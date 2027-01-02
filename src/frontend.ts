import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import { type FnSort, type Lit, type Sort, UNKNOWN, Unsupported, fill, isScalar, leaves, sameSort, sameType, showSort, unionOf } from "./values.ts";

export interface Fn {
  id: number;
  name: string;
  node: ts.FunctionDeclaration | ts.ArrowFunction | ts.FunctionExpression | ts.MethodDeclaration | ts.GetAccessorDeclaration | ts.SetAccessorDeclaration | ts.ConstructorDeclaration;
  file: ts.SourceFile;
  symbol: ts.Symbol;
  params: { name: string; symbol: ts.Symbol; sort: Sort }[];
  ret: Sort;
  requires: ts.Expression[];
  ensures: ts.ArrowFunction[];
  decreases?: ts.Expression;
  /** What the class says of every object, its parents' facts first. For a constructor and for methods that use `this`. */
  facts: ts.Expression[];
  /** It throws when one of these holds on entry, and only then. */
  throws: ts.Expression[];
  total: boolean;
  spec: boolean;
  trusted: boolean;
  /** Parameters whose contents may change. */
  modifies: ts.Symbol[];
  /** The result is newly made and unshared. */
  fresh: boolean;
  /** `ret` is then what its promise gives. */
  async?: boolean;
  /** Contracted methods this one replaces in a parent class. */
  overrides: Fn[];
  body: ts.Statement[];
  /** From tsproof/std, which was proved when this package was built. Its contract is used, not re-proved. */
  library: boolean;
  /** The function that this one returns, when that has a contract of its own. */
  gives?: Fn;
  /** The function that returns this one. */
  maker?: Fn;
  /** Function parameters whose calls are counted, because a contract here uses `calls(f)`. */
  counted: Set<ts.Symbol>;
  /** Set when the signature or contract header is outside the subset. */
  error?: Unsupported;
}

export interface Project {
  program: ts.Program;
  checker: ts.TypeChecker;
  files: ts.SourceFile[];
  fns: Map<ts.Symbol, Fn>;
  /** A setter has the same symbol as its getter, so setters are in `fns` under a key found here. */
  setters: Map<ts.Symbol, ts.Symbol>;
  tsErrors: ts.Diagnostic[];
  /** Contract calls that no verified function owns. Reported, so they cannot be silently skipped. */
  stray: ts.CallExpression[];
  unchecked: string[];
  /** Overrides that would escape checking. */
  problems: { node: ts.Node; message: string }[];
}

/** Stands for `this` wherever parameters are looked up. */
export const THIS = { name: "this" } as ts.Symbol;

const HEADER = new Set(["requires", "ensures", "decreases", "total", "spec", "trusted", "modifies", "fresh", "throws"]);

export const collectFiles = (inputs: string[]): string[] => {
  const out: string[] = [];
  const visit = (p: string, explicit: boolean): void => {
    const stat = fs.statSync(p);
    if (stat.isDirectory()) {
      for (const e of fs.readdirSync(p).sort()) {
        if (e !== "node_modules" && !e.startsWith(".")) visit(path.join(p, e), false);
      }
    } else if (/\.(ts|tsx|mts|cts)$/.test(p) && !/\.d\.[mc]?ts$/.test(p)) out.push(path.resolve(p));
    else if (explicit) throw new Error(`${p}: only TypeScript files can be verified`);
  };
  for (const i of inputs) visit(i, true);
  return [...new Set(out.map((f) => fs.realpathSync(f)))];
};

export const compilerOptions = (from: string): ts.CompilerOptions => {
  const cfg = ts.findConfigFile(from, ts.sys.fileExists);
  let options: ts.CompilerOptions = {
    target: ts.ScriptTarget.ES2022,
    module: ts.ModuleKind.ESNext,
    moduleResolution: ts.ModuleResolutionKind.Bundler,
  };
  if (cfg) {
    const read = ts.readConfigFile(cfg, ts.sys.readFile);
    if (read.error) throw new Error(ts.flattenDiagnosticMessageText(read.error.messageText, "\n"));
    options = ts.parseJsonConfigFileContent(read.config, ts.sys, path.dirname(cfg)).options;
  }
  // The proofs rely on strict types, whatever the project config says.
  return {
    ...options, strict: true, strictNullChecks: true, noImplicitAny: true, noImplicitReturns: true,
    noEmit: true, skipLibCheck: true, allowImportingTsExtensions: true, rewriteRelativeImportExtensions: false,
    composite: false, incremental: false, declaration: false, declarationMap: false, emitDeclarationOnly: false,
    // Style rules. Fall-through in particular is modelled exactly, so it needs no ban.
    noFallthroughCasesInSwitch: false, erasableSyntaxOnly: false, noUnusedLocals: false, noUnusedParameters: false, rootDir: undefined, tsBuildInfoFile: undefined,
  };
};

const PACKAGE = path.join(import.meta.dirname, "..");
const STD = path.join(PACKAGE, "std") + path.sep;
const inStd = (file: string): boolean => path.resolve(file).startsWith(STD);

const contractFiles = new Map<string, boolean>();
const isContractFile = (file: string): boolean => {
  let known = contractFiles.get(file);
  if (known === undefined) {
    known = false;
    if (/^contracts\.(d\.)?ts$/.test(path.basename(file))) {
      const pkg = path.join(path.dirname(file), "..", "package.json");
      known = fs.existsSync(pkg) && JSON.parse(fs.readFileSync(pkg, "utf8")).name === "tsproof";
    }
    contractFiles.set(file, known);
  }
  return known;
};

export const resolveSymbol = (checker: ts.TypeChecker, node: ts.Node): ts.Symbol | undefined => {
  // In `{ xs }` the name is both a new property and a variable. The variable is what matters.
  const s = ts.isShorthandPropertyAssignment(node.parent) && node.parent.name === node ? checker.getShorthandAssignmentValueSymbol(node.parent) : checker.getSymbolAtLocation(node);
  if (s && s.flags & ts.SymbolFlags.Alias) return checker.getAliasedSymbol(s);
  // The compiler sometimes gives a member another symbol where it is used. Its declaration has the original.
  const d = s && s.flags & ts.SymbolFlags.Transient ? s.valueDeclaration : undefined;
  return d && ts.isClassElement(d) && d.name ? checker.getSymbolAtLocation(d.name) ?? s : s;
};

/** Name of the tsproof contract function this node calls, decided by symbol and not by spelling. */
export const contractName = (checker: ts.TypeChecker, node: ts.Node): string | undefined => {
  if (!ts.isCallExpression(node)) return undefined;
  const callee = ts.isPropertyAccessExpression(node.expression) ? node.expression.name : node.expression;
  if (!ts.isIdentifier(callee)) return undefined;
  const s = resolveSymbol(checker, callee);
  const d = s?.declarations?.[0];
  return s && d && (ts.isVariableDeclaration(d) || ts.isFunctionDeclaration(d)) && isContractFile(d.getSourceFile().fileName) ? s.name : undefined;
};

/** `isEqual` from the library. The verifier knows what it means, because no contract can say that for every type. */
export const isEqualFn = (fn: Fn): boolean => fn.library && fn.name === "isEqual";

const classIds = new Map<ts.Symbol, number>();
const classId = (s: ts.Symbol): number => {
  if (!classIds.has(s)) classIds.set(s, classIds.size + 1);
  return classIds.get(s)!;
};

export const baseClass = (checker: ts.TypeChecker, c: ts.ClassLikeDeclaration): ts.ClassLikeDeclaration | undefined => {
  const parent = c.heritageClauses?.find((h) => h.token === ts.SyntaxKind.ExtendsKeyword)?.types[0];
  return parent && resolveSymbol(checker, parent.expression)?.declarations?.find(ts.isClassLike);
};

/** `super(…);` in a constructor. */
export const isSuperCall = (s: ts.Node | undefined): s is ts.ExpressionStatement & { expression: ts.CallExpression } =>
  !!s && ts.isExpressionStatement(s) && ts.isCallExpression(s.expression) && s.expression.expression.kind === ts.SyntaxKind.SuperKeyword;

/** The type of a field that starts as a plain literal. As for `let`, an integer literal means int. */
const literalSort = (e: ts.Expression): Sort | undefined => {
  if (ts.isStringLiteral(e)) return { k: "string" };
  if (e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword) return { k: "bool" };
  const n = ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken ? e.operand : e;
  return ts.isNumericLiteral(n) ? { k: Number.isSafeInteger(Number(n.text)) ? "int" : "number" } : undefined;
};

/** Data fields of a class, parents first. Methods and accessors are left out, so using one is refused. */
/** The type of each class seen so far, by its number. */
export const CLASSES = new Map<number, Extract<Sort, { k: "record" }>>();
export const classSort = (checker: ts.TypeChecker, c: ts.ClassLikeDeclaration, symbol: ts.Symbol, depth = 0): Sort => {
  const fields: Record<string, Sort> = {};
  if (c.typeParameters) throw new Unsupported(c, "generic classes are not supported");
  const parent = baseClass(checker, c);
  if (parent) {
    const p = checker.getSymbolAtLocation(parent.name!);
    const s = classSort(checker, parent, p!, depth + 1);
    if (s.k === "record") Object.assign(fields, s.fields);
  } else if (c.heritageClauses?.some((h) => h.token === ts.SyntaxKind.ExtendsKeyword)) throw new Unsupported(c, "the parent class cannot be resolved");
  const add = (at: ts.Node, name: ts.PropertyName | ts.BindingName, type: ts.TypeNode | undefined, optional: boolean): void => {
    if (!ts.isIdentifier(name) && !ts.isPrivateIdentifier(name)) throw new Unsupported(at, "class fields need plain names");
    if (!type) throw new Unsupported(at, `field '${name.text}' needs a type`);
    if (Object.hasOwn(fields, name.text)) throw new Unsupported(at, `field '${name.text}' is declared again`);
    const s = sortOf(checker, type, depth + 1);
    fields[name.text] = optional ? unionOf([s, { k: "undefined" }]) : s;
  };
  for (const m of c.members) {
    if (ts.isPropertyDeclaration(m)) {
      if (m.modifiers?.some((x) => x.kind === ts.SyntaxKind.StaticKeyword || x.kind === ts.SyntaxKind.AccessorKeyword)) continue;
      const start = !m.type && m.initializer && literalSort(m.initializer);
      if (start && ts.isIdentifier(m.name) && !Object.hasOwn(fields, m.name.text)) fields[m.name.text] = start;
      else add(m, m.name, m.type, !!m.questionToken);
    } else if (ts.isConstructorDeclaration(m)) {
      for (const p of m.parameters) if (ts.isParameterPropertyDeclaration(p, m)) add(p, p.name, p.type, !!p.questionToken);
    }
  }
  const cls = classId(symbol), sort: Sort = { k: "record", name: symbol.name, fields, cls };
  CLASSES.set(cls, sort);
  return sort;
};

/** `Map<K, V>` or `Set<K>`, from what is written between the angle brackets. */
export const collectionSort = (checker: ts.TypeChecker, at: ts.Node, args: readonly ts.TypeNode[], depth = 0): Sort => {
  const bad = (why: string): never => { throw new Unsupported(at, `'${at.getText()}' is not supported: ${why}`); };
  const key = sortOf(checker, args[0]!, depth + 1);
  if (key.k !== "int" && key.k !== "string" && key.k !== "bool") return bad(`keys must be int, string or boolean, not ${showSort(key)}`);
  if (!args[1]) return { k: "map", key };
  const val = sortOf(checker, args[1], depth + 1);
  return leaves(val).length ? { k: "map", key, val } : bad("its values hold nothing");
};

export const sortOf = (checker: ts.TypeChecker, t: ts.TypeNode, depth = 0): Sort => {
  const bad = (why: string): never => {
    throw new Unsupported(t, `type '${t.getText()}' ${why}`);
  };
  if (depth > 8) bad("is recursive or too deeply nested");
  if (ts.isParenthesizedTypeNode(t)) return sortOf(checker, t.type, depth);
  switch (t.kind) {
    case ts.SyntaxKind.NumberKeyword: return { k: "number" };
    case ts.SyntaxKind.BooleanKeyword: return { k: "bool" };
    case ts.SyntaxKind.StringKeyword: return { k: "string" };
    case ts.SyntaxKind.VoidKeyword: return { k: "void" };
    case ts.SyntaxKind.UndefinedKeyword: return { k: "undefined" };
    case ts.SyntaxKind.UnknownKeyword: return UNKNOWN;
  }
  // A type guard gives a boolean. What it says about the type is checked again wherever that is relied on.
  if (ts.isTypePredicateNode(t) && !t.assertsModifier) return { k: "bool" };
  if (ts.isLiteralTypeNode(t)) {
    const l = t.literal;
    if (l.kind === ts.SyntaxKind.NullKeyword) return { k: "null" };
    if (l.kind === ts.SyntaxKind.TrueKeyword || l.kind === ts.SyntaxKind.FalseKeyword) return { k: "bool", of: [l.kind === ts.SyntaxKind.TrueKeyword] };
    if (ts.isStringLiteral(l)) return { k: "string", of: [l.text] };
    const n = Number(l.getText());
    if (Number.isSafeInteger(n)) return { k: "int", of: [n as Lit] };
    return bad("is not supported");
  }
  if (ts.isUnionTypeNode(t)) {
    const u = unionOf(t.types.map((x) => sortOf(checker, x, depth + 1)), t.getText());
    if (u.k === "union") {
      const kinds = u.alts.map((a) => a.k);
      if (kinds.includes("void")) bad("mixes void with other types");
      if (kinds.includes("int") && kinds.includes("number")) bad("mixes int and number, which cannot be told apart");
    }
    return u;
  }
  const array = (e: ts.TypeNode): Sort => {
    const s = sortOf(checker, e, depth + 1);
    if (leaves(s).length === 0) return bad("is not supported: its items hold nothing");
    return { k: "array", elem: s };
  };
  const dictionary = (v: ts.TypeNode): Sort => {
    const val = sortOf(checker, v, depth + 1);
    return leaves(val).length ? { k: "map", key: { k: "string" }, val, dict: true } : bad("is not supported: its values hold nothing");
  };
  const record = (name: string, members: ts.NodeArray<ts.TypeElement>): Sort => {
    const only = members[0];
    if (members.length === 1 && only && ts.isIndexSignatureDeclaration(only)) {
      if (only.parameters[0]!.type?.kind !== ts.SyntaxKind.StringKeyword) return bad("is not supported: its keys must be strings");
      return dictionary(only.type);
    }
    const fields: [string, Sort][] = [];
    for (const m of members) {
      if (!ts.isPropertySignature(m) || !m.type || !ts.isIdentifier(m.name)) {
        throw new Unsupported(m, `member '${m.getText()}' is not supported: use plainly named data fields`);
      }
      const s = sortOf(checker, m.type, depth + 1);
      fields.push([m.name.text, m.questionToken ? unionOf([s, { k: "undefined" }]) : s]);
    }
    return { k: "record", name, fields: Object.fromEntries(fields) };
  };
  if (ts.isArrayTypeNode(t)) return array(t.elementType);
  if (ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.ReadonlyKeyword) return sortOf(checker, t.type, depth + 1);
  if (ts.isTypeLiteralNode(t)) return record("{…}", t.members);
  if (ts.isTypeReferenceNode(t)) {
    const sym = resolveSymbol(checker, t.typeName);
    const decl = sym?.declarations?.[0];
    if (!sym || !decl) return bad("cannot be resolved");
    const lib = /[\\/]lib\.[^\\/]*\.d\.ts$/.test(decl.getSourceFile().fileName);
    const arg = t.typeArguments?.[0];
    if (ts.isTypeParameterDeclaration(decl)) {
      const list = (decl.parent as ts.SignatureDeclaration | ts.TypeAliasDeclaration | ts.InterfaceDeclaration).typeParameters;
      const id = list?.indexOf(decl) ?? -1;
      return id < 0 ? bad("is not supported") : { k: "opaque", name: sym.name, id };
    }
    if (lib && arg && (sym.name === "Array" || sym.name === "ReadonlyArray")) return array(arg);
    const kind = lib && /^(Readonly)?(Map|Set)$/.exec(sym.name)?.[2];
    if (kind && t.typeArguments?.length === (kind === "Map" ? 2 : 1)) return collectionSort(checker, t, t.typeArguments, depth);
    if (lib && sym.name === "Record" && t.typeArguments?.length === 2) {
      const key = sortOf(checker, arg!, depth + 1);
      if (key.k !== "string") return bad("is not supported: its keys must be strings");
      if (!key.of) return dictionary(t.typeArguments[1]!);
      const val = sortOf(checker, t.typeArguments[1]!, depth + 1);
      return { k: "record", name: t.getText(), fields: Object.fromEntries(key.of.map((f) => [f, val])) };
    }
    if (lib && arg && sym.name === "Readonly") return sortOf(checker, arg, depth + 1);
    const generic = (ts.isTypeAliasDeclaration(decl) || ts.isInterfaceDeclaration(decl)) && !lib ? decl.typeParameters : undefined;
    if (generic?.length !== t.typeArguments?.length) return bad(generic ? "needs all its type arguments" : "is generic, which is not supported");
    if (generic) {
      const types = new Map(t.typeArguments!.map((a, i) => [i, sortOf(checker, a, depth + 1)] as const));
      if (ts.isInterfaceDeclaration(decl) && (decl.heritageClauses || sym.declarations!.length > 1)) return bad("uses extends or declaration merging, which is not supported");
      const s = fill(ts.isInterfaceDeclaration(decl) ? record(sym.name, decl.members) : sortOf(checker, (decl as ts.TypeAliasDeclaration).type, depth + 1), types);
      return s.k === "record" || s.k === "union" ? { ...s, name: t.getText() } : s;
    }
    if (ts.isTypeAliasDeclaration(decl)) {
      if (sym.name === "int" && isContractFile(decl.getSourceFile().fileName)) return { k: "int" };
      const s = sortOf(checker, decl.type, depth + 1);
      return s.k === "record" || s.k === "union" ? { ...s, name: sym.name } : s;
    }
    if (ts.isInterfaceDeclaration(decl)) {
      if (decl.heritageClauses || sym.declarations!.length > 1) return bad("uses extends or declaration merging, which is not supported");
      return record(sym.name, decl.members);
    }
    if (ts.isClassDeclaration(decl) && decl.name && sym.declarations!.length === 1) return classSort(checker, decl, sym, depth);
  }
  return bad("is not supported");
};

/** Values that nothing can change, whoever else has them. */
export const simple = (s: Sort): boolean => isScalar(s) || s.k === "null" || s.k === "undefined" || (s.k === "union" && s.alts.every(simple));

/** The `T` in `Promise<T>`. */
const promised = (checker: ts.TypeChecker, t: ts.TypeNode): ts.TypeNode => {
  const s = ts.isTypeReferenceNode(t) ? resolveSymbol(checker, t.typeName) : undefined;
  if (!s || s.name !== "Promise" || !s.declarations?.every((d) => /[\\/]lib\.[^\\/]*\.d\.ts$/.test(d.getSourceFile().fileName))) throw new Unsupported(t, "an async function needs the return type Promise<…>");
  return (t as ts.TypeReferenceNode).typeArguments![0]!;
};

/** The type of a parameter or result, which may also be a function. */
export const paramSort = (checker: ts.TypeChecker, t: ts.TypeNode, result = false): Sort => {
  let f: ts.TypeNode = t;
  for (let depth = 0; depth < 8; depth++) {
    if (ts.isParenthesizedTypeNode(f)) f = f.type;
    else if (ts.isTypeReferenceNode(f) && !f.typeArguments) {
      const d = resolveSymbol(checker, f.typeName)?.declarations?.[0];
      if (!d || !ts.isTypeAliasDeclaration(d) || d.typeParameters || isContractFile(d.getSourceFile().fileName)) break;
      f = d.type;
    } else break;
  }
  if (!ts.isFunctionTypeNode(f)) return sortOf(checker, t);
  const part = (x: ts.TypeNode): Sort => {
    const s = sortOf(checker, x);
    if (leaves(s).length === 0) throw new Unsupported(x, "a function parameter must take and return values here");
    return s;
  };
  // A function that returns nothing is only useful for what it keeps, so that is for the one that makes it to say.
  const gives = (x: ts.TypeNode): Sort => { const s = paramSort(checker, x); return s.k === "fn" || (result && s.k === "void") ? s : part(x); };
  if (f.typeParameters) throw new Unsupported(t, "generic functions are not supported");
  if (f.parameters.some((p) => !p.type || p.questionToken || p.dotDotDotToken || !ts.isIdentifier(p.name) || p.name.text === "this")) throw new Unsupported(t, "the parameters here must be plain, typed and required");
  return { k: "fn", params: f.parameters.map((p) => part(p.type!)), ret: gives(f.type) };
};

const isStaticMember = (m: ts.ClassElement): boolean => ts.canHaveModifiers(m) && !!ts.getModifiers(m)?.some((x) => x.kind === ts.SyntaxKind.StaticKeyword);

/** Where sources are read from, when that is not the working tree. */
export interface Sources { roots: string[]; read(file: string): string | undefined | null }

export const loadProject = (paths: string[], sources?: Sources): Project => {
  const roots = sources?.roots ?? collectFiles(paths);
  if (roots.length === 0) throw new Error("no TypeScript files found");
  const options = compilerOptions(path.dirname(roots[0]!));
  const host = ts.createCompilerHost(options, true);
  if (sources) {
    // `null` means the file does not exist there; `undefined` defers to the disk.
    const { readFile, fileExists } = host;
    host.readFile = (f) => { const t = sources.read(f); return t === undefined ? readFile(f) : t ?? undefined; };
    host.fileExists = (f) => { const t = sources.read(f); return t === undefined ? fileExists(f) : t !== null; };
    host.getSourceFile = (f, target) => { const t = host.readFile(f); return t === undefined ? undefined : ts.createSourceFile(f, t, target, true); };
  }
  // Users' compilers see plain declarations for tsproof/std. The verifier needs the contracts, so it reads the source.
  const cache = ts.createModuleResolutionCache(process.cwd(), (f) => f, options);
  host.resolveModuleNameLiterals = (names, from, redirect, opts, file) => names.map((n) => {
    const std = /^tsproof\/std(?:\/([a-z]+))?$/.exec(n.text);
    if (std) return { resolvedModule: { resolvedFileName: `${STD}${std[1] ?? "index"}.ts`, extension: ts.Extension.Ts, isExternalLibraryImport: false } };
    return ts.resolveModuleName(n.text, from, opts, host, cache, redirect, ts.getModeForUsageLocation(file, n, opts));
  });
  const program = ts.createProgram(roots, options, host);
  const checkingStd = roots.some(inStd);
  const isLibrary = (f: ts.SourceFile): boolean => !checkingStd && inStd(f.fileName);
  const checker = program.getTypeChecker();
  // Imported files are included: their contracts are used, so they must be proved too.
  const readable = program.getSourceFiles().filter(
    (f) => !f.isDeclarationFile && (inStd(f.fileName) || !program.isSourceFileFromExternalLibrary(f)) && !isContractFile(f.fileName),
  );
  const files = readable.filter((f) => !isLibrary(f));
  const tsErrors = ts.getPreEmitDiagnostics(program).filter((d) => d.category === ts.DiagnosticCategory.Error);
  const fns = new Map<ts.Symbol, Fn>(), setters: Project["setters"] = new Map();
  const stray: ts.CallExpression[] = [];
  const unchecked: string[] = [];
  const problems: Project["problems"] = [];
  const facts = new Map<ts.ClassLikeDeclaration, ts.Expression[]>();
  let id = 0;

  for (const file of readable) {
    const owned = new Set<ts.Node>();
    const add = (node: Fn["node"], name: ts.Identifier, owner?: ts.ClassDeclaration, isStatic = false, maker?: Fn): void => {
      const statements = node.body && ts.isBlock(node.body) ? node.body.statements : [];
      const headers: { name: string; call: ts.CallExpression }[] = [];
      // super(…) may come before the contract.
      const first = ts.isConstructorDeclaration(node) && isSuperCall(statements[0]) ? 1 : 0;
      for (const st of statements.slice(first)) {
        const c = ts.isExpressionStatement(st) ? contractName(checker, st.expression) : undefined;
        // In a constructor, an invariant is a fact about every object of the class.
        if (!c || (!HEADER.has(c) && !(c === "invariant" && (ts.isConstructorDeclaration(node) || maker)))) break;
        headers.push({ name: c, call: (st as ts.ExpressionStatement).expression as ts.CallExpression });
      }
      if (headers.length === 0) { if (!isLibrary(file) && !owner && !maker) unchecked.push(name.text); return; }
      owned.add(node);
      const setter = ts.isSetAccessorDeclaration(node);
      let symbol = maker ? (node as unknown as { symbol: ts.Symbol }).symbol : checker.getSymbolAtLocation(name)!;
      if (setter) { const key = { name: symbol.name } as ts.Symbol; setters.set(symbol, key); symbol = key; }
      const has = (n: string): boolean => headers.some((h) => h.name === n);
      const fn: Fn = {
        id: id++, name: maker ? `${maker.name}()` : owner ? `${owner.name!.text}.${ts.isConstructorDeclaration(node) ? "constructor" : name.text}${setter ? " (set)" : ""}` : name.text, node, file, symbol, params: [], ret: { k: "void" }, requires: [], ensures: [], facts: [], throws: [],
        total: has("total"), spec: has("spec"), trusted: has("trusted"), modifies: [], fresh: has("fresh"), overrides: [], maker, counted: new Set(maker?.counted), library: isLibrary(file), body: [...statements.slice(0, first), ...statements.slice(first + headers.length)],
      };
      fns.set(symbol, fn);
      if (maker) maker.gives = fn;
      else {
        const count = (n: ts.Node): void => {
          const s = contractName(checker, n) === "calls" ? resolveSymbol(checker, (n as ts.CallExpression).arguments[0]!) : undefined;
          if (s) fn.counted.add(s);
          ts.forEachChild(n, count);
        };
        count(node);
      }
      try {
        if (maker) {
          const used = headers.find((h) => ["spec", "trusted", "modifies", "throws", "decreases"].includes(h.name));
          if (used) throw new Unsupported(used.call, `${used.name}(...) is not supported in a function that is returned`);
          if (node.typeParameters) throw new Unsupported(name, "a function that is returned cannot be generic by itself; make the function that returns it generic");
          if (maker.async || node.modifiers?.length) throw new Unsupported(node, "async functions that are returned, or that return one, are not supported");
        }
        for (const h of headers) {
          const counts = (n: ts.Node): boolean => contractName(checker, n) === "calls" || !!ts.forEachChild(n, (c) => counts(c) || undefined);
          if (!["ensures", "invariant"].includes(h.name) && counts(h.call)) throw new Unsupported(h.call, "calls(...) is for ensures, invariant and assert");
        }
        if (node.asteriskToken) throw new Unsupported(name, "generators are not supported");
        if (node.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) {
          if (has("spec")) throw new Unsupported(name, "a spec function cannot be async");
          fn.async = true;
        }
        if (ts.isConstructorDeclaration(node)) {
          for (const h of ["spec", "fresh", "trusted"]) if (has(h)) throw new Unsupported(name, `${h}() is not for constructors`);
          fn.ret = classSort(checker, owner!, symbol);
        } else if (owner && !isStatic) {
          if (owner.typeParameters) throw new Unsupported(name, "generic classes are not supported");
          const c = checker.getSymbolAtLocation(owner.name!)!;
          fn.params.push({ name: "this", symbol: THIS, sort: classSort(checker, owner, c) });
        }
        for (const p of node.parameters) {
          if (!ts.isIdentifier(p.name) || p.questionToken || p.initializer || p.dotDotDotToken || !p.type) {
            throw new Unsupported(p, "parameters must be plain, typed and required");
          }
          // `constructor(public n: int)` makes both a parameter and a field. The body means the parameter.
          const symbol = ts.isParameterPropertyDeclaration(p, p.parent) ? checker.getSymbolsOfParameterPropertyDeclaration(p, p.name.text)[0]! : checker.getSymbolAtLocation(p.name)!;
          fn.params.push({ name: p.name.text, symbol, sort: paramSort(checker, p.type) });
        }
        if (setter && isStatic) throw new Unsupported(name, "static setters are not supported");
        if (setter && has("fresh")) throw new Unsupported(name, "fresh() is not for setters");
        if (!ts.isConstructorDeclaration(node) && !setter) {
          if (!node.type) throw new Unsupported(name, "a verified function needs an explicit return type");
          fn.ret = fn.async ? sortOf(checker, promised(checker, node.type)) : paramSort(checker, node.type, true);
          if (fn.async) {
            const t = checker.getTypeFromTypeNode(promised(checker, node.type));
            // A promise that gives such an object calls its then() instead, and gives what that gives.
            if ((t.isUnion() ? t.types : [t]).some((x) => x.getProperty("then"))) throw new Unsupported(node.type, "an async function cannot give an object with a 'then'");
          }
          if (fn.async && !fn.fresh && fn.ret.k !== "void" && !simple(fn.ret)) throw new Unsupported(node.type, "an async function that gives an array or object needs fresh(): otherwise other code could still change it");
        }
        for (const { name: h, call } of headers) {
          const arg = call.arguments[0];
          if (h === "modifies") {
            for (const a of call.arguments) {
              const target = a.kind === ts.SyntaxKind.ThisKeyword ? THIS : resolveSymbol(checker, a);
              const p = fn.params.find((x) => x.symbol === target);
              if (!p || !["array", "record", "map"].includes(p.sort.k)) throw new Unsupported(a, "modifies(...) takes array, object, Map or Set parameters, or this");
              fn.modifies.push(p.symbol);
            }
          }
          if (h === "requires") fn.requires.push(arg!);
          if (h === "invariant") {
            const check = (n: ts.Node): void => {
              const d = ts.isIdentifier(n) ? resolveSymbol(checker, n)?.declarations?.[0] : undefined;
              // `this.n` and the parameter `n` differ, and methods only know the first.
              if (d && ts.isParameter(d) && d.parent === node && maker) throw new Unsupported(n, `this holds between calls, when there is no '${n.getText()}', so it can only speak of what the function keeps`);
              if (d && ts.isParameter(d) && d.parent === node && !(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)) throw new Unsupported(n, `a fact about every object can only speak of 'this', so write this.${n.getText()} or use ensures`);
              if (contractName(checker, n) === "old") throw new Unsupported(n, maker ? "what holds between calls cannot use old(...)" : "a fact about every object cannot use old(...)");
              ts.forEachChild(n, check);
            };
            check(arg!);
            if (maker) fn.facts.push(arg!);
            else facts.set(owner!, [...(facts.get(owner!) ?? []), arg!]);
          }
          if (h === "throws") fn.throws.push(arg!);
          if (h === "decreases") {
            if (fn.decreases) throw new Unsupported(call, "only one decreases clause is allowed");
            fn.decreases = arg!;
          }
          if (h === "ensures") {
            if (!arg || !ts.isArrowFunction(arg) || ts.isBlock(arg.body) || arg.parameters.length > 1) {
              throw new Unsupported(call, "write ensures((r: int) => condition), with the return type of the function");
            }
            const r = arg.parameters[0];
            if (r && (!ts.isIdentifier(r.name) || r.questionToken || r.initializer || r.dotDotDotToken)) throw new Unsupported(r, "write the result in ensures as a plain name, as in ensures((r: int) => condition)");
            if (ts.isConstructorDeclaration(node) && arg.parameters.length) throw new Unsupported(call, "write ensures(() => condition) in a constructor, and use this");
            // The contract is about what the function really returns, so another type here would only mislead the reader and the editor.
            if (r?.type && r.type.kind !== ts.SyntaxKind.AnyKeyword && !sameType(paramSort(checker, r.type, true), fn.ret)) {
              const ret = node.type && !setter ? (fn.async ? promised(checker, node.type) : node.type) : undefined;
              throw new Unsupported(r.type, `the function returns ${!ret ? "nothing" : ts.isTypePredicateNode(ret) ? "boolean" : ret.getText()}, so the result cannot be declared as ${r.type.getText()} here`);
            }
            fn.ensures.push(arg);
          }
        }
        if (fn.fresh && !["array", "record", "map"].includes(fn.ret.k)) throw new Unsupported(name, "fresh() is for functions that return an array, object, Map or Set");
        if (fn.spec && (fn.trusted || fn.fresh || fn.modifies.length || fn.requires.length || fn.ensures.length || fn.throws.length)) {
          throw new Unsupported(name, "a spec function takes only spec() and decreases(...)");
        }
        if (fn.ret.k === "fn" && (fn.spec || fn.trusted)) throw new Unsupported(name, `a ${fn.spec ? "spec" : "trusted"} function cannot return a function`);
        if (maker) {
          const own: FnSort = { k: "fn", params: fn.params.map((p) => p.sort), ret: fn.ret };
          if (!sameSort(own, maker.ret)) throw new Unsupported(node, `this function is ${showSort(own)}, but '${maker.name}' says that it returns ${showSort(maker.ret)}; give both the same types`);
        }
        const last = statements.at(-1), inner = last && ts.isReturnStatement(last) && last.expression;
        let given = inner;
        while (given && ts.isParenthesizedExpression(given)) given = given.expression;
        if (given && ts.isArrowFunction(given) && !owner && fn.ret.k === "fn") add(given, name, undefined, false, fn);
      } catch (e) {
        if (!(e instanceof Unsupported)) throw e;
        fn.error = e;
      }
    };

    for (const s of file.statements) {
      if (ts.isFunctionDeclaration(s) && s.name && s.body) add(s, s.name);
      else if (ts.isClassDeclaration(s) && s.name) {
        for (const m of s.members) {
          // Known by its class, which is the name written after `new`.
          if (ts.isConstructorDeclaration(m) && m.body) add(m, s.name, s);
          if ((ts.isMethodDeclaration(m) || ts.isAccessor(m)) && m.body && ts.isIdentifier(m.name)) add(m, m.name, s, isStaticMember(m));
        }
      }
      else if (ts.isVariableStatement(s) && s.declarationList.flags & ts.NodeFlags.Const) {
        for (const d of s.declarationList.declarations) {
          const init = d.initializer;
          if (init && ts.isIdentifier(d.name) && (ts.isArrowFunction(init) || ts.isFunctionExpression(init))) add(init, d.name);
        }
      }
    }
    const scan = (n: ts.Node): void => {
      if (owned.has(n)) return;
      if (contractName(checker, n)) stray.push(n as ts.CallExpression);
      else ts.forEachChild(n, scan);
    };
    scan(file);
  }
  if (facts.size) for (const fn of fns.values()) {
    if (fn.spec || !(ts.isConstructorDeclaration(fn.node) || fn.params[0]?.symbol === THIS)) continue;
    for (let c: ts.ClassLikeDeclaration | undefined = fn.node.parent as ts.ClassDeclaration, depth = 0; c && depth < 50; c = baseClass(checker, c), depth++) fn.facts.unshift(...(facts.get(c) ?? []));
  }
  const contracted = (m: ts.ClassElement): Fn | undefined => {
    const s = checker.getSymbolAtLocation(m.name!)!, key = ts.isSetAccessorDeclaration(m) ? setters.get(s) : s;
    return key && fns.get(key);
  };
  /** The name of a class member, also when it is computed as in ["m"]. Undefined if it is only known when the program runs. */
  const nameOf = (m: ts.ClassElement): string | undefined => {
    const n = m.name!;
    if (!ts.isComputedPropertyName(n)) return n.text;
    const t = checker.getTypeAtLocation(n.expression);
    if (t.isStringLiteral() || t.isNumberLiteral()) return String(t.value);
    // A symbol is never the same as a name, and only names have contracts.
    return t.flags & ts.TypeFlags.ESSymbolLike ? "" : undefined;
  };
  // A call through a parent class may reach any override, so each must keep the parent's contract.
  const classes = (n: ts.Node): void => {
    if (ts.isClassLike(n)) {
      // The parent can also be an expression, such as a call, and then only its type is known.
      let top: ts.ClassLikeDeclaration = n;
      for (let depth = 0; depth < 50; depth++) { const next = baseClass(checker, top); if (!next) break; top = next; }
      const from = top.heritageClauses?.find((h) => h.token === ts.SyntaxKind.ExtendsKeyword)?.types[0];
      if (from && checker.getTypeAtLocation(from).getProperties().some((s) => fns.has(s) || s.declarations?.some((d) => ts.isClassElement(d) && d.name && contracted(d)))) {
        problems.push({ node: from, message: "name the parent class directly here, because it has methods with contracts that must be kept" });
      }
      for (const m of n.members) {
        const name = m.name;
        // Static members are always called through one named class, so nothing can take their place.
        if (!name || ts.isPrivateIdentifier(name) || isStaticMember(m)) continue;
        const text = nameOf(m), is = (x: ts.ClassElement): boolean => !!x.name && !ts.isPrivateIdentifier(x.name) && !isStaticMember(x) && nameOf(x) === text;
        for (let p = baseClass(checker, n), depth = 0; p && depth < 50; p = baseClass(checker, p), depth++) {
          if (text === undefined) {
            if (p.members.some((x) => x.name && !isStaticMember(x) && contracted(x))) problems.push({ node: name, message: "this name is only known at run time, so it could replace a method that has a contract" });
            continue;
          }
          const above = p.members.filter(is);
          const twin = ts.isAccessor(m) && above.find((x) => ts.isAccessor(x) && x.kind !== m.kind), same = above.find((x) => x.kind === m.kind) ?? above.find((x) => !ts.isAccessor(x));
          // A getter on its own hides the setter of the parent, and the other way round.
          if (twin && contracted(twin) && !n.members.some((x) => x.kind === twin.kind && is(x))) problems.push({ node: name, message: `'${text}' hides ${contracted(twin)!.name}, which has a contract, so it needs both a getter and a setter` });
          const base = same && contracted(same);
          if (!base) continue;
          const own = contracted(m);
          if (own) own.overrides.push(base);
          else problems.push({ node: name, message: `'${text}' replaces ${base.name}, which has a contract, so it needs one too` });
        }
      }
    }
    ts.forEachChild(n, classes);
  };
  files.forEach(classes);
  return { program, checker, files, fns, setters, tsErrors, stray, unchecked, problems };
};
