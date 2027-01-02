import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import { type Report, verifiedSources } from "./api.ts";
import { type Project, THIS, compilerOptions, contractName } from "./frontend.ts";
import { type Lit, type Sort, showSort } from "./values.ts";

/** Emit JavaScript with every contract erased. Call only with a report that passed. */
export const emit = (outDir: string, report: Report, guard = false): string[] => {
  if (!report.ok) throw new Error("refusing to emit: verification did not pass");
  const project = verifiedSources.get(report);
  if (!project) throw new Error("this report did not come from verify()");
  const root = commonDir(project.files.map((f) => f.fileName));
  const written: string[] = [];
  const options = compilerOptions(root);
  for (const file of project.files) {
    const cuts: { from: number; to: number; text: string }[] = [];
    for (const fn of project.fns.values()) {
      if (fn.spec && fn.file === file && !guard) {
        const b = fn.node.body!;
        cuts.push({ from: b.getStart(), to: b.end, text: `{ throw new Error("${fn.name} is proof-only"); }` });
      }
    }
    let guarded = false;
    if (guard) {
      // The facts of a class become a method of it, where the names in them mean the same.
      for (const fn of project.fns.values()) {
        const own = ts.isConstructorDeclaration(fn.node) && fn.file === file ? fn.facts.filter((f) => classOf(f) === fn.node.parent) : [];
        if (!own.length) continue;
        guarded = true;
        const name = (fn.node.parent as ts.ClassDeclaration).name!.text, at = fn.node.getStart();
        cuts.push({ from: at, to: at, text: `$tsproofFacts${name}(from: string): void {${own.map((f) => ` if (!(${asCode(project, f)})) throw new RangeError(from + ${JSON.stringify(`: not true of this ${name}: ${f.getText().replace(/\s+/g, " ")}`)});`).join("")} } ` });
      }
      const moduleSymbol = project.checker.getSymbolAtLocation(file);
      const exported = new Set((moduleSymbol ? project.checker.getExportsOfModule(moduleSymbol) : [])
        .map((s) => (s.flags & ts.SymbolFlags.Alias ? project.checker.getAliasedSymbol(s) : s)));
      for (const fn of project.fns.values()) {
        const body = fn.node.body!;
        if (fn.file !== file || fn.spec) continue;
        let outer = fn;
        while (outer.maker) outer = outer.maker;
        const owner = ts.isClassDeclaration(fn.node.parent) ? project.checker.getSymbolAtLocation((fn.node.parent as ts.ClassDeclaration).name!)! : outer.symbol;
        const exportedFn = exported.has(owner) || exported.has(project.checker.getExportSymbolOfSymbol(owner));
        if (!exportedFn) continue;
        guarded = true;
        const own = fn.params.filter((p) => p.symbol !== THIS);
        const shapes = own.map((p) => ` if (!(${shape(p.name, p.sort)})) throw new TypeError(${JSON.stringify(`${fn.name}: ${p.name} must be ${showSort(p.sort)}`)});`);
        for (const p of fn.params.filter((x) => fn.modifies.includes(x.symbol))) {
          const others = fn.params.filter((q) => q !== p).flatMap((q) => parts(q.name, q.sort));
          if (others.length) shapes.push(` if (([${others.join(", ")}] as unknown[]).includes(${p.name})) throw new TypeError(${JSON.stringify(`${fn.name}: ${p.name} is changed, so no other argument may be the same object`)});`);
        }
        // A constructor makes the facts of its class hold, and every method relies on them.
        if (!ts.isConstructorDeclaration(fn.node) && !fn.maker) for (const c of new Set(fn.facts.map((f) => classOf(f)))) shapes.push(` this.$tsproofFacts${c.name!.text}(${JSON.stringify(fn.name)});`);
        for (const r of fn.requires) {
          const st = r.parent.parent;
          cuts.push({ from: st.getStart(), to: r.getStart(), text: "if (!(" });
          cuts.push({ from: r.end, to: st.end, text: `)) throw new RangeError(${JSON.stringify(`${fn.name}: requires ${r.getText().replace(/\s+/g, " ")}`)});` });
        }
        cuts.push({ from: body.getStart() + 1, to: body.getStart() + 1, text: shapes.join("") });
      }
    }
    const visit = (n: ts.Node): void => {
      if (cuts.some((c) => n.getStart() >= c.from && n.end <= c.to)) return;
      const kept = guard && cuts.some((c) => c.text === "if (!(" && c.from === n.getStart());
      const helper = contractName(project.checker, n);
      if (guard && helper === "implies") {
        // Written out, so that the second part only runs when the first holds.
        const c = n as ts.CallExpression, [p, q] = c.arguments as unknown as [ts.Expression, ts.Expression];
        cuts.push({ from: c.getStart(), to: p.getStart(), text: "(!(" }, { from: p.end, to: q.getStart(), text: ") || (" }, { from: q.end, to: c.end, text: "))" });
        c.arguments.forEach(visit);
      } else if (guard && helper && ["forall", "exists", "equal", "sameItems"].includes(helper)) {
        cuts.push({ from: n.getStart(), to: (n as ts.CallExpression).expression.end, text: `$tsproof.${helper}` });
        guarded = true;
        (n as ts.CallExpression).arguments.forEach(visit);
      } else if (!kept && ts.isExpressionStatement(n) && contractName(project.checker, n.expression)) cuts.push({ from: n.getStart(), to: n.end, text: ";" });
      else ts.forEachChild(n, visit);
    };
    visit(file);
    let text = file.text;
    for (const c of cuts.sort((a, b) => b.from - a.from)) {
      // Keep line breaks so stack traces still match the source.
      text = text.slice(0, c.from) + c.text + text.slice(c.from, c.to).replace(/[^\n]/g, "") + text.slice(c.to);
    }
    if (guarded) text = text.replace(/^(#!.*\n)?/, (bang) => bang + HELPERS);
    // Emit the module format Node would infer for the source file.
    const format = file.impliedNodeFormat === undefined ? options.module : file.impliedNodeFormat === ts.ModuleKind.ESNext ? ts.ModuleKind.ESNext : ts.ModuleKind.CommonJS;
    const js = ts.transpileModule(text, {
      fileName: file.fileName,
      compilerOptions: { ...options, module: format, moduleResolution: ts.ModuleResolutionKind.Bundler, noEmit: false, verbatimModuleSyntax: false, sourceMap: false, inlineSourceMap: false, allowImportingTsExtensions: false, rewriteRelativeImportExtensions: true },
    }).outputText.replace(/^\s*;\n/gm, "");
    const target = path.join(outDir, path.relative(root, file.fileName).replace(/\.(m|c)?tsx?$/, ".$1js"));
    fs.mkdirSync(path.dirname(target), { recursive: true });
    fs.writeFileSync(target, js);
    written.push(target);
  }
  return written;
};

const classOf = (n: ts.Node): ts.ClassDeclaration => { while (!ts.isClassDeclaration(n)) n = n.parent; return n; };

/** A condition as it is run, on one line. */
const asCode = (project: Project, e: ts.Expression): string => {
  const cuts: { from: number; to: number; text: string }[] = [], printer = ts.createPrinter({ removeComments: true });
  const visit = (n: ts.Node): void => {
    const helper = contractName(project.checker, n);
    if (helper) cuts.push({ from: (n as ts.CallExpression).expression.getStart(), to: (n as ts.CallExpression).expression.end, text: `$tsproof.${helper}` });
    // Written out, so that the second part only runs when the first holds.
    if (helper === "implies") {
      const [p, q] = (n as ts.CallExpression).arguments as unknown as [ts.Expression, ts.Expression];
      cuts.pop();
      cuts.push({ from: n.getStart(), to: p.getStart(), text: "(!(" }, { from: p.end, to: q.getStart(), text: ") || (" }, { from: q.end, to: n.end, text: "))" });
    }
    ts.forEachChild(n, visit);
  };
  visit(e);
  const start = e.getStart();
  let text = e.getText();
  for (const c of cuts.sort((a, b) => b.from - a.from)) text = text.slice(0, c.from - start) + c.text + text.slice(c.to - start);
  const parsed = ts.createSourceFile("fact.ts", `(${text})`, ts.ScriptTarget.ES2022, true);
  return printer.printNode(ts.EmitHint.Unspecified, (parsed.statements[0] as ts.ExpressionStatement).expression, parsed).replace(/\n\s*/g, " ");
};

/** Run-time versions of the quantifiers, on one line so that line numbers stay put. */
const HELPERS = "const $tsproof: any = { equal: (a: any, b: any): boolean => a === b || (a !== a && b !== b) || (!!a && !!b && typeof a === \"object\" && typeof b === \"object\" && (Array.isArray(a) !== Array.isArray(b) || (Array.isArray(a) && a.length !== b.length) ? false : a instanceof Set || a instanceof Map ? b.size === a.size && [...a.keys()].every((k: any) => b.has(k) && (a instanceof Set || $tsproof.equal(a.get(k), b.get(k)))) : [...new Set([...Object.keys(a), ...Object.keys(b)])].every((k) => $tsproof.equal(a[k], b[k])))), sameItems: (a: any, b: any): boolean => { const left = [...b]; return a.length === b.length && a.every((x: any) => { const i = left.findIndex((y: any) => $tsproof.equal(x, y)); if (i >= 0) left.splice(i, 1); return i >= 0; }); }, forall: (lo: any, hi: any, p?: any) => { if (!p) return (lo instanceof Map || lo instanceof Set ? [...lo.keys()] : Object.keys(lo)).every((k: any) => hi(k)); for (let i = lo; i < hi; i++) if (!p(i)) return false; return true; }, exists: (lo: any, hi: any, p?: any) => { if (!p) return (lo instanceof Map || lo instanceof Set ? [...lo.keys()] : Object.keys(lo)).some((k: any) => hi(k)); for (let i = lo; i < hi; i++) if (p(i)) return true; return false; }, implies: (p: any, q: any) => !p || q }; ";

/** A run-time test that `x` has this type. */
const shape = (x: string, s: Sort): string => {
  const among = (test: string): string => {
    const of = (s as { of?: Lit[] }).of;
    return of ? `(${of.map((l) => `${x} === ${JSON.stringify(l)}`).join(" || ")})` : test;
  };
  switch (s.k) {
    case "int": return among(`Number.isSafeInteger(${x})`);
    case "number": return among(`typeof ${x} === "number"`);
    case "bool": return among(`typeof ${x} === "boolean"`);
    case "string": return among(`typeof ${x} === "string"`);
    case "null": return `${x} === null`;
    case "undefined": return `${x} === undefined`;
    case "void": return "true";
    // Array.from turns holes into undefined, which then fails the element test.
    case "fn": return `typeof ${x} === "function"`;
    case "opaque": return "true";
    case "array": return `Array.isArray(${x}) && Array.from(${x} as any[]).every((e: any) => ${shape("e", s.elem)})`;
    case "map": return s.dict ? `typeof ${x} === "object" && ${x} !== null && !Array.isArray(${x}) && !((${x} as unknown) instanceof Map) && !((${x} as unknown) instanceof Set) && Object.values(${x} as object).every((v: any) => ${shape("v", s.val!)})` : s.val ? `${x} instanceof Map && [...(${x} as Map<any, any>)].every(([k, v]: any) => (${shape("k", s.key)}) && (${shape("v", s.val)}))` : `${x} instanceof Set && [...(${x} as Set<any>)].every((k: any) => ${shape("k", s.key)})`;
    case "record": return [`typeof ${x} === "object" && ${x} !== null`, ...Object.entries(s.fields).map(([f, t]) => `(${shape(`(${x} as any).${f}`, t)})`)].join(" && ");
    case "union": return `(${s.alts.map((a) => `(${shape(x, a)})`).join(" || ")})`;
  }
};

/** Paths to every array and object inside a parameter, for checking that a changeable one is not shared. */
const parts = (x: string, s: Sort): string[] => {
  // Objects inside an array are listed too: one of them could be the changeable argument.
  if (s.k === "array") { const inner = parts("e", s.elem); return inner.length ? [x, `...((${x} as any[]) ?? []).flatMap((e: any) => [${inner.join(", ")}])`] : [x]; }
  if (s.k === "map") { const inner = s.val ? parts("e", s.val) : []; return inner.length ? [x, `...[...${s.dict ? `Object.values((${x} as any) ?? {})` : `((${x} as Map<any, any>)?.values() ?? [])`}].flatMap((e: any) => [${inner.join(", ")}])`] : [x]; }
  if (s.k === "record") return [x, ...Object.entries(s.fields).flatMap(([f, t]) => parts(`(${x} as any)?.${f}`, t))];
  if (s.k === "opaque") return [x];
  return s.k === "union" ? s.alts.flatMap((a) => parts(x, a)) : [];
};

const commonDir = (files: string[]): string => {
  let dir = path.dirname(files[0]!);
  while (!files.every((f) => f.startsWith(dir + "/") || f.startsWith(dir + path.sep))) dir = path.dirname(dir);
  return dir;
};
