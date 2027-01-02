import ts from "typescript";
import { CLASSES, type Fn, THIS, classSort, baseClass, collectionSort, contractName, isEqualFn, isSuperCall, paramSort, resolveSymbol, simple, sortOf } from "./frontend.ts";
import {
  OTHER, ASCII, SHARED, TooNarrow, ambiguous, and, type ArrayVal, type FnSort, type Lit, MAX_SAFE, type MapSort, type MapVal, SPACE, type RecordVal, type Scalar, type Sort, Unsupported, type Val, assemble, blank, couldBe, covers, exactly, fill, hasClosure, holdsAggregate, inRange, isClosure, isGeneric, isScalar,
  itemAt, leaves, loosen, partsOf, resultOf, sameSort, seal, shapeOf, showSort, smtDouble, smtInt, smtScalar, smtString, takes, UNKNOWN, isUnknown, unionOf, valueAt, widen,
} from "./values.ts";
import { type Flow, type FnGoals, type Generator, type Kept, type Obligation, isRandom } from "./vcgen.ts";

/** Something with contents that can change. */
type Held = ArrayVal | RecordVal | MapVal;
type Heap = Map<number, Held>;
export interface State {
  env: Map<ts.Symbol, Val>;
  facts: string[];
  summarized: boolean;
  /** Contents of everything this function may change, by identity. */
  heap: Heap;
  /** Contents when the function was entered, for `old()`. */
  old?: Heap;
  /** What changes without being in the heap, as it was on entry, for `old()`: what a returned function keeps, and counted calls. */
  before?: Map<ts.Symbol, Val>;
  /** Evaluating a contract clause, whose names are the clause's own parameters. */
  clause?: boolean;
  /** Position in the innermost enclosing for...of, for `index()`. */
  index?: string;
}
/** What a for...of loop goes through. `value` is the second name in `for (const [key, value] of map)`. */
interface Each { item: ts.Symbol; position?: ts.Symbol; value?: { item: ts.Symbol; xs: ArrayVal }; xs: ArrayVal }
export interface Outcome { how: "next" | "return" | "break" | "continue"; st: State; val?: Val; node?: ts.Node }

const MAX_PATHS = 1000;
const MAX_LENGTH = "4294967295";
export const emptyState = (): State => ({ env: new Map(), facts: [], summarized: false, heap: new Map() });
const fork = (s: State): State => ({ ...s, env: new Map(s.env), facts: [...s.facts], heap: new Map(s.heap) });
const K = ts.SyntaxKind;
export const COMPOUND = new Map<ts.SyntaxKind, ts.SyntaxKind>([
  [K.PlusEqualsToken, K.PlusToken], [K.MinusEqualsToken, K.MinusToken], [K.AsteriskEqualsToken, K.AsteriskToken],
  [K.SlashEqualsToken, K.SlashToken], [K.PercentEqualsToken, K.PercentToken],
  [K.AmpersandEqualsToken, K.AmpersandToken], [K.BarEqualsToken, K.BarToken], [K.CaretEqualsToken, K.CaretToken],
  [K.LessThanLessThanEqualsToken, K.LessThanLessThanToken], [K.GreaterThanGreaterThanEqualsToken, K.GreaterThanGreaterThanToken],
  [K.GreaterThanGreaterThanGreaterThanEqualsToken, K.GreaterThanGreaterThanGreaterThanToken],
]);
/** Array methods that take a function. */
const EACH = new Set(["every", "some", "map", "filter", "find", "findIndex", "reduce"]);
/** What `{}` answers to without having it. */
const INHERITED = ["toString", "constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable", "toLocaleString", "valueOf", "__proto__", "__defineGetter__", "__defineSetter__", "__lookupGetter__", "__lookupSetter__"];
/** Methods that change a map or set. */
const WRITES = new Set(["set", "add", "delete", "clear"]);
/** Operators that work on 32 bits, with the solver's name for each. */
const BITS = new Map<ts.SyntaxKind, string>([
  [K.AmpersandToken, "bvand"], [K.BarToken, "bvor"], [K.CaretToken, "bvxor"],
  [K.LessThanLessThanToken, "bvshl"], [K.GreaterThanGreaterThanToken, "bvashr"], [K.GreaterThanGreaterThanGreaterThanToken, "bvlshr"],
]);

/** Without parentheses and `!`, for places where only the shape of the code matters. */
export const strip = (e: ts.Expression): ts.Expression => {
  while (ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e)) e = e.expression;
  return e;
};
const isNullish = (v: Val | Sort): boolean => v.k === "null" || v.k === "undefined" || (v.k === "absent" && isNullish(v.sort));
const nullishAlts = (v: Extract<Val, { k: "union" }>): number[] => v.alts.flatMap((a, i) => (isNullish(a) ? [i] : []));
const anyOf = (xs: string[]): string => (xs.length === 0 ? "false" : xs.length === 1 ? xs[0]! : `(or ${xs.join(" ")})`);

/** Say when a quantified fact is to be used. The solver takes no conditions there, and then finds its own places. */
const when = (body: string, terms: string[]): string => {
  const usable = terms.filter((t) => !/\((ite|js_)/.test(t));
  return usable.length ? `(! ${body} ${usable.map((t) => `:pattern (${t})`).join(" ")})` : body;
};

/** For a function parameter, the name that stands for the number of times it was called. */
const counters = new Map<ts.Symbol, ts.Symbol>();
const counterOf = (s: ts.Symbol): ts.Symbol => {
  if (!counters.has(s)) counters.set(s, { name: `calls(${s.name})` } as ts.Symbol);
  return counters.get(s)!;
};
/** What a returned function keeps is stored under names that no field has. */
const slotName = (s: ts.Symbol, i: number): string => `${s.name} ${i}`;
const isCounter = (s: ts.Symbol): boolean => s.name.startsWith("calls(");

/** What must hold when a function is called. A constructor is what makes the facts of its class hold. */
export const needs = (fn: Fn): ts.Expression[] => (ts.isConstructorDeclaration(fn.node) ? fn.requires : [...fn.facts, ...fn.requires]);
/** What holds when it returns. A method that cannot change its object need not repeat the facts of its class. */
export const promises = (fn: Fn): ts.ArrowFunction[] => {
  if (!fn.facts.length || !(fn.maker || ts.isConstructorDeclaration(fn.node) || fn.modifies.includes(THIS))) return fn.ensures;
  return [...fn.ensures, ...fn.facts.map((e) => ts.factory.createArrowFunction(undefined, undefined, [], undefined, undefined, e))];
};

export interface Mode {
  /** Contract arithmetic is over unbounded integers and raises no obligations. */
  contract: boolean;
  /** Inside forall/exists, where terms mention a bound variable and cannot become path facts. */
  quant: boolean;
  specBody?: boolean;
}
export const CODE: Mode = { contract: false, quant: false };
export const CONTRACT: Mode = { contract: true, quant: false };

/** Built-in classes that can stand after `instanceof`. */
const INSTANCES = new Set([
  "Date", "RegExp", "Map", "Set", "WeakMap", "WeakSet", "WeakRef", "Promise", "ArrayBuffer", "SharedArrayBuffer", "DataView", "URL", "URLSearchParams",
  "Error", "RangeError", "TypeError", "SyntaxError", "EvalError", "ReferenceError", "URIError",
  "Int8Array", "Uint8Array", "Uint8ClampedArray", "Int16Array", "Uint16Array", "Int32Array", "Uint32Array", "Float32Array", "Float64Array", "BigInt64Array", "BigUint64Array",
]);

export class Exec {
  g: Generator;
  fn: Fn;
  out: FnGoals;
  entry = new Map<ts.Symbol, Val>();
  entryHeap: Heap = new Map();
  entryMeasure?: string;
  /** Whether the function has to throw, from its arguments. */
  private throwing = "false";
  /** Open try blocks, each with the states in which something in it threw. */
  private tries: State[][] = [];
  /** Inside a function that something else will call. */
  private later = false;
  specSelf?: { fn: Fn; name: string; types?: Map<ts.Symbol, Sort> };
  outcomes: Outcome[] = [];
  private checker: ts.TypeChecker;
  /** Whether arrays and objects made here need identity. Functions that change nothing keep plain values. */
  private tracksArrays = false;
  private tracksRecords = false;
  private tracksMaps = false;
  /** The kinds of contents that something in this body changes. */
  private writes: { array: boolean; record: boolean; map: boolean };
  /** The size of a map was used. It is not fully tied to the keys, so a counterexample may not be real. */
  sized = false;
  /** Parts of the heap written since the innermost loop began. */
  private touched = new Map<number, Set<string>>();
  /** Outer variables reassigned by an enclosing loop. */
  private loopVars = new Set<ts.Symbol>();
  /** Names for the arbitrary item in `each`. They are always bound again, so they never leak out of it. */
  private positions = new Set<string>();
  /** This body uses an unknown value as an object with known fields, or copies such an object as a whole. */
  private guarded = false;
  private copied = false;
  /** The same for arrays, which only structuredClone copies with everything else they have. */
  private givenList = false;
  private listCloned = false;
  /** Whether a contract here speaks of `sameItems`. Counting items costs time, so it is only done then. */
  private counts = false;
  /** Whether a contract or the code here uses `join` or `split`. */
  private joins = false;
  /** Type of the items wanted from the call about to be evaluated, for `map`. */
  private wanted?: Sort;
  /** The whole type wanted from the call about to be evaluated, for generic functions. */
  private asked?: Sort;
  /** Type arguments already worked out for a call in this body. */
  private inferred = new Map<ts.Node, Map<number, Sort>>();
  /** The one call that may change its arguments: it stands alone, so evaluation order cannot matter. */
  private effectful?: ts.Node;

  constructor(g: Generator, fn: Fn, out: FnGoals) {
    this.g = g;
    this.fn = fn;
    this.out = out;
    this.checker = g.p.checker;
    const visit = (n: ts.Node): void => {
      const target = ts.isBinaryExpression(n) && n.operatorToken.kind >= K.FirstAssignment && n.operatorToken.kind <= K.LastAssignment ? n.left
        : (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === K.PlusPlusToken || n.operator === K.MinusMinusToken) ? n.operand : undefined;
      const t = target && strip(target);
      if (t && ts.isElementAccessExpression(t)) this.tracksArrays = this.tracksMaps = true;
      if (t && ts.isPropertyAccessExpression(t)) this.tracksRecords = this.tracksMaps = true;
      if (ts.isDeleteExpression(n)) this.tracksMaps = true;
      if (ts.isCallExpression(n)) {
        if (ts.isPropertyAccessExpression(n.expression) && (n.expression.name.text === "push" || n.expression.name.text === "pop" || n.expression.name.text === "sort")) this.tracksArrays = true;
        if (ts.isPropertyAccessExpression(n.expression) && WRITES.has(n.expression.name.text)) this.tracksMaps = true;
        if (this.callee(n)?.modifies.length) this.tracksArrays = this.tracksRecords = this.tracksMaps = true;
      }
      ts.forEachChild(n, visit);
    };
    fn.body.forEach(visit);
    this.writes = { array: this.tracksArrays, record: this.tracksRecords, map: this.tracksMaps };
    if (fn.fresh || fn.modifies.length || ts.isConstructorDeclaration(fn.node)) this.tracksArrays = this.tracksRecords = this.tracksMaps = true;
    const speaks = (n: ts.Node, own = true): void => {
      if (contractName(this.checker, n) === "sameItems") this.counts = true;
      if (ts.isPropertyAccessExpression(n) && (n.name.text === "join" || n.name.text === "split")) this.joins = true;
      const f = own && n !== fn.node && ts.isCallExpression(n) ? this.callee(n) : undefined;
      if (f && f !== fn) for (const c of [...f.facts, ...f.requires, ...f.ensures]) speaks(c, false);
      ts.forEachChild(n, (c) => speaks(c, own));
    };
    speaks(fn.node);
    for (const c of fn.facts) speaks(c, false);
    this.shares = !!fn.async && fn.params.some((p) => !simple(p.sort));
  }

  /**
   * What lies beyond the end of an array made here. Nothing is known about it, so a contract that looks there learns nothing.
   * It is the same for every array of one type, so two with the same items are still equal.
   */
  private beyond(elem: Sort, part: number): string {
    const sort = `(Array Int ${leaves(elem)[part]})`, name = this.g.bagName(sort, `beyond ${part} ${exactly(elem)}`);
    this.out.decls.set(name, sort);
    this.positions.add(name);
    SHARED.set(name, sort);
    return name;
  }
  /** How often each value occurs in an array: a solver array from values to numbers. */
  private bag(a: ArrayVal): string {
    const types = leaves(a.elem), sort = `(Array ${types.map((t) => `(Array Int ${t})`).join(" ")} Int (Array ${types.join(" ")} Int))`, name = this.g.bagName(sort);
    this.out.decls.set(name, sort);
    return `(select ${name} ${a.cols.join(" ")} ${a.len})`;
  }
  /** `a.join(separator)`. */
  private joined(a: ArrayVal, separator: string): string {
    const sort = "(Array (Array Int String) Int String String)", name = this.g.bagName(sort);
    this.out.decls.set(name, sort);
    return `(select ${name} ${a.cols[0]} ${a.len} ${separator})`;
  }
  /** The items of `a`, and for objects also each of their fields by itself, as arrays. */
  private columns(a: ArrayVal): ArrayVal[] {
    const out = [a];
    if (a.elem.k === "record") {
      let n = 0;
      for (const s of Object.values(a.elem.fields)) {
        const size = leaves(s).length;
        if (size) out.push(...this.columns({ k: "array", elem: s, cols: a.cols.slice(n, n + size), len: a.len }));
        n += size;
      }
    }
    return out;
  }
  /** The counts after one item more or less. */
  private more(bag: string, item: string[], by: 1 | -1): string { return `(store ${bag} ${item.join(" ")} (+ (select ${bag} ${item.join(" ")}) ${by === 1 ? "1" : "(- 1)"}))`; }
  /** Say how the counts of `next` follow from those of `now`, when `gone` was taken out and `item` put in. */
  private recount(now: ArrayVal, next: ArrayVal, gone: string[] | undefined, item: string[] | undefined, st: State): void {
    if (this.joins && now.elem.k === "string" && item && !gone) {
      // Patterns cannot hold a choice, so the array gets a name of its own.
      const s = this.g.fresh("s"), len = this.g.fresh("len"), items = this.g.fresh("items"), t = this.joined({ ...next, cols: [items], len }, s);
      this.out.decls.set(len, "Int");
      this.out.decls.set(items, "(Array Int String)");
      st.facts.push(`(= ${len} ${next.len})`, `(= ${items} ${next.cols[0]})`, `(forall ((${s} String)) (! (= ${t} (ite (= ${now.len} 0) ${item[0]} (str.++ ${this.joined(now, s)} ${s} ${item[0]}))) :pattern (${t})))`);
    }
    if (!this.counts) return;
    let b = this.bag(now);
    if (gone) b = this.more(b, gone, -1);
    if (item) b = this.more(b, item, 1);
    st.facts.push(`(= ${this.bag(next)} ${b})`);
  }
  /** A value is counted at least once exactly when it is somewhere in the array. */
  private occurs(a: ArrayVal, st: State): void {
    const types = leaves(a.elem), i = this.g.fresh("i"), at = this.g.fresh("where"), xs = types.map(() => this.g.fresh("x")), bag = this.g.fresh("bag"), cols = types.map(() => this.g.fresh("col"));
    this.out.decls.set(at, `(Array ${types.join(" ")} Int)`);
    this.out.decls.set(bag, `(Array ${types.join(" ")} Int)`);
    cols.forEach((c, n) => this.out.decls.set(c, `(Array Int ${types[n]})`));
    const item = cols.map((c) => `(select ${c} ${i})`), where = `(select ${at} ${xs.join(" ")})`, n = `(select ${bag} ${xs.join(" ")})`;
    st.facts.push(
      `(= ${bag} ${this.bag(a)})`, ...cols.map((c, k) => `(= ${c} ${a.cols[k]})`),
      `(forall ((${i} Int)) (! (=> (and (<= 0 ${i}) (< ${i} ${a.len})) (<= 1 (select ${bag} ${item.join(" ")}))) ${item.map((t) => `:pattern (${t})`).join(" ")}))`,
      `(forall (${xs.map((x, k) => `(${x} ${types[k]})`).join(" ")}) (! (and (<= 0 ${n}) (=> (<= 1 ${n}) (and (<= 0 ${where}) (< ${where} ${a.len}) ${cols.map((c, k) => `(= (select ${c} ${where}) ${xs[k]})`).join(" ")}))) :pattern (${n})))`,
    );
  }

  callee(e: ts.CallExpression): Fn | undefined {
    const s = resolveSymbol(this.checker, ts.isPropertyAccessExpression(e.expression) ? e.expression.name : e.expression);
    return s && this.g.p.fns.get(s);
  }

  /** Fresh inputs. Parameters that may change get an identity; the rest are plain values. */
  enter(st: State, inputs?: Map<ts.Symbol, Val>, inputHeap?: Heap): void {
    if (inputHeap) st.heap = new Map(inputHeap);
    for (const p of this.fn.params) if (this.fn.counted.has(p.symbol)) st.env.set(counterOf(p.symbol), { k: "int", t: "0" });
    for (const p of this.fn.params) {
      const v = inputs?.get(p.symbol) ?? this.freshVal(p.sort, p.name, st);
      st.env.set(p.symbol, !inputs && this.fn.modifies.includes(p.symbol) ? this.identify(v as Held, st) : v);
    }
    this.entry = new Map(st.env);
    this.entryHeap = new Map(st.heap);
  }

  /** The object a constructor is making. */
  private self?: number;
  /** Start a constructor: parameters that are fields are stored first, then the initial values of the others. */
  private construct(st: State): void {
    const { node } = this.fn, sort = this.fn.ret as Extract<Sort, { k: "record" }>;
    if (!ts.isConstructorDeclaration(node)) return;
    const c = node.parent as ts.ClassDeclaration, above = c.heritageClauses?.some((h) => h.token === K.ExtendsKeyword);
    if (above && !isSuperCall(this.fn.body[0])) throw new Unsupported(node, "super(…) must come first here, right before or after the contract");
    const visit = (n: ts.Node): void => {
      if (n.kind === K.SuperKeyword && n.parent.parent !== this.fn.body[0]) throw new Unsupported(n, "super can only be used once here, as the first statement");
      if (n.kind === K.ThisKeyword) {
        const p = n.parent;
        if (!ts.isPropertyAccessExpression(p) || !Object.hasOwn(sort.fields, p.name.text)) throw new Unsupported(n, "a constructor can only use 'this' to read or set a field, because the object is not complete yet");
      }
      ts.forEachChild(n, visit);
    };
    this.fn.body.forEach(visit);
    const unset = Object.fromEntries(Object.entries(sort.fields).map(([f, s]) => [f, { k: "absent", sort: s } as Val]));
    const given = new Map(node.parameters.map((p, i) => [p, st.env.get(this.fn.params[i]!.symbol)!] as const));
    const v = this.identify({ k: "record", name: sort.name, cls: sort.cls, fields: { ...unset, ...(above ? {} : this.initial(c, sort, given, st)) } }, st) as { k: "ref"; id: number };
    this.self = v.id;
    st.env.set(THIS, v);
  }
  /** `super(…)`: make an object of the parent class and take over its fields. Then come the initial values of the fields added here. */
  private above(call: ts.CallExpression, st: State): void {
    const { node } = this.fn, sort = this.fn.ret as Extract<Sort, { k: "record" }>, c = node.parent as ts.ClassDeclaration, given = new Map(node.parameters.map((p, i) => [p, st.env.get(this.fn.params[i]!.symbol)!] as const));
    const made = this.view(this.make(this.parent(c, call), [...call.arguments], call, st), st.heap) as RecordVal, now = st.heap.get(this.self!) as RecordVal;
    st.heap.set(this.self!, { ...now, fields: { ...now.fields, ...made.fields, ...this.initial(c, sort, given, st) } });
  }
  private parent(c: ts.ClassLikeDeclaration, at: ts.Node): ts.Symbol {
    const p = baseClass(this.checker, c), s = p?.name && this.checker.getSymbolAtLocation(p.name);
    if (!s) throw new Unsupported(at, "the parent class cannot be resolved");
    return s;
  }
  /** Fields that have a value before the body of the constructor runs. */
  private initial(c: ts.ClassDeclaration, sort: Extract<Sort, { k: "record" }>, given: Map<ts.ParameterDeclaration, Val>, st: State): Record<string, Val> {
    const out: Record<string, Val> = {};
    for (const [p, v] of given) if (ts.isParameterPropertyDeclaration(p, p.parent)) out[(p.name as ts.Identifier).text] = v;
    for (const m of c.members) {
      if (!ts.isPropertyDeclaration(m) || !m.initializer || m.modifiers?.some((x) => x.kind === K.StaticKeyword)) continue;
      // These run outside any contract, so a call here could lead back to this class unseen.
      const plain = (n: ts.Node): void => {
        if (n.kind === K.ThisKeyword || ts.isCallExpression(n) || (ts.isNewExpression(n) && !this.isCollection(n))) throw new Unsupported(n, "the initial value of a field cannot use 'this' or call anything; set it in the constructor");
        if (ts.isSpreadElement(n) || (ts.isPropertyAccessExpression(n) && (resolveSymbol(this.checker, n.name)?.flags ?? 0) & ts.SymbolFlags.Accessor)) throw new Unsupported(n, "the initial value of a field cannot use a getter or a spread; set it in the constructor");
        ts.forEachChild(n, plain);
      };
      plain(m.initializer);
      const f = (m.name as ts.Identifier).text;
      out[f] = this.evalAs(m.initializer, sort.fields[f]!, st, CODE);
    }
    return out;
  }
  /** The finished object. Every field must have been set. */
  private finish(o: Outcome): Val {
    const v = o.st.env.get(THIS)!, now = this.view(v, o.st.heap) as RecordVal;
    const fields = Object.entries(now.fields).map(([f, x]) => {
      if (x.k !== "absent") return [f, x] as const;
      if (!this.accepts(x.sort, "undefined")) throw new Unsupported(o.node ?? this.fn.node, `'${f}' is not set on every path through the constructor`);
      return [f, this.coerce({ k: "undefined" }, x.sort, this.fn.node, o.st, CODE)] as const;
    });
    o.st.heap.set(this.self!, { ...now, fields: Object.fromEntries(fields) });
    this.settle(this.self!, this.fn.ret, o.st, this.fn.node);
    return v;
  }

  /** `new C(…)`. Without a contract, only a class whose constructor does nothing but store its parameters is understood. */
  private create(e: ts.NewExpression, st: State, m: Mode): Val {
    if (m.contract) throw new Unsupported(e, "contracts cannot make objects");
    const symbol = resolveSymbol(this.checker, e.expression);
    if (!symbol) throw new Unsupported(e, `'new ${e.expression.getText()}' is not in the verified subset`);
    return this.make(symbol, [...(e.arguments ?? [])], e, st);
  }
  private make(symbol: ts.Symbol, args: ts.Expression[], e: ts.NewExpression | ts.CallExpression, st: State): Val {
    const m = CODE, c = symbol.declarations?.[0];
    if ( !c || !ts.isClassDeclaration(c) || !c.name || symbol.declarations!.length !== 1 || c.getSourceFile().isDeclarationFile) throw new Unsupported(e, `'${e.getText()}' is not in the verified subset`);
    if (args.some(ts.isSpreadElement)) throw new Unsupported(e, "spread arguments are not supported");
    const fn = this.g.p.fns.get(symbol);
    if (fn?.error) throw new Unsupported(e, `'${fn.name}' is not usable: ${fn.error.message}`);
    if (fn) return this.invoke(fn, args, false, e, st, m, false);
    const maker = c.members.filter(ts.isConstructorDeclaration);
    const above = c.heritageClauses?.some((h) => h.token === K.ExtendsKeyword);
    if (maker.length > 1 || maker[0]?.body?.statements.length || (above && maker.length)) throw new Unsupported(e, `the constructor of '${c.name.text}' has no contract`);
    const sort = classSort(this.checker, c, symbol) as Extract<Sort, { k: "record" }>, params = maker[0]?.parameters ?? [];
    if (above) {
      // Without a constructor of its own, the arguments go to the parent.
      const made = this.view(this.make(this.parent(c, e), args, e, st), st.heap) as RecordVal, known = { ...made.fields, ...this.initial(c, sort, new Map(), st) };
      const fields = Object.entries(sort.fields).map(([f, s]) => {
        if (Object.hasOwn(known, f)) return [f, known[f]!] as const;
        if (!this.accepts(s, "undefined")) throw new Unsupported(e, `'${f}' is never set`);
        return [f, this.coerce({ k: "undefined" }, s, e, st, m)] as const;
      });
      return this.made({ k: "record", name: sort.name, cls: sort.cls, fields: Object.fromEntries(fields) }, st, m);
    }
    if (args.length !== params.length) throw new Unsupported(e, "wrong number of arguments");
    const given = new Map([...params].map((p, i) => {
      if (!ts.isIdentifier(p.name) || p.questionToken || p.initializer || p.dotDotDotToken || !p.type) throw new Unsupported(e, "the parameters of this constructor must be plain, typed and required");
      return [p, this.evalAs(args[i]!, sortOf(this.checker, p.type), st, m)] as const;
    }));
    const known = this.initial(c, sort, given, st);
    const fields = Object.entries(sort.fields).map(([f, s]) => {
      if (Object.hasOwn(known, f)) return [f, known[f]!] as const;
      if (!this.accepts(s, "undefined")) throw new Unsupported(e, `'${f}' is never set`);
      return [f, this.coerce({ k: "undefined" }, s, e, st, m)] as const;
    });
    return this.made({ k: "record", name: sort.name, cls: sort.cls, fields: Object.fromEntries(fields) }, st, m);
  }

  run(inputs?: Map<ts.Symbol, Val>, inputHeap?: Heap): void {
    const { fn } = this, pre: string[][] = [], outcomes: Outcome[] = [];
    if (fn.maker) this.out.deps.add(fn.maker);
    for (const st of this.starts(inputs, inputHeap)) {
      this.begin(st);
      pre.push(this.out.pre!);
      this.from(st, !fn.maker || pre.length === 1);
      outcomes.push(...this.outcomes);
    }
    // One way through the function that makes this one is enough for a call to be possible.
    if (pre.length !== 1) this.out.pre = [anyOf(pre.map(and))];
    if (pre.length !== 1) this.out.trivial = undefined;
    this.outcomes = outcomes;
    if (!fn.trusted) this.gives();
  }

  /** The states in which the body can start. A returned function has one for each way through the function that makes it. */
  private *starts(inputs?: Map<ts.Symbol, Val>, inputHeap?: Heap): IterableIterator<State> {
    const { fn } = this;
    if (!fn.maker) {
      const st = emptyState();
      this.enter(st, inputs, inputHeap);
      yield st;
      return;
    }
    for (const made of this.made0()) {
      const st = fork(made), used = this.captured(fn.node, st), kept = new Set<number>(), changed = this.assigned(fn.node);
      for (const s of [...st.env.keys()]) if (!used.has(s)) st.env.delete(s);
      for (const [s, v] of st.env) {
        this.refsIn(v, st.heap, kept);
        if (!changed.has(s)) continue;
        if (this.refsIn(v, st.heap).size) throw new Unsupported(fn.node, `'${s.name}' would point to a different changeable array or object after a call; change its contents instead`);
        st.env.set(s, this.unknownNow(s, this.sortOfVal(v, st.heap), st));
      }
      for (const id of [...st.heap.keys()]) {
        if (!kept.has(id)) st.heap.delete(id);
        else if (this.writes[st.heap.get(id)!.k]) this.forget(id, undefined, st, fn.node, true);
      }
      this.touched.clear();
      st.index = undefined;
      // Other calls may have come before this one.
      st.summarized = true;
      this.enter(st, undefined, undefined);
      yield st;
    }
  }
  /** What this function keeps can have any value of its type between calls, as far as the type says. */
  unknownNow(s: ts.Symbol, sort: Sort, st: State): Val {
    if (!isCounter(s)) return this.freshVal(sort, s.name, st);
    const t = this.g.fresh("calls");
    this.out.decls.set(t, "Int");
    st.facts.push(`(<= 0 ${t})`);
    return { k: "int", t };
  }
  /** The states in which the function that makes this one returns it. Its own goals are proved for itself, so here they are known. */
  private made0(): State[] {
    const scratch: FnGoals = { fn: this.fn.maker!, obligations: [], decls: this.out.decls, assumptions: [], deps: new Set() };
    const maker = new Exec(this.g, this.fn.maker!, scratch), out: State[] = [];
    maker.probing = true;
    for (const st of maker.starts()) {
      maker.begin(st);
      for (const o of maker.block(maker.fn.body, st)) if (o.how === "return") out.push(o.st);
    }
    this.guarded ||= maker.guarded;
    this.copied ||= maker.copied;
    this.givenList ||= maker.givenList;
    this.listCloned ||= maker.listCloned;
    this.sized ||= maker.sized;
    for (const p of maker.positions) this.positions.add(p);
    if (!out.length) throw new Unsupported(this.fn.node, "this function is never returned");
    return out;
  }
  /** Only run up to the return, to see what a returned function starts from. */
  private probing = false;

  /** What is assigned somewhere in this code, and which counted functions it calls. */
  private assigned(node: ts.Node): Set<ts.Symbol> {
    const out = new Set<ts.Symbol>();
    const visit = (n: ts.Node): void => {
      let t: ts.Expression | undefined;
      if (ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) t = n.operand;
      else if (ts.isBinaryExpression(n) && n.operatorToken.kind >= K.FirstAssignment && n.operatorToken.kind <= K.LastAssignment) t = n.left;
      if (t && ts.isIdentifier(strip(t))) out.add(resolveSymbol(this.checker, strip(t))!);
      const f = ts.isCallExpression(n) && !contractName(this.checker, n) ? strip(n.expression) : undefined, s = f && ts.isIdentifier(f) ? resolveSymbol(this.checker, f) : undefined;
      if (s && this.fn.counted.has(s)) out.add(counterOf(s));
      ts.forEachChild(n, visit);
    };
    visit(node);
    return out;
  }
  /** The variables of this state that a function uses. */
  private captured(node: ts.Node, st: State): Map<ts.Symbol, Val> {
    const out = new Map<ts.Symbol, Val>();
    const visit = (n: ts.Node): void => {
      if (n.kind === K.ThisKeyword || n.kind === K.SuperKeyword) throw new Unsupported(n, "a function that is returned cannot use 'this'");
      const s = ts.isIdentifier(n) ? resolveSymbol(this.checker, n) : undefined, v = s && st.env.get(s);
      if (s && v) out.set(s, v);
      const c = s && counters.get(s), count = c && st.env.get(c);
      if (c && count) out.set(c, count);
      ts.forEachChild(n, visit);
    };
    visit(node);
    return out;
  }
  /** What a caller has to know about what this returned function keeps. */
  keeps(): Kept {
    const maker = this.fn.maker!, own = new Set(maker.params.map((p) => p.symbol)), vars: Kept["vars"] = [];
    const changed = this.assigned(this.fn.node), outer = new Set<ts.Symbol>();
    for (let f: Fn | undefined = maker.maker; f; f = f.maker) { f.params.forEach((p) => outer.add(p.symbol)); if (f.gives && f.maker) this.g.kept(f).vars.forEach((v) => outer.add(v.symbol)); }
    if (maker.maker) for (const v of this.g.kept(maker).vars) outer.add(v.symbol);
    this.made0().forEach((st, i) => {
      // A contract of the function that makes this one may also speak of what this one keeps, and of nothing else.
      const all = [...this.captured(this.fn.node, st)].filter(([s]) => !own.has(s) && !outer.has(s)).map(([symbol, v]) => {
        const sort = this.sortOfVal(v, st.heap), now = this.view(v, st.heap);
        const plain = (s: Sort): boolean => simple(s) || s.k === "opaque" || (s.k === "union" && s.alts.every(plain));
        const fine = plain(sort) || sort.k === "fn" || sort.k === "array" || sort.k === "map" || (sort.k === "record" && sort.cls === undefined && Object.values(sort.fields).every(plain));
        if (!fine) throw new Unsupported(this.fn.node, `'${symbol.name}' cannot be kept between calls: only simple values, functions, arrays, maps, sets and flat objects can`);
        return { symbol, sort, changes: changed.has(symbol) || ((now.k === "array" || now.k === "map" || now.k === "record") && v.k === "ref" && this.writes[now.k]) };
      });
      if (!i) vars.push(...all);
      else if (all.length !== vars.length || all.some((v, n) => v.symbol !== vars[n]!.symbol || !sameSort(v.sort, vars[n]!.sort))) throw new Unsupported(this.fn.node, "what this function keeps has a different type on each path; give those variables a type");
    });
    const still = !vars.some((v) => v.changes) && !this.fn.counted.size;
    if (maker.maker && (vars.length || !still)) throw new Unsupported(this.fn.node, "a function that is returned by a returned function cannot keep anything of its own yet; keep it in the outermost function");
    const pure = still && this.fn.total && this.fn.ret.k !== "void" && !this.fn.requires.length && !this.fn.facts.length && !this.g.varies(maker);
    if (!pure && (maker.maker || this.fn.gives || this.fn.ret.k === "fn")) throw new Unsupported(this.fn.node, "a returned function that returns another one must be total(), and neither may use requires or invariant, or keep anything that changes");
    if (!pure && !this.fn.fresh && this.fn.ret.k !== "void" && holdsAggregate(this.fn.ret)) throw new Unsupported(this.fn.node, "this function keeps something between calls, so an array or object that it returns must be fresh(), or a later call could change it");
    return { vars, pure };
  }

  /** `return (x: int): int => { … }`, where that function has its own contract. */
  private handOver(at: ts.Node, st: State): Val {
    const inner = this.fn.gives!, used = this.captured(inner.node, st), changed = this.assigned(this.fn.node);
    for (const [s, v] of used) {
      if ([...this.refsIn(v, st.heap)].some((id) => this.entryHeap.has(id))) throw new Unsupported(at, `callers can still change '${s.name}', so a function that is returned cannot use it; use a copy`);
      if (this.fn.params.some((p) => p.symbol === s) && changed.has(s)) throw new Unsupported(at, `'${s.name}' is a parameter that changes, so a contract could not tell which value is meant; keep it in a variable of its own`);
    }
    this.out.deps.add(inner);
    this.flow.calls.push({ to: inner, given: [...used.values()].flatMap((v) => this.loose(v, this.sortOfVal(v, st.heap), st.heap)) });
    const kept = this.g.kept(inner);
    for (const c of inner.facts) this.prove("invariant", `holds when the function is made: ${c.getText()}`, c, this.bool(c, { ...st, index: undefined }, CONTRACT), st);
    if (!kept.pure) return { k: "void" };
    const f = this.freshVal(this.fn.ret, "made", st) as Extract<Val, { k: "fn" }>;
    st.facts.push(this.promised(inner, st.env, f, { ...st, index: undefined }));
    st.summarized = true;
    return f;
  }
  /** The contract of a returned function that keeps nothing, for every input. */
  private promised(inner: Fn, env0: Map<ts.Symbol, Val>, f: Extract<Val, { k: "fn" }>, st: State): string {
    const { names, vals, typed, ranges } = this.inputs(f), calls = f.ts.map((t) => resultOf(t, names)), result = assemble(f.ret, calls), env = new Map(env0);
    inner.params.forEach((p, i) => env.set(p.symbol, vals[i]!));
    const s: State = { ...fork(st), env, index: undefined, old: undefined, before: undefined, clause: true }, each: Mode = { contract: true, quant: true };
    const all = inner.ensures.map((c) => {
      const r = c.parameters[0], own = new Map(env);
      if (r) own.set(this.checker.getSymbolAtLocation(r.name)!, result);
      return this.bool(c.body as ts.Expression, { ...s, env: own }, each);
    });
    if (inner.gives && result.k === "fn") { this.g.kept(inner.gives); all.push(this.promised(inner.gives, env, result, s)); }
    const body = and([...this.known(result), ...all]);
    return names.length ? `(forall (${typed}) (! (=> ${ranges} ${body}) ${calls.map((c) => `:pattern (${c})`).join(" ")}))` : body;
  }

  /** What holds on entry, from the contract. */
  private begin(st: State): void {
    const { fn } = this;
    for (const r of needs(fn)) st.facts.push(this.bool(r, { ...st, clause: true }, CONTRACT));
    this.out.pre = [...st.facts];
    this.throwing = anyOf(fn.throws.map((t) => this.bool(t, { ...st, clause: true }, CONTRACT)));
    if (fn.decreases) this.entryMeasure = this.int(fn.decreases, { ...st, clause: true }, CONTRACT);
    st.old = this.entryHeap;
    st.before = this.entry;
  }

  /** Run the body from here, and check what it promises. */
  private from(st: State, first: boolean): void {
    const { fn } = this;
    this.outcomes = [];
    if (fn.trusted) {
      // Still translate the clauses so a malformed axiom is reported here.
      const s = fork(st);
      this.assumeEnsures(fn, this.entry, this.freshVal(fn.ret, "result", s), s, this.entryHeap);
      return;
    }
    if (first) this.out.trivial = this.anyResult(st);
    if (!fn.node.body || !ts.isBlock(fn.node.body)) throw new Unsupported(fn.node, "a verified function needs a block body");
    const maker = ts.isConstructorDeclaration(fn.node);
    if (maker) this.construct(st);
    this.outcomes = this.block(fn.body, st);
    for (const o of this.outcomes) {
      if (maker) o.val = this.finish(o);
      else if (o.how === "next") {
        if (fn.ret.k !== "void" && !this.accepts(fn.ret, "undefined")) this.prove("return", "every path returns a value", fn.node, "false", o.st);
        o.val = fn.ret.k === "void" ? { k: "void" } : this.coerce(this.accepts(fn.ret, "undefined") ? { k: "undefined" } : { k: "absent", sort: fn.ret }, fn.ret, fn.node, o.st, CODE);
      }
      this.leave(o.st);
      if (fn.throws.length) this.prove("throws", `returns only when it should not throw: ${fn.throws.map((t) => t.getText()).join(" || ")}`, fn.throws[0]!, `(not ${this.throwing})`, o.st, o.node);
      if (fn.fresh) this.checkFresh(o);
      for (const e of promises(fn)) {
        const env = new Map(this.entry), r = e.parameters[0];
        if (maker) env.set(THIS, o.val!);
        for (const [s, v] of o.st.env) if (isCounter(s) || (fn.maker && env.has(s) && !fn.params.some((p) => p.symbol === s))) env.set(s, v);
        if (fn.gives) for (const { symbol } of this.g.kept(fn.gives).vars) env.set(symbol, o.st.env.get(symbol)!);
        if (r && fn.gives && o.val!.k !== "fn") throw new Unsupported(r, "this result keeps something between calls or has conditions, so ensures cannot speak of it here; say what it does in its own contract, and what it starts with in ensures(() => …)");
        if (r) env.set(this.checker.getSymbolAtLocation(r.name)!, o.val!);
        const s: State = { ...o.st, env, index: undefined, old: this.entryHeap, clause: true };
        const goal = this.bool(e.body as ts.Expression, s, CONTRACT);
        const show: Obligation["show"] = o.val!.k === "void" || o.val!.k === "fn" ? [] : [{ label: "result", val: o.val! }];
        this.prove("ensures", e.body.getText(), e.body, goal, s, o.node, show, e);
      }
    }
  }

  /** The postconditions, about a result and changes that could be anything. */
  private anyResult(entry: State): Obligation | undefined {
    const { fn } = this;
    // A function that returns and changes nothing can only state a fact, which is a fair use of a contract.
    const promised = promises(fn);
    if (promised.length === 0 || (fn.ret.k === "void" && fn.modifies.length === 0)) return undefined;
    const st = fork(entry);
    const from = this.out.obligations.length;
    try {
      for (const p of fn.modifies) this.forget((this.entry.get(p) as { id: number }).id, undefined, st, fn.node, this.g.replaces(fn));
      const now = new Map(this.entry);
      for (const [s, v] of this.entry) if (isCounter(s) || (fn.maker && this.assigned(fn.node).has(s))) now.set(s, this.unknownNow(s, this.sortOfVal(v, st.heap), st));
      if (fn.maker) for (const [id, v] of [...st.heap]) if (this.writes[v.k]) this.forget(id, undefined, st, fn.node, true);
      const result = this.freshVal(fn.ret, "result", st);
      const goals = promised.map((e) => {
        const env = new Map(now);
        if (ts.isConstructorDeclaration(fn.node)) env.set(THIS, result);
        if (e.parameters[0]) env.set(this.checker.getSymbolAtLocation(e.parameters[0].name)!, result);
        return this.bool(e.body as ts.Expression, { ...st, env, index: undefined, old: this.entryHeap, clause: true }, CONTRACT);
      });
      this.prove("trivial", "the postconditions hold for every result, so they promise nothing", promised[0]!.body, `(and ${goals.join(" ")})`, st);
      return this.out.obligations.at(-1);
    } catch (e) {
      if (!(e instanceof Unsupported)) throw e;
      return undefined; // The body's own check reports it.
    } finally {
      this.out.obligations.length = from;
      this.touched.clear();
    }
  }

  private accepts(s: Sort, k: string): boolean { return s.k === k || (s.k === "union" && s.alts.some((a) => a.k === k)); }

  /** A fresh result is made here, and no part of it is reachable twice or from a parameter. */
  private checkFresh(o: Outcome): void {
    const at = o.node ?? this.fn.node;
    const seen = new Set<number>();
    const visit = (v: Val): void => {
      if (v.k === "ref") {
        if (this.entryHeap.has(v.id) || seen.has(v.id)) throw new Unsupported(at, "a fresh() result cannot be, or share parts with, something that already existed");
        seen.add(v.id);
        visit(o.st.heap.get(v.id)!);
      } else if (v.k === "array" || v.k === "map") {
        if (!seen.size) throw new Unsupported(at, "a fresh() result must be made in this function, or come from another fresh() function");
      } else if (v.k === "record") {
        if (!seen.size) throw new Unsupported(at, "a fresh() result must be made in this function, or come from another fresh() function");
        for (const f of Object.values(v.fields)) {
          if (f.k === "array" || f.k === "record" || f.k === "map") throw new Unsupported(at, "part of this fresh() result already existed; copy it first");
          visit(f);
        }
      } else if (v.k === "union") v.alts.forEach((a) => { if (a.k === "array" || a.k === "record" || a.k === "map") throw new Unsupported(at, "part of this fresh() result already existed; copy it first"); visit(a); });
    };
    visit(o.val!);
  }

  // ---- helpers ----

  prove(kind: string, message: string, node: ts.Node, goal: string, st: State, via?: ts.Node, extra: Obligation["show"] = [], clause?: ts.ArrowFunction): void {
    const show: Obligation["show"] = [];
    const inputs: Obligation["show"] = [];
    for (const [s, val] of this.entry) if (!isCounter(s)) inputs.push({ label: s.name, val: this.snapshot(val, this.entryHeap) });
    show.push(...inputs);
    for (const [s, val] of st.env) {
      const before = this.entry.get(s);
      const same = before === val && (val.k !== "ref" || st.heap.get(val.id) === this.entryHeap.get(val.id));
      if (!same && (extra.length === 0 || before)) show.push({ label: before ? `${s.name} (now)` : s.name, val: this.snapshot(val, st.heap) });
    }
    if (st.index !== undefined) show.push({ label: "index()", val: { k: "int", t: st.index } });
    for (const x of extra) show.push({ label: x.label, val: this.snapshot(x.val, st.heap) });
    this.out.obligations.push({ kind, message, node, goal, facts: [...st.facts, ...(this.madeForInts ? this.safeItems([...st.env.values(), ...st.heap.values()], st) : [])], show, inputs, summarized: st.summarized || this.sized, via, clause });
    st.facts.push(goal);
  }

  /** What `equal` finds at run time for two values of any types: only contents count. */
  private alike(a: Val, b: Val, at: ts.Node, st: State, m: Mode): string {
    const no = (): never => { throw new Unsupported(at, `${showSort(a)} and ${showSort(b)} are different types, so ${m.contract ? "equal" : "isEqual"}(...) cannot compare them`); };
    if (a.k === "absent" || b.k === "absent") return "false";
    if (a.k === "union") return anyOf(a.alts.flatMap((x, i) => { const t = this.alike(x, b, at, st, m); return t === "false" ? [] : [`(and (= ${a.tag} ${i}) ${t})`]; }));
    if (b.k === "union") return this.alike(b, a, at, st, m);
    if (isScalar(a) && isScalar(b)) {
      const [x, y] = [a, b].map((v): Val => (v.k === "int" && v.lit !== undefined && (a.k === "number" || b.k === "number") ? { k: "number", t: smtDouble(v.lit as number) } : v)) as [Val, Val];
      if (x.k === y.k) return this.identical(x, y);
      return [x.k, y.k].every((k) => k === "int" || k === "number") ? no() : "false";
    }
    if (a.k === "opaque" || b.k === "opaque") {
      const [t, other] = a.k === "opaque" ? [a, b] : [b as Extract<Val, { k: "opaque" }>, a];
      if (isNullish(other) || (t.id === OTHER && isScalar(other))) return "false";
      return other.k === "opaque" && other.id === t.id ? this.identical(a, b) : no();
    }
    if (a.k === "record" && b.k === "record") {
      const field = (v: RecordVal, f: string): Val => (Object.hasOwn(v.fields, f) ? v.fields[f]! : { k: "undefined" });
      return and([...new Set([...Object.keys(a.fields), ...Object.keys(b.fields)])].map((f) => this.alike(field(a, f), field(b, f), at, st, m)));
    }
    if (a.k === "array" && b.k === "array") {
      const i = this.g.fresh("i"), item = this.alike(itemAt(a, i), itemAt(b, i), at, st, m);
      return `(and (= ${a.len} ${b.len}) (forall ((${i} Int)) (=> (and (<= 0 ${i}) (< ${i} ${a.len})) ${item})))`;
    }
    if (a.k === "map" && b.k === "map") {
      if (a.dict !== b.dict || !a.val !== !b.val || a.key.k !== b.key.k) return no();
      const k = this.g.fresh("k"), [mine, yours] = [`(select ${a.has} ${k})`, `(select ${b.has} ${k})`], missing: Val = { k: "undefined" };
      const same = a.val ? this.alike(valueAt(a, k), valueAt(b, k), at, st, m) : "true";
      // In a plain object, a key with the value undefined counts like one that is not there.
      if (a.dict) return `(forall ((${k} ${leaves(a.key)[0]})) (ite ${mine} (ite ${yours} ${same} ${this.alike(valueAt(a, k), missing, at, st, m)}) (=> ${yours} ${this.alike(valueAt(b, k), missing, at, st, m)})))`;
      return `(and (= ${a.size} ${b.size}) (forall ((${k} ${leaves(a.key)[0]})) (and (= ${mine} ${yours}) (=> ${mine} ${same}))))`;
    }
    if ((a.k === "map" && b.k === "record") || (a.k === "record" && b.k === "map")) return no();
    if (a.k === "fn" || b.k === "fn") return no();
    return a.k === b.k ? "true" : "false";
  }

  /** `equal(a, b)` in a contract, and `isEqual(a, b)` from the library, which finds the same at run time. */
  private sameContents(e: ts.CallExpression, st: State, m: Mode): Val {
    if (e.arguments.length !== 2) throw new Unsupported(e, "wrong number of arguments");
    const [a, b] = e.arguments.map((x) => this.snapshot(this.eval(x, st, m), st.heap, e)) as [Val, Val], [x, y] = [this.sortOfVal(a, st.heap), this.sortOfVal(b, st.heap)];
    const hard = (s: Sort): boolean => isClosure(s) || s.k === "fn" || s.k === "void" || (s.k === "array" ? hard(s.elem) : s.k === "map" ? !!s.val && hard(s.val) : s.k === "record" ? Object.values(s.fields).some(hard) : s.k === "union" && s.alts.some(hard));
    if (hard(x) || hard(y)) throw new Unsupported(e, `functions cannot be compared, so ${m.contract ? "equal" : "isEqual"}(...) does not work on ${showSort(x)}`);
    if (!m.contract) {
      [x, y].forEach((s) => this.comparable(s, e));
      // Of an array, only its length and items are compared.
      for (const [v, s] of [[a, x], [b, y]] as const) for (const part of this.loose(v, s, st.heap)) if (part.k === "record") this.flow.copies.push({ at: e, sort: part, how: "compared" });
      if (!this.out.assumptions.includes(e)) this.out.assumptions.push(e);
    }
    // Comparing which alternative each one is only works if that says all there is to say.
    return { k: "bool", t: sameSort(x, y) && !ambiguous(x) ? this.identical(a, b) : this.alike(a, b, e, st, m) };
  }
  /** Code compares what is really there, so the type must say all that can be. */
  private comparable(s: Sort, at: ts.Node): void {
    if (s.k === "opaque") throw new Unsupported(at, s.id === OTHER ? "isEqual(...) does not work on values of unknown type; test what they are first, and compare the parts" : `isEqual(...) cannot look inside a ${s.name}; take a function that compares, such as same: (a: ${s.name}, b: ${s.name}) => boolean`);
    if (s.k === "record" && s.cls !== undefined) throw new Unsupported(at, `isEqual(...) does not work on a ${s.name}, because a child class can have more fields; compare the fields that matter`);
    if (s.k === "record") this.whole(at, "copied");
    if (s.k === "array") this.comparable(s.elem, at);
    else if (s.k === "map") { if (s.val) this.comparable(s.val, at); } else if (s.k === "record") Object.values(s.fields).forEach((x) => this.comparable(x, at));
    else if (s.k === "union") s.alts.forEach((x) => this.comparable(x, at));
  }

  /** Same result for a caller: NaN matches NaN, and 0 matches -0 as it does under ===. */
  identical(a: Val, b: Val): string {
    if (a.k === "record" && b.k === "record") return `(and true ${Object.keys(a.fields).map((f) => this.identical(a.fields[f]!, b.fields[f]!)).join(" ")})`;
    if (a.k === "array" && b.k === "array") {
      const i = this.g.fresh("i");
      const [x, y] = [a, b].map((v) => itemAt(v, i));
      return `(and (= ${a.len} ${b.len}) (forall ((${i} Int)) (=> (and (<= 0 ${i}) (< ${i} ${a.len})) ${this.identical(x!, y!)})))`;
    }
    if (a.k === "map" && b.k === "map") {
      const k = this.g.fresh("k"), own = `(select ${a.has} ${k})`;
      return `(and (= ${a.size} ${b.size}) (forall ((${k} ${leaves(a.key)[0]})) (and (= ${own} (select ${b.has} ${k}))${a.val ? ` (=> ${own} ${this.identical(valueAt(a, k), valueAt(b, k))})` : ""})))`;
    }
    if (a.k === "union" && b.k === "union") return `(and (= ${a.tag} ${b.tag}) ${a.alts.map((x, i) => `(=> (= ${a.tag} ${i}) ${this.identical(x, b.alts[i]!)})`).join(" ")})`;
    if (a.k === "number" && b.k === "number") return `(or (= ${a.t} ${b.t}) (fp.eq ${a.t} ${b.t}))`;
    if (a.k === "opaque" && b.k === "opaque") return and(a.parts.map((x, i) => `(= ${x} ${b.parts[i]})`));
    if (a.k === "fn" && b.k === "fn") { const y = b.ts; return and(a.ts.map((x, i) => `(= ${x} ${y[i]})`)); }
    return isScalar(a) && isScalar(b) ? `(= ${a.t} ${b.t})` : "true";
  }

  freshVal(sort: Sort, name: string, st: State): Val {
    switch (sort.k) {
      case "void": case "null": case "undefined": return { k: sort.k };
      case "record": {
        const fields = Object.entries(sort.fields).map(([f, s]) => [f, this.freshVal(s, `${name}_${f}`, st)] as const);
        return { k: "record", name: sort.name, fields: Object.fromEntries(fields), cls: sort.cls };
      }
      case "union": {
        const tag = this.g.fresh(`${name}_tag`);
        this.out.decls.set(tag, "Int");
        st.facts.push(`(<= 0 ${tag} ${sort.alts.length - 1})`);
        return { k: "union", name: sort.name, tag, alts: sort.alts.map((a) => this.freshVal(a, name, st)) };
      }
      case "array": {
        const t = this.g.fresh(name);
        const cols = leaves(sort.elem).map((l, i) => {
          const c = i ? this.g.fresh(name) : t;
          this.out.decls.set(c, `(Array Int ${l})`);
          return c;
        });
        this.out.decls.set(`${t}_len`, "Int");
        st.facts.push(`(<= 0 ${t}_len ${MAX_LENGTH})`);
        const v: ArrayVal = { k: "array", elem: sort.elem, cols, len: `${t}_len` };
        // Items that are simple values get this when they are read. Anything deeper needs it for all items at once.
        if (!isScalar(sort.elem)) st.facts.push(this.sane(v));
        return v;
      }
    }
    if (sort.k === "map") {
      const parts = leaves(sort).map((l) => { const n = this.g.fresh(name); this.out.decls.set(n, l); return n; });
      const v = assemble(sort, parts) as MapVal;
      st.facts.push(this.sane(v), this.counted(v));
      return v;
    }
    const t = this.g.fresh(name);
    if (sort.k === "fn" || sort.k === "opaque") {
      const ts = leaves(sort).map((l, i) => { const n = i ? this.g.fresh(name) : t; this.out.decls.set(n, l); return n; });
      return sort.k === "fn" ? { ...sort, ts } : { ...sort, parts: ts };
    }
    this.out.decls.set(t, smtScalar(sort.k));
    if (sort.k === "int") st.facts.push(inRange(t));
    if (sort.of) st.facts.push(this.among(sort.k, t, sort.of));
    return { k: sort.k, t, of: sort.of };
  }

  private among(k: Scalar, t: string, of: Lit[]): string { return anyOf(of.map((l) => `(= ${t} ${this.literal(k, l)})`)); }
  private literal(k: Scalar, l: Lit): string { return k === "string" ? smtString(l as string) : k === "bool" ? String(l) : k === "int" ? smtInt(l as number) : smtDouble(l as number); }

  /** What is true of every real value of its type, down to the last item. */
  private sane(v: Val): string {
    if (v.k === "int") return and([inRange(v.t), ...(v.of ? [this.among(v.k, v.t, v.of)] : [])]);
    if (isScalar(v)) return v.of ? this.among(v.k, v.t, v.of) : "true";
    if (v.k === "record") return and(Object.values(v.fields).map((x) => this.sane(x)).filter((x) => x !== "true"));
    if (v.k === "union") return and([`(<= 0 ${v.tag} ${v.alts.length - 1})`, ...v.alts.map((x) => this.sane(x)).filter((x) => x !== "true")]);
    if (v.k === "map") {
      const k = this.g.fresh("k"), own = `(select ${v.has} ${k})`, key = this.sane({ k: v.key.k, of: (v.key as { of?: Lit[] }).of, t: k } as Val), item = v.val ? this.sane(valueAt(v, k)) : "true", size = `(<= 0 ${v.size} ${MAX_LENGTH})`;
      const each = [key, item].filter((x) => x !== "true");
      return each.length ? and([size, `(forall ((${k} ${leaves(v.key)[0]})) ${when(`(=> ${own} ${and(each)})`, [own])})`]) : size;
    }
    if (v.k !== "array") return "true";
    const i = this.g.fresh("i"), item = this.sane(itemAt(v, i)), size = `(<= 0 ${v.len} ${MAX_LENGTH})`;
    return item === "true" ? size : and([size, `(forall ((${i} Int)) ${when(`(=> (and (<= 0 ${i}) (< ${i} ${v.len})) ${item})`, v.cols.map((c) => `(select ${c} ${i})`))})`]);
  }
  /** A map is empty exactly when its size is 0. */
  private counted(v: MapVal): string {
    const k = this.g.fresh("k"), type = leaves(v.key)[0], own = `(select ${v.has} ${k})`;
    return `(and (<= 0 ${v.size}) (forall ((${k} ${type})) (! (=> ${own} (> ${v.size} 0)) :pattern (${own}))) (=> (> ${v.size} 0) (exists ((${k} ${type})) ${own})))`;
  }
  /**
   * The simple parts of a value of the given type. An alternative that does not hold may have anything left in it,
   * which must not make two equal values differ, so it is cleared.
   */
  private flat(v: Val, s: Sort, at: ts.Node): string[] {
    if (v.k === "absent") return blank(s);
    if (s.k === "array" && v.k === "array") return [...v.cols, v.len];
    if (s.k === "map" && v.k === "map") return [v.has, ...v.cols, v.size];
    if (s.k === "record" && v.k === "record") return Object.entries(s.fields).flatMap(([f, x]) => this.flat(v.fields[f]!, x, at));
    if (s.k === "union" && v.k === "union") return [v.tag, ...s.alts.flatMap((x, i) => {
      const none = blank(x);
      return this.flat(v.alts[i]!, x, at).map((t, j) => (t === none[j] || v.tag === String(i) ? t : /^\d+$/.test(v.tag) ? none[j]! : `(ite (= ${v.tag} ${i}) ${t} ${none[j]})`));
    })];
    if (isScalar(v) && v.k === s.k) return [v.t];
    if (v.k === "opaque" && s.k === "opaque" && v.id === s.id) return v.parts;
    if (v.k === "fn" && s.k === "fn") return v.ts;
    if (v.k === s.k && leaves(s).length === 0) return [];
    throw new Unsupported(at, `expected ${showSort(s)}, found ${showSort(v)}`);
  }
  /**
   * A value about to be put in an array. Items have no identity here, so an object that something
   * else can still change must not go in. `mark` is the first identity made while working it out.
   */
  private stored(v0: Val, elem: Sort, mark: number, at: ts.Expression, st: State, m: Mode): string[] {
    const v = this.coerce(v0, elem, at, st, m);
    if (hasClosure(elem)) throw new Unsupported(at, "a function that keeps something between calls cannot be put in an array or Map");
    if (m.contract && !covers(elem, this.sortOfVal(v, st.heap))) throw new TooNarrow(at, `this may be something else than ${showSort(elem)}: ${at.getText()}`);
    if ([...this.refsIn(v, st.heap)].some((id) => id < mark)) throw new Unsupported(at, "this could still be changed from outside the array; put a copy in, such as { ...item } or items.slice()");
    return this.flat(this.snapshot(v, st.heap, at), elem, at);
  }

  /** Give a new array or object an identity, so writes to it are seen through every alias. */
  private identify(v: Held, st: State): Val {
    const id = this.g.nextId++;
    st.heap.set(id, v);
    return { k: "ref", id };
  }
  private made(v0: Held, st: State, m: Mode): Val {
    const v: Held = v0.k === "map" ? v0 : { ...v0, exact: true };
    return !m.contract && (v.k === "array" ? this.tracksArrays : v.k === "map" ? this.tracksMaps : this.tracksRecords) ? this.identify(v, st) : v;
  }
  /** A fresh() call result: every array and object in it is new. */
  private identifyAll(v: Val, st: State): Val {
    if (v.k === "array" || v.k === "map") return this.made(v, st, CODE);
    if (v.k === "record") return this.made({ ...v, fields: Object.fromEntries(Object.entries(v.fields).map(([f, x]) => [f, this.identifyAll(x, st)])) }, st, CODE);
    if (v.k === "union") return { ...v, alts: v.alts.map((a) => this.identifyAll(a, st)) };
    return v;
  }

  view(v: Val, heap: Heap, at?: ts.Node): Exclude<Val, { k: "ref" }> {
    if (v.k !== "ref") return v;
    const x = heap.get(v.id);
    if (!x) throw new Unsupported(at ?? this.fn.node, "old(...) can only be used on what existed when the function was called");
    return x;
  }
  /** A plain copy of the value as it is now. */
  snapshot(v0: Val, heap: Heap, at?: ts.Node): Val {
    const v = this.view(v0, heap, at);
    if (v.k === "record") return { ...v, fields: Object.fromEntries(Object.entries(v.fields).map(([f, x]) => [f, this.snapshot(x, heap, at)])) };
    if (v.k === "union") return { ...v, alts: v.alts.map((a) => this.snapshot(a, heap, at)) };
    return v;
  }
  private refsIn(v: Val, heap: Heap, out = new Set<number>()): Set<number> {
    if (v.k === "ref") { out.add(v.id); this.refsIn(this.view(v, heap), heap, out); }
    else if (v.k === "record") Object.values(v.fields).forEach((x) => this.refsIn(x, heap, out));
    else if (v.k === "union") v.alts.forEach((x) => this.refsIn(x, heap, out));
    return out;
  }
  private touch(id: number, part: string): void {
    if (!this.touched.has(id)) this.touched.set(id, new Set());
    this.touched.get(id)!.add(part);
  }

  sortOfVal(v0: Val, heap: Heap): Sort {
    const v = this.view(v0, heap);
    switch (v.k) {
      case "record": return { k: "record", name: v.name, cls: v.cls, fields: Object.fromEntries(Object.entries(v.fields).map(([f, x]) => [f, this.sortOfVal(x, heap)])) };
      case "array": return { k: "array", elem: v.elem };
      case "map": return v.dict ? { k: "map", key: v.key, val: v.val, dict: true } : v.val ? { k: "map", key: v.key, val: v.val } : { k: "map", key: v.key };
      case "union": return { k: "union", name: v.name, alts: v.alts.map((a) => this.sortOfVal(a, heap)) };
      case "absent": return v.sort;
      case "fn": return { k: "fn", params: v.params, ret: v.ret };
      case "opaque": return { k: "opaque", name: v.name, id: v.id, as: v.as };
      case "void": case "null": case "undefined": return { k: v.k };
      default: return { k: v.k, of: v.of };
    }
  }

  /** The type of a value, with what is written out in it as literal types. */
  private narrowest(v0: Val, heap: Heap): Sort {
    const v = this.view(v0, heap);
    if (isScalar(v) && v.lit !== undefined) return { k: v.k, of: [v.lit] };
    if (v.k === "record") return { k: "record", name: v.name, cls: v.cls, fields: Object.fromEntries(Object.entries(v.fields).map(([f, x]) => [f, this.narrowest(x, heap)])) };
    return this.sortOfVal(v, heap);
  }

  /** Could this value have this type? Decided from structure and literals alone. */
  private fits(v0: Val, s: Sort, heap: Heap): boolean {
    const v = this.view(v0, heap);
    if (s.k === "union") return v.k === "union" ? v.alts.some((a) => this.fits(a, s, heap)) : s.alts.some((a) => this.fits(v, a, heap));
    if (v.k === "union") return v.alts.some((a) => this.fits(a, s, heap));
    if (v.k === "absent") return sameSort(v.sort, s);
    if (isScalar(v)) {
      if (v.k !== s.k && !(v.k === "int" && s.k === "number" && v.lit !== undefined)) return false;
      const of = (s as { of?: Lit[] }).of;
      return !of || (v.lit !== undefined ? of.includes(v.lit) : !v.of || v.of.some((l) => of.includes(l)));
    }
    if (v.k === "opaque") return s.k === "opaque" && s.id === v.id;
    if (v.k === "array") return s.k === "array" && sameSort(s.elem, v.elem);
    if (v.k === "map") return s.k === "map" && sameSort(s, this.sortOfVal(v, heap));
    if (v.k === "record") {
      if (s.k !== "record" || s.cls !== v.cls) return false;
      const extra = Object.keys(v.fields).some((f) => !Object.hasOwn(s.fields, f));
      return !extra && Object.entries(s.fields).every(([f, t]) => (Object.hasOwn(v.fields, f) ? this.fits(v.fields[f]!, t, heap) : !!v.literal && this.accepts(t, "undefined")));
    }
    return v.k === s.k;
  }

  /**
   * Which alternative a value belongs to: the one that surely takes it, or else the first that may. Nothing is proved
   * in a contract, so a guess there could put `{ kind }` under the wrong kind.
   */
  private slot(v: Val, to: Extract<Sort, { k: "union" }>, at: ts.Node, st: State, m: Mode): number {
    const fit = to.alts.flatMap((a, i) => (this.fits(v, a, st.heap) ? [i] : [])), own = this.narrowest(v, st.heap);
    const sure = fit.find((i) => covers(to.alts[i]!, own));
    if (sure === undefined && fit.length > 1 && m.contract) throw new Unsupported(at, `this may be more than one of the alternatives of ${to.name}, and a contract cannot tell which: ${at.getText()}`);
    return sure ?? fit[0] ?? -1;
  }

  // ---- values of unknown type ----

  /** A solver array over all values that are not simple. What it holds for one of them is fixed, but not known. */
  private about(what: string, type: string): string {
    const sort = `(Array TsAny ${type})`, name = this.g.bagName(sort, `unknown ${what}`);
    this.out.decls.set(name, sort);
    // One name for everything, so it means the same for each item of an array.
    this.positions.add(name);
    return name;
  }
  /** What `typeof` gives for a value that is not simple: always one of these four. */
  private kindOf(x: string): string {
    const k = this.kindNumber(x);
    return `(ite (= ${k} 1) "function" (ite (= ${k} 2) "symbol" (ite (= ${k} 3) "bigint" "object")))`;
  }
  /** Numbers are easier for the solver than text: 1 to 3 stand for the three below, and any other for an object. */
  private kindNumber(x: string): string { return `(select ${this.about("kind", "Int")} ${x})`; }
  private kindIs(x: string, kind: string): string {
    const n = ["function", "symbol", "bigint"].indexOf(kind) + 1, k = this.kindNumber(x);
    return n ? `(= ${k} ${n})` : kind === "object" ? `(not (<= 1 ${k} 3))` : "false";
  }
  /** An unknown value as the simple type that the compiler has worked out for it here. That is then proved. */
  private typed(v: Val, e: ts.Expression, st: State, m: Mode): Val {
    if (!this.inner(v, st)) return v;
    const f = this.checker.getTypeAtLocation(e).flags, k = f & ts.TypeFlags.StringLike ? "string" : f & ts.TypeFlags.NumberLike ? "number" : f & ts.TypeFlags.BooleanLike ? "bool" : undefined;
    return k ? this.coerce(v, { k }, e, st, m) : v;
  }
  private inner(v0: Val, st: State): { tag: string; at: number; x: string } | undefined {
    const v = this.view(v0, st.heap), at = v.k === "union" ? v.alts.findIndex((a) => (a.k === "opaque" || (a.k === "absent" && a.sort.k === "opaque")) && (a.k === "absent" ? (a.sort as { id: number }).id : a.id) === OTHER) : -1;
    if (v.k !== "union" || at < 0) return undefined;
    const a = v.alts[at]!;
    return { tag: v.tag, at, x: a.k === "opaque" ? a.parts[0]! : "ts_any" };
  }
  /** The solver's name for an unknown object or array, once that is what it is proved to be. */
  private opened(v: Val, array: boolean, at: ts.Node, st: State, m: Mode): string | undefined {
    const u = this.inner(v, st);
    if (!u) return undefined;
    if (m.specBody) throw new Unsupported(at, "a spec function cannot look inside a value of unknown type");
    const is = array ? this.isArray(v, at, st, m) as { t: string } : { t: `(and (= ${u.tag} ${u.at}) (not (<= 2 ${this.kindNumber(u.x)} 3)))` };
    if (!m.contract) this.prove("type", `is an ${array ? "array" : "object"}: ${at.getText()}`, at, is.t, st);
    return u.x;
  }
  private listOf(x: string, st: State, m: Mode): ArrayVal {
    const len = `(select ${this.about("length", "Int")} ${x})`;
    if (!m.quant) st.facts.push(`(<= 0 ${len} ${MAX_LENGTH})`);
    const list: ArrayVal = { k: "array", elem: UNKNOWN, cols: leaves(UNKNOWN).map((l, i) => `(select ${this.about(`item ${i}`, `(Array Int ${l})`)} ${x})`), len };
    if (!m.quant) st.facts.push(this.sane(list));
    return list;
  }
  /** `key in x`, which also finds what an object has from its class. */
  private present(x: string, key: string): string { return `(select (select ${this.about("in", "(Array String Bool)")} ${x}) ${key})`; }
  /** `x[key]`, which is undefined exactly when that is what is there or nothing is. */
  private part(x: string, key: string, at: ts.Node, st: State, m: Mode): Val {
    const v = assemble(UNKNOWN, leaves(UNKNOWN).map((l, i) => `(select (select ${this.about(`field ${i}`, `(Array String ${l})`)} ${x}) ${key})`));
    if (!m.quant) st.facts.push(...this.known(v));
    return this.ite(this.present(x, key), v, { k: "undefined" }, at, st, m);
  }
  /** Whether the compiler knows this expression as an array. That decides which of its members are meant, and is proved. */
  private listed0(e: ts.Node): boolean { const t = this.checker.getNonNullableType(this.checker.getTypeAtLocation(e)); return this.checker.isArrayType(t) || this.checker.isTupleType(t); }
  private asList(v: Val, e: ts.Node, st: State, m: Mode, items = false): Val {
    if (!this.inner(v, st) || !this.listed0(e)) return v;
    const f = items ? this.checker.getIndexTypeOfType(this.checker.getNonNullableType(this.checker.getTypeAtLocation(e)), ts.IndexKind.Number)?.flags ?? 0 : 0;
    const k = f & ts.TypeFlags.String ? "string" : f & ts.TypeFlags.Number ? "number" : f & ts.TypeFlags.Boolean ? "bool" : undefined;
    if (k) return this.coerce(v, { k: "array", elem: { k } }, e, st, m);
    return this.listOf(this.opened(v, true, e, st, m)!, st, m);
  }
  /**
   * A guard shows what reading a field gives. It says nothing about other fields, or about where a field comes from, and
   * both matter for a copy: `{ n: 1, ...x }` can replace n, and what x has from its class is left out. So one body cannot do
   * both, in any order, because a loop can turn the order around.
   */
  private whole(at: ts.Node, use: "guarded" | "copied"): void {
    this[use] = true;
    if (this.guarded && this.copied) throw new Unsupported(at, "an object that came from an unknown value may have more fields than its type says, so it cannot be copied with '...' or structuredClone, or compared with isEqual, in the same function; write out the fields, as in { name: x.name }");
  }
  private get flow(): Flow { return this.out.flow ??= { opened: [], copies: [], calls: [], gives: [] }; }
  /** The types of the arrays and objects in a value that may have more than their type says, for all that is known here. */
  private loose(v0: Val, s: Sort, heap: Heap): Sort[] {
    const v = this.view(v0, heap);
    if (v.k === "absent") return [];
    if (v.k === "record" && s.k === "record") return [...(v.exact ? [] : [s]), ...Object.entries(s.fields).flatMap(([f, x]) => (Object.hasOwn(v.fields, f) ? this.loose(v.fields[f]!, x, heap) : partsOf(x)))];
    if (v.k === "array" && s.k === "array") return [...(v.exact ? [] : [s]), ...partsOf(s.elem)];
    if (v.k === "union" && s.k === "union" && v.alts.length === s.alts.length) return v.alts.flatMap((a, i) => this.loose(a, s.alts[i]!, heap));
    return partsOf(s);
  }
  /** What a caller may get: the result, what it lets this function change, and what goes to a function that it gave. */
  private gives(): void {
    const { fn } = this;
    for (const p of fn.params) if (p.sort.k === "fn" || fn.modifies.includes(p.symbol)) this.flow.gives.push(...partsOf(p.sort));
    for (const o of this.outcomes) if (o.val) this.flow.gives.push(...(ts.isConstructorDeclaration(fn.node) ? partsOf(fn.ret) : this.loose(o.val, fn.ret, o.st.heap)));
  }
  private wholeList(at: ts.Node): void {
    if (this.givenList && this.listCloned) throw new Unsupported(at, "an array that came from an unknown value may have more than its items, so structuredClone cannot be used on arrays in the same function; use xs.slice()");
  }
  /** The whole number that a double stands for, which is only known when the double is a safe integer. */
  private wholeOf(t: string): { n: string; safe: string; link: string } {
    const ints = this.g.bagName("(Array Float64 Int)", "whole"), n = `(select ${ints} ${t})`;
    this.out.decls.set(ints, "(Array Float64 Int)");
    this.positions.add(ints);
    const safe = `(and (fp.leq (fp.abs ${t}) ${smtDouble(Number(MAX_SAFE))}) (fp.eq ${t} (fp.roundToIntegral RTZ ${t})))`;
    return { n, safe, link: `(=> ${safe} (and ${inRange(n)} (fp.eq ((_ to_fp 11 53) RNE (to_real ${n})) ${t})))` };
  }
  /** Use an unknown value as a type that has parts or is a whole number. Each part must be proved to fit. */
  private shaped(v: Extract<Val, { k: "union" }>, to: Sort, at: ts.Node, st: State, m: Mode): Val {
    const wants = to.k === "union" ? to.alts : [to];
    const deep = wants.filter((s) => s.k === "array" || s.k === "map" || s.k === "record"), alts = [...v.alts], u = this.inner(v, st)!;
    const whole = wants.some((s) => s.k === "int") ? v.alts.findIndex((a) => a.k === "number") : -1;
    if (whole >= 0) alts[whole] = this.under(`(= ${v.tag} ${whole})`, st, (s) => {
      const t = (v.alts[whole] as { t: string }).t, { n, safe, link } = this.wholeOf(t);
      if (!m.contract) this.prove("type", `is a safe integer: ${at.getText()}`, at, safe, s);
      if (!m.quant && !m.specBody) s.facts.push(link);
      return { k: "int", t: n };
    });
    if (deep.length > 1) throw new Unsupported(at, `an unknown value cannot be used as ${showSort(to)} here, because it has more than one kind of object; test which one it is and use that type`);
    const s = deep[0];
    if (s && alts[u.at]!.k !== "absent") alts[u.at] = this.under(`(= ${v.tag} ${u.at})`, st, (inside) => {
      if (s.k === "map" || (s.k === "record" && s.cls !== undefined)) throw new Unsupported(at, `an unknown value cannot be used as ${showSort(s)} here, only as an array or an object with known fields`);
      const x = this.opened(v, s.k === "array", at, inside, m)!;
      if (!m.contract) this.flow.opened.push(s);
      if (s.k === "record") this.whole(at, "guarded");
      if (s.k === "record") return { k: "record", name: s.name, fields: Object.fromEntries(Object.entries(s.fields).map(([f, t]) => [f, this.coerce(this.part(x, smtString(f), at, inside, m), t, at, inside, m)])) };
      const xs = this.listOf(x, inside, m);
      this.givenList = true;
      this.wholeList(at);
      if (isUnknown(s.elem)) return xs;
      const n = (UNKNOWN as Extract<Sort, { k: "union" }>).alts.findIndex((a) => a.k === s.elem.k);
      if (n < 0 || !isScalar(s.elem) || s.elem.of) return this.items(xs, s, at, inside, m);
      const i = this.g.fresh("i");
      if (!m.contract) this.prove("type", `every item is a ${showSort(s.elem)}: ${at.getText()}`, at, `(forall ((${i} Int)) (=> (and (<= 0 ${i}) (< ${i} ${xs.len})) (= (select ${xs.cols[0]} ${i}) ${n})))`, inside);
      return { k: "array", elem: s.elem, cols: [xs.cols[n + 1]!], len: xs.len };
    });
    return { ...v, alts };
  }

  /** An unknown array as one whose items have parts, or are whole numbers. Any one item is proved to fit, so all of them do. */
  private items(xs: ArrayVal, to: Extract<Sort, { k: "array" }>, at: ts.Node, st: State, m: Mode): Val {
    if (m.contract) throw new Unsupported(at, `a contract cannot use an unknown value as ${showSort(to)}; say what holds for each item with forall`);
    const i = this.g.fresh("at"), inside = `(and (<= 0 ${i}) (< ${i} ${xs.len}))`, item = itemAt(xs, i), one = fork(st);
    this.positions.add(i);
    this.out.decls.set(i, "Int");
    one.facts.push(inside, ...this.known(item));
    const facts = one.facts.length, known = new Set(this.out.decls.keys());
    const cells = this.flat(this.coerce(item, to.elem, at, one, m), to.elem, at);
    // A value invented for this one item cannot stand for all of them.
    if ([...this.out.decls.keys()].some((d) => !known.has(d) && !this.positions.has(d))) throw new Unsupported(at, `an unknown value cannot be used as ${showSort(to)} here, because its items are too complex; go through the items instead`);
    const out = this.freshVal(to, "items", st) as ArrayVal;
    const triggers = [...out.cols, xs.cols[0]!].map((c) => `:pattern ((select ${c} ${i}))`).join(" ");
    st.facts.push(`(= ${out.len} ${xs.len})`, `(forall ((${i} Int)) (! (=> ${inside} ${and([...one.facts.slice(facts), ...out.cols.map((c, k) => `(= (select ${c} ${i}) ${cells[k]})`)])}) ${triggers}))`);
    return out;
  }
  /** `x instanceof C` for an unknown value. What it gives for one object is fixed, but not known. */
  private instance(e: ts.BinaryExpression, st: State, m: Mode): Val {
    const v = this.eval(e.left, st, m), u = this.inner(v, st), c = strip(e.right);
    if (!u) throw new Unsupported(e, "'instanceof' works on values of unknown type here");
    if (m.specBody) throw new Unsupported(e, "a spec function cannot look inside a value of unknown type");
    if (!ts.isIdentifier(c)) throw new Unsupported(e.right, "write the name of a class after 'instanceof'");
    if (this.isBuiltIn(c)) {
      if (c.text === "Array") throw new Unsupported(e, "use Array.isArray(x), which is also right for arrays from another window or worker");
      if (!INSTANCES.has(c.text)) throw new Unsupported(e.right, `'instanceof ${c.text}' is not supported`);
    } else {
      // A class can decide for itself what its instances are, also through one that it extends. Other code can do that to it
      // as well, in more ways than can be recognized, but all of them have to name this symbol.
      if (this.g.p.program.getSourceFiles().some((f) => !f.isDeclarationFile && f.text.includes("hasInstance"))) throw new Unsupported(e.right, "this program uses Symbol.hasInstance, which could change what 'instanceof' means for its classes");
      for (let d: ts.Node | undefined = resolveSymbol(this.checker, c)?.declarations?.[0]; ;) {
        if (!d || !ts.isClassDeclaration(d)) throw new Unsupported(e.right, "write the name of a class after 'instanceof'");
        if (d.getSourceFile().isDeclarationFile) throw new Unsupported(e.right, "the source of this class, or of one that it extends, is not known, so neither is what 'instanceof' means for it");
        if (d.members.some((x) => x.name && ts.isComputedPropertyName(x.name))) throw new Unsupported(e.right, `'${c.text}' has a member with a computed name, which could change what 'instanceof' means`);
        const base = d.heritageClauses?.find((h) => h.token === K.ExtendsKeyword)?.types[0]?.expression;
        if (!base || (ts.isIdentifier(base) && this.isBuiltIn(base) && INSTANCES.has(base.text))) break;
        d = resolveSymbol(this.checker, base)?.declarations?.[0];
      }
    }
    const d = resolveSymbol(this.checker, c)!.declarations![0]!, of = (name: string): string => `(select ${this.about(`instance of ${name}`, "Bool")} ${u.x})`;
    const is = of(this.isBuiltIn(c) ? c.text : `${d.getSourceFile().fileName}:${d.pos}`);
    if (!m.quant) st.facts.push(`(=> ${is} (not (<= 2 ${this.kindNumber(u.x)} 3)))`, ...(this.isBuiltIn(c) && c.text !== "Error" && c.text.endsWith("Error") ? [`(=> ${is} ${of("Error")})`] : []));
    return { k: "bool", t: `(and (= ${u.tag} ${u.at}) ${is})` };
  }
  /** `Number(x)` for anything but an object. What it makes of a text is fixed, but not known. */
  private asNumber(e: ts.CallExpression, st: State, m: Mode): Val {
    const at = e.arguments[0]!, given = this.eval(at, st, m), v = this.as(given, (x) => ["int", "number", "string", "bool", "null", "undefined"].includes(x.k), at, st, m);
    const one = (x0: Val): Val => {
      const x = this.view(x0, st.heap);
      if (x.k === "int") return x.lit === undefined ? x : { k: "number", t: smtDouble(x.lit as number) };
      if (x.k === "number") return { k: "number", t: x.t };
      if (x.k === "bool") return { k: "number", t: `(ite ${x.t} ${smtDouble(1)} ${smtDouble(0)})` };
      if (x.k === "null") return { k: "number", t: smtDouble(0) };
      if (x.k === "undefined") return { k: "number", t: "(_ NaN 11 53)" };
      if (x.k !== "string") throw new Unsupported(at, `Number(…) is not supported on ${showSort(x)}`);
      if (x.lit !== undefined) return { k: "number", t: Number.isNaN(Number(x.lit)) ? "(_ NaN 11 53)" : smtDouble(Number(x.lit)) };
      const texts = this.g.bagName("(Array String Float64)", "number written");
      this.out.decls.set(texts, "(Array String Float64)");
      this.positions.add(texts);
      return { k: "number", t: `(select ${texts} ${x.t})` };
    };
    if (v.k !== "union") return one(v);
    const parts = v.alts.flatMap((a, i) => (a.k === "absent" || a.k === "opaque" ? [] : [{ i, x: one(a) }]));
    if (parts.some((p) => p.x.k !== "number")) throw new Unsupported(at, `Number(…) is not supported on ${showSort(v)}`);
    return parts.slice(0, -1).reduceRight((rest, p) => this.ite(`(= ${v.tag} ${p.i})`, p.x, rest, e, st, m), parts.at(-1)!.x);
  }

  coerce(v: Val, to: Sort, at: ts.Node, st: State, m: Mode): Val {
    if (v.k === "union" && this.inner(v, st) && !isUnknown(to) && to.k !== "opaque") v = this.shaped(v, to, at, st, m);
    const fail = (): never => {
      const from = this.view(v, st.heap);
      const hint = from.k === "int" && to.k === "number" ? " (int and number are modelled differently and are not mixed; use one of them throughout)"
        : from.k === "number" && to.k === "int" ? " (declare it as int if it is always a safe integer)" : "";
      throw new Unsupported(at, `expected ${showSort(to)}, found ${showSort(from)}${hint}`);
    };
    if (v.k === "absent") return this.anything(to, st, m);
    if (v.k === "ref") {
      const now = this.view(v, st.heap) as Held;
      if (to.k === "union") {
        const j = this.slot(v, to, at, st, m);
        return j < 0 ? fail() : this.inject(this.coerce(v, to.alts[j]!, at, st, m), j, to);
      }
      const next = this.coerce(now, to, at, st, m) as Held;
      if (next !== now && !m.contract) st.heap.set(v.id, next);
      return v;
    }
    if (to.k === "union") {
      if (v.k !== "union") {
        let j = this.slot(v, to, at, st, m);
        if (j < 0 && m.contract) {
          const own = widen(this.sortOfVal(v, st.heap)), near = to.alts.flatMap((a, i) => (sameSort(widen(a), own) ? [i] : []));
          if (near.length === 1) j = near[0]!;
        }
        return j < 0 ? fail() : this.inject(this.coerce(v, to.alts[j]!, at, st, m), j, to);
      }
      if (sameSort(this.sortOfVal(v, st.heap), to)) return { ...v, name: to.name };
      const kept = v.alts.flatMap((a, i) => (this.fits(a, to, st.heap) ? [i] : []));
      if (kept.length === 0) return fail();
      this.require(v, kept, at, st, m);
      const parts = kept.map((i) => this.under(`(= ${v.tag} ${i})`, st, (s) => this.coerce(v.alts[i]!, to, at, s, m)));
      return this.onlyIf(v, kept, parts.slice(0, -1).reduceRight((rest, p, i) => this.ite(`(= ${v.tag} ${kept[i]})`, p, rest, at, st, m, true), parts.at(-1)!), at, st, m);
    }
    if (v.k === "union") {
      const kept = v.alts.flatMap((a, i) => (this.fits(a, to, st.heap) ? [i] : []));
      return kept.length === 0 ? fail() : this.coerce(this.pick(v, kept, at, st, m), to, at, st, m);
    }
    if (isScalar(v)) {
      if (v.k === "int" && to.k === "number" && v.lit !== undefined) return { k: "number", t: smtDouble(v.lit as number), of: to.of };
      if (v.k !== to.k) return fail();
      const of = (to as { of?: Lit[] }).of;
      const known = !of || (v.lit !== undefined ? of.includes(v.lit) : v.of?.every((l) => of.includes(l)));
      // Nothing is proved in a contract, so nothing may be claimed there.
      if (!known && m.contract) return { k: v.k, t: v.t, lit: v.lit, of: v.of };
      if (!known) this.prove("type", `value is one of ${of!.map((l) => JSON.stringify(l)).join(", ")}: ${at.getText()}`, at, this.among(v.k, v.t, of!), st);
      return { k: v.k, t: v.t, lit: v.lit, of };
    }
    if (v.k !== to.k) return fail();
    if (v.k === "fn") return sameSort(this.sortOfVal(v, st.heap), to) ? v : fail();
    if (v.k === "map" && m.contract && sameSort(widen(this.sortOfVal(v, st.heap)), widen(to))) return v;
    if (v.k === "opaque" || v.k === "map") return this.fits(v, to, st.heap) ? v : fail();
    if (v.k === "array" && to.k === "array") return sameSort(v.elem, to.elem) || (m.contract && sameSort(widen(v.elem), widen(to.elem))) ? v : fail();
    if (v.k === "record" && to.k === "record") {
      if (v.cls !== to.cls || Object.keys(v.fields).some((f) => !Object.hasOwn(to.fields, f))) return fail();
      const fields = Object.entries(to.fields).map(([f, s]) => {
        const x = Object.hasOwn(v.fields, f) ? v.fields[f]! : v.literal && this.accepts(s, "undefined") ? { k: "undefined" } as Val : fail();
        return [f, this.coerce(x, s, at, st, m)] as const;
      });
      return { k: "record", name: to.name, fields: Object.fromEntries(fields), cls: to.cls, exact: v.exact, closure: v.closure };
    }
    return v;
  }
  private inject(v: Val, j: number, to: Extract<Sort, { k: "union" }>): Val {
    return { k: "union", name: to.name, tag: String(j), alts: to.alts.map((sort, i) => (i === j ? v : { k: "absent", sort })) };
  }

  /** In code, the alternatives that would misbehave must be proved impossible. */
  private require(v: Extract<Val, { k: "union" }>, kept: number[], at: ts.Node, st: State, m: Mode): void {
    if (m.contract || kept.length === v.alts.length) return;
    const lost = v.alts.filter((_, i) => !kept.includes(i));
    const message = lost.every(isNullish) ? `is not ${[...new Set(lost.map((a) => showSort(a)))].join(" or ")}` : `is ${kept.map((i) => showSort(this.sortOfVal(v.alts[i]!, st.heap))).join(" or ")}`;
    this.prove("type", `${message}: ${at.getText()}`, at, anyOf(kept.map((i) => `(= ${v.tag} ${i})`)), st);
  }
  /**
   * Some value of the type that nothing else is known about, and a new one each time. One that is shared could
   * be asked to be two things at once, and everything follows from a contradiction. In a contract it is not limited
   * to literals either: if `r` may be undefined, `r! === "a"` must not hold just because "a" is all it could be.
   */
  private anything(s: Sort, st: State, m: Mode): Val {
    const before = new Set(this.out.decls.keys()), v = this.freshVal(m.contract ? widen(s) : s, "missing", st);
    for (const [name, sort] of this.out.decls) if (!before.has(name)) {
      this.positions.add(name);
      if (m.specBody) SHARED.set(name, sort);
    }
    return v;
  }
  /** A contract may use a union as something it is not, as in `r!` for undefined, and learns nothing from it. */
  private onlyIf(v: Extract<Val, { k: "union" }>, kept: number[], then: Val, at: ts.Node, st: State, m: Mode): Val {
    if (!m.contract || kept.length === v.alts.length || kept.some((i) => v.tag === String(i))) return then;
    const value = this.snapshot(then, st.heap, at), r = this.ite(anyOf(kept.map((i) => `(= ${v.tag} ${i})`)), value, this.anything(this.sortOfVal(value, st.heap), st, m), at, st, m, true);
    return r.k === "record" && value.k === "record" ? { ...r, literal: value.literal } : r;
  }
  /** Use a union as one of the given alternatives. */
  private pick(v: Extract<Val, { k: "union" }>, kept: number[], at: ts.Node, st: State, m: Mode): Val {
    this.require(v, kept, at, st, m);
    const parts = kept.map((i) => { const a = v.alts[i]!; return a.k !== "absent" ? a : this.anything(a.sort, st, m); });
    return this.onlyIf(v, kept, parts.slice(0, -1).reduceRight((rest, p, i) => this.ite(`(= ${v.tag} ${kept[i]})`, p, rest, at, st, m), parts.at(-1)!), at, st, m);
  }
  /** Narrow a union to the kinds an operation works on. */
  private as(v0: Val, want: (v: Val) => boolean, at: ts.Node, st: State, m: Mode): Exclude<Val, { k: "ref" }> {
    const v = this.view(v0, st.heap);
    if (v.k !== "union") return v;
    const real = (a: Val): Val => (a.k === "absent" ? this.shell(a.sort) : this.view(a, st.heap));
    const kept = v.alts.flatMap((a, i) => (want(real(a)) ? [i] : []));
    if (kept.length === 0) throw new Unsupported(at, `'${at.getText()}' is not supported on ${v.name}`);
    return this.view(this.pick(v, kept, at, st, m), st.heap);
  }
  /** Enough of a value to ask what kind it is. */
  private shell(s: Sort): Val {
    if (s.k === "record") return { k: "record", name: s.name, cls: s.cls, fields: Object.fromEntries(Object.entries(s.fields).map(([f, x]) => [f, { k: "absent", sort: x } as Val])) };
    if (s.k === "array") return { k: "array", elem: s.elem, cols: [], len: "" };
    if (s.k === "map") return { ...s, has: "", cols: [], size: "" };
    if (s.k === "union") return { k: "union", name: s.name, tag: "", alts: [] };
    if (s.k === "fn") return { ...s, ts: [] };
    if (s.k === "opaque") return { ...s, parts: [] };
    return s.k === "void" || s.k === "null" || s.k === "undefined" ? { k: s.k } : { k: s.k, t: "" };
  }

  bool(e: ts.Expression, st: State, m: Mode): string {
    const v = this.as(this.eval(e, st, m), (x) => x.k === "bool", e, st, m);
    if (v.k !== "bool") throw new Unsupported(e, `expected a boolean condition, found ${showSort(v)}; truthiness is not supported`);
    return v.t;
  }
  int(e: ts.Expression, st: State, m: Mode): string { return (this.coerce(this.eval(e, st, m), { k: "int" }, e, st, m) as { t: string }).t; }
  str(e: ts.Expression, st: State, m: Mode): string { return (this.coerce(this.eval(e, st, m), { k: "string" }, e, st, m) as { t: string }).t; }

  /** Evaluate under a condition; facts learned inside only hold when it does. */
  /** An inline function given to an array method, with any invariants it opens with. */
  private callback(e: ts.Expression | undefined, most: number, at: ts.Node): { params: ts.Symbol[]; invariants: ts.Expression[]; body: ts.Expression } {
    const f = e && strip(e);
    const no = (why: string): never => { throw new Unsupported(f ?? at, why); };
    if (!f || !ts.isArrowFunction(f)) return no("write the function here, as in xs.map((x) => x + 1)");
    if (f.modifiers?.length || f.typeParameters?.length) no("async and generic functions are not supported here");
    if (f.parameters.length > most) no(`this function can take at most ${most} parameters`);
    const params = f.parameters.map((p) => (ts.isIdentifier(p.name) && !p.initializer && !p.dotDotDotToken ? this.checker.getSymbolAtLocation(p.name)! : no("parameters here must be plain names")));
    if (!ts.isBlock(f.body)) return { params, invariants: [], body: f.body };
    const stmts = [...f.body.statements], invariants: ts.Expression[] = [];
    while (stmts[0] && ts.isExpressionStatement(stmts[0]) && contractName(this.checker, stmts[0].expression) === "invariant") {
      invariants.push((stmts.shift() as ts.ExpressionStatement & { expression: ts.CallExpression }).expression.arguments[0]!);
    }
    const last = stmts[0];
    if (stmts.length !== 1 || !last || !ts.isReturnStatement(last) || !last.expression) return no("the function here must be a single expression or return; use a loop for more");
    return { params, invariants, body: last.expression };
  }

  /**
   * The function is checked for one arbitrary item. What it gives for that item is a term about its
   * position, and the result of the whole call is described by saying the same of every position.
   */
  private each(e: ts.CallExpression, name: string, xs: ArrayVal, st: State, m: Mode, wanted?: Sort): Val {
    if (m.contract && name !== "every" && name !== "some") throw new Unsupported(e, `${name} is not supported in contracts; use forall or exists`);
    if (name === "reduce") return this.reduce(e, xs, st);
    if (e.arguments.length !== 1) throw new Unsupported(e, `${name} takes one function here`);
    const f = this.callback(e.arguments[0], 2, e);
    if (f.invariants.length) throw new Unsupported(f.invariants[0]!, "invariant(...) is only for loops and reduce");
    const i = this.g.fresh("at");
    this.positions.add(i);
    this.out.decls.set(i, "Int");
    const inside = `(and (<= 0 ${i}) (< ${i} ${xs.len}))`, item = itemAt(xs, i);
    const s = fork(st);
    if (!m.contract) s.facts.push(inside, ...this.known(item));
    if (f.params[0]) s.env.set(f.params[0], item);
    if (f.params[1]) s.env.set(f.params[1], { k: "int", t: i });
    const goals = this.out.obligations.length, known = new Set(this.out.decls.keys());
    const inner: Mode = { ...m, quant: m.contract };
    let elem: Sort = { k: "bool" }, value = "", made: string[] = [];
    if (name === "map") {
      const mark = this.g.nextId, type = (strip(e.arguments[0]!) as ts.ArrowFunction).type, want = type ? sortOf(this.checker, type) : wanted;
      const v = want ? this.evalAs(f.body, want, s, inner) : this.eval(f.body, s, inner), found = this.sortOfVal(v, s.heap);
      elem = want ?? (isScalar(found) ? { k: found.k } : found);
      if (leaves(elem).length === 0) throw new Unsupported(f.body, "map needs a function that gives a value");
      made = this.stored(v, elem, mark, f.body, s, inner);
    } else value = this.bool(f.body, s, inner);
    // A value invented for this one item, such as the result of a call, cannot stand for all of them.
    if ([...this.out.decls.keys()].some((d) => !known.has(d) && !this.positions.has(d))) throw new Unsupported(f.body, "this is too complex for a function given to an array method; use a loop");

    const all = (range: string, p: string): string => `(forall ((${i} Int)) (=> ${range} ${p}))`;
    const at = (where: string, p: string): string => `(let ((${i} ${where})) ${p})`;
    const upTo = (end: string): string => `(and (<= 0 ${i}) (< ${i} ${end}))`;
    if (name === "every" || name === "some" || name === "find" || name === "findIndex") {
      const miss = name === "every" ? value : `(not ${value})`;
      // These stop early, so an item is reached only if none before it settled the answer.
      const here = this.g.fresh("here");
      this.positions.add(here);
      this.out.decls.set(here, "Int");
      for (const o of this.out.obligations.slice(goals)) o.facts = [...o.facts, `(= ${here} ${i})`, all(upTo(here), miss)];
      if (name === "every") return { k: "bool", t: all(inside, value) };
      if (name === "some") return { k: "bool", t: `(exists ((${i} Int)) (and ${inside} ${value}))` };
      const found = this.g.fresh("found"), j = this.g.fresh("first");
      this.out.decls.set(found, "Bool");
      this.out.decls.set(j, "Int");
      st.facts.push(`(=> ${found} (and (<= 0 ${j}) (< ${j} ${xs.len}) ${at(j, value)} ${all(upTo(j), miss)}))`, `(=> (not ${found}) ${all(inside, miss)})`);
      if (name === "findIndex") return { k: "int", t: `(ite ${found} ${j} (- 1))` };
      return this.maybe(found, itemAt(xs, j), e, st, m);
    }
    const out = this.freshVal({ k: "array", elem: name === "map" ? elem : xs.elem }, name, st) as ArrayVal;
    const triggers = (cols: string[], n: string): string => cols.map((c) => `:pattern ((select ${c} ${n}))`).join(" ");
    if (name === "map") {
      st.facts.push(`(= ${out.len} ${xs.len})`, `(forall ((${i} Int)) (! (=> ${inside} ${and(out.cols.map((c, n) => `(= (select ${c} ${i}) ${made[n]})`))}) ${triggers(out.cols, i)}))`);
      // Where the new items, or fields of them, are taken over as they are, they occur as often as before.
      if (this.counts) {
        // Only an array with one index, not a function of several arguments of which this is the last.
        const whole = (t: string): boolean => { let open = 0; return ![...t].some((c) => { open += c === "(" ? 1 : c === ")" ? -1 : 0; return open === 0 && c === " "; }); };
        const was = made.map((t) => (t.startsWith("(select ") && t.endsWith(` ${i})`) && whole(t.slice(8, -i.length - 2)) ? t.slice(8, -i.length - 2) : i));
        this.columns({ ...out, cols: was }).forEach((c, n) => {
          if (c.cols.every((t) => !t.includes(i))) st.facts.push(`(= ${this.bag(this.columns(out)[n]!)} ${this.bag(c)})`);
        });
      }
      return this.made(out, st, m);
    }
    // filter: `from` says where each kept item came from, and `to` where each item that passes went.
    const [from, to] = ["from", "to"].map((n) => this.g.fresh(n)) as [string, string];
    const source = xs.cols.map(() => this.g.fresh("source")), types = leaves(xs.elem);
    this.out.decls.set(from, "(Array Int Int)");
    this.out.decls.set(to, "(Array Int Int)");
    source.forEach((c, n) => this.out.decls.set(c, `(Array Int ${types[n]})`));
    const q = this.g.fresh("q"), p = this.g.fresh("p"), was = `(select ${from} ${q})`, went = `(select ${to} ${i})`;
    st.facts.push(
      ...source.map((c, n) => `(= ${c} ${xs.cols[n]})`), `(<= ${out.len} ${xs.len})`,
      `(forall ((${q} Int)) (! (=> (and (<= 0 ${q}) (< ${q} ${out.len})) (and (<= ${q} ${was}) (< ${was} ${xs.len}) ${and(out.cols.map((c, n) => `(= (select ${c} ${q}) (select ${source[n]} ${was}))`))} ${at(was, value)})) ${triggers(out.cols, q)} :pattern (${was})))`,
      `(forall ((${p} Int) (${q} Int)) (! (=> (and (<= 0 ${p}) (< ${p} ${q}) (< ${q} ${out.len})) (< (select ${from} ${p}) ${was})) :pattern ((select ${from} ${p}) ${was})))`,
      `(forall ((${i} Int)) (! (=> (and ${inside} ${value}) (and (<= 0 ${went}) (< ${went} ${out.len}) (= (select ${from} ${went}) ${i}))) ${triggers(source, i)} :pattern (${went})))`,
    );
    return this.made(out, st, m);
  }

  /** Facts about one item, for when it is read. */
  private known(v: Val): string[] { const s = this.sane(v); return s === "true" ? [] : [s]; }
  /** `v` if the condition holds, or else undefined. */
  private maybe(there: string, v: Val, at: ts.Node, st: State, m: Mode): Val {
    if (!m.quant && !m.specBody) st.facts.push(...this.known(v).map((x) => `(=> ${there} ${x})`));
    if (v.k === "union") return this.ite(there, v, { k: "undefined" }, at, st, m);
    return { k: "union", name: `${showSort(v)} | undefined`, tag: `(ite ${there} 0 1)`, alts: [v, { k: "undefined" }] };
  }

  /** One name for each function value, so that writing the same function in code and in a contract means the same thing. */
  private functions = new Map<string, string[]>();
  private functionName(key: string, sort: FnSort): string[] {
    const types = leaves(sort), names = this.functions.get(key) ?? types.map(() => this.g.fresh("fn"));
    this.functions.set(key, names);
    names.forEach((n, i) => this.out.decls.set(n, types[i]!));
    return names;
  }
  /** One arbitrary input, with names for its simple parts. */
  private inputs(sort: FnSort): { names: string[]; types: string[]; vals: Val[]; typed: string; ranges: string } {
    const types = sort.params.flatMap(leaves), names = types.map(() => this.g.fresh("in")), rest = [...names];
    const vals = sort.params.map((p) => assemble(p, rest.splice(0, leaves(p).length)));
    return { names, types, vals, typed: names.map((n, i) => `(${n} ${types[i]})`).join(" "), ranges: and(vals.flatMap((v) => this.known(v))) };
  }

  /** A function written where one is expected. It is checked for every input, because the receiver may call it with anything. */
  private lambda(e: ts.ArrowFunction, sort: FnSort, st: State, m: Mode): Val {
    if (m.quant || m.specBody) throw new Unsupported(e, "a function cannot be written inside forall, exists or a spec function");
    const f = this.callback(e, sort.params.length, e);
    if (f.invariants.length) throw new Unsupported(f.invariants[0]!, "invariant(...) is only for loops and reduce");
    const { names, types, vals, typed, ranges } = this.inputs(sort);
    names.forEach((n, i) => { this.positions.add(n); this.out.decls.set(n, types[i]!); });
    const s = fork(st);
    s.facts.push(ranges);
    f.params.forEach((p, i) => s.env.set(p, vals[i]!));
    const known = new Set(this.out.decls.keys()), mark = this.g.nextId;
    // An object given back must be new, or one that cannot change: the receiver may keep it.
    // It runs later, inside the receiver, which relies on it not to throw. So no try around it here counts.
    const { tries, later } = this;
    this.tries = [];
    this.later = true;
    let parts: string[];
    try { parts = this.stored(this.evalAs(f.body, sort.ret, s, m), sort.ret, mark, f.body, s, m); } finally { this.tries = tries; this.later = later; }
    if ([...this.out.decls.keys()].some((d) => !known.has(d) && !this.positions.has(d))) throw new Unsupported(f.body, "this is too complex for a function written here; give it a name and a contract");
    const key = names.reduce((t, n, i) => t.replaceAll(n, `#${i}`), parts.join(" "));
    const ts = this.functionName(`${exactly(sort)} ${key}`, sort);
    // The term has a value for every integer, not only safe ones, so this cannot contradict anything.
    ts.forEach((t, i) => { const call = resultOf(t, names); st.facts.push(names.length ? `(forall (${typed}) (! (= ${call} ${parts[i]}) :pattern (${call})))` : `(= ${call} ${parts[i]})`); });
    return { ...sort, ts };
  }

  /** A function with a contract, passed by name. Only its contract is known to the receiver. */
  private named(fn: Fn, sort: FnSort, at: ts.Node, st: State, m: Mode): Val {
    const no = (why: string): never => { throw new Unsupported(at, `'${fn.name}' cannot be passed as a function: ${why}`); };
    if (m.quant || m.specBody) no("not inside forall, exists or a spec function");
    if (fn.error) no(fn.error.message);
    if (fn.async) no("it is async");
    if (fn.node.typeParameters) { const names = fn.node.parameters.map((x) => x.name.getText()).join(", "); no(`it is generic; write (${names}) => ${fn.name}(${names}) instead`); };
    if (fn.spec) no("it is a spec function, which cannot run");
    if (fn.ret.k === "fn") no("it returns a function");
    if (fn.trusted) no("it is trusted, so it is not known to give the same result each time");
    if (this.g.varies(fn)) no("it uses Math.random(), a trusted function or the order of a Map, Set or object, so equal arguments may give different results");
    if (!fn.total) no("it is not total()");
    if (fn.modifies.length) no("it changes its arguments");
    if (fn.throws.length) no("it can throw");
    if (this.g.sameGroup(this.fn, fn) || fn === this.fn) no("it can call back into this function, so nothing shows that this ends");
    if (fn.params.length > sort.params.length || fn.params.some((p, i) => !sameSort(p.sort, sort.params[i]!)) || !sameSort(fn.ret, sort.ret)) no(`its type is not ${showSort(sort)}`);
    this.out.deps.add(fn);
    this.flow.calls.push({ to: fn, given: fn.params.flatMap((p) => partsOf(p.sort)) });
    const { names, vals, typed, ranges } = this.inputs(sort), ts = this.functionName(`named ${fn.id} ${shapeOf(sort)}`, sort), calls = ts.map((t) => resultOf(t, names)), every = (body: string, terms: string[] = []): string => (names.length ? `(forall (${typed}) ${terms.length ? `(! ${body} ${terms.map((c) => `:pattern (${c})`).join(" ")})` : body})` : body);
    const result = assemble(sort.ret, calls);
    const env = new Map(fn.params.map((p, i) => [p.symbol, vals[i]!]));
    const s: State = { ...fork(st), env, index: undefined, old: undefined, before: undefined, clause: true };
    const each: Mode = { contract: true, quant: true };
    for (const r of fn.requires) {
      const goal = every(`(=> ${ranges} ${this.bool(r, s, each)})`);
      if (!m.contract) this.prove("precondition", `${fn.name} is passed as a function, so it must accept every input: ${r.getText()}`, at, goal, st);
    }
    const promises = fn.ensures.map((c) => {
      const r = c.parameters[0], own = new Map(env);
      if (r) own.set(this.checker.getSymbolAtLocation(r.name)!, result);
      return this.bool(c.body as ts.Expression, { ...s, env: own }, each);
    });
    const pre = m.contract ? fn.requires.map((r) => this.bool(r, s, each)) : [];
    st.facts.push(every(`(=> ${and([ranges, ...pre])} ${and([...this.known(result), ...promises])})`, calls));
    if (sort.params.some((p) => p.k === "int")) st.facts.push(...this.safeItems(st.env.values(), st));
    st.summarized = true;
    return { ...sort, ts };
  }

  /** The contract of a function is only known to hold for safe integers, so say that array items are. */
  private safeItems(vals: Iterable<Val>, st: State): string[] {
    const arrays = new Map([...vals].flatMap((x) => { const v = this.view(x, st.heap); return v.k === "array" && v.elem.k === "int" ? [[v.cols[0]!, v.len] as const] : []; }));
    return [...arrays].map(([items, len]) => {
      const i = this.g.fresh("i"), item = `(select ${items} ${i})`;
      return `(forall ((${i} Int)) ${when(`(=> (and (<= 0 ${i}) (< ${i} ${len})) ${inRange(item)})`, [item])})`;
    });
  }
  /** A function with a contract of its own was made here, and takes integers. Arrays may come later, so each goal is told about them. */
  private madeForInts = false;

  /** Call a function that was given as a parameter. */
  private apply(f: Extract<Val, { k: "fn" }>, e: ts.CallExpression, st: State, m: Mode, name?: ts.Symbol): Val {
    if (e.arguments.length !== f.params.length) throw new Unsupported(e, "wrong number of arguments");
    const mark = this.g.nextId, given = f.params.map((s, i) => this.evalAs(e.arguments[i]!, s, st, m));
    if (!m.contract && f.ret.k === "fn") given.forEach((_, i) => this.lent(e.arguments[i]!, given[i]!, mark, st));
    if (!m.contract && holdsAggregate(f.ret) && given.some((v) => [...this.refsIn(v, st.heap)].some((id) => id < mark))) throw new Unsupported(e, "the result might be one of the arguments, which can change; pass a copy, such as { ...item } or items.slice()");
    const vals = given.map((v) => this.snapshot(v, st.heap, e)), args = vals.flatMap((v, i) => this.flat(v, f.params[i]!, e));
    const v = assemble(f.ret, f.ts.map((t) => resultOf(t, args)));
    if (!m.quant && !m.specBody) st.facts.push(...this.known(v).map((x) => `(=> ${and(vals.flatMap((a) => this.known(a)))} ${x})`));
    if (!m.contract && name && this.fn.counted.has(name)) {
      let p: ts.Node = e.parent;
      while (!ts.isFunctionLike(p)) p = p.parent;
      if (p !== this.fn.node) throw new Unsupported(e, `calls(${name.name}) cannot count calls made inside another function; use a loop`);
      // What is assigned to is worked out more than once here, but only once when it runs.
      for (let n: ts.Node = e; n !== p; n = n.parent) {
        const up = n.parent, target = ts.isBinaryExpression(up) ? up.left === n && up.operatorToken.kind >= K.FirstAssignment && up.operatorToken.kind <= K.LastAssignment
          : ts.isDeleteExpression(up) || ((ts.isPrefixUnaryExpression(up) || ts.isPostfixUnaryExpression(up)) && (up.operator === K.PlusPlusToken || up.operator === K.MinusMinusToken));
        if (target) throw new Unsupported(e, `calls(${name.name}) cannot count a call inside what is assigned to; put its result in a const first`);
      }
      const c = counterOf(name);
      st.env.set(c, { k: "int", t: `(+ ${(st.env.get(c) as { t: string }).t} 1)` });
    }
    return v;
  }
  /**
   * An argument of something that returns a function, which may go on using it. So nothing here may change it later: not
   * an array or object, and not a variable that a function written here reads.
   */
  private lent(at: ts.Expression, v: Val, mark: number, st: State): void {
    const no = (n: ts.Node, what: string): never => { throw new Unsupported(n, `${what}, and the function that is made here may use it after that; pass a copy or a constant`); };
    if ([...this.refsIn(v, st.heap)].some((id) => id < mark)) no(at, "this can still change");
    if (this.shares && !simple(this.sortOfVal(v, st.heap))) no(at, "other code could change this during an await");
    const changed = this.assigned(this.fn.node);
    const visit = (n: ts.Node, inside: boolean): void => {
      const s = ts.isIdentifier(n) ? resolveSymbol(this.checker, n) : n.kind === K.ThisKeyword ? THIS : undefined, x = s && st.env.get(s);
      if (inside && s && x && (changed.has(s) || this.refsIn(x, st.heap).size || (this.shares && !simple(this.sortOfVal(x, st.heap)) && x.k !== "fn"))) no(n, `'${n.getText()}' can still change`);
      ts.forEachChild(n, (c) => visit(c, inside || ts.isFunctionLike(n)));
    };
    visit(at, false);
  }

  /** Call a returned function that keeps something between calls, or that has conditions. */
  private resume(id: number, e: ts.CallExpression, st: State, m: Mode, alone: boolean): Val {
    const { inner, env: outer, types } = (st.heap.get(id) as RecordVal).closure!, kept = this.g.kept(inner), name = e.expression.getText();
    if (m.contract) throw new Unsupported(e, `contracts cannot call '${name}', because it keeps something between calls or has conditions`);
    if (inner.error) throw new Unsupported(e, `'${name}' is not usable: ${inner.error.message}`);
    const moves = kept.vars.some((v) => v.changes);
    if (moves && !alone) throw new Unsupported(e, `'${name}' changes what it keeps, so call it in a statement of its own, as in const x = ${name}(…)`);
    if (this.fn.total && !inner.total) throw new Unsupported(e, `a total() function cannot call '${name}', which is not total()`);
    if (this.g.sameGroup(this.fn, inner)) throw new Unsupported(e, `'${name}' can call back into this function, so nothing shows that this ends`);
    if (e.arguments.length !== inner.params.length) throw new Unsupported(e, "wrong number of arguments");
    const mark = this.g.nextId, real = (s: Sort): Sort => (types ? fill(s, types) : s), own = (s: Sort): Sort => (types ? seal(s, types) : s);
    const args = inner.params.map((p, i) => this.evalAs(e.arguments[i]!, real(p.sort), st, m));
    // It may keep what it is given.
    args.forEach((a, i) => this.lent(e.arguments[i]!, a, mark, st));
    this.out.deps.add(inner);
    this.flow.calls.push({ to: inner, given: inner.params.flatMap((p, i) => this.loose(args[i]!, real(p.sort), st.heap)) });
    const now = st.heap.get(id) as RecordVal, held = (v: RecordVal): [ts.Symbol, Val][] => kept.vars.map((x, i) => [x.symbol, v.fields[slotName(x.symbol, i)]!]);
    const heap: Heap = new Map(st.heap), seen = args.map((a, i) => this.sealed(this.snapshot(a, st.heap, e), own(inner.params[i]!.sort), st.heap, heap, e.arguments[i]!));
    const base = new Map([...outer, ...inner.params.map((p, i) => [p.symbol, seen[i]!] as const)]), before = new Map([...base, ...held(now)]);
    const cs: State = { ...st, env: before, index: undefined, old: undefined, before: undefined, clause: true };
    // Only its own calls change what it keeps, and each of them keeps these true.
    for (const c of inner.facts) st.facts.push(this.bool(c, cs, CONTRACT));
    for (const r of inner.requires) this.prove("precondition", `${name} requires ${r.getText()}`, e, this.bool(r, cs, CONTRACT), st);
    const fields = { ...now.fields };
    kept.vars.forEach((x, i) => {
      if (!x.changes) return;
      fields[slotName(x.symbol, i)] = this.unknownNow(x.symbol, own(x.sort), st);
      this.touch(id, slotName(x.symbol, i));
    });
    const next: RecordVal = { ...now, fields };
    st.heap.set(id, next);
    let result = this.freshVal(real(inner.ret), name.replace(/\W.*/s, ""), st);
    if (inner.fresh) result = this.identifyAll(result, st);
    const after: Heap = new Map(st.heap), r = types ? this.sealed(result, own(inner.ret), st.heap, after, e) : result;
    this.assumeEnsures(inner, new Map([...base, ...held(next)]), r, { ...st, heap: after }, new Map(heap), before);
    st.summarized = true;
    return result;
  }
  /** What a caller gets from a function that returns another one with its own contract. `env` has the parameters, as a contract sees them. */
  private received(callee: Fn, env: Map<ts.Symbol, Val>, types: Map<number, Sort> | undefined, result: Val, seen: Val, st: State): Val {
    const inner = callee.gives!, kept = this.g.kept(inner);
    this.out.deps.add(inner);
    this.flow.calls.push({ to: inner, given: inner.params.flatMap((p) => partsOf(types ? fill(p.sort, types) : p.sort)) });
    if (kept.pure) { st.facts.push(this.promised(inner, env, seen as Extract<Val, { k: "fn" }>, st)); for (let f: Fn | undefined = inner; f; f = f.gives) this.madeForInts ||= f.params.some((p) => p.sort.k === "int"); return result; }
    const fields = Object.fromEntries(kept.vars.map((x, i) => [slotName(x.symbol, i), env.get(x.symbol)!]));
    const given = new Map(callee.params.map((p) => [p.symbol, env.get(p.symbol)!]));
    return this.identify({ k: "record", name: showSort(types ? fill(callee.ret, types) : callee.ret), cls: -1 - inner.id, fields, closure: { inner, env: given, types } }, st);
  }

  /** Like a loop: only the invariants say what the running value is. */
  private reduce(e: ts.CallExpression, xs: ArrayVal, st: State): Val {
    if (e.arguments.length !== 2) throw new Unsupported(e, "reduce needs a function and a starting value here");
    const f = this.callback(e.arguments[0], 3, e);
    const start = this.view(this.eval(e.arguments[1]!, st, CODE), st.heap);
    if (!isScalar(start)) throw new Unsupported(e.arguments[1]!, "reduce can build an int, number, boolean or string");
    const sort: Sort = { k: start.k };
    const [total, item, position] = f.params;
    const holds = (c: ts.Expression, s: State, v: Val, i: string): string => {
      const env = new Map(s.env);
      if (total) env.set(total, v);
      if (position) env.set(position, { k: "int", t: i });
      return this.bool(c, { ...s, env, index: i }, CONTRACT);
    };
    for (const c of f.invariants) this.prove("invariant", `holds on entry: ${c.getText()}`, c, holds(c, st, start, "0"), st);
    const s = fork(st);
    s.summarized = true;
    const now = this.freshVal(sort, total?.name ?? "total", s), i = (this.freshVal({ k: "int" }, "index", s) as { t: string }).t, x = itemAt(xs, i);
    s.facts.push(`(<= 0 ${i})`, `(< ${i} ${xs.len})`, ...this.known(x));
    for (const c of f.invariants) s.facts.push(holds(c, s, now, i));
    if (total) s.env.set(total, now);
    if (item) s.env.set(item, x);
    if (position) s.env.set(position, { k: "int", t: i });
    const next = this.coerce(this.eval(f.body, s, CODE), sort, f.body, s, CODE);
    if (item) s.env.delete(item);
    for (const c of f.invariants) this.prove("invariant", `kept by each iteration: ${c.getText()}`, c, holds(c, s, next, `(+ ${i} 1)`), s);
    const result = this.freshVal(sort, "reduced", st) as { t: string };
    st.facts.push(`(=> (= ${xs.len} 0) (= ${result.t} ${start.t}))`);
    for (const c of f.invariants) st.facts.push(holds(c, st, result as Val, xs.len));
    st.summarized = true;
    return result as Val;
  }

  under<T>(cond: string, st: State, f: (s: State) => T): T {
    const s = fork(st);
    s.facts.push(cond);
    const n = s.facts.length;
    const r = f(s);
    for (const x of s.facts.slice(n)) st.facts.push(`(=> ${cond} ${x})`);
    for (const [id, x] of s.heap) if (!st.heap.has(id)) st.heap.set(id, x);
    if (this.fn.counted.size) for (const [name, x] of s.env) {
      const was = isCounter(name) ? st.env.get(name) as { t: string } : undefined, now = (x as { t: string }).t;
      if (was && was.t !== now) st.env.set(name, { k: "int", t: `(ite ${cond} ${now} ${was.t})` });
    }
    st.summarized ||= s.summarized;
    return r;
  }

  /** Bring two numbers to one sort, turning a literal into a double if the other side is one. */
  private unify(a: Val, b: Val, at: ts.Node, st: State, m: Mode): [Val, Val] {
    if (a.k === "number" && b.k === "int") return [a, this.coerce(b, { k: "number" }, at, st, m)];
    if (a.k === "int" && b.k === "number") return [this.coerce(a, { k: "number" }, at, st, m), b];
    return [a, b];
  }

  /** `lined` when both were made for one type, so that alternatives in the same place belong together even if their literals differ. */
  ite(c: string, a0: Val, b0: Val, at: ts.Node, st: State, m: Mode, lined = false): Val {
    if (a0.k === "absent") return b0;
    if (b0.k === "absent") return a0;
    if (a0.k === "ref" && b0.k === "ref" && a0.id === b0.id) return a0;
    let a = a0 as Val, b = b0 as Val;
    if (m.contract) { a = this.view(a, st.heap); b = this.view(b, st.heap); }
    if (a.k === "ref" || b.k === "ref") {
      const x = this.view(a, st.heap), y = this.view(b, st.heap);
      if (x.k === y.k) throw new Unsupported(at, "choosing between two changeable arrays or objects is not supported; use if statements or copy one first");
    }
    [a, b] = this.unify(a, b, at, st, m);
    if (isScalar(a) && isScalar(b) && a.k === b.k) {
      const lits = (v: typeof a): Lit[] | undefined => (v.k !== "string" && v.k !== "bool" ? v.of : v.lit !== undefined ? [v.lit] : v.of);
      const x = lits(a), y = lits(b);
      return { k: a.k, t: `(ite ${c} ${a.t} ${b.t})`, of: x && y ? [...new Set([...x, ...y])] : undefined };
    }
    // A contract does not hold on to literal types, so there two of these can differ in them.
    const near = (x: Sort, y: Sort): boolean => sameSort(x, y) || (m.contract && sameSort(widen(x), widen(y)));
    const both = <S extends Sort>(x: S, y: Sort): S => (sameSort(x, y) ? x : widen(x) as S);
    if (a.k === "array" && b.k === "array" && near(a.elem, b.elem)) return { ...a, exact: a.exact && b.exact, elem: both(a.elem, b.elem), cols: a.cols.map((x, i) => `(ite ${c} ${x} ${(b as ArrayVal).cols[i]})`), len: `(ite ${c} ${a.len} ${b.len})` };
    if (a.k === "map" && b.k === "map" && near(this.sortOfVal(a, st.heap), this.sortOfVal(b, st.heap))) return { ...a, ...both(this.sortOfVal(a, st.heap) as MapSort, this.sortOfVal(b, st.heap)), has: `(ite ${c} ${a.has} ${b.has})`, cols: a.cols.map((x, i) => `(ite ${c} ${x} ${(b as MapVal).cols[i]})`), size: `(ite ${c} ${a.size} ${b.size})` };
    if (a.k === "record" && b.k === "record" && a.cls === b.cls) {
      const x = a, y = b, fields = Object.keys(x.fields);
      if (fields.length === Object.keys(y.fields).length && fields.every((f) => Object.hasOwn(y.fields, f))) {
        return { k: "record", name: x.name, cls: x.cls, literal: x.literal && y.literal, exact: x.exact && y.exact, fields: Object.fromEntries(fields.map((f) => [f, this.ite(c, x.fields[f]!, y.fields[f]!, at, st, m, lined)])) };
      }
    }
    if (a.k === "fn" && b.k === "fn") {
      if (!sameSort(this.sortOfVal(a, st.heap), this.sortOfVal(b, st.heap))) throw new Unsupported(at, "these two functions have different types");
      const y = b.ts;
      return { ...a, ts: a.ts.map((t, i) => (t === y[i] ? t : `(ite ${c} ${t} ${y[i]})`)) };
    }
    if (a.k === "opaque" && b.k === "opaque" && a.id === b.id) { const y = b.parts; return { ...a, parts: a.parts.map((x, i) => `(ite ${c} ${x} ${y[i]})`) }; }
    if (a.k === b.k && !isScalar(a) && a.k !== "opaque" && a.k !== "record" && a.k !== "union" && a.k !== "array" && a.k !== "map") return a;
    // An alternative is never a union itself: what asks which kind of value this is would get it wrong.
    const merge = (x: Extract<Val, { k: "union" }>, y: Extract<Val, { k: "union" }>, line = lined): Val[] => x.alts.map((p, i) => {
      const r = this.ite(c, p, y.alts[i]!, at, st, m, line);
      if (r.k === "union") throw new Unsupported(at, "these two results cannot be combined");
      return r;
    });
    if (a.k === "union" && b.k === "union") {
      const x = this.sortOfVal(a, st.heap), y = this.sortOfVal(b, st.heap);
      if (sameSort(x, y) || (lined && (sameSort(loosen(x), loosen(y)) || near(x, y)))) return { k: "union", name: a.name, tag: `(ite ${c} ${a.tag} ${b.tag})`, alts: merge(a, b) };
    }
    if (a.k === "void" || b.k === "void") return a;
    // A whole number written out next to something that may be a number is one too.
    const written = (v: Val, other: Val): Val => (v.k === "int" && v.lit !== undefined && other.k === "union" && this.sortOfVal(other, st.heap).k === "union" && (this.sortOfVal(other, st.heap) as Extract<Sort, { k: "union" }>).alts.some((x) => x.k === "number") ? this.coerce(v, { k: "number" }, at, st, m) : v);
    const [one, two] = [written(a, b), written(b, a)];
    const to = unionOf([this.sortOfVal(one, st.heap), this.sortOfVal(two, st.heap)]);
    if (to.k !== "union") throw new Unsupported(at, "these two results cannot be combined");
    const kinds = to.alts.map((x) => x.k);
    if (kinds.includes("int") && kinds.includes("number")) throw new Unsupported(at, "expected number, found int (int and number are modelled differently and are not mixed; use one of them throughout)");
    const wide = (v: Val): Extract<Val, { k: "union" }> => this.coerce(v, to, at, st, { ...m, contract: true }) as Extract<Val, { k: "union" }>;
    const x = wide(one), y = wide(two);
    return { k: "union", name: to.name, tag: `(ite ${c} ${x.tag} ${y.tag})`, alts: merge(x, y, true) };
  }

  isGlobal(e: ts.Expression, name: string): boolean {
    if (!ts.isIdentifier(e) || e.text !== name) return false;
    const decls = resolveSymbol(this.checker, e)?.declarations ?? [];
    return decls.length > 0 && decls.every((d) => this.g.p.program.isSourceFileDefaultLibrary(d.getSourceFile()));
  }

  // ---- expressions ----

  /** Evaluate with the wanted type known, which an empty array or a nested literal needs. */
  evalAs(e0: ts.Expression, sort: Sort, st: State, m: Mode): Val {
    const e = strip(e0);
    if (ts.isArrayLiteralExpression(e)) {
      const s = sort.k === "union" ? sort.alts.find((a) => a.k === "array") : sort;
      if (s?.k === "array") return this.coerce(this.arrayLiteral(e, st, m, s.elem), sort, e0, st, m);
    }
    if (ts.isObjectLiteralExpression(e)) {
      const s = sort.k === "union" ? sort.alts.find((a) => a.k === "map" && a.dict) : sort;
      if (s?.k === "map" && s.dict) return this.coerce(this.dictionary(e, s, st, m), sort, e0, st, m);
    }
    if (ts.isObjectLiteralExpression(e)) return this.coerce(this.object(e, st, m, sort), sort, e0, st, m);
    if (ts.isNewExpression(e) && this.isCollection(e)) return this.coerce(this.collection(e, st, m, sort), sort, e0, st, m);
    if (sort.k === "array" && ts.isCallExpression(e)) this.wanted = sort.elem;
    if (ts.isCallExpression(e)) this.asked = sort;
    if (sort.k === "fn") {
      if (ts.isArrowFunction(e)) return this.lambda(e, sort, st, m);
      const named = ts.isIdentifier(e) && resolveSymbol(this.checker, e), fn = named && !st.env.has(named) && this.g.p.fns.get(named);
      if (fn) return this.named(fn, sort, e, st, m);
    }
    return this.coerce(this.eval(e0, st, m), sort, e0, st, m);
  }

  eval(e0: ts.Expression, st: State, m: Mode): Val {
    let e = e0;
    while (ts.isParenthesizedExpression(e)) e = e.expression;
    if (ts.isNonNullExpression(e)) {
      const v = this.eval(e.expression, st, m);
      if (isNullish(v)) throw new Unsupported(e, "this is always null or undefined");
      if (v.k !== "union") return v;
      const none = nullishAlts(v);
      return none.length ? this.pick(v, v.alts.flatMap((_, i) => (none.includes(i) ? [] : [i])), e, st, m) : v;
    }
    if (ts.isNumericLiteral(e)) {
      const mut = this.g.mutation;
      const n = mut?.node === e ? mut.literal! : Number(e.text);
      return Number.isSafeInteger(n) ? { k: "int", t: smtInt(n), lit: n } : { k: "number", t: smtDouble(n) };
    }
    if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return { k: "string", t: smtString(e.text), lit: e.text };
    if (ts.isTemplateExpression(e)) {
      const parts = [smtString(e.head.text), ...e.templateSpans.flatMap((s) => {
        return [(this.asText(this.typed(this.eval(s.expression, st, m), s.expression, st, m), s, st, m) as { t: string }).t, smtString(s.literal.text)];
      })];
      return { k: "string", t: `(str.++ ${parts.join(" ")})` };
    }
    if (e.kind === K.TrueKeyword) return { k: "bool", t: "true", lit: true };
    if (e.kind === K.FalseKeyword) return { k: "bool", t: "false", lit: false };
    if (e.kind === K.NullKeyword) return { k: "null" };
    if (e.kind === K.ThisKeyword) {
      const v = st.env.get(THIS);
      if (!v) throw new Unsupported(e, "'this' is only supported in class methods");
      return v;
    }
    if (ts.isIdentifier(e)) return this.identifier(e, st, m);
    if (ts.isTypeOfExpression(e)) return this.typeOf(this.eval(e.expression, st, m), e, st, m);
    if (ts.isPrefixUnaryExpression(e)) {
      if (e.operator === K.ExclamationToken) return { k: "bool", t: `(not ${this.bool(e.operand, st, m)})` };
      if (e.operator === K.MinusToken) {
        const v = this.as(this.eval(e.operand, st, m), (x) => x.k === "int" || x.k === "number", e.operand, st, m);
        if (v.k === "int") return v.lit !== undefined ? { k: "int", t: smtInt(-v.lit), lit: -v.lit } : { k: "int", t: `(- ${v.t})` };
        if (v.k === "number") return { k: "number", t: `(fp.neg ${v.t})` };
      }
      if (e.operator === K.TildeToken) {
        const v = this.as(this.eval(e.operand, st, m), (x) => x.k === "int", e.operand, st, m);
        if (v.k === "int") return { k: "int", t: `(- (- (js_int32 ${v.t})) 1)` };
      }
      throw new Unsupported(e, `'${e.getText()}' is not supported here`);
    }
    if (ts.isConditionalExpression(e)) {
      const c = this.bool(e.condition, st, m);
      const { whenTrue, whenFalse } = e;
      const a = this.under(c, st, (s) => this.eval(whenTrue, s, m));
      const b = this.under(`(not ${c})`, st, (s) => this.eval(whenFalse, s, m));
      return this.ite(c, a, b, e, st, m);
    }
    if (ts.isBinaryExpression(e)) return this.binary(e, st, m);
    if (ts.isOptionalChain(e)) return this.chain(e, st, m, (v) => v);
    if (ts.isPropertyAccessExpression(e)) return this.property(e, st, m);
    if (ts.isElementAccessExpression(e)) return this.element(this.eval(e.expression, st, m), e, st, m);
    if (ts.isObjectLiteralExpression(e)) return this.object(e, st, m);
    if (ts.isArrayLiteralExpression(e)) return this.arrayLiteral(e, st, m);
    if (ts.isCallExpression(e)) return this.call(e, st, m);
    if (ts.isAwaitExpression(e)) {
      // Nothing here can go stale: parameters are simple values, and what was made here has not been given to anyone.
      const c = strip(e.expression), f = ts.isCallExpression(c) ? this.callee(c) : undefined;
      if (m.contract || !f?.async) throw new Unsupported(e, "await works on a direct call of an async function that has a contract");
      if (this.shares) {
        // `this.n + await f()` reads this.n before the wait, which is not the order things are worked out in here.
        let p: ts.Node = e.parent;
        while (ts.isParenthesizedExpression(p) || ts.isNonNullExpression(p)) p = p.parent;
        const plain = ts.isExpressionStatement(p) || ts.isReturnStatement(p) || ts.isVariableDeclaration(p) || (ts.isBinaryExpression(p) && p.operatorToken.kind === K.EqualsToken && ts.isIdentifier(strip(p.left)) && ts.isExpressionStatement(p.parent));
        if (!plain) throw new Unsupported(e, "this function shares an array or object with other code, so give the awaited value a name of its own first, as in const x = await …");
      }
      if (this.effectful === e) this.effectful = c;
      this.awaited = c;
      return this.call(c as ts.CallExpression, st, m);
    }
    if (ts.isNewExpression(e)) return this.isCollection(e) ? this.collection(e, st, m) : this.create(e, st, m);
    throw new Unsupported(e, `${K[e.kind]} is not in the verified subset`);
  }

  /**
   * `a?.b.c` is undefined as soon as `a` is null or undefined, and nothing after it runs.
   * `rest` is what the chain does with the value of `e`.
   */
  private chain(e: ts.Expression, st: State, m: Mode, rest: (v: Val, st: State) => Val): Val {
    if (!ts.isOptionalChain(e)) return rest(this.eval(e, st, m), st);
    if (ts.isNonNullExpression(e)) return this.chain(e.expression, st, m, rest);
    if (!ts.isPropertyAccessExpression(e) && !ts.isElementAccessExpression(e)) throw new Unsupported(e, "calls in optional chains are not supported");
    const access = (o: Val, s: State): Val => rest(ts.isPropertyAccessExpression(e) ? this.field(o, e.name.text, e, e.expression, s, m) : this.element(o, e, s, m), s);
    return this.chain(e.expression, st, m, (o, s) => {
      if (!e.questionDotToken) return access(o, s);
      if (isNullish(o)) return { k: "undefined" };
      const none = o.k === "union" ? nullishAlts(o) : [];
      if (o.k !== "union" || none.length === 0) return access(o, s);
      const c = anyOf(none.map((i) => `(= ${o.tag} ${i})`));
      const v = this.under(`(not ${c})`, s, (s2) => access(this.pick(o, o.alts.flatMap((_, i) => (none.includes(i) ? [] : [i])), e.expression, s2, m), s2));
      return this.ite(c, { k: "undefined" }, v, e, s, m);
    });
  }

  private element(o: Val, e: ts.ElementAccessExpression, st: State, m: Mode): Val {
    if (this.inner(o, st)) {
      if (!this.listed0(e.expression)) return this.part(this.opened(o, false, e.expression, st, m)!, this.str(e.argumentExpression, st, m), e, st, m);
      o = this.asList(o, e.expression, st, m);
    }
    const a = this.as(o, (x) => x.k === "array" || (x.k === "map" && !!x.dict), e.expression, st, m);
    if (a.k === "map") return this.lookup(a, this.str(e.argumentExpression, st, m), e, st, m);
    if (a.k !== "array") throw new Unsupported(e, "only arrays and dictionaries can be indexed");
    return this.item(a, this.int(e.argumentExpression, st, m), e, st, m);
  }

  private item(a: ArrayVal, i: string, at: ts.Node, st: State, m: Mode): Val {
    if (!m.contract) this.prove("bounds", `index in range: ${at.getText()}`, at, `(and (<= 0 ${i}) (< ${i} ${a.len}))`, st);
    const v = itemAt(a, i);
    if (!m.quant && !m.specBody) st.facts.push(...this.known(v).map((x) => `(=> (and (<= 0 ${i}) (< ${i} ${a.len})) ${x})`));
    return v;
  }

  private typeOf(v0: Val, at: ts.Node, st: State, m: Mode): Val {
    const v = this.view(v0, st.heap);
    const name = (x: Val): string => {
      const y = x.k === "absent" ? this.shell(x.sort) : this.view(x, st.heap);
      if (y.k === "opaque" && y.id !== OTHER) throw new Unsupported(at, `the kind of a value of type ${y.name} is not known here`);
      if (isClosure(y)) return "function";
      if (y.k === "void") throw new Unsupported(at, "what a void function gives is not known, so it has no typeof here");
      return y.k === "int" || y.k === "number" ? "number" : y.k === "bool" ? "boolean" : y.k === "string" || y.k === "undefined" ? y.k : y.k === "fn" ? "function" : "object";
    };
    const str = (s: string): Val => ({ k: "string", t: smtString(s), lit: s });
    const kind = (x: Val): Val => {
      const y = x.k === "absent" ? this.shell(x.sort) : x;
      if (y.k !== "opaque" || y.id !== OTHER) return str(name(x));
      if (m.specBody) throw new Unsupported(at, "typeof an unknown value is not supported inside a spec function");
      const t = this.kindOf(y.parts[0] ?? "ts_any");
      return { k: "string", t };
    };
    if (v.k !== "union") return kind(v);
    return v.alts.slice(0, -1).reduceRight<Val>((rest, a, i) => this.ite(`(= ${v.tag} ${i})`, kind(a), rest, at, st, m), kind(v.alts.at(-1)!));
  }

  /** `typeof x === "string"`, as a question about which kind of value it is and not about a text. */
  private typeIs(v0: Val, kind: string, at: ts.Node, st: State, m: Mode): string {
    const v = this.view(v0, st.heap), test = (x: Val): string => {
      const y = x.k === "absent" ? this.shell(x.sort) : x;
      if (y.k === "opaque" && y.id === OTHER && !m.specBody) return this.kindIs(y.parts[0] ?? "ts_any", kind);
      return String((this.typeOf(x, at, st, m) as { lit?: Lit }).lit === kind);
    };
    if (v.k !== "union") return test(v);
    return anyOf(v.alts.flatMap((a, i) => { const is = test(a), here = `(= ${v.tag} ${i})`; return is === "false" ? [] : is === "true" ? [here] : [`(and ${here} ${is})`]; }));
  }

  private isArray(v0: Val, at: ts.Node, st: State, m: Mode): Val {
    const v = this.view(v0, st.heap), test = (x: Val): string => {
      const y = x.k === "absent" ? this.shell(x.sort) : this.view(x, st.heap);
      if (y.k !== "opaque") return String(y.k === "array");
      if (y.id !== OTHER || m.specBody) throw new Unsupported(at, "Array.isArray is not supported here");
      const sort = "(Array TsAny Bool)", arrays = this.g.bagName(sort);
      this.out.decls.set(arrays, sort);
      this.positions.add(arrays);
      if (!m.quant && y.parts[0]) st.facts.push(`(=> (select ${arrays} ${y.parts[0]}) ${this.kindIs(y.parts[0], "object")})`);
      return `(select ${arrays} ${y.parts[0] ?? "ts_any"})`;
    };
    return { k: "bool", t: v.k === "union" ? v.alts.slice(0, -1).reduceRight((rest, a, i) => `(ite (= ${v.tag} ${i}) ${test(a)} ${rest})`, test(v.alts.at(-1)!)) : test(v) };
  }

  property(e: ts.PropertyAccessExpression, st: State, m: Mode): Val {
    const name = e.name.text;
    if (this.isGlobal(e.expression, "Number") && (name === "MAX_SAFE_INTEGER" || name === "MIN_SAFE_INTEGER")) {
      return name[1] === "A" ? { k: "int", t: MAX_SAFE, lit: Number(MAX_SAFE) } : { k: "int", t: `(- ${MAX_SAFE})`, lit: -Number(MAX_SAFE) };
    }
    const getter = this.g.p.fns.get(resolveSymbol(this.checker, e.name)!);
    if (getter && ts.isGetAccessorDeclaration(getter.node)) {
      if (getter.error) throw new Unsupported(e, `'${getter.name}' is not usable: ${getter.error.message}`);
      if (getter.modifies.length) throw new Unsupported(e, `'${getter.name}' changes its object, which is not supported for a getter`);
      const own = getter.params[0]?.symbol === THIS, owner = ts.isIdentifier(e.expression) ? resolveSymbol(this.checker, e.expression) : undefined;
      if (!own && !(owner && owner.flags & ts.SymbolFlags.Class)) throw new Unsupported(e, `read this through its class by name, as in Name.${name}`);
      return this.invoke(getter, own ? [e.expression] : [], own, e, st, m, false);
    }
    return this.field(this.eval(e.expression, st, m), name, e, e.expression, st, m);
  }

  private field(o0: Val, name: string, e: ts.Node, owner: ts.Node, st: State, m: Mode): Val {
    const has = (v: Val): boolean => (v.k === "record" ? Object.hasOwn(v.fields, name) : v.k === "map" ? v.dict || name === "size" : name === "length" && (v.k === "array" || v.k === "string"));
    const read = (v: Val): Val => {
      if (!has(v)) throw new Unsupported(e, `property '${name}' of ${showSort(v)} is not supported`);
      if (v.k === "record") return v.fields[name]!;
      if (v.k === "array") return { k: "int", t: v.len };
      if (v.k === "map" && v.dict) return this.lookup(v, smtString(name), e, st, m);
      if (v.k === "map") { this.sized = true; return { k: "int", t: v.size }; }
      const t = `(str.len ${(v as { t: string }).t})`;
      if (!m.quant && !m.specBody) st.facts.push(`(<= ${t} ${MAX_SAFE})`);
      return { k: "int", t };
    };
    if (this.inner(o0, st)) {
      const type = this.checker.getTypeAtLocation(owner);
      if (this.listed0(owner)) o0 = this.asList(o0, owner, st, m);
      else if (!(type.flags & ts.TypeFlags.StringLike)) return this.part(this.opened(o0, false, owner, st, m)!, smtString(name), e, st, m);
    }
    const o = this.view(o0, st.heap);
    if (o0.k === "ref" && o0.id === this.self && o.k === "record" && o.fields[name]?.k === "absent") throw new Unsupported(e, `'${name}' is read before it is set`);
    if (o.k !== "union") return read(o);
    // Read the field from whichever alternative holds; the ones without it must be impossible.
    const real = o.alts.map((a) => (a.k === "absent" ? this.anything(a.sort, st, m) : this.view(a, st.heap)));
    const kept = real.flatMap((a, i) => (has(a) ? [i] : []));
    if (kept.length === 0) throw new Unsupported(e, `property '${name}' of ${o.name} is not supported`);
    this.require(o, kept, owner, st, m);
    const parts = kept.map((i) => read(real[i]!));
    return this.onlyIf(o, kept, parts.slice(0, -1).reduceRight((rest, p, i) => this.ite(`(= ${o.tag} ${kept[i]})`, p, rest, e, st, m), parts.at(-1)!), e, st, m);
  }

  identifier(e: ts.Identifier, st: State, m: Mode): Val {
    const s = resolveSymbol(this.checker, e);
    const v = s && st.env.get(s);
    if (v && !m.contract && this.fn.counted.has(s)) throw new Unsupported(e, `calls(${e.text}) only counts calls written here, so '${e.text}' cannot be passed on or given another name`);
    if (v) return v;
    if (e.text === "undefined" && !s?.declarations?.length) return { k: "undefined" };
    if (this.isGlobal(e, "NaN")) return { k: "number", t: "(_ NaN 11 53)" };
    if (this.isGlobal(e, "Infinity")) return { k: "number", t: "(_ +oo 11 53)" };
    const d = s?.declarations?.[0];
    if (d && ts.isVariableDeclaration(d) && ts.isSourceFile(d.parent.parent.parent) && d.parent.flags & ts.NodeFlags.Const && d.initializer) {
      let lit = strip(d.initializer);
      if (ts.isPrefixUnaryExpression(lit)) lit = strip(lit.operand);
      if (ts.isNumericLiteral(lit) || ts.isStringLiteral(lit) || lit.kind === K.TrueKeyword || lit.kind === K.FalseKeyword) {
        const c = this.eval(d.initializer, st, m);
        return d.type ? this.coerce(c, sortOf(this.checker, d.type), d, st, m) : c;
      }
    }
    if (d && (ts.isVariableDeclaration(d) || ts.isParameter(d)) && d.pos >= this.fn.node.pos && d.end <= this.fn.node.end && !st.clause) throw new Unsupported(e, `'${e.text}' was put in a field above, so use it through that field from there on`);
    throw new Unsupported(e, `'${e.text}' is not a local variable or a module constant with a literal value`);
  }

  binary(e: ts.BinaryExpression, st: State, m: Mode): Val {
    const op = this.g.mutation?.node === e ? this.g.mutation.op! : e.operatorToken.kind;
    if (op === K.AmpersandAmpersandToken || op === K.BarBarToken) {
      const isAnd = op === K.AmpersandAmpersandToken;
      const a = this.bool(e.left, st, m);
      const b = this.under(isAnd ? a : `(not ${a})`, st, (s) => this.bool(e.right, s, m));
      return { k: "bool", t: `(${isAnd ? "and" : "or"} ${a} ${b})` };
    }
    if (op === K.QuestionQuestionToken) {
      const a = this.eval(e.left, st, m);
      if (isNullish(a)) return this.eval(e.right, st, m);
      const none = a.k === "union" ? nullishAlts(a) : [];
      if (a.k !== "union" || none.length === 0) return a;
      const c = anyOf(none.map((i) => `(= ${a.tag} ${i})`));
      // `?? []` and `?? new Map()` take the type of what is on the left.
      const rest = a.alts.filter((_, i) => !none.includes(i)), want = rest.length === 1 && holdsAggregate(this.sortOfVal(rest[0]!, st.heap)) ? this.sortOfVal(rest[0]!, st.heap) : undefined;
      const mark = this.g.nextId;
      let b = this.under(c, st, (s) => (want ? this.evalAs(e.right, want, s, m) : this.eval(e.right, s, m)));
      // Nothing else can reach an array or object written here. The result may be either side, so it cannot be changed.
      if (want && b.k === "ref" && b.id >= mark && this.refsIn(b, st.heap).size === 1 && this.refsIn(a, st.heap).size === 0) b = this.view(b, st.heap);
      const kept = this.under(`(not ${c})`, st, (s) => this.pick(a, a.alts.flatMap((_, i) => (none.includes(i) ? [] : [i])), e.left, s, m));
      return this.ite(c, b, kept, e, st, m);
    }
    if (op === K.InstanceOfKeyword) return this.instance(e, st, m);
    if (op === K.InKeyword) {
      const right = this.eval(e.right, st, m);
      if (this.inner(right, st)) return { k: "bool", t: this.present(this.opened(right, false, e.right, st, m)!, this.str(e.left, st, m)) };
      const o = this.as(right, (x) => x.k === "map" && !!x.dict, e.right, st, m);
      if (o.k !== "map" || !o.dict) throw new Unsupported(e, "'in' works on dictionaries, such as Record<string, int>");
      const k = this.str(e.left, st, m);
      this.ownName(o, k, e, st, m);
      return { k: "bool", t: `(select ${o.has} ${k})` };
    }
    if (op === K.EqualsToken || COMPOUND.has(op)) throw new Unsupported(e, "assignment is only supported as a statement");
    if (op === K.EqualsEqualsEqualsToken || op === K.ExclamationEqualsEqualsToken) {
      const [x, y] = [strip(e.left), strip(e.right)], [asked, kind] = ts.isTypeOfExpression(x) ? [x, y] : [y, x];
      if (ts.isTypeOfExpression(asked) && ts.isStringLiteralLike(kind)) {
        const is = this.typeIs(this.eval(asked.expression, st, m), kind.text, asked, st, m);
        return { k: "bool", t: op === K.EqualsEqualsEqualsToken ? is : `(not ${is})` };
      }
    }
    const same = op === K.EqualsEqualsEqualsToken || op === K.ExclamationEqualsEqualsToken, side = (x: ts.Expression): Val => { const v = this.eval(x, st, m); return same ? v : this.typed(v, x, st, m); };
    const [left, right] = [side(e.left), side(e.right)];
    return this.arith(op, right.k === "number" ? this.lengthAsNumber(e.left, left) : left, left.k === "number" ? this.lengthAsNumber(e.right, right) : right, e, st, m);
  }

  /** `===`. Different types are never equal; arrays and objects would compare identity. */
  private equal(a0: Val, b0: Val, at: ts.Node, st: State, m: Mode): string {
    const alts = (v0: Val): [cond: string | undefined, v: Val][] => {
      const v = this.view(v0, st.heap);
      return v.k === "union" ? v.alts.flatMap((x, i) => (x.k === "absent" ? [] : [[`(= ${v.tag} ${i})`, this.view(x, st.heap)] as [string, Val]])) : [[undefined, v]];
    };
    const cases: string[] = [], loose = this.inner(a0, st) !== undefined || this.inner(b0, st) !== undefined;
    for (const [ca, x] of alts(a0)) for (const [cb, y] of alts(b0)) {
      const conds = [ca, cb].filter((c): c is string => c !== undefined);
      if (isScalar(x) && isScalar(y)) {
        // Every whole number in the safe range is a double exactly, so the two are equal when the double is safe and
        // stands for that number. Outside the range, which only a contract can reach, the number is rounded first.
        const [n, d] = x.k === "int" ? [x, y] : [y, x];
        if (loose && n.k === "int" && n.lit === undefined && d.k === "number") {
          const w = this.wholeOf(d.t);
          if (!m.quant && !m.specBody) st.facts.push(w.link);
          conds.push(`(ite ${inRange(n.t)} (and ${w.safe} (= ${w.n} ${n.t})) (fp.eq ((_ to_fp 11 53) RNE (to_real ${n.t})) ${d.t}))`);
          cases.push(`(and ${conds.join(" ")})`);
          continue;
        }
        const [p, q] = this.unify(x, y, at, st, m) as [typeof x, typeof y];
        if (p.k !== q.k) continue;
        conds.push(`(${p.k === "number" ? "fp.eq" : "="} ${p.t} ${q.t})`);
      } else if (x.k === "opaque" || y.k === "opaque") {
        // A type argument never includes null or undefined, so those are always different.
        if (isNullish(x) || isNullish(y)) continue;
        // Something else than a simple value, so never equal to one.
        if ((x.k === "opaque" && x.id === OTHER && isScalar(y)) || (y.k === "opaque" && y.id === OTHER && isScalar(x))) continue;
        if (x.k !== "opaque" || y.k !== "opaque" || x.id !== y.id) throw new Unsupported(at, `${showSort(x)} and ${showSort(y)} may or may not be the same type, so they cannot be compared`);
        if (!m.contract) throw new Unsupported(at, `'===' on type ${x.name} means something different for objects and for NaN; take a function that compares, such as (a: ${x.name}, b: ${x.name}) => boolean`);
        conds.push(...x.parts.map((p, i) => `(= ${p} ${y.parts[i]})`));
      } else if (x.k !== y.k) continue;
      else if (x.k === "record" || x.k === "array" || x.k === "map" || x.k === "void" || x.k === "fn") {
        throw new Unsupported(at, `'===' on ${showSort(x)} compares identity, which is not modelled; to compare contents, use ${m.contract ? "equal(a, b)" : "isEqual(a, b) from tsproof/std"}`);
      }
      cases.push(conds.length === 0 ? "true" : conds.length === 1 ? conds[0]! : `(and ${conds.join(" ")})`);
    }
    return anyOf(cases);
  }

  arith(op: ts.SyntaxKind, a0: Val, b0: Val, at: ts.Node, st: State, m: Mode): Val {
    const text = ts.tokenToString(op) ?? "operator";
    if (op === K.EqualsEqualsEqualsToken || op === K.ExclamationEqualsEqualsToken) {
      const eq = this.equal(a0, b0, at, st, m);
      return { k: "bool", t: op === K.EqualsEqualsEqualsToken ? eq : `(not ${eq})` };
    }
    const kindOf = (v0: Val): string => { const v = this.view(v0, st.heap); return v.k === "union" ? "" : v.k; };
    const wantText = op === K.PlusToken && (kindOf(a0) === "string" || kindOf(b0) === "string");
    const ordered = (op === K.LessThanToken || op === K.LessThanEqualsToken || op === K.GreaterThanToken || op === K.GreaterThanEqualsToken) && kindOf(a0) === "string" && kindOf(b0) === "string";
    const usable = (v: Val): boolean => (wantText || ordered ? v.k === "string" : v.k === "int" || v.k === "number");
    let [a, b] = this.unify(this.as(a0, usable, at, st, m), this.as(b0, usable, at, st, m), at, st, m) as [Exclude<Val, { k: "ref" }>, Exclude<Val, { k: "ref" }>];
    if (a.k === "string" && b.k === "string" && ordered) {
      const [x, y] = op === K.LessThanToken || op === K.LessThanEqualsToken ? [a.t, b.t] : [b.t, a.t];
      return { k: "bool", t: `(${op === K.LessThanToken || op === K.GreaterThanToken ? "str.<" : "str.<="} ${x} ${y})` };
    }
    if (a.k === "string" && b.k === "string" && op === K.PlusToken) return { k: "string", t: `(str.++ ${a.t} ${b.t})` };
    if (op === K.SlashToken && a.k === "int" && b.k === "int" && a.lit !== undefined && b.lit !== undefined) {
      a = { k: "number", t: smtDouble(a.lit as number) };
      b = { k: "number", t: smtDouble(b.lit as number) };
    }
    if (a.k === "int" && b.k === "int") {
      const x = a.t, y = b.t;
      if (BITS.has(op)) return this.bits(op, a, b, st, m);
      const ranged = (t: string): Val => {
        if (!m.contract) this.prove("overflow", `stays a safe integer: ${at.getText()}`, at, inRange(t), st);
        return { k: "int", t };
      };
      switch (op) {
        case K.PlusToken: return ranged(`(+ ${x} ${y})`);
        case K.MinusToken: return ranged(`(- ${x} ${y})`);
        case K.AsteriskToken: return ranged(`(* ${x} ${y})`);
        case K.PercentToken:
          this.divisor(y, at, st, m);
          return { k: "int", t: `(js_rem ${x} ${y})` };
        case K.LessThanToken: return { k: "bool", t: `(< ${x} ${y})` };
        case K.LessThanEqualsToken: return { k: "bool", t: `(<= ${x} ${y})` };
        case K.GreaterThanToken: return { k: "bool", t: `(> ${x} ${y})` };
        case K.GreaterThanEqualsToken: return { k: "bool", t: `(>= ${x} ${y})` };
        case K.SlashToken: throw new Unsupported(at, "int / int may be fractional: wrap it in Math.floor, Math.trunc or Math.ceil, or use number");
      }
    }
    if (a.k === "number" && b.k === "number") {
      const x = a.t, y = b.t;
      const round = (f: string): Val => ({ k: "number", t: `(${f} RNE ${x} ${y})` });
      switch (op) {
        case K.PlusToken: return round("fp.add");
        case K.MinusToken: return round("fp.sub");
        case K.AsteriskToken: return round("fp.mul");
        case K.SlashToken: return round("fp.div");
        case K.LessThanToken: return { k: "bool", t: `(fp.lt ${x} ${y})` };
        case K.LessThanEqualsToken: return { k: "bool", t: `(fp.leq ${x} ${y})` };
        case K.GreaterThanToken: return { k: "bool", t: `(fp.gt ${x} ${y})` };
        case K.GreaterThanEqualsToken: return { k: "bool", t: `(fp.geq ${x} ${y})` };
      }
    }
    throw new Unsupported(at, `'${text}' on ${showSort(a)} and ${showSort(b)} is not in the verified subset`);
  }

  /** JavaScript turns both sides into 32 bits first, so the result always fits. Plain arithmetic is used where it can be: solvers mix it badly with bits. */
  private bits(op: ts.SyntaxKind, a: { t: string; lit?: Lit }, b: { t: string; lit?: Lit }, st: State, m: Mode): Val {
    const int = (t: string): Val => ({ k: "int", t });
    const x = `(js_int32 ${a.t})`, y = `(js_int32 ${b.t})`;
    if (op === K.LessThanLessThanToken || op === K.GreaterThanGreaterThanToken || op === K.GreaterThanGreaterThanGreaterThanToken) {
      if (b.lit !== undefined) {
        const by = 2 ** (Number(b.lit) & 31);
        return int(op === K.LessThanLessThanToken ? `(js_int32 (* ${a.t} ${by}))` : op === K.GreaterThanGreaterThanToken ? `(div ${x} ${by})` : `(div (mod ${a.t} 4294967296) ${by})`);
      }
      const t = `(bv2int (${BITS.get(op)} ((_ int2bv 32) ${a.t}) ((_ int2bv 32) (mod ${b.t} 32))))`;
      return int(op === K.GreaterThanGreaterThanGreaterThanToken ? t : `(js_int32 ${t})`);
    }
    for (const [v, w] of [[a, b], [b, a]] as const) {
      if (w.lit === undefined) continue;
      const n = Number(w.lit) | 0;
      if (n === 0) return int(op === K.AmpersandToken ? "0" : `(js_int32 ${v.t})`);
      // A run of low bits, such as 255, keeps the remainder.
      if (op === K.AmpersandToken && n > 0 && Number.isInteger(Math.log2(n + 1))) return int(`(mod ${v.t} ${n + 1})`);
    }
    const t = `(js_int32 (bv2int (${BITS.get(op)} ((_ int2bv 32) ${a.t}) ((_ int2bv 32) ${b.t}))))`;
    if (!m.quant && !m.specBody) {
      const both = `(and (<= 0 ${x}) (<= 0 ${y}))`;
      st.facts.push(...(op === K.AmpersandToken ? [`(=> (<= 0 ${x}) (<= 0 ${t} ${x}))`, `(=> (<= 0 ${y}) (<= 0 ${t} ${y}))`]
        : op === K.BarToken ? [`(=> ${both} (and (<= ${x} ${t}) (<= ${y} ${t}) (<= ${t} (+ ${x} ${y}))))`]
        : [`(=> ${both} (<= 0 ${t} (+ ${x} ${y})))`]));
    }
    return int(t);
  }

  divisor(y: string, at: ts.Node, st: State, m: Mode): void {
    if (!m.contract) this.prove("divisor", `divisor is not zero: ${at.getText()}`, at, `(not (= ${y} 0))`, st);
  }

  object(e: ts.ObjectLiteralExpression, st: State, m: Mode, sort?: Sort): Val {
    const fields = new Map<string, Val>();
    let literal = true;
    const want = (f: string): Sort | undefined => {
      const s = sort?.k === "union" ? sort.alts.filter((a) => a.k === "record" && Object.hasOwn(a.fields, f)) : sort ? [sort] : [];
      return s.length === 1 && s[0]!.k === "record" && Object.hasOwn(s[0]!.fields, f) ? s[0]!.fields[f] : undefined;
    };
    e.properties.forEach((p, i) => {
      if (ts.isSpreadAssignment(p)) {
        const v = this.view(this.eval(p.expression, st, m), st.heap);
        if (v.k !== "record" || v.cls !== undefined) throw new Unsupported(p, "only a plain object can be spread here");
        if (!v.literal) this.whole(p, "copied");
        if (!m.contract && !v.exact) this.flow.copies.push({ at: p, sort: this.sortOfVal(v, st.heap), how: "copied" });
        for (const [f, x] of Object.entries(v.fields)) {
          // A field that is missing leaves the earlier one alone, and one set to undefined replaces it. The two look the same here.
          if (fields.has(f) && this.accepts(this.sortOfVal(x, st.heap), "undefined")) throw new Unsupported(p, `'${f}' may be missing or undefined here, and only one of those would replace the earlier '${f}'; write it out instead, as in { ...a, ${f}: b.${f} ?? a.${f} }`);
          fields.set(f, x);
        }
        if (i === 0) literal = false;
        else literal &&= !!v.literal;
      } else if (ts.isPropertyAssignment(p) && ts.isIdentifier(p.name) && p.name.text !== "__proto__") {
        const s = want(p.name.text);
        fields.set(p.name.text, s && (ts.isArrayLiteralExpression(strip(p.initializer)) || ts.isNewExpression(strip(p.initializer))) ? this.evalAs(p.initializer, s, st, m) : this.eval(p.initializer, st, m));
      } else if (ts.isShorthandPropertyAssignment(p)) {
        const s = this.checker.getShorthandAssignmentValueSymbol(p);
        const v = s && st.env.get(s);
        if (!v) throw new Unsupported(p, `'${p.name.text}' is not a local variable`);
        fields.set(p.name.text, v);
      } else throw new Unsupported(p, "only plain properties are supported in object literals");
    });
    return this.made({ k: "record", name: "{…}", fields: Object.fromEntries(fields), literal }, st, m);
  }

  arrayLiteral(e: ts.ArrayLiteralExpression, st: State, m: Mode, elem?: Sort): Val {
    try { return this.itemsOf(e, st, m, false, elem); } catch (x) {
      // In `[...xs, n]`, where the items of xs are 1 or 2 and n is any int, nothing says that n is 1 or 2.
      if (!(x instanceof TooNarrow)) throw x;
      return this.itemsOf(e, st, m, true, elem);
    }
  }
  private itemsOf(e: ts.ArrayLiteralExpression, st: State, m: Mode, wide: boolean, elem?: Sort): Val {
    let base: ArrayVal | undefined;
    const items: ts.Expression[] = [];
    e.elements.forEach((x, i) => {
      if (ts.isOmittedExpression(x)) throw new Unsupported(e, "arrays with holes are not supported");
      if (!ts.isSpreadElement(x)) { items.push(x); return; }
      const v = this.one(x.expression, st, m) ?? this.as(this.eval(x.expression, st, m), (y) => y.k === "array", x, st, m);
      if (i !== 0 || v.k !== "array") throw new Unsupported(x, "a spread must be an array and come first");
      base = v;
    });
    const mark = this.g.nextId;
    if (wide && base) base = { ...base as ArrayVal, elem: widen((base as ArrayVal).elem) };
    const own = elem ?? base?.elem, known = wide && own ? widen(own) : own;
    const vals = items.map((x) => (known ? this.evalAs(x, known, st, m) : this.eval(x, st, m)));
    const sorts = vals.map((v) => this.sortOfVal(v, st.heap)), simple = sorts.every((s) => isScalar(s));
    const kind = known ?? (simple && sorts.some((s) => s.k === "number") ? { k: "number" as const } : simple && sorts[0] ? { k: sorts[0].k as Scalar } : sorts[0]);
    if (!kind) throw new Unsupported(e, "give this empty array a type, as in const xs: int[] = []");
    if (!simple && !known && sorts.some((s) => !sameSort(s, kind))) throw new Unsupported(e, "give this array a type, as in const xs: Item[] = […]");
    if (leaves(kind).length === 0) throw new Unsupported(e, "arrays of only null or undefined are not supported");
    if (base && !sameSort(base.elem, kind)) throw new Unsupported(e, `expected ${showSort({ k: "array", elem: kind })}, found ${showSort(base)}`);
    const size = items.length;
    if (!m.contract && base && size) this.prove("length", `array length stays valid: ${e.getText()}`, e, `(<= (+ ${base.len} ${size}) ${MAX_LENGTH})`, st);
    const types = leaves(kind);
    let cols = base?.cols ?? types.map((_, n) => this.beyond(kind, n));
    const start = base?.len ?? "0";
    vals.forEach((v, i) => {
      const parts = this.stored(v, kind, mark, items[i]!, st, m), place = (n: number): string => (base ? (n ? `(+ ${start} ${n})` : start) : String(n)), before: ArrayVal = { k: "array", elem: kind, cols, len: place(i) };
      cols = cols.map((c, n) => `(store ${c} ${base ? `(+ ${start} ${i})` : i} ${parts[n]})`);
      this.recount(before, { k: "array", elem: kind, cols, len: place(i + 1) }, undefined, parts, st);
    });
    return this.made({ k: "array", elem: kind, cols, len: base ? (size ? `(+ ${start} ${size})` : start) : String(size) }, st, m);
  }

  /**
   * In code, what a type guard says is proved where the value is used. A contract proves nothing on the way, so there a guard
   * that is only claimed would make a value look like something it is not.
   */
  private unprovedGuard(e: ts.CallExpression): void {
    for (const x of e.arguments) {
      const f = strip(x);
      if (ts.isArrowFunction(f) && f.type && ts.isTypePredicateNode(f.type)) throw new Unsupported(f.type, "a function inside a contract cannot claim a type, because nothing would check it; leave the type out, as in (x) => typeof x === \"string\"");
    }
    const s = this.checker.getResolvedSignature(e), d = s?.declaration;
    if (s && d && this.checker.getTypePredicateOfSignature(s) && !this.g.p.program.isSourceFileDefaultLibrary(d.getSourceFile())) throw new Unsupported(e, "a type guard cannot be called in a contract, because nothing would check the type that it claims; write the test itself, such as typeof x === \"string\"");
  }

  /** The call that the `await` around it is for. */
  private awaited?: ts.Node;
  call(e: ts.CallExpression, st: State, m: Mode): Val {
    if (e.questionDotToken) throw new Unsupported(e, "optional calls are not supported");
    if (e.arguments.some(ts.isSpreadElement)) throw new Unsupported(e, "spread arguments are not supported");
    const alone = this.effectful === e, wanted = this.wanted, asked = this.asked;
    this.effectful = this.wanted = this.asked = undefined;
    const contract = contractName(this.checker, e);
    if (contract) return this.contractCall(contract, e, st, m);
    if (m.contract) this.unprovedGuard(e);
    const known = this.callee(e);
    if (known && isEqualFn(known)) return this.sameContents(e, st, m);
    const local = ts.isIdentifier(e.expression) ? resolveSymbol(this.checker, e.expression) : undefined, given0 = local && st.env.get(local);
    if (given0?.k === "fn") return this.apply(given0, e, st, m, local);
    if (given0?.k === "ref" && (st.heap.get(given0.id) as RecordVal).closure) return this.resume(given0.id, e, st, m, alone);
    if (given0 && isClosure(given0)) throw new Unsupported(e, `'${e.expression.getText()}' cannot be called here`);
    // `make(1)(2)`
    if (!known && ts.isCallExpression(strip(e.expression))) {
      const f = this.eval(e.expression, st, m);
      if (f.k === "fn") return this.apply(f, e, st, m);
      if (f.k === "ref" && (st.heap.get(f.id) as RecordVal).closure) return this.resume(f.id, e, st, m, alone);
    }
    const callee = known;
    const access = ts.isPropertyAccessExpression(e.expression) ? e.expression : undefined;
    const isMethod = callee && callee.params[0]?.symbol === THIS;
    if (access && !callee && this.isGlobal(access.expression, "Array") && access.name.text === "isArray" && e.arguments.length === 1) return this.isArray(this.eval(e.arguments[0]!, st, m), e, st, m);
    if (!callee && (this.isGlobal(e.expression, "parseInt") || (access && this.isGlobal(access.expression, "Number") && access.name.text === "parseInt"))) return this.parsed(e, st, m);
    if (!callee && ts.isIdentifier(e.expression) && e.expression.text === "structuredClone" && this.isBuiltIn(e.expression) && e.arguments.length === 1) return this.cloned(e, st, m);
    if (this.isGlobal(e.expression, "Number") && e.arguments.length === 1) return this.asNumber(e, st, m);
    if (this.isGlobal(e.expression, "String") && e.arguments.length === 1) return this.asText(this.eval(e.arguments[0]!, st, m), e, st, m);
    if (access && !callee && this.isGlobal(access.expression, "Object")) {
      const [x, y] = e.arguments, name = access.name.text;
      if (name === "is" && x && y) {
        // A whole number written out counts as a number here, and -0 differs from 0.
        const [a, b] = [x, y].map((n): Val => {
          const v = this.as(this.eval(n, st, m), (z) => z.k === "number", n, st, m);
          return v.k === "int" && v.lit !== undefined ? { k: "number", t: smtDouble(v.lit as number) } : v;
        }) as [Val, Val];
        if (a.k !== "number" || b.k !== "number") throw new Unsupported(e, "Object.is compares two values of type number here; use === for others");
        return { k: "bool", t: `(= ${a.t} ${b.t})` };
      }
      const o = x && this.as(this.eval(x, st, m), (v) => v.k === "map" && !!v.dict, x, st, m);
      if (o?.k !== "map" || !o.dict) throw new Unsupported(e, `Object.${name} works on dictionaries here, such as Record<string, int>`);
      if (name === "hasOwn" && y) return { k: "bool", t: `(select ${o.has} ${this.str(y, st, m)})` };
      if (name !== "keys" && name !== "values") throw new Unsupported(e, `Object.${name} is not supported${name === "entries" ? " outside for...of" : ""}`);
      if (m.contract) throw new Unsupported(e, "contracts cannot list the keys of an object; use forall(object, (key) => …)");
      const { keys, values } = this.contents(o, st);
      return this.made(name === "keys" ? keys : values!, st, m);
    }
    if (access && !callee) return this.builtin(e, access, st, m, alone, wanted);
    if (!callee) throw new Unsupported(e, `'${e.expression.getText()}' has no contract; add one, or wrap it in a trusted() function`);
    if (callee.error) throw new Unsupported(e, `'${callee.name}' is not usable: ${callee.error.message}`);
    if (callee.async && this.awaited !== e) throw new Unsupported(e, `'${callee.name}' is async, so write await ${callee.name}(…) right where it is called`);
    const given = isMethod ? [access!.expression, ...e.arguments] : [...e.arguments];
    if (access && !isMethod) {
      const owner = ts.isIdentifier(access.expression) ? resolveSymbol(this.checker, access.expression) : undefined;
      if (!owner || !(owner.flags & (ts.SymbolFlags.Class | ts.SymbolFlags.Module))) throw new Unsupported(e, `call this through its class or module by name, as in Name.${access.name.text}(…)`);
    }
    return this.invoke(callee, given, isMethod === true, e, st, m, alone, asked);
  }

  /** Use a function with a contract: prove what it requires, forget what it changes, and learn what it promises. */
  private invoke(callee: Fn, given: ts.Expression[], isMethod: boolean, e: ts.Expression, st: State, m: Mode, alone: boolean, asked?: Sort): Val {
    if (given.length !== callee.params.length) throw new Unsupported(e, "wrong number of arguments");
    const types = callee.node.typeParameters ? this.typeArguments(callee, given, isMethod, e, st, m, asked) : undefined;
    const sorts = callee.params.map((p) => (types ? fill(p.sort, types) : p.sort)), ret = types ? fill(callee.ret, types) : callee.ret;
    const mark = this.g.nextId;
    const args = sorts.map((s, i) => (i === 0 && isMethod ? this.receiver(given[0]!, s, st, m) : this.evalAs(given[i]!, s, st, m)));
    // The contract of a generic function sees what was filled in only as T, as it did when it was proved.
    const sealed = types && callee.params.map((p) => seal(p.sort, types));
    const sealAll = (heap: Heap): { vals: Val[]; heap: Heap } => {
      if (!sealed) return { vals: args, heap };
      const out: Heap = new Map(heap);
      return { vals: args.map((a, i) => this.sealed(a, sealed[i]!, heap, out, given[i]!)), heap: out };
    };
    const start = sealAll(st.heap);
    const env = new Map(callee.params.map((p, i) => [p.symbol, start.vals[i]!] as const));
    if (callee !== this.fn) this.out.deps.add(callee);
    if (ret.k === "fn" && !callee.spec) {
      if (this.g.sameGroup(this.fn, callee)) throw new Unsupported(e, `'${callee.name}' returns a function and can lead back to this one, which is not supported`);
      args.forEach((a, i) => this.lent(given[i]!, a, mark, st));
    }

    if (callee.spec) {
      if (!m.contract) throw new Unsupported(e, `'${callee.name}' is a spec function: only contracts may call it`);
      const seen = sealed ?? sorts, flat = start.vals.flatMap((a, i) => this.flat(this.snapshot(a, start.heap, e), seen[i]!, given[i]!));
      let name: string;
      if (this.specSelf?.fn === callee) {
        name = this.specSelf.name;
        if (m.quant) throw new Unsupported(e, "a spec function cannot recurse inside forall or exists");
        if (leaves({ k: "fn", params: seen, ret }).join() !== leaves({ k: "fn", params: this.fn.params.map((p) => this.specSelf!.types?.get(p.symbol) ?? p.sort), ret }).join()) throw new Unsupported(e, "a spec function must call itself with the same types");
        this.terminates(callee, env, e, st, start.heap);
      } else name = (sealed ? this.g.specAt(callee, sealed, e) : this.g.specFor(callee, e)).name;
      return { k: callee.ret.k as Scalar, t: flat.length ? `(${name} ${flat.join(" ")})` : name };
    }
    if (m.contract) throw new Unsupported(e, `contracts may only call spec functions, and '${callee.name}' is not one`);
    this.flow.calls.push({ to: callee, given: callee.params.flatMap((p, i) => this.loose(args[i]!, p.sort, st.heap)) });
    if (this.fn.total && !callee.total) throw new Unsupported(e, `a total() function cannot call '${callee.name}', which is not total()`);

    const targets = callee.params.flatMap((p, i) => (callee.modifies.includes(p.symbol) ? [i] : []));
    if (targets.length && !alone) throw new Unsupported(e, `'${callee.name}' changes its arguments, so call it in a statement of its own`);
    for (const i of targets) {
      const a = args[i]!;
      if (a.k !== "ref") throw new Unsupported(given[i]!, `'${callee.name}' changes this, so it must be made here or listed in modifies(...)`);
      const shared = args.some((b, j) => j !== i && this.refsIn(b, st.heap).has(a.id));
      if (shared) this.prove("alias", `${callee.name} changes '${given[i]!.getText()}', so no other argument may be the same object`, e, "false", st);
    }
    // The function must keep giving the same results while the call runs, so nothing it reads may change.
    if (targets.length) given.forEach((g, i) => {
      if (sorts[i]!.k !== "fn") return;
      const reads = (n: ts.Node): boolean => {
        const s = ts.isIdentifier(n) ? resolveSymbol(this.checker, n) : n.kind === K.ThisKeyword || n.kind === K.SuperKeyword ? THIS : undefined, v = s && st.env.get(s);
        return (!!v && this.refsIn(v, st.heap).size > 0) || !!ts.forEachChild(n, (c) => reads(c) || undefined);
      };
      if (reads(g)) throw new Unsupported(g, `'${callee.name}' changes its arguments, so a function given to it cannot read arrays or objects that can change`);
    });
    // An object given to the callee could end up inside an array that it changes or returns, and later change there unseen.
    const kept = (s: Sort): Sort[] => (s.k === "array" ? inside(s.elem) : s.k === "map" ? (s.val ? inside(s.val) : []) : s.k === "record" ? Object.values(s.fields).flatMap(kept) : s.k === "union" ? s.alts.flatMap(kept) : []);
    const inside = (s: Sort): Sort[] => (s.k === "array" ? [s, ...inside(s.elem)] : s.k === "map" ? [s, ...(s.val ? inside(s.val) : [])] : s.k === "record" ? [s, ...Object.values(s.fields).flatMap(inside)] : s.k === "union" ? s.alts.flatMap(inside) : []);
    const maker = ts.isConstructorDeclaration(callee.node);
    const slots = [...(maker ? Object.values((ret as Extract<Sort, { k: "record" }>).fields).flatMap(inside) : callee.fresh ? kept(ret) : []), ...targets.flatMap((i) => { const s = sorts[i]!; return s.k === "record" && this.g.replaces(callee) ? Object.values(s.fields).flatMap(inside) : kept(s); })];
    if (slots.length) args.forEach((a, i) => {
      // What this object held is forgotten below, after checking that nothing else refers to it.
      if (targets.includes(i) && this.g.replaces(callee)) return;
      if ([...this.refsIn(a, st.heap)].some((id) => id < mark && slots.some((s) => couldBe(this.sortOfVal(st.heap.get(id)!, st.heap), s)))) {
        throw new Unsupported(given[i]!, `'${callee.name}' could keep this inside an array or object, where later changes to it would go unseen; pass a copy`);
      }
    });
    // Inside an array items have no identity, but `{ value: T }` could be holding on to an argument.
    const holds = (s: Sort): boolean => (s.k === "opaque" ? s.id !== OTHER && holdsAggregate(types!.get(s.id)!) : s.k === "record" ? Object.values(s.fields).some(holds) : s.k === "union" && s.alts.some(holds));
    if (types && callee.fresh && holds(callee.ret)) throw new Unsupported(e, `the result of '${callee.name}' would be new, but not the ${showSort([...types.values()].find(holdsAggregate)!)} inside it`);
    const cs: State = { ...st, env, heap: start.heap, index: undefined, old: undefined, before: undefined, clause: true };
    for (const r of needs(callee)) {
      const goal = this.bool(r, cs, CONTRACT);
      this.prove("precondition", `${callee.name} requires ${r.getText()}`, e, goal, st);
    }
    if (this.g.sameGroup(this.fn, callee, given[0]?.kind === K.SuperKeyword) && (this.fn.total || this.fn.decreases)) this.terminates(callee, env, e, st, start.heap);

    if (callee.throws.length) {
      const bad = anyOf(callee.throws.map((t) => this.bool(t, cs, CONTRACT))), s = fork(st);
      s.facts.push(bad);
      s.summarized = true;
      // It may have made some of its changes before it threw.
      for (const i of targets) this.forget((args[i] as { id: number }).id, undefined, s, e, this.g.replaces(callee));
      if (callee.async) this.stale(s, e);
      this.raise(s, e, `${callee.name} does not throw: ${callee.throws.map((t) => t.getText()).join(" || ")}`);
      st.facts.push(`(not ${bad})`);
    }

    const before: Heap = new Map(start.heap);
    for (const i of targets) this.forget((args[i] as { id: number }).id, undefined, st, e, this.g.replaces(callee));
    const own = this.g.nextId;
    for (const p of callee.counted) env.set(counterOf(p), this.unknownNow(counterOf(p), { k: "int" }, st));
    const keeps = callee.gives && this.g.kept(callee.gives);
    if (keeps) {
      callee.params.forEach((p) => env.set(p.symbol, this.snapshot(env.get(p.symbol)!, start.heap, e)));
      for (const x of keeps.vars) env.set(x.symbol, this.unknownNow(x.symbol, types ? seal(x.sort, types) : x.sort, st));
    }
    let result = this.freshVal(ret, callee.name.replace(/.*\./, ""), st);
    // The object is new, but what its fields hold may have been given to the constructor.
    if (maker) env.set(THIS, result = this.made(result as RecordVal, st, m));
    else if (callee.fresh) result = this.identifyAll(result, st);
    else if (holdsAggregate(ret) && args.some((a) => this.refsIn(a, st.heap).size)) {
      throw new Unsupported(e, `the result of '${callee.name}' might be one of its arguments, which can change; mark '${callee.name}' as fresh() if it returns a new one`);
    }
    if (types) {
      const after = sealAll(st.heap).heap, r = this.sealed(result, seal(callee.ret, types), st.heap, after, e);
      this.assumeEnsures(callee, env, r, { ...st, heap: after }, before);
      if (keeps) result = this.received(callee, env, types, result, r, st);
    } else {
      this.assumeEnsures(callee, env, result, st, before);
      if (keeps) result = this.received(callee, env, types, result, result, st);
    }
    st.summarized = true;
    if (callee.async) this.stale(st, e, own);
    return result;
  }

  /** Whether other code can reach arrays or objects that this async function was given. */
  private shares = false;
  /**
   * Other code ran during an await. It may have changed whatever it can reach, so all that is forgotten. That is
   * everything given to this function, and whatever is inside something made here that could have come from there.
   * What was made at `own` or later is the result of the call itself, and nobody else has it.
   */
  private stale(st: State, at: ts.Node, own = Infinity): void {
    if (!this.shares) return;
    const within = (v: Val, top: boolean): Val => {
      if (v.k === "ref" || v.k === "absent") return v;
      if (v.k === "record") return { ...v, literal: undefined, exact: undefined, fields: Object.fromEntries(Object.entries(v.fields).map(([f, x]) => [f, within(x, false)])) };
      if (v.k === "union" && top) return { ...v, alts: v.alts.map((a) => within(a, true)) };
      if (top && simple(this.sortOfVal(v, st.heap))) return v;
      if (v.k === "union" && this.refsIn(v, st.heap).size) throw new Unsupported(at, "an object made here may be inside a value that other code can change during this await; use it before, or make it after");
      return this.freshVal(this.sortOfVal(v, st.heap), "later", st);
    };
    const given = new Set<number>();
    for (const id of this.entryHeap.keys()) { given.add(id); this.refsIn({ k: "ref", id }, st.heap, given); }
    for (const [s, v] of st.env) st.env.set(s, within(v, true));
    for (const [id, v] of [...st.heap]) {
      if (id >= own) continue;
      if (given.has(id)) this.forget(id, undefined, st, at, true);
      else if (v.k === "record") {
        const next = Object.entries(v.fields).map(([f, x]) => [f, within(x, true)] as const);
        for (const [f, x] of next) if (x !== v.fields[f]) this.touch(id, f);
        st.heap.set(id, { ...v, fields: Object.fromEntries(next) });
      } else if (!simple(v.k === "array" ? v.elem : v.val ?? { k: "bool" })) this.forget(id, undefined, st, at, true);
    }
  }
  /** `await Promise.all([f(x), g(y)])`, whose calls only take simple values and so cannot get in each other's way. */
  private together(e0: ts.Expression, st: State): Val[] | undefined {
    const e = strip(e0), c = ts.isAwaitExpression(e) ? strip(e.expression) : undefined;
    if (!c || !ts.isCallExpression(c) || !ts.isPropertyAccessExpression(c.expression) || c.expression.name.text !== "all" || !this.isGlobal(c.expression.expression, "Promise")) return undefined;
    const list = c.arguments[0] && strip(c.arguments[0]);
    if (!list || !ts.isArrayLiteralExpression(list)) throw new Unsupported(c, "write the calls out, as in Promise.all([load(1), load(2)])");
    const calls = list.elements.map((x0) => {
      const x = strip(x0), f = ts.isCallExpression(x) ? this.callee(x) : undefined;
      if (!f?.async) throw new Unsupported(x0, "Promise.all takes direct calls of async functions that have a contract");
      if (f.params.some((p) => !simple(p.sort))) throw new Unsupported(x0, `'${f.name}' takes an array or object, which the other calls could change meanwhile; await it by itself`);
      return x as ts.CallExpression;
    });
    // All arguments are worked out before anything waits.
    const waits = (n: ts.Node): boolean => ts.isAwaitExpression(n) || !!ts.forEachChild(n, (x) => waits(x) || undefined);
    if (calls.some(waits)) throw new Unsupported(list, "await cannot be used inside the calls given to Promise.all");
    // All of them start before any ends, so none may rely on what another promises, or on it not having thrown.
    const own = this.g.nextId, known = st.facts.length;
    const ends = calls.map((x) => { const s = fork(st); this.awaited = x; return { v: this.eval(x, s, CODE), s }; });
    for (const { s } of ends) {
      st.facts.push(...s.facts.slice(known));
      for (const [id, v] of s.heap) if (id >= own) st.heap.set(id, v);
    }
    st.summarized = true;
    this.stale(st, e, own);
    return ends.map((x) => x.v);
  }

  /** See a value as a generic contract does. `out` gets the same view of everything it refers to. */
  private sealed(v: Val, to: Sort, heap: Heap, out: Heap, at: ts.Node): Val {
    if (v.k === "absent") return { k: "absent", sort: to };
    if (to.k === "opaque" && !to.as) return v;
    if (to.k === "opaque") return { ...to, parts: this.flat(this.snapshot(v, heap), to.as!, at) };
    if (v.k === "ref") {
      const now = this.view(v, heap), next = this.sealed(now, to, heap, out, at) as Held, had = out.get(v.id);
      if (had && had !== heap.get(v.id) && !sameSort(this.sortOfVal(had, out), this.sortOfVal(next, out))) throw new Unsupported(at, "this object is given twice, with two different types");
      out.set(v.id, next);
      return v;
    }
    if ((v.k === "array" && to.k === "array") || (v.k === "map" && to.k === "map")) {
      const same = (a: Sort, b: Sort): boolean => (b.k === "opaque" ? (b.as ? sameSort(a, b.as) : sameSort(a, b)) : a.k === "array" && b.k === "array" ? same(a.elem, b.elem)
        : a.k === "map" && b.k === "map" ? sameSort(a.key, b.key) && a.dict === b.dict && (a.val && b.val ? same(a.val, b.val) : a.val === b.val)
        : a.k === "record" && b.k === "record" ? Object.keys(b.fields).every((f) => Object.hasOwn(a.fields, f) && same(a.fields[f]!, b.fields[f]!))
        : a.k === "union" && b.k === "union" ? a.alts.length === b.alts.length && b.alts.every((x, i) => same(a.alts[i]!, x)) : a.k === b.k);
      if (!same(this.sortOfVal(v, heap), to) || leaves(this.sortOfVal(v, heap)).join() !== leaves(to).join()) throw new Unsupported(at, `this type is too complex to fill in here: ${showSort(v)}`);
      return assemble(to, this.flat(v, this.sortOfVal(v, heap), at));
    }
    if (v.k === "record" && to.k === "record") return { ...v, fields: Object.fromEntries(Object.entries(v.fields).map(([f, x]) => [f, this.sealed(x, to.fields[f]!, heap, out, at)])) };
    if (v.k === "fn" && to.k === "fn") {
      if (leaves({ ...v, k: "fn" }).join() !== leaves(to).join() || (v.ret.k === "union") !== (to.ret.k === "union") || (v.ret.k === "union" && to.ret.k === "union" && v.ret.alts.length !== to.ret.alts.length)) throw new Unsupported(at, "this function type is too complex to fill in here");
      return { ...to, ts: v.ts };
    }
    if (v.k === "union" && to.k === "union") {
      if (v.alts.length === to.alts.length) return { ...v, alts: v.alts.map((a, i) => this.sealed(a, to.alts[i]!, heap, out, at)) };
      // `T | undefined` with a union for T has all its alternatives side by side: gather those that belong to T.
      const own = to.alts.filter((a) => a.k === "opaque");
      if (own.length !== 1 || to.alts.some((a) => a.k !== "opaque" && !isNullish(a))) throw new Unsupported(at, `this type is too complex to fill in here: ${showSort(v)}`);
      const t = own[0] as Extract<Sort, { k: "opaque" }>, of = t.as as Extract<Sort, { k: "union" }>, mine = v.alts.flatMap((a, i) => (isNullish(a) ? [] : [i]));
      if (of.k !== "union" || mine.length !== of.alts.length) throw new Unsupported(at, `this type is too complex to fill in here: ${showSort(v)}`);
      const pickTag = (cases: [number, number][]): string => cases.slice(0, -1).reduceRight((rest, [from, k]) => `(ite (= ${v.tag} ${from}) ${k} ${rest})`, String(cases.at(-1)![1]));
      const inner: Val = { k: "union", name: of.name, tag: pickTag(mine.map((i, k) => [i, k])), alts: mine.map((i) => v.alts[i]!) };
      const place = to.alts.map((a) => (a.k === "opaque" ? -1 : v.alts.findIndex((x) => x.k === a.k || (x.k === "absent" && x.sort.k === a.k))));
      const self = place.indexOf(-1);
      const tag = place.reduce((rest, i, j) => (i < 0 ? rest : `(ite (= ${v.tag} ${i}) ${j} ${rest})`), String(self));
      return { k: "union", name: to.name, tag, alts: to.alts.map((a): Val => (a.k === "opaque" ? this.sealed(inner, a, heap, out, at) : { k: a.k as "null" | "undefined" })) };
    }
    return v;
  }
  /** Evaluate only to learn something, and leave no trace. */
  private trial<T>(f: () => T): T | undefined {
    const { obligations, assumptions, decls } = this.out, n = obligations.length, a = assumptions.length, before = new Map(decls);
    const { touched, effectful, wanted, asked } = this, open = this.tries.at(-1), threw = open?.length ?? 0;
    this.touched = new Map();
    this.effectful = this.wanted = this.asked = undefined;
    try { return f(); } catch (e) {
      if (!(e instanceof Unsupported)) throw e;
      return undefined; // Evaluating it for real reports this.
    } finally {
      obligations.length = n;
      assumptions.length = a;
      if (open) open.length = threw;
      for (const d of [...decls.keys()]) if (!before.has(d)) decls.delete(d);
      Object.assign(this, { touched, effectful, wanted, asked });
    }
  }

  /** What each type parameter stands for in this call: written out, or found from the arguments and the wanted result. */
  private typeArguments(callee: Fn, given: ts.Expression[], isMethod: boolean, e: ts.Expression, st: State, m: Mode, asked?: Sort): Map<number, Sort> {
    const known = !m.contract && this.inferred.get(e);
    if (known) return known;
    const list = callee.node.typeParameters!, types = new Map<number, Sort>();
    if (ts.isCallExpression(e) && e.typeArguments) e.typeArguments.forEach((t, i) => types.set(i, sortOf(this.checker, t)));
    else {
      // Items of an array fix the type exactly; a value on its own only suggests one.
      const firm = new Map<number, Sort>(), loose = new Map<number, Sort[]>(), tight = new Map<number, Sort[]>();
      const match = (p: Sort, a: Sort, exact: boolean, into = loose): void => {
        if (p.k === "opaque") { if (exact) { if (!firm.has(p.id)) firm.set(p.id, a); } else into.set(p.id, [...(into.get(p.id) ?? []), a]); }
        else if (p.k === "array" && a.k === "array") match(p.elem, a.elem, true);
        else if (p.k === "map" && a.k === "map") { if (p.val && a.val) match(p.val, a.val, true); }
        else if (p.k === "record" && a.k === "record") { for (const [f, x] of Object.entries(p.fields)) if (Object.hasOwn(a.fields, f)) match(x, a.fields[f]!, exact, into); }
        else if (p.k === "fn" && a.k === "fn") { p.params.forEach((x, i) => { if (a.params[i]) match(x, a.params[i]!, true); }); match(p.ret, a.ret, true); }
        else if (p.k === "union") {
          const own = p.alts.filter(isGeneric), fixed = p.alts.filter((x) => !isGeneric(x)).map((x) => x.k), rest = (a.k === "union" ? a.alts : [a]).filter((x) => !fixed.includes(x.k));
          if (own.length === 1 && rest.length) match(own[0]!, unionOf(rest), exact, into);
        }
      };
      // An object literal adds nothing if it fits the type of another argument, as `{ kind: "dot" }` fits a union that has it.
      const needed = (all: Sort[], narrow: Sort[]): Sort[] => {
        if (!ambiguous(unionOf(all))) return all;
        let left = all.map((s, i) => ({ s, t: narrow[i]! }));
        for (const x of [...left]) if (left.some((y) => y !== x && takes(y.s, x.t))) left = left.filter((y) => y !== x);
        return left.map((x) => x.s);
      };
      const settle = (): void => {
        for (const [i, a] of loose) if (!firm.has(i)) types.set(i, a.some((s) => s.k === "number") && a.every((s) => s.k === "number" || s.k === "int") ? { k: "number" } : unionOf(needed(a, tight.get(i) ?? a).map((s) => (isScalar(s) ? { k: s.k } : s))));
        for (const [i, a] of firm) types.set(i, a);
      };
      const late: number[] = [];
      callee.params.forEach((p, i) => {
        if (!isGeneric(p.sort)) return;
        const x = strip(given[i]!);
        if (p.sort.k === "fn" && !(ts.isIdentifier(x) && st.env.has(resolveSymbol(this.checker, x)!))) { late.push(i); return; }
        if (ts.isArrayLiteralExpression(x) && x.elements.length === 0) return;
        const s = this.trial(() => { const t = fork(st), v = this.eval(x, t, m); return [this.sortOfVal(v, t.heap), this.narrowest(v, t.heap)] as const; });
        if (s) { match(p.sort, s[0], false); match(p.sort, s[1], false, tight); }
      });
      if (asked && isGeneric(callee.ret)) {
        const from = new Map(firm);
        match(callee.ret, asked, true);
        // The wanted type only helps where the arguments leave a choice.
        for (const [i, a] of from) firm.set(i, a);
      }
      settle();
      for (const i of late) {
        const p = callee.params[i]!.sort as FnSort, x = strip(given[i]!);
        if (!ts.isArrowFunction(x)) {
          const f = ts.isIdentifier(x) ? this.g.p.fns.get(resolveSymbol(this.checker, x)!) : undefined;
          if (f && !f.error) match(p, { k: "fn", params: f.params.map((q) => q.sort), ret: f.ret }, true);
          settle();
          continue;
        }
        x.parameters.forEach((q, j) => { if (q.type && p.params[j]) match(p.params[j]!, sortOf(this.checker, q.type), true); });
        if (x.type) match(p.ret, sortOf(this.checker, x.type), true);
        settle();
        const open = (s: Sort): boolean => { let n = false; const go = (y: Sort): void => { if (y.k === "opaque") n ||= !types.has(y.id); else if (y.k === "array") go(y.elem); else if (y.k === "map") { if (y.val) go(y.val); } else if (y.k === "record") Object.values(y.fields).forEach(go); else if (y.k === "union") y.alts.forEach(go); }; go(s); return n; };
        if (!open(p.ret) || p.params.some(open)) continue;
        const s = this.trial(() => {
          const t = fork(st), f = this.callback(x, p.params.length, x);
          f.params.forEach((q, j) => t.env.set(q, this.freshVal(fill(p.params[j]!, types), "x", t)));
          return this.sortOfVal(this.eval(f.body, t, m), t.heap);
        });
        if (s) match(p.ret, s, false);
        settle();
      }
    }
    list.forEach((t, i) => {
      const s = types.get(i), name = t.name.text;
      if (!s) throw new Unsupported(e, `the type for ${name} is not clear here; write it out, as in ${callee.name}<int>(…)`);
      const alts = s.k === "union" ? s.alts : [s];
      if (alts.some((a) => a.k === "null" || a.k === "undefined" || a.k === "void")) throw new Unsupported(e, `${name} would be ${showSort(s)} here, and a type argument cannot include null or undefined`);
      if (ambiguous(s)) throw new Unsupported(e, `${name} would be ${showSort(s)} here, where two values can have the same contents and still differ in another way`);
      if (alts.some((a) => a.k === "fn") || hasClosure(s) || leaves(s).length === 0) throw new Unsupported(e, `${name} cannot be ${showSort(s)}`);
    });
    if (!m.contract) this.inferred.set(e, types);
    return types;
  }

  /** An object of a child class is fine as the receiver: overrides are held to the parent's contract. */
  private receiver(e: ts.Expression, want: Sort, st: State, m: Mode): Val {
    const v = e.kind === K.SuperKeyword ? st.env.get(THIS)! : this.eval(e, st, m);
    const o = this.as(v, (x) => x.k === "record", e, st, m);
    if (o.k !== "record" || want.k !== "record" || o.cls === undefined || !Object.keys(want.fields).every((f) => Object.hasOwn(o.fields, f))) {
      throw new Unsupported(e, `expected ${showSort(want)}, found ${showSort(o)}`);
    }
    if (m.contract) return v.k === "ref" ? v : o;
    // The method was proved for the declared types, so each part must have its own again. An override may use every field of the child.
    const own = CLASSES.get(o.cls)!.fields;
    if (Object.entries(o.fields).every(([f, x]) => sameSort(this.sortOfVal(x, st.heap), own[f]!))) return v.k === "ref" ? v : o;
    const next: RecordVal = { ...o, fields: Object.fromEntries(Object.entries(o.fields).map(([f, x]) => [f, this.coerce(x, own[f]!, e, st, m)])) };
    if (v.k !== "ref") return next;
    st.heap.set(v.id, next);
    return v;
  }

  /** Replace changed contents with unknown ones. Fields that hold arrays or objects are kept unless they may have been replaced. */
  private forget(id: number, parts: Set<string> | undefined, st: State, at: ts.Node, replaced: boolean): void {
    const now = st.heap.get(id)!;
    if (now.k === "array") {
      const next = this.freshVal({ k: "array", elem: now.elem }, "items", st) as ArrayVal;
      const resized = !parts || parts.has("length");
      st.heap.set(id, { ...next, exact: now.exact, ...(resized ? {} : { len: now.len }) });
      if (!resized) st.facts.push(`(= ${next.len} ${now.len})`);
      this.touch(id, "items");
      if (resized) this.touch(id, "length");
      return;
    }
    if (now.k === "map") {
      st.heap.set(id, this.freshVal(this.sortOfVal(now, st.heap), "entries", st) as MapVal);
      this.touch(id, "entries");
      return;
    }
    const fields = Object.entries(now.fields).map(([f, v]) => {
      if (v.k === "absent") return [f, v] as const; // Not set yet, in a constructor.
      const s = this.sortOfVal(v, st.heap);
      if ((parts && !parts.has(f)) || (holdsAggregate(s) && !replaced)) return [f, v] as const;
      // Afterwards the field may or may not be what it was, so nothing else may be able to change the old one.
      const inside = this.refsIn(v, st.heap);
      if (inside.size) {
        const others = new Set<number>();
        for (const x of st.env.values()) if (x.k !== "ref" || x.id !== id) this.refsIn(x, new Map([...st.heap, [id, { k: "record", name: "", fields: {} } as RecordVal]]), others);
        for (const [other, x] of st.heap) if (other !== id && !inside.has(other)) this.refsIn(x, st.heap, others);
        if ([...inside].some((x) => others.has(x))) throw new Unsupported(at, `'${f}' may be replaced here while something else still refers to what it held; give the object a copy`);
      }
      this.touch(id, f);
      return [f, this.freshVal(s, f, st)] as const;
    });
    st.heap.set(id, { ...now, fields: Object.fromEntries(fields) });
  }

  assumeEnsures(callee: Fn, params: Map<ts.Symbol, Val>, result: Val, st: State, old: Heap, before = new Map([...callee.counted].map((p): [ts.Symbol, Val] => [counterOf(p), { k: "int", t: "0" }]))): void {
    for (const c of promises(callee)) {
      const env = new Map(params);
      const r = c.parameters[0];
      if (r) env.set(this.checker.getSymbolAtLocation(r.name)!, result);
      const s: State = { ...st, env, index: undefined, old, before, clause: true };
      st.facts.push(this.bool(c.body as ts.Expression, s, CONTRACT));
    }
  }

  /** The callee's measure at these arguments is below ours, and ours is bounded below. */
  terminates(callee: Fn, env: Map<ts.Symbol, Val>, at: ts.Node, st: State, heap: Heap): void {
    if (!this.fn.decreases || !callee.decreases) {
      throw new Unsupported(at, `recursion needs decreases(...) in '${(this.fn.decreases ? callee : this.fn).name}'`);
    }
    const mode: Mode = this.fn.spec ? { contract: true, quant: false, specBody: true } : CONTRACT;
    const base = { ...st, index: undefined, old: undefined, before: undefined, clause: true };
    const before = this.entryMeasure ?? this.int(this.fn.decreases, { ...base, env: this.entry }, mode);
    const after = this.int(callee.decreases, { ...base, env, heap }, mode);
    this.prove("decreases", `recursion measure falls: ${callee.decreases.getText()}`, at, `(and (<= 0 ${before}) (< ${after} ${before}))`, st);
  }

  contractCall(name: string, e: ts.CallExpression, st: State, m: Mode): Val {
    if (!m.contract) throw new Unsupported(e, `${name}(...) is not allowed here${name === "equal" ? "; in code, use isEqual(a, b) from tsproof/std" : ""}`);
    if (name === "index") {
      if (st.index === undefined) throw new Unsupported(e, "index() is only for contracts inside a for...of loop");
      return { k: "int", t: st.index };
    }
    if (name === "old") {
      if (!st.old) throw new Unsupported(e, "old(...) is not available here: nothing has changed yet");
      const env = new Map(st.env);
      if (!st.clause) for (const [s, v] of this.entry) env.set(s, v);
      else for (const [s, v] of st.before ?? []) if (env.has(s)) env.set(s, v);
      const s: State = { ...st, env, heap: st.old };
      return this.snapshot(this.eval(e.arguments[0]!, s, m), st.old, e);
    }
    if (name === "calls") {
      const s = ts.isIdentifier(e.arguments[0]!) ? resolveSymbol(this.checker, e.arguments[0]) : undefined, n = s && counters.get(s), v = n && st.env.get(n);
      if (!v) throw new Unsupported(e, "calls(...) takes a function that is a parameter here");
      return v;
    }
    if (name === "equal") return this.sameContents(e, st, m);
    if (name === "sameItems") {
      const [a, b] = e.arguments.map((x) => this.as(this.eval(x, st, m), (v) => v.k === "array", x, st, m)) as [ArrayVal, ArrayVal];
      if (a.k !== "array" || b.k !== "array" || leaves(a.elem).join() !== leaves(b.elem).join() || !sameSort(a.elem, b.elem)) throw new Unsupported(e, "sameItems(...) takes two arrays of the same type");
      // Counting needs one form for each value. Optional values and arrays keep more than can be seen, so two equal ones may differ in it.
      const plain = (s: Sort): boolean => isScalar(s) || s.k === "null" || s.k === "undefined" || (s.k === "opaque" && (!s.as || plain(s.as))) || (s.k === "record" && Object.values(s.fields).every(plain)) || (s.k === "union" && !s.alts.some((x) => leaves(x).length));
      if (!plain(a.elem)) throw new Unsupported(e, `sameItems(...) cannot count items of type ${showSort(a.elem)}, only simple values and objects whose fields all have one type`);
      if (m.quant || m.specBody) throw new Unsupported(e, "sameItems is not supported inside forall, exists or a spec function");
      this.occurs(a, st);
      this.occurs(b, st);
      const i = this.g.fresh("i");
      st.facts.push(`(=> (and (= ${a.len} ${b.len}) (forall ((${i} Int)) (=> (and (<= 0 ${i}) (< ${i} ${a.len})) ${and(a.cols.map((c, n) => `(= (select ${c} ${i}) (select ${b.cols[n]} ${i}))`))}))) (= ${this.bag(a)} ${this.bag(b)}))`);
      return { k: "bool", t: `(and (= ${a.len} ${b.len}) (= ${this.bag(a)} ${this.bag(b)}))` };
    }
    if (name === "implies") {
      const a = this.bool(e.arguments[0]!, st, m);
      const b = this.under(a, st, (s) => this.bool(e.arguments[1]!, s, m));
      return { k: "bool", t: `(=> ${a} ${b})` };
    }
    if (name === "forall" || name === "exists") {
      if (e.arguments.length === 2) return this.overKeys(name, e, st, m);
      const lo = this.int(e.arguments[0]!, st, m);
      const hi = this.int(e.arguments[1]!, st, m);
      const f = strip(e.arguments[2]!);
      if (!ts.isArrowFunction(f) || ts.isBlock(f.body) || f.parameters.length !== 1) throw new Unsupported(e, `write ${name}(lo, hi, (i) => condition)`);
      const v = this.g.fresh(f.parameters[0]!.name.getText());
      const s = fork(st);
      s.env.set(this.checker.getSymbolAtLocation(f.parameters[0]!.name)!, { k: "int", t: v });
      const body = this.bool(f.body, s, { ...m, quant: true });
      const range = `(and (<= ${lo} ${v}) (< ${v} ${hi}))`;
      // Before a loop starts, an invariant is often about no items at all. Left in, that would only distract the solver.
      if (/^\d+$/.test(lo) && /^\d+$/.test(hi) && Number(lo) >= Number(hi)) return { k: "bool", t: String(name === "forall") };
      return { k: "bool", t: name === "forall" ? `(forall ((${v} Int)) (=> ${range} ${body}))` : `(exists ((${v} Int)) (and ${range} ${body}))` };
    }
    throw new Unsupported(e, `${name}(...) is not allowed here`);
  }

  /** Something throws in this state. */
  private raise(st: State, at: ts.Node, message: string): void {
    const open = this.tries.at(-1);
    if (open) open.push(st);
    else if (this.fn.throws.length && !this.later) {
      this.leave(st);
      this.prove("throws", `throws only when it should: ${this.fn.throws.map((t) => t.getText()).join(" || ")}`, at, this.throwing, st);
    } else this.prove("throw", message, at, "false", st);
  }

  /**
   * An object can be seen as a wider type, as in `const o: { a: int } = p` where `p.a` is 1 or 2, and changed through that.
   * Wherever its first type is relied on again, it must still have it.
   */
  private settle(id: number, sort: Sort, st: State, at: ts.Node): void {
    const now = { k: "ref", id } as Val;
    if (sameSort(this.sortOfVal(now, st.heap), sort)) return;
    const name = [...st.env].find(([, v]) => v.k === "ref" && v.id === id)?.[0].declarations?.[0];
    this.coerce(now, sort, (name && ts.getNameOfDeclaration(name)) ?? at, st, CODE);
  }
  /** Callers know what may have changed only by its type. */
  private leave(st: State): void {
    for (const p of this.fn.params) if (this.fn.modifies.includes(p.symbol)) this.settle((this.entry.get(p.symbol) as { id: number }).id, p.sort, st, this.fn.node);
  }

  /** Making the error must not do anything else, and could not fail in some other way. */
  private error(e: ts.Expression, st: State): void {
    const x = strip(e), no = (): never => { throw new Unsupported(e, 'throw a new built-in error with a message, as in throw new RangeError("too large")'); };
    if (!ts.isNewExpression(x) || !["Error", "RangeError", "TypeError", "SyntaxError", "EvalError", "ReferenceError", "URIError"].some((n) => this.isGlobal(x.expression, n)) || (x.arguments?.length ?? 0) > 1) return no();
    const arg = x.arguments?.[0];
    if (!arg) return;
    for (const part of ts.isTemplateExpression(arg) ? arg.templateSpans.map((s) => s.expression) : [arg]) if (!isScalar(this.as(this.eval(part, st, CODE), () => true, part, st, CODE))) no();
  }

  private attempt(s: ts.TryStatement, st: State): Outcome[] {
    if (s.finallyBlock || !s.catchClause) throw new Unsupported(s, "finally is not supported");
    const threw: State[] = [], { index } = st;
    this.tries.push(threw);
    let out: Outcome[];
    try { out = this.block(s.tryBlock.statements, st); } finally { this.tries.pop(); }
    // What was thrown is not modelled, so the name after `catch` cannot be used.
    for (const t of threw) out.push(...this.block(s.catchClause.block.statements, { ...t, index }));
    if (out.length > MAX_PATHS) throw new Unsupported(s, `more than ${MAX_PATHS} paths; split the function up`);
    return out;
  }

  /** `forall(map, (key) => …)`. */
  private overKeys(name: string, e: ts.CallExpression, st: State, m: Mode): Val {
    const v = this.as(this.eval(e.arguments[0]!, st, m), (x) => x.k === "map", e.arguments[0]!, st, m), f = strip(e.arguments[1]!);
    if (v.k !== "map") throw new Unsupported(e.arguments[0]!, `${name} works on a Map or Set here, not ${showSort(v)}`);
    if (!ts.isArrowFunction(f) || ts.isBlock(f.body) || f.parameters.length > 1) throw new Unsupported(e, `write ${name}(map, (key) => condition)`);
    const p = f.parameters[0], k = this.g.fresh(p?.name.getText() ?? "key"), s = fork(st), own = `(select ${v.has} ${k})`;
    if (p) s.env.set(this.checker.getSymbolAtLocation(p.name)!, { k: v.key.k as "int", t: k });
    const body = this.bool(f.body, s, { ...m, quant: true });
    return { k: "bool", t: `(${name} ((${k} ${leaves(v.key)[0]})) (${name === "forall" ? "=>" : "and"} ${own} ${body}))` };
  }

  /** `new Map(…)` and `new Set(…)`, from JavaScript itself and not from a class of the same name. */
  private isCollection(e: ts.NewExpression): boolean { return this.isGlobal(e.expression, "Map") || this.isGlobal(e.expression, "Set"); }

  private collection(e: ts.NewExpression, st: State, m: Mode, wanted?: Sort): Val {
    if (m.contract) throw new Unsupported(e, "contracts cannot make objects");
    const isMap = this.isGlobal(e.expression, "Map"), arg = e.arguments?.[0] && strip(e.arguments[0]);
    if ((e.arguments?.length ?? 0) > 1) throw new Unsupported(e, "wrong number of arguments");
    const right = (s: Sort | undefined): MapSort | undefined => (s?.k === "map" && !s.dict && !!s.val === isMap ? s : undefined);
    const written = e.typeArguments && collectionSort(this.checker, e, e.typeArguments), want = right(written) ?? right(wanted?.k === "union" ? wanted.alts.find((a) => right(a)) : wanted);
    return this.made(this.filled(e, isMap, arg, want, st, m), st, m);
  }

  private filled(e: ts.NewExpression, isMap: boolean, arg: ts.Expression | undefined, want: MapSort | undefined, st: State, m: Mode): MapVal {
    const untyped = (): never => { throw new Unsupported(e, `give this ${isMap ? "map" : "set"} a type, as in ${isMap ? "new Map<string, int>()" : "new Set<int>()"}`); };
    const empty = (s: MapSort): MapVal => assemble(s, blank(s)) as MapVal;
    if (!arg) return empty(want ?? untyped());
    if (isMap && ts.isArrayLiteralExpression(arg)) {
      let v = empty(want ?? untyped());
      const mark = this.g.nextId;
      for (const x of arg.elements) {
        const pair = strip(x);
        if (!ts.isArrayLiteralExpression(pair) || pair.elements.length !== 2 || pair.elements.some(ts.isSpreadElement)) throw new Unsupported(x, "write each entry as [key, value]");
        v = this.put(v, this.key(v, pair.elements[0]!, st, m), this.stored(this.evalAs(pair.elements[1]!, v.val!, st, m), v.val!, mark, pair.elements[1]!, st, m));
      }
      return v;
    }
    const from = (/^(Readonly)?(Map|Set)$/.test(this.checker.getTypeAtLocation(arg).symbol?.name ?? "") ? undefined : this.one(arg, st, m)) ?? this.view(ts.isArrayLiteralExpression(arg) && want ? this.evalAs(arg, { k: "array", elem: want.key }, st, m) : this.eval(arg, st, m), st.heap);
    if (from.k === "map" && (!!from.val === isMap)) {
      if (want && !sameSort(want, this.sortOfVal(from, st.heap))) throw new Unsupported(arg, `expected ${showSort(want)}, found ${showSort(from)}`);
      return from;
    }
    if (isMap || from.k !== "array") throw new Unsupported(arg, isMap ? "a Map can be made empty, from [[key, value], …] or from another Map" : `a Set can be made from an array or another Set, not ${showSort(from)}`);
    const sort: MapSort = want ?? { k: "map", key: from.elem };
    if (!["int", "string", "bool"].includes(from.elem.k)) throw new Unsupported(arg, `the items of a Set must be int, string or boolean, not ${showSort(from.elem)}`);
    if (!sameSort(sort.key, from.elem)) throw new Unsupported(arg, `expected ${showSort({ k: "array", elem: sort.key })}, found ${showSort(from)}`);
    const v = this.freshVal(sort, "unique", st) as MapVal, type = leaves(sort.key)[0], [i, j, k, place] = ["i", "j", "k", "place"].map((n) => this.g.fresh(n)) as [string, string, string, string];
    this.out.decls.set(place, `(Array ${type} Int)`);
    const at = (n: string): string => `(select ${from.cols[0]} ${n})`, own = `(select ${v.has} ${k})`, where = `(select ${place} ${k})`;
    st.facts.push(
      `(<= ${v.size} ${from.len})`,
      `(forall ((${i} Int)) ${when(`(=> (and (<= 0 ${i}) (< ${i} ${from.len})) (select ${v.has} ${at(i)}))`, [at(i)])})`,
      `(forall ((${k} ${type})) (! (=> ${own} (and (<= 0 ${where}) (< ${where} ${from.len}) (= ${at(where)} ${k}))) :pattern (${own})))`,
      // There are as many different items as items only if none is repeated.
      `(= (= ${v.size} ${from.len}) (forall ((${i} Int) (${j} Int)) ${when(`(=> (and (<= 0 ${i}) (< ${i} ${j}) (< ${j} ${from.len})) (not (= ${at(i)} ${at(j)})))`, [`${at(i)} ${at(j)}`])}))`,
    );
    return v;
  }

  private key(v: MapVal, e: ts.Expression, st: State, m: Mode): string { return (this.evalAs(e, v.key, st, m) as { t: string }).t; }
  /** The map with one more entry, or with another value for a key it has. */
  private put(v: MapVal, key: string, parts: string[]): MapVal {
    return { ...v, has: `(store ${v.has} ${key} true)`, cols: v.cols.map((c, i) => `(store ${c} ${key} ${parts[i]})`), size: `(ite (select ${v.has} ${key}) ${v.size} (+ ${v.size} 1))` };
  }

  /**
   * The items of a set, or the keys, values or entries of a map, as an array. They come in the order in which
   * they were added, but nothing is known about that order here except that each comes once.
   */
  private listed(e0: ts.Expression, st: State, m: Mode): { items: ArrayVal; values?: ArrayVal; source: Val } | undefined {
    const e = strip(e0);
    if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && this.isGlobal(e.expression.expression, "Object") && e.expression.name.text === "entries" && e.arguments.length === 1) {
      const source = this.eval(e.arguments[0]!, st, m), v = this.as(source, (x) => x.k === "map" && !!x.dict, e, st, m);
      if (v.k !== "map" || !v.dict || m.contract) throw new Unsupported(e, "Object.entries works on dictionaries here, such as Record<string, int>");
      const { keys, values } = this.contents(v, st);
      // The entries were copied into an array first, so the object may change while they are gone through.
      return { items: keys, values, source: { k: "undefined" } };
    }
    const call = ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && !ts.isOptionalChain(e) && e.arguments.length === 0 && ["keys", "values", "entries"].includes(e.expression.name.text) ? e.expression : undefined;
    const type = this.checker.getTypeAtLocation(call?.expression ?? e).symbol;
    if (!type || !/^(Readonly)?(Map|Set)$/.test(type.name) || !type.declarations?.every((d) => this.g.p.program.isSourceFileDefaultLibrary(d.getSourceFile()))) return undefined;
    const source = this.eval(call?.expression ?? e, st, m), v = this.as(source, (x) => x.k === "map", e, st, m);
    if (v.k !== "map") return undefined;
    if (m.contract) throw new Unsupported(e, "contracts cannot list the keys of a Map or Set; use forall(map, (key) => …)");
    const what = call?.name.text ?? (v.val ? "entries" : "keys");
    if (what === "entries" && !v.val) throw new Unsupported(e, "entries() of a Set is not supported; use the Set itself");
    const { keys, values } = this.contents(v, st);
    return !v.val || what === "keys" ? { items: keys, source } : what === "values" ? { items: values!, source } : { items: keys, values, source };
  }

  private contents(v: MapVal, st: State): { keys: ArrayVal; values?: ArrayVal } {
    this.sized = true;
    const keys = this.freshVal({ k: "array", elem: v.key }, "keys", st) as ArrayVal, type0 = leaves(v.key)[0], [i, k, place, has] = ["i", "k", "place", "has"].map((n) => this.g.fresh(n)) as [string, string, string, string];
    this.out.decls.set(place, `(Array ${type0} Int)`);
    this.out.decls.set(has, `(Array ${type0} Bool)`);
    const item = `(select ${keys.cols[0]} ${i})`, own = `(select ${has} ${k})`, where = `(select ${place} ${k})`;
    st.facts.push(
      `(= ${has} ${v.has})`, `(= ${keys.len} ${v.size})`,
      `(forall ((${i} Int)) (! (=> (and (<= 0 ${i}) (< ${i} ${keys.len})) (and (select ${has} ${item}) (= (select ${place} ${item}) ${i}))) :pattern (${item})))`,
      `(forall ((${k} ${type0})) (! (=> ${own} (and (<= 0 ${where}) (< ${where} ${keys.len}) (= (select ${keys.cols[0]} ${where}) ${k}))) :pattern (${own}) :pattern (${where})))`,
    );
    if (!v.val) return { keys };
    const values = this.freshVal({ k: "array", elem: v.val }, "values", st) as ArrayVal;
    st.facts.push(`(= ${values.len} ${v.size})`, `(forall ((${i} Int)) (! (=> (and (<= 0 ${i}) (< ${i} ${keys.len})) ${and(values.cols.map((c, n) => `(= (select ${c} ${i}) (select ${v.cols[n]} ${item}))`))}) ${values.cols.map((c) => `:pattern ((select ${c} ${i}))`).join(" ")} :pattern (${item})))`);
    return { keys, values };
  }

  /** Names that every object has from `Object.prototype`, whatever is put in it. */
  private ownName(v: MapVal, key: string, at: ts.Node, st: State, m: Mode, names = INHERITED): void {
    if (!m.contract) this.prove("key", `the key is there, or is not a name that every object has, such as "${names[0]}": ${at.getText()}`, at, `(or (select ${v.has} ${key}) ${names.map((n) => `(not (= ${key} "${n}"))`).reduce((a, b) => `(and ${a} ${b})`)})`, st);
  }
  /** `dictionary[key]`. In contracts this means the object's own entry. */
  private lookup(v: MapVal, key: string, at: ts.Node, st: State, m: Mode): Val {
    this.ownName(v, key, at, st, m);
    return this.maybe(`(select ${v.has} ${key})`, valueAt(v, key), at, st, m);
  }
  /** `{ ...other, name: 1, [key]: 2 }`, where a dictionary is wanted. */
  private dictionary(e: ts.ObjectLiteralExpression, sort: MapSort, st: State, m: Mode): Val {
    let v = assemble(sort, blank(sort)) as MapVal;
    const mark = this.g.nextId;
    e.properties.forEach((p, i) => {
      if (ts.isSpreadAssignment(p)) {
        const from = this.as(this.eval(p.expression, st, m), (x) => x.k === "map", p.expression, st, m);
        if (from.k !== "map" || !sameSort(this.sortOfVal(from, st.heap), sort) || i !== 0) throw new Unsupported(p, `a spread here must be ${showSort(sort)} and come first`);
        v = from;
        return;
      }
      if (!ts.isPropertyAssignment(p) && !ts.isShorthandPropertyAssignment(p)) throw new Unsupported(p, "only plain properties are supported in object literals");
      const n = p.name;
      if (!ts.isIdentifier(n) && !ts.isStringLiteral(n) && !ts.isComputedPropertyName(n)) throw new Unsupported(n, "keys must be strings");
      if (!ts.isComputedPropertyName(n) && n.text === "__proto__") throw new Unsupported(n, "this sets the prototype and is not supported");
      const key = ts.isComputedPropertyName(n) ? this.str(n.expression, st, m) : smtString(n.text);
      if (ts.isShorthandPropertyAssignment(p)) {
        const s = this.checker.getShorthandAssignmentValueSymbol(p), x = s && st.env.get(s);
        if (!x) throw new Unsupported(p, `'${p.name.text}' is not a local variable`);
        v = this.put(v, key, this.stored(x, sort.val!, mark, p.name, st, m));
      } else v = this.put(v, key, this.stored(this.evalAs(p.initializer, sort.val!, st, m), sort.val!, mark, p.initializer, st, m));
    });
    return this.made(v, st, m);
  }

  private one(e: ts.Expression, st: State, m: Mode): ArrayVal | undefined {
    const x = this.listed(e, st, m);
    if (x?.values) throw new Unsupported(e, "an array of [key, value] pairs is not supported; use keys(), values() or a for...of loop");
    return x?.items;
  }

  /** Methods of Map and Set. */
  private mapMethod(e: ts.CallExpression, name: string, target: Val, v: MapVal, st: State, m: Mode, alone: boolean): Val | undefined {
    if (v.dict) return undefined;
    const [a, b] = e.arguments, count = e.arguments.length;
    if (name === "has" && count === 1) return { k: "bool", t: `(select ${v.has} ${this.key(v, a!, st, m)})` };
    if (name === "get" && count === 1 && v.val) {
      const k = this.key(v, a!, st, m);
      return this.maybe(`(select ${v.has} ${k})`, valueAt(v, k), e, st, m);
    }
    if (["keys", "values", "entries"].includes(name)) throw new Unsupported(e, `use ${name}() in a for...of loop or as [...map.${name}()]`);
    if (!WRITES.has(name) || count !== { set: 2, add: 1, delete: 1, clear: 0 }[name] || (name === "set" && !v.val) || (name === "add" && v.val)) return undefined;
    if (m.contract || !alone) throw new Unsupported(e, `${name} changes the ${v.val ? "map" : "set"}, so use it in a statement of its own`);
    if (target.k !== "ref") throw new Unsupported(e, `this ${v.val ? "map" : "set"} was not made here and is not listed in modifies(...), so it cannot be changed`);
    const id = target.id;
    this.touch(id, "entries");
    if (name === "clear") {
      const sort = this.sortOfVal(v, st.heap) as MapSort;
      st.heap.set(id, assemble(sort, blank(sort)) as MapVal);
      return { k: "void" };
    }
    const key = this.key(v, a!, st, m);
    if (name === "delete") return { k: "bool", t: this.drop(id, v, key, st) };
    const mark = this.g.nextId, parts = name === "set" ? this.stored(this.evalAs(b!, v.val!, st, m), v.val!, mark, b!, st, m) : [];
    st.heap.set(id, this.put(v, key, parts));
    return target;
  }

  builtin(e: ts.CallExpression, f: ts.PropertyAccessExpression, st: State, m: Mode, alone: boolean, wanted?: Sort): Val {
    const name = this.g.mutation?.node === f ? this.g.mutation.call! : f.name.text;
    const no = (): never => { throw new Unsupported(e, `call to '${f.getText()}' is not in the verified subset`); };
    const isMath = this.isGlobal(f.expression, "Math");
    if (!isMath && !this.isGlobal(f.expression, "Number")) return this.valueMethod(e, f, st, m, alone, wanted);
    if (isRandom(this.g.p, e)) return this.randomly({ k: "number" }, e, (r) => `(and (fp.leq ${smtDouble(0)} ${r}) (fp.lt ${r} ${smtDouble(1)}))`, st, m);
    const arg = e.arguments[0];
    if (!arg) return no();
    const inner = strip(arg);
    if (isMath && name === "floor" && ts.isBinaryExpression(inner) && inner.operatorToken.kind === K.AsteriskToken) {
      const [x, y] = [strip(inner.left), strip(inner.right)], other = isRandom(this.g.p, x) ? inner.right : isRandom(this.g.p, y) ? inner.left : undefined;
      const n = other && this.eval(other, st, m);
      // Even the largest result of random(), 1 - 2^-53, times a safe integer n rounds to less than n.
      if (n?.k === "int") return this.randomly({ k: "int" }, e, (r) => `(ite (> ${n.t} 0) (and (<= 0 ${r}) (< ${r} ${n.t})) (and (<= ${n.t} ${r}) (<= ${r} 0)))`, st, m);
    }
    const intDiv = { floor: "js_floordiv", ceil: "js_ceildiv", trunc: "js_truncdiv" }[name];
    const numeric = (x: ts.Expression): Val => this.as(this.eval(x, st, m), (v) => v.k === "int" || v.k === "number", x, st, m);
    if (isMath && intDiv && ts.isBinaryExpression(inner) && inner.operatorToken.kind === K.SlashToken) {
      const a = numeric(inner.left), b = numeric(inner.right);
      if (a.k === "int" && b.k === "int") {
        // The double quotient of two safe integers never rounds across an integer, so this is exact.
        this.divisor(b.t, inner, st, m);
        return { k: "int", t: `(${intDiv} ${a.t} ${b.t})` };
      }
      const q = this.arith(K.SlashToken, a, b, inner, st, m);
      if (q.k !== "number") return no();
      return { k: "number", t: `(fp.roundToIntegral ${{ floor: "RTN", ceil: "RTP", trunc: "RTZ" }[name]} ${q.t})` };
    }
    const vs = e.arguments.map(numeric);
    const v = vs[0]!;
    if (isMath && (name === "min" || name === "max")) {
      return vs.slice(1).reduce((a0, b0) => {
        const [a, b] = this.unify(a0, b0, e, st, m);
        if (a.k === "int" && b.k === "int") return { k: "int", t: `(ite (${name === "min" ? "<=" : ">="} ${a.t} ${b.t}) ${a.t} ${b.t})` };
        if (a.k === "number" && b.k === "number") return { k: "number", t: `(js_f${name} ${a.t} ${b.t})` };
        return no();
      }, v);
    }
    if (vs.length !== 1) return no();
    if (isMath && name === "abs") {
      if (v.k === "int") return { k: "int", t: `(ite (>= ${v.t} 0) ${v.t} (- ${v.t}))` };
      if (v.k === "number") return { k: "number", t: `(fp.abs ${v.t})` };
    }
    if (isMath && intDiv) {
      if (v.k === "int") return v;
      if (v.k === "number") return { k: "number", t: `(fp.roundToIntegral ${{ floor: "RTN", ceil: "RTP", trunc: "RTZ" }[name]} ${v.t})` };
    }
    if (isMath && name === "round") {
      if (v.k === "int") return v;
      // Halves go up, also below zero. The fraction is exact, and Math.ceil keeps the sign of a zero.
      const [down, up] = ["RTN", "RTP"].map((r) => `(fp.roundToIntegral ${r} x)`);
      if (v.k === "number") return { k: "number", t: `(let ((x ${v.t})) (ite (fp.geq (fp.sub RNE x ${down}) ${smtDouble(0.5)}) ${up} ${down}))` };
    }
    if (!isMath && (v.k === "number" || v.k === "int")) {
      const isNum = v.k === "number";
      if (name === "isNaN") return { k: "bool", t: isNum ? `(fp.isNaN ${v.t})` : "false" };
      const finite = isNum ? `(not (or (fp.isNaN ${v.t}) (fp.isInfinite ${v.t})))` : "true";
      if (name === "isFinite") return { k: "bool", t: finite };
      if (name === "isSafeInteger") return { k: "bool", t: isNum ? `(and (fp.leq (fp.abs ${v.t}) ${smtDouble(Number(MAX_SAFE))}) (fp.eq ${v.t} (fp.roundToIntegral RTZ ${v.t})))` : inRange(v.t) };
      if (name === "isInteger") return { k: "bool", t: isNum ? `(and ${finite} (fp.eq ${v.t} (fp.roundToIntegral RTZ ${v.t})))` : "true" };
    }
    return no();
  }

  /** A length may be used among numbers. Another int may not: it can be -0, which is 0 as an int but not as a number. */
  private lengthAsNumber(e0: ts.Expression, v: Val): Val {
    const e = strip(e0);
    if (v.k !== "int" || !ts.isPropertyAccessExpression(e) || ts.isOptionalChain(e) || e.name.text !== "length") return v;
    const type = this.checker.getNonNullableType(this.checker.getTypeAtLocation(e.expression));
    return this.checker.isArrayType(type) || type.flags & ts.TypeFlags.StringLike ? { k: "number", t: /^\d+$/.test(v.t) ? smtDouble(Number(v.t)) : `((_ to_fp 11 53) RNE (to_real ${v.t}))` } : v;
  }

  /** Any value that fits. Each use gives another one. */
  private randomly(s: Sort, e: ts.Node, fits: (r: string) => string, st: State, m: Mode): Val {
    if (m.contract) throw new Unsupported(e, "a contract cannot use Math.random(); say what holds for every outcome");
    const v = this.freshVal(s, "random", st) as { t: string };
    st.facts.push(fits(v.t));
    st.summarized = true;
    return v as Val;
  }

  /** `String(x)`, where the result is exact. */
  private asText(v0: Val, at: ts.Node, st: State, m: Mode): Val {
    const v = this.as(v0, (x) => x.k === "int" || x.k === "string" || x.k === "bool", at, st, m);
    if (v.k === "string") return v;
    if (v.k === "bool") return { k: "string", t: `(ite ${v.t} "true" "false")` };
    if (v.k === "int") return v.lit !== undefined ? { k: "string", t: smtString(String(v.lit)) } : { k: "string", t: `(ite (< ${v.t} 0) (str.++ "-" (str.from_int (- ${v.t}))) (str.from_int ${v.t}))` };
    throw new Unsupported(at, `only int, boolean and string can be turned into text, not ${showSort(v)}`);
  }

  /** `parseInt(text, 10)`, for text that is a whole number and nothing else. Other text gives NaN or drops what follows the digits. */
  private parsed(e: ts.CallExpression, st: State, m: Mode): Val {
    if (m.quant || m.specBody) throw new Unsupported(e, "parseInt is not supported inside forall, exists or a spec function");
    const [x, base] = e.arguments;
    if (e.arguments.length !== 2 || !ts.isNumericLiteral(base!) || base.text !== "10") throw new Unsupported(e, "write parseInt(text, 10)");
    const s = this.str(x!, st, m), i = this.g.fresh("i"), c = `(str.at ${s} ${i})`, t = `(str.to_int ${s})`;
    const digits = `(and (<= 1 (str.len ${s}) 15) (forall ((${i} Int)) (=> (and (<= 0 ${i}) (< ${i} (str.len ${s}))) (and (str.<= "0" ${c}) (str.<= ${c} "9")))))`;
    // Nothing is proved in a contract, so there nothing is known about other text.
    if (m.contract) return { k: "int", t: `(ite ${digits} ${t} ${(this.anything({ k: "int" }, st, m) as { t: string }).t})` };
    this.prove("argument", `the text is 1 to 15 digits: ${e.getText()}`, e, digits, st);
    st.facts.push(`(<= 0 ${t} 999999999999999)`);
    return { k: "int", t };
  }
  /** Like `isGlobal`, also for what only the types of Node.js or a browser declare. */
  private isBuiltIn(e: ts.Identifier): boolean {
    const d = resolveSymbol(this.checker, e)?.declarations ?? [];
    return d.length > 0 && d.every((x) => this.g.p.program.isSourceFileDefaultLibrary(x.getSourceFile()) || /[\\/]@types[\\/]node[\\/]/.test(x.getSourceFile().fileName));
  }
  /** `structuredClone(x)`: the same contents, all of it new. */
  private cloned(e: ts.CallExpression, st: State, m: Mode): Val {
    if (m.contract) throw new Unsupported(e, "contracts cannot make objects; to say that two have the same contents, write equal(a, b)");
    const v = this.snapshot(this.eval(e.arguments[0]!, st, m), st.heap, e), sort = this.sortOfVal(v, st.heap);
    const parts: Sort[] = [], deep = new Set<Sort>();
    /** `own`: it can be changed through its own name, and is not just an item of an array. */
    const visit = (s: Sort, own: boolean): void => {
      if (s.k === "fn" || s.k === "opaque" || (s.k === "record" && s.cls !== undefined)) throw new Unsupported(e, `structuredClone does not keep a ${s.k === "record" ? `${s.name} object of its class` : showSort(s)}, so copy it another way`);
      if (s.k === "union") { s.alts.forEach((a) => visit(a, own)); return; }
      if (s.k !== "array" && s.k !== "map" && s.k !== "record") return;
      if (s.k === "record") this.whole(e, "copied");
      if (s.k === "array") { this.listCloned = true; this.wholeList(e); }
      parts.push(s);
      if (own) deep.add(s);
      if (s.k === "array") visit(s.elem, false);
      else if (s.k === "map") { if (s.val) visit(s.val, false); } else Object.values(s.fields).forEach((x) => visit(x, own));
    };
    visit(sort, true);
    for (const s of this.loose(v, sort, st.heap)) this.flow.copies.push({ at: e, sort: s, how: "copied" });
    // One object in two places stays one object in the copy, and then a change in one place shows in the other.
    parts.forEach((a, i) => parts.forEach((b, j) => {
      if (i !== j && deep.has(a) && (couldBe(a, b) || couldBe(b, a))) throw new Unsupported(e, "two parts of this could be the same object, and then they are in the copy too; copy each part by itself, as in { ...x, items: x.items.slice() }");
    }));
    return this.identifyAll(v, st);
  }

  /** Methods of strings and arrays. */
  private valueMethod(e: ts.CallExpression, f: ts.PropertyAccessExpression, st: State, m: Mode, alone: boolean, wanted?: Sort): Val {
    const name = f.name.text;
    const no = (): never => { throw new Unsupported(e, `call to '${f.getText()}' is not in the verified subset`); };
    // Only the built-in methods, never something of the same name.
    const decls = this.checker.getSymbolAtLocation(f.name)?.declarations ?? [];
    // A result without a type, as in ensures((r) => …), has no static type, so there is nothing there to confuse it with.
    const untyped = m.contract && !decls.length;
    if (!untyped && (!decls.length || !decls.every((d) => this.g.p.program.isSourceFileDefaultLibrary(d.getSourceFile())))) {
      throw new Unsupported(e, `'${f.getText()}' has no contract; add one, or wrap it in a trusted() function`);
    }
    const args = e.arguments;
    const made = strip(f.expression);
    if (name === "fill" && args.length === 1 && ts.isNewExpression(made) && this.isGlobal(made.expression, "Array") && made.arguments?.length === 1) {
      const n = this.int(made.arguments[0]!, st, m);
      if (!m.contract) this.prove("length", `array length is valid: ${made.getText()}`, made, `(<= 0 ${n} ${MAX_LENGTH})`, st);
      const declared = made.typeArguments?.[0] && sortOf(this.checker, made.typeArguments[0]);
      const mark = this.g.nextId;
      const v = declared ? this.evalAs(args[0]!, declared, st, m) : this.as(this.eval(args[0]!, st, m), (x) => isScalar(x), args[0]!, st, m);
      const elem = (declared ?? { k: v.k }) as Sort;
      const parts = this.stored(v, elem, mark, args[0]!, st, m), out = { ...(this.freshVal({ k: "array", elem }, "filled", st) as ArrayVal), len: n }, i = this.g.fresh("i");
      st.facts.push(...out.cols.map((c, j) => `(forall ((${i} Int)) (! (= (select ${c} ${i}) (ite (and (<= 0 ${i}) (< ${i} ${n})) ${parts[j]} (select ${this.beyond(elem, j)} ${i}))) :pattern ((select ${c} ${i}))))`));
      return this.made(out, st, m);
    }
    if (name === "toString" && args.length === 0) return this.asText(this.eval(f.expression, st, m), e, st, m);
    const target = this.typed(this.asList(this.eval(f.expression, st, m), f.expression, st, m, true), f.expression, st, m);
    const o = this.as(target, (x) => x.k === "string" || x.k === "array" || x.k === "map", f.expression, st, m);
    if (o.k === "map") return this.mapMethod(e, name, target, o, st, m, alone) ?? no();
    if (o.k === "string") {
      const s = o.t;
      if (args.length === 1) {
        if (name === "includes") return { k: "bool", t: `(str.contains ${s} ${this.str(args[0]!, st, m)})` };
        if (name === "startsWith") return { k: "bool", t: `(str.prefixof ${this.str(args[0]!, st, m)} ${s})` };
        if (name === "endsWith") return { k: "bool", t: `(str.suffixof ${this.str(args[0]!, st, m)} ${s})` };
        if (name === "indexOf") return { k: "int", t: `(str.indexof ${s} ${this.str(args[0]!, st, m)} 0)` };
        if (name === "charAt") return { k: "string", t: `(str.at ${s} ${this.int(args[0]!, st, m)})` };
      }
      if (name === "slice" && (args.length === 1 || args.length === 2)) {
        // A literal or a length is never negative, and str.substr already stops at the end, so clipping would only slow the solver.
        const place = (t: string) => (/^(\d+|\(str\.len [^\s()]+\))$/.test(t) ? t : `(js_clip ${t} (str.len ${s}))`);
        const from = place(this.int(args[0]!, st, m));
        const to = args[1] ? place(this.int(args[1], st, m)) : `(str.len ${s})`;
        return { k: "string", t: `(str.substr ${s} ${from} (- ${to} ${from}))` };
      }
      return this.text(e, name, s, st, m) ?? no();
    }
    if (o.k !== "array") return no();
    if (EACH.has(name)) return this.each(e, name, o, st, m, wanted);
    if (name === "slice" && args.length <= 2) {
      const from = args[0] ? `(js_clip ${this.int(args[0], st, m)} ${o.len})` : "0";
      const to = args[1] ? `(js_clip ${this.int(args[1], st, m)} ${o.len})` : o.len;
      if (args.length === 0) return this.made({ ...o }, st, m);
      if (m.quant || m.specBody) return no();
      // A new array described item by item, which the solver handles better than a shifted function.
      const copy = this.freshVal({ k: "array", elem: o.elem }, "slice", st) as ArrayVal;
      const i = this.g.fresh("i");
      st.facts.push(`(= ${copy.len} (ite (> ${to} ${from}) (- ${to} ${from}) 0))`);
      st.facts.push(`(forall ((${i} Int)) (! (=> (and (<= 0 ${i}) (< ${i} ${copy.len})) ${and(copy.cols.map((c, n) => `(= (select ${c} ${i}) (select ${o.cols[n]} (+ ${from} ${i})))`))}) ${copy.cols.map((c) => `:pattern ((select ${c} ${i}))`).join(" ")}))`);
      return this.made(copy, st, m);
    }
    if (name === "join" && args.length <= 1) {
      if (o.elem.k !== "string") throw new Unsupported(e, "join works on arrays of strings here");
      if (m.quant || m.specBody) throw new Unsupported(e, "join is not supported inside forall, exists or a spec function");
      const separator = args[0] ? this.str(args[0], st, m) : '","', t = this.joined(o, separator);
      st.facts.push(`(=> (= ${o.len} 0) (= ${t} ""))`, `(=> (= ${o.len} 1) (= ${t} (select ${o.cols[0]} 0)))`);
      return { k: "string", t };
    }
    if (name === "sort") return this.sort(e, target, o, st, m, alone);
    if (name === "push" || name === "pop") {
      if (m.contract || !alone) throw new Unsupported(e, `${name} changes the array, so use it in a statement of its own`);
      if (target.k !== "ref") throw new Unsupported(e, "this array was not made here and is not listed in modifies(...), so it cannot be changed");
      this.touch(target.id, "items");
      this.touch(target.id, "length");
      if (name === "push" && args.length === 1) {
        const mark = this.g.nextId, v = this.stored(this.evalAs(args[0]!, o.elem, st, m), o.elem, mark, args[0]!, st, m);
        const now = this.view(target, st.heap) as ArrayVal;
        this.prove("length", `array length stays valid: ${e.getText()}`, e, `(< ${now.len} ${MAX_LENGTH})`, st);
        const next: ArrayVal = { ...now, cols: now.cols.map((c, i) => `(store ${c} ${now.len} ${v[i]})`), len: `(+ ${now.len} 1)` };
        st.heap.set(target.id, next);
        this.recount(now, next, undefined, v, st);
        return { k: "int", t: `(+ ${now.len} 1)` };
      }
      if (name === "pop" && args.length === 0) {
        const some = `(> ${o.len} 0)`;
        // The slot is emptied too, or a contract could still see what was there.
        const next: ArrayVal = { ...o, cols: o.cols.map((c, i) => `(store ${c} (- ${o.len} 1) (select ${this.beyond(o.elem, i)} (- ${o.len} 1)))`), len: `(ite ${some} (- ${o.len} 1) 0)` };
        st.heap.set(target.id, next);
        if (this.counts) st.facts.push(`(=> ${some} (= ${this.bag(next)} ${this.more(this.bag(o), o.cols.map((c) => `(select ${c} (- ${o.len} 1))`), -1)}))`);
        return this.maybe(some, itemAt(o, `(- ${o.len} 1)`), e, st, m);
      }
    }
    return no();
  }
  /**
   * `xs.sort((a, b) => key(a) - key(b))`, or `key(b) - key(a)` to go down. JavaScript promises a stable result if the
   * function orders the items consistently, which any int key does.
   */
  private sort(e: ts.CallExpression, target: Val, xs: ArrayVal, st: State, m: Mode, alone: boolean): Val {
    if (m.contract || (!alone && target.k === "ref" && [...st.env.values()].some((v) => this.refsIn(v, st.heap).has(target.id)))) throw new Unsupported(e, "sort changes the array, so use it in a statement of its own");
    if (target.k !== "ref") throw new Unsupported(e, "this array was not made here and is not listed in modifies(...), so it cannot be sorted; sort a copy, as in xs.slice().sort(…)");
    const how = (): never => { throw new Unsupported(e.arguments[0] ?? e, "write the order as a difference of two int keys, as in xs.sort((a, b) => a.age - b.age)"); };
    const maybe = (s: Sort): boolean => s.k === "undefined" || s.k === "void" || s.k === "opaque" || (s.k === "union" && s.alts.some(maybe));
    if (maybe(xs.elem)) throw new Unsupported(e, "undefined goes last without asking the function, so items that may be undefined cannot be sorted here; sort objects that hold them, or use sortBy from tsproof/std");
    const text = !e.arguments.length && xs.elem.k === "string";
    if (!e.arguments.length && !text) throw new Unsupported(e, "without a function, sort compares items as text, so 10 comes before 9; write xs.sort((a, b) => a - b)");
    if (e.arguments.length > 1) return how();
    if (text) return this.sorted(e, target, xs, true, (item) => (item as { t: string }).t, "str.<=", st);
    const f = this.callback(e.arguments[0], 2, e), body = strip(f.body);
    if (f.invariants.length || f.params.length !== 2 || !ts.isBinaryExpression(body) || body.operatorToken.kind !== K.MinusToken) return how();
    const [a, b] = f.params as [ts.Symbol, ts.Symbol];
    const uses = (n: ts.Node, s: ts.Symbol): boolean => (ts.isIdentifier(n) && resolveSymbol(this.checker, n) === s) || !!ts.forEachChild(n, (c) => uses(c, s) || undefined);
    // The same key on both sides: the two only differ in which item they read.
    const same = (n: ts.Node, own: ts.Symbol): string => (ts.isIdentifier(n) && resolveSymbol(this.checker, n) === own ? "#" : n.getChildCount() ? n.getChildren().map((c) => same(c, own)).join(" ") : n.getText());
    const up = uses(body.left, a), [left, right] = up ? [a, b] : [b, a];
    if (uses(body.left, right) || uses(body.right, left) || same(strip(body.left), left) !== same(strip(body.right), right)) return how();
    return this.sorted(e, target, xs, up, (item, s, i) => {
      const known = new Set(this.out.decls.keys());
      s.facts.push(`(and (<= 0 ${i}) (< ${i} ${xs.len}))`, ...this.known(item));
      s.env.set(left, item);
      const k = this.as(this.eval(body.left, s, CODE), () => true, body.left, s, CODE);
      if (k.k !== "int") return how();
      if ([...this.out.decls.keys()].some((d) => !known.has(d) && !this.positions.has(d))) throw new Unsupported(body, "this key is too complex; work it out first and keep it in the items");
      return k.t;
    }, "<=", st);
  }

  /** Puts the items of `target` in the order of their keys, and says where each one came from and went. */
  private sorted(e: ts.CallExpression, target: Val & { k: "ref" }, xs: ArrayVal, up: boolean, key: (item: Val, st: State, i: string) => string, most: string, st: State): Val {
    const at = (v: ArrayVal, name: string): { i: string; key: string } => {
      const i = this.g.fresh(name);
      this.positions.add(i);
      this.out.decls.set(i, "Int");
      return { i, key: key(itemAt(v, i), fork(st), i) };
    };
    at(xs, "at"); // Checks the key for every item there is.
    const goals = this.out.obligations.length, id = target.id;
    const out = this.freshVal({ k: "array", elem: xs.elem }, "sorted", st) as ArrayVal, p = at(out, "p"), q = at(out, "q");
    this.out.obligations.length = goals;
    const [from, to, i] = ["from", "to", "i"].map((n) => this.g.fresh(n)) as [string, string, string], source = xs.cols.map(() => this.g.fresh("source")), types = leaves(xs.elem);
    this.out.decls.set(from, "(Array Int Int)");
    this.out.decls.set(to, "(Array Int Int)");
    source.forEach((c, n) => this.out.decls.set(c, `(Array Int ${types[n]})`));
    const inside = (t: string): string => `(<= 0 ${t}) (< ${t} ${xs.len})`, was = `(select ${from} ${i})`, went = `(select ${to} ${i})`, item = (c: string, n: string): string => `(select ${c} ${n})`;
    const pair = out.cols.map((c) => `:pattern (${item(c, p.i)} ${item(c, q.i)})`).join(" ");
    st.facts.push(
      `(= ${out.len} ${xs.len})`, ...source.map((c, n) => `(= ${c} ${xs.cols[n]})`),
      `(forall ((${i} Int)) (! (=> (and ${inside(i)}) (and ${inside(was)} (= (select ${to} ${was}) ${i}) ${out.cols.map((c, n) => `(= ${item(c, i)} ${item(source[n]!, was)})`).join(" ")})) ${out.cols.map((c) => `:pattern (${item(c, i)})`).join(" ")} :pattern (${was})))`,
      `(forall ((${i} Int)) (! (=> (and ${inside(i)}) (and ${inside(went)} (= (select ${from} ${went}) ${i}))) ${source.map((c) => `:pattern (${item(c, i)})`).join(" ")} :pattern (${went})))`,
      `(forall ((${p.i} Int) (${q.i} Int)) (! (=> (and (<= 0 ${p.i}) (< ${p.i} ${q.i}) (< ${q.i} ${xs.len})) (and (${most} ${up ? `${p.key} ${q.key}` : `${q.key} ${p.key}`}) (=> (= ${p.key} ${q.key}) (< (select ${from} ${p.i}) (select ${from} ${q.i}))))) ${pair}))`,
    );
    if (this.counts) this.columns(out).forEach((c, n) => st.facts.push(`(= ${this.bag(c)} ${this.bag(this.columns(xs)[n]!)})`));
    st.heap.set(id, out);
    this.touch(id, "items");
    return target;
  }

  /** String methods that the solver has no exact match for. */
  private text(e: ts.CallExpression, name: string, s: string, st: State, m: Mode): Val | undefined {
    const args = e.arguments;
    const plain = (why: string): void => { if (m.quant || m.specBody) throw new Unsupported(e, `${name} is not supported inside forall, exists or a spec function${why}`); };
    const need = (message: string, goal: string): void => { if (!m.contract) this.prove("argument", `${message}: ${e.getText()}`, e, goal, st); };
    if (name === "split" && args.length === 1) {
      if (m.contract) throw new Unsupported(e, "split is not supported in contracts; say what joining the parts gives, as in r.join(separator) === text");
      const separator = this.str(args[0]!, st, m), out = this.freshVal({ k: "array", elem: { k: "string" } }, "parts", st) as ArrayVal, i = this.g.fresh("i"), part = `(select ${out.cols[0]} ${i})`;
      need("the separator is not empty", `(not (= ${separator} ""))`);
      st.facts.push(
        // No engine has strings of more than 2^31 characters, so the parts always leave room for more items.
        `(<= 1 ${out.len} (+ (str.len ${s}) 1))`, `(<= ${out.len} 2147483648)`, `(= ${this.joined(out, separator)} ${s})`, `(= (= ${out.len} 1) (not (str.contains ${s} ${separator})))`, `(=> (= ${out.len} 1) (= (select ${out.cols[0]} 0) ${s}))`,
        `(forall ((${i} Int)) (! (=> (and (<= 0 ${i}) (< ${i} ${out.len})) (and (not (str.contains ${part} ${separator})) (<= (str.len ${part}) (str.len ${s})))) :pattern (${part})))`,
      );
      return this.made(out, st, m);
    }
    if (name === "lastIndexOf" && args.length === 1) {
      plain("");
      const p = this.str(args[0]!, st, m), t = `(js_lastindex ${s} ${p})`;
      st.facts.push(`(ite (= ${p} "") (= ${t} (str.len ${s})) (ite (str.contains ${s} ${p}) (and (<= 0 ${t}) (<= (+ ${t} (str.len ${p})) (str.len ${s})) (= (str.substr ${s} ${t} (str.len ${p})) ${p}) (not (str.contains (str.substr ${s} (+ ${t} 1) (- (str.len ${s}) (+ ${t} 1))) ${p}))) (= ${t} (- 1))))`);
      return { k: "int", t };
    }
    if ((name === "replace" || name === "replaceAll") && args.length === 2) {
      const from = this.eval(args[0]!, st, m), to = this.eval(args[1]!, st, m);
      if (from.k !== "string" || to.k !== "string") throw new Unsupported(e, `${name} takes two strings here`);
      // `$&` and similar have a meaning of their own in the new text.
      if (to.lit === undefined || String(to.lit).includes("$")) {
        if (m.contract) throw new Unsupported(e, `in a contract, the new text for ${name} must be a literal without '$'`);
        need("the new text has no '$', which has a special meaning", `(not (str.contains ${to.t} "\\u{24}"))`);
      }
      if (name === "replace") return { k: "string", t: `(str.replace ${s} ${from.t} ${to.t})` };
      if (!from.lit) {
        if (m.contract) throw new Unsupported(e, "in a contract, the text to look for must be a literal that is not empty");
        need("the text to look for is not empty", `(not (= ${from.t} ""))`);
      }
      return { k: "string", t: `(str.replace_all ${s} ${from.t} ${to.t})` };
    }
    if (name === "charCodeAt" && args.length === 1) {
      plain("; compare charAt(i) instead");
      const i = this.int(args[0]!, st, m), inside = `(and (<= 0 ${i}) (< ${i} (str.len ${s})))`, t = `(str.to_code (str.at ${s} ${i}))`;
      if (m.contract) throw new Unsupported(e, "charCodeAt is not supported in contracts; compare charAt(i) instead");
      this.prove("bounds", `index in range: ${e.getText()}`, e, inside, st);
      st.facts.push(`(<= 0 ${t} 65535)`);
      return { k: "int", t };
    }
    if (name === "repeat" && args.length === 1) {
      const n = this.int(args[0]!, st, m);
      need("the count is not negative", `(<= 0 ${n})`);
      return { k: "string", t: `(js_repeat ${s} ${n})` };
    }
    if ((name === "padStart" || name === "padEnd") && (args.length === 1 || args.length === 2)) {
      const missing = `(- ${this.int(args[0]!, st, m)} (str.len ${s}))`, fill = args[1] ? this.str(args[1], st, m) : smtString(" ");
      const extra = `(str.substr (js_repeat ${fill} ${missing}) 0 ${missing})`;
      return { k: "string", t: name === "padStart" ? `(str.++ ${extra} ${s})` : `(str.++ ${s} ${extra})` };
    }
    if ((name === "trim" || name === "trimStart" || name === "trimEnd") && args.length === 0) {
      plain("");
      const cut = (x: string, start: boolean): string => {
        const t = `(${start ? "js_trimstart" : "js_trimend"} ${x})`, gone = `(- (str.len ${x}) (str.len ${t}))`;
        const edge = `(str.at ${t} ${start ? "0" : `(- (str.len ${t}) 1)`})`, off = start ? `(str.substr ${x} 0 ${gone})` : `(str.substr ${x} (str.len ${t}) ${gone})`;
        st.facts.push(`(= ${x} ${start ? `(str.++ ${off} ${t})` : `(str.++ ${t} ${off})`})`, `(str.in_re ${off} (re.* ${SPACE}))`, `(not (str.in_re ${edge} ${SPACE}))`, `(<= (str.len ${t}) (str.len ${x}))`);
        return t;
      };
      if (name !== "trim") return { k: "string", t: cut(s, name === "trimStart") };
      const t = cut(cut(s, true), false);
      // Both follow from the two cuts, but take the solver several steps.
      st.facts.push(`(str.contains ${s} ${t})`, `(not (str.in_re (str.at ${t} 0) ${SPACE}))`);
      return { k: "string", t };
    }
    if ((name === "toUpperCase" || name === "toLowerCase") && args.length === 0) {
      plain("");
      // Outside ASCII one character can become several, by rules the solver does not know.
      const ascii = `(str.in_re ${s} ${ASCII})`, up = name === "toUpperCase", t = `(${up ? "js_upper" : "js_lower"} ${s})`, i = this.g.fresh("i");
      need("the text is ASCII", ascii);
      // For one character, how the result compares with others. The solver does not work this out from the codes.
      const [a, z, b, y] = up ? ["a", "z", "A", "Z"] : ["A", "Z", "a", "z"], one = `(= (str.len ${s}) 1)`, changes = `(and (str.<= "${a}" ${s}) (str.<= ${s} "${z}"))`;
      st.facts.push(`(=> (and ${ascii} ${one}) (and (= (str.len ${t}) 1) (or (str.< ${t} "${a}") (str.< "${z}" ${t})) (ite ${changes} (and (str.<= "${b}" ${t}) (str.<= ${t} "${y}")) (= ${t} ${s}))))`);
      st.facts.push(`(=> ${ascii} (and (= (str.len ${t}) (str.len ${s})) (forall ((${i} Int)) (! (=> (and (<= 0 ${i}) (< ${i} (str.len ${s}))) (= (str.at ${t} ${i}) (${up ? "js_up1" : "js_low1"} (str.at ${s} ${i})))) :pattern ((str.at ${t} ${i}))))))`);
      return { k: "string", t };
    }
    return undefined;
  }

  // ---- statements ----

  block(stmts: readonly ts.Statement[], st: State): Outcome[] {
    let live: State[] = [st];
    const done: Outcome[] = [];
    for (const s of stmts) {
      const next: State[] = [];
      for (const l of live) for (const o of this.stmt(s, l)) o.how === "next" ? next.push(o.st) : done.push(o);
      live = next;
      if (live.length + done.length > MAX_PATHS) throw new Unsupported(s, `more than ${MAX_PATHS} paths; split the function up`);
      if (live.length === 0) break;
    }
    return [...done, ...live.map((l): Outcome => ({ how: "next", st: l }))];
  }

  stmt(s: ts.Statement, st: State): Outcome[] {
    const next: Outcome[] = [{ how: "next", st }];
    if (ts.isBlock(s)) return this.block(s.statements, st);
    if (ts.isEmptyStatement(s)) return next;
    if (ts.isVariableStatement(s)) { this.declare(s.declarationList, st); return next; }
    if (isSuperCall(s) && s === this.fn.body[0]) {
      this.above(s.expression, st);
      return next;
    }
    if (ts.isExpressionStatement(s)) {
      const c = contractName(this.checker, s.expression);
      if (c === "assert" || c === "assume") {
        const arg = (s.expression as ts.CallExpression).arguments[0]!;
        const goal = this.bool(arg, st, CONTRACT);
        if (c === "assert") this.prove("assert", arg.getText(), arg, goal, st);
        else {
          st.facts.push(goal);
          if (!this.out.assumptions.includes(arg)) this.out.assumptions.push(arg);
        }
        return next;
      }
      if (c === "invariant" || c === "decreases") throw new Unsupported(s, `${c}(...) must come first in ${c === "invariant" ? "a loop" : "a function or loop"} body`);
      if (c) throw new Unsupported(s, `${c}(...) must come first in a function body`);
      this.effect(s.expression, st);
      return next;
    }
    if (ts.isIfStatement(s)) {
      const c = this.bool(s.expression, st, CODE);
      const a = fork(st), b = fork(st);
      a.facts.push(c);
      b.facts.push(`(not ${c})`);
      return [...this.stmt(s.thenStatement, a), ...(s.elseStatement ? this.stmt(s.elseStatement, b) : [{ how: "next", st: b } as Outcome])];
    }
    if (ts.isReturnStatement(s)) {
      if (!s.expression) {
        if (this.fn.ret.k !== "void" && !ts.isConstructorDeclaration(this.fn.node)) throw new Unsupported(s, "return needs a value");
        return [{ how: "return", st, val: { k: "void" }, node: s }];
      }
      if (ts.isConstructorDeclaration(this.fn.node)) throw new Unsupported(s, "a constructor cannot return a value");
      if (this.fn.gives) {
        if (strip(s.expression) !== this.fn.gives.node) throw new Unsupported(s, "a function that returns one with its own contract needs a single return, at the end");
        return [{ how: "return", st, val: this.probing ? { k: "void" } : this.handOver(s, st), node: s }];
      }
      if (this.fn.ret.k === "fn") {
        const f = strip(s.expression);
        if (ts.isArrowFunction(f)) {
          if (ts.isBlock(f.body)) throw new Unsupported(f, "give this function a contract of its own, as in (x: int): int => { total(); ensures((r: int) => …); … }, or write it as a single expression");
          for (const [n, v] of this.captured(f, st)) if ([...this.refsIn(v, st.heap)].some((id) => this.entryHeap.has(id))) throw new Unsupported(f, `callers can still change '${n.name}', so a function that is returned cannot use it; use a copy`);
        }
      }
      this.effectful = strip(s.expression);
      return [{ how: "return", st, val: this.evalAs(s.expression, this.fn.ret, st, CODE), node: s }];
    }
    if (ts.isThrowStatement(s)) {
      if (this.tries.length || this.fn.throws.length) this.error(s.expression, st);
      this.raise(st, s, "this throw is never reached");
      return [];
    }
    if (ts.isTryStatement(s)) return this.attempt(s, st);
    if (ts.isBreakStatement(s) && !s.label) return [{ how: "break", st }];
    if (ts.isContinueStatement(s) && !s.label) return [{ how: "continue", st }];
    if (ts.isWhileStatement(s)) return this.loop(s, s.expression, undefined, st);
    if (ts.isForStatement(s)) {
      if (s.initializer) {
        if (ts.isVariableDeclarationList(s.initializer)) this.declare(s.initializer, st);
        else this.effect(s.initializer, st);
      }
      return this.loop(s, s.condition, s.incrementor, st);
    }
    if (ts.isForOfStatement(s)) return this.forOf(s, st);
    if (ts.isSwitchStatement(s)) return this.switch(s, st);
    throw new Unsupported(s, `${K[s.kind]} is not in the verified subset`);
  }

  declare(list: ts.VariableDeclarationList, st: State): void {
    if (!(list.flags & ts.NodeFlags.BlockScoped)) throw new Unsupported(list, "use let or const instead of var");
    for (const d of list.declarations) {
      if (!d.initializer) throw new Unsupported(d, "variables need an initial value");
      const all = this.together(d.initializer, st);
      if (all) {
        const names = d.name;
        if (d.type || !ts.isArrayBindingPattern(names) || names.elements.length > all.length || names.elements.some((x) => !ts.isOmittedExpression(x) && (!!x.dotDotDotToken || !!x.initializer))) throw new Unsupported(d, "name each result, as in const [a, b] = await Promise.all([…])");
        names.elements.forEach((x, i) => { if (!ts.isOmittedExpression(x)) this.bind(x.name, all[i]!, st); });
        continue;
      }
      this.effectful = strip(d.initializer);
      const v = d.type ? this.evalAs(d.initializer, sortOf(this.checker, d.type), st, CODE) : this.eval(d.initializer, st, CODE);
      this.bind(d.name, v, st);
    }
  }

  /** Give names to a value or, with `{ x, y }` and `[a, b]`, to its parts. */
  private bind(name: ts.BindingName, v: Val, st: State): void {
    if (ts.isIdentifier(name)) { st.env.set(this.checker.getSymbolAtLocation(name)!, v); return; }
    name.elements.forEach((x, i) => {
      if (ts.isOmittedExpression(x)) return;
      if (x.dotDotDotToken) throw new Unsupported(x, "'...' is not supported when destructuring");
      const otherwise = x.initializer;
      let part: Val;
      if (ts.isObjectBindingPattern(name)) {
        const key = x.propertyName ?? x.name;
        if (!ts.isIdentifier(key)) throw new Unsupported(x, "only plain property names are supported when destructuring");
        part = this.field(v, key.text, x, name, st, CODE);
      } else {
        const xs = this.as(v, (a) => a.k === "array", name, st, CODE);
        if (xs.k !== "array") throw new Unsupported(name, `only arrays can be destructured with [ ], not ${showSort(xs)}`);
        if (otherwise) {
          const inside = `(< ${i} ${xs.len})`;
          const there = this.under(inside, st, (s) => this.item(xs, String(i), x, s, CODE));
          const missing = this.under(`(not ${inside})`, st, (s) => this.evalAs(otherwise, xs.elem, s, CODE));
          this.bind(x.name, this.ite(inside, there, missing, x, st, CODE), st);
          return;
        }
        part = this.item(xs, String(i), x, st, CODE);
      }
      this.bind(x.name, otherwise ? this.orElse(part, otherwise, x, st) : part, st);
    });
  }

  /** A default is used for undefined only, not for null. */
  private orElse(v: Val, otherwise: ts.Expression, at: ts.Node, st: State): Val {
    if (v.k === "undefined") return this.eval(otherwise, st, CODE);
    const none = v.k === "union" ? v.alts.flatMap((a, i) => (a.k === "undefined" || (a.k === "absent" && a.sort.k === "undefined") ? [i] : [])) : [];
    if (v.k !== "union" || none.length === 0) return v;
    const c = anyOf(none.map((i) => `(= ${v.tag} ${i})`));
    const b = this.under(c, st, (s) => this.eval(otherwise, s, CODE));
    const kept = this.under(`(not ${c})`, st, (s) => this.pick(v, v.alts.flatMap((_, i) => (none.includes(i) ? [] : [i])), at, s, CODE));
    return this.ite(c, b, kept, at, st, CODE);
  }

  /** Assignments, ++/-- and calls made for their contract. */
  effect(e0: ts.Expression, st: State): void {
    const e = strip(e0);
    if (ts.isAwaitExpression(e)) {
      if (this.together(e, st)) return;
      this.effectful = e;
      this.eval(e, st, CODE);
      return;
    }
    if (ts.isCallExpression(e)) {
      this.effectful = e;
      this.eval(e, st, CODE);
      return;
    }
    if ((ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) && (e.operator === K.PlusPlusToken || e.operator === K.MinusMinusToken)) {
      const op = e.operator === K.PlusPlusToken ? K.PlusToken : K.MinusToken;
      const old = this.eval(e.operand, st, CODE);
      this.assign(e.operand, this.arith(op, old, { k: "int", t: "1", lit: 1 }, e, st, CODE), st);
      return;
    }
    if (ts.isDeleteExpression(e)) {
      const t = strip(e.expression);
      if (!ts.isElementAccessExpression(t) && !ts.isPropertyAccessExpression(t)) throw new Unsupported(e, "this cannot be deleted");
      const o = this.eval(t.expression, st, CODE), now = this.view(o, st.heap);
      if (now.k !== "map" || !now.dict) throw new Unsupported(e, "delete works on dictionaries, such as Record<string, int>");
      if (o.k !== "ref") throw new Unsupported(e, `'${t.expression.getText()}' is not made here or listed in modifies(...), so it cannot be changed`);
      this.touch(o.id, "entries");
      this.drop(o.id, now, ts.isPropertyAccessExpression(t) ? smtString(t.name.text) : this.str(t.argumentExpression, st, CODE), st);
      return;
    }
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind;
      if (op === K.EqualsToken) {
        const target = strip(e.left);
        const key = ts.isPropertyAccessExpression(target) ? this.g.p.setters.get(resolveSymbol(this.checker, target.name)!) : undefined, setter = key && this.g.p.fns.get(key);
        if (setter) {
          if (setter.error) throw new Unsupported(e, `'${setter.name}' is not usable: ${setter.error.message}`);
          const owner = (target as ts.PropertyAccessExpression).expression;
          this.invoke(setter, [owner, e.right], true, e, st, CODE, true);
          return;
        }
        const local = ts.isIdentifier(target) ? st.env.get(resolveSymbol(this.checker, target)!) : undefined;
        if (local) this.effectful = strip(e.right);
        const mark = this.g.nextId;
        // An object or array written here takes the type of the item it replaces.
        const items = ts.isElementAccessExpression(target) || ts.isPropertyAccessExpression(target) ? this.view(this.eval(target.expression, st, CODE), st.heap) : undefined;
        const owner = ts.isPropertyAccessExpression(target) ? this.view(this.eval(target.expression, st, CODE), st.heap) : undefined;
        const held = owner?.k === "record" && Object.hasOwn(owner.fields, (target as ts.PropertyAccessExpression).name.text) ? this.sortOfVal(owner.fields[(target as ts.PropertyAccessExpression).name.text]!, st.heap) : undefined;
        const want = held && holdsAggregate(held) ? held : local ? this.sortOfVal(local, st.heap) : items?.k === "array" ? items.elem : items?.k === "map" && items.dict ? items.val : undefined;
        const v = want ? this.evalAs(e.right, want, st, CODE) : this.eval(e.right, st, CODE);
        return this.assign(e.left, v, st, mark, e.right);
      }
      const base = COMPOUND.get(op);
      if (base) {
        const old = this.eval(e.left, st, CODE);
        return this.assign(e.left, this.arith(this.g.mutation?.node === e ? this.g.mutation.op! : base, old, this.eval(e.right, st, CODE), e, st, CODE), st);
      }
    }
    throw new Unsupported(e, "this expression has no supported effect");
  }

  /** `dictionary[key] = value`. */
  private write(o: Val, now: MapVal, key: string, v: Val, t: ts.ElementAccessExpression | ts.PropertyAccessExpression, mark: number, from: ts.Expression | undefined, st: State): void {
    if (o.k !== "ref") throw new Unsupported(t, `'${t.expression.getText()}' is not made here or listed in modifies(...), so it cannot be changed`);
    // Writing this one changes the prototype and adds no entry.
    this.ownName(now, key, t, st, CODE, ["__proto__"]);
    st.heap.set(o.id, this.put(now, key, this.stored(v, now.val!, mark, from ?? t, st, CODE)));
    this.touch(o.id, "entries");
  }
  /** Take a key out, and say whether it was there. */
  private drop(id: number, v: MapVal, key: string, st: State): string {
    const was = `(select ${v.has} ${key})`, has = this.g.fresh("has"), none = v.val ? blank(v.val) : [];
    // Nothing may be left behind that would make two equal maps differ.
    const next: MapVal = { ...v, has, cols: v.cols.map((c, i) => `(store ${c} ${key} ${none[i]})`), size: `(ite ${was} (- ${v.size} 1) ${v.size})` };
    st.heap.set(id, next);
    this.out.decls.set(has, leaves(this.sortOfVal(v, st.heap))[0]!);
    st.facts.push(`(= ${has} (store ${v.has} ${key} false))`, this.counted(next));
    return was;
  }

  private inLoop = 0;
  /**
   * `const s = …; this.items = s` gives the object away if nothing else refers to it. The name cannot be used
   * after that, so nothing can change it unseen. Inside a loop the next pass would still have the name.
   */
  private moved(from: ts.Expression | undefined, v: Val, st: State): boolean {
    const e = from && strip(from), s = e && ts.isIdentifier(e) ? resolveSymbol(this.checker, e) : undefined;
    if (!s || !st.env.has(s) || this.inLoop) return false;
    const own = this.refsIn(v, st.heap), others = new Set<number>(this.entryHeap.keys());
    for (const [name, x] of st.env) if (name !== s) this.refsIn(x, st.heap, others);
    for (const [id, x] of st.heap) if (!own.has(id)) this.refsIn(x, st.heap, others);
    if ([...own].some((id) => others.has(id))) return false;
    st.env.delete(s);
    return true;
  }

  assign(target: ts.Expression, v: Val, st: State, mark = this.g.nextId, from?: ts.Expression): void {
    const t = strip(target);
    const owned = "is not made here or listed in modifies(...), so it cannot be changed";
    if (ts.isElementAccessExpression(t)) {
      const a = this.eval(t.expression, st, CODE);
      const now = this.view(a, st.heap);
      if (now.k === "map" && now.dict) return this.write(a, now, this.str(t.argumentExpression, st, CODE), v, t, mark, from, st);
      if (now.k !== "array") throw new Unsupported(t, "only array items and dictionary entries can be assigned this way");
      if (a.k !== "ref") throw new Unsupported(t, `'${t.expression.getText()}' ${owned}`);
      const i = this.int(t.argumentExpression, st, CODE);
      this.prove("bounds", `index in range: ${t.getText()}`, t, `(and (<= 0 ${i}) (< ${i} ${now.len}))`, st);
      const x = this.stored(v, now.elem, mark, from ?? t, st, CODE);
      const next: ArrayVal = { ...now, cols: now.cols.map((c, n) => `(store ${c} ${i} ${x[n]})`) };
      st.heap.set(a.id, next);
      this.recount(now, next, now.cols.map((c) => `(select ${c} ${i})`), x, st);
      this.touch(a.id, "items");
      return;
    }
    if (ts.isPropertyAccessExpression(t)) {
      const o = this.eval(t.expression, st, CODE);
      const now = this.view(o, st.heap);
      const f = t.name.text;
      if (this.g.p.setters.has(resolveSymbol(this.checker, t.name)!)) throw new Unsupported(t, `'${f}' has a setter, so write it out, as in x.${f} = x.${f} + 1`);
      if (now.k === "map" && now.dict) return this.write(o, now, smtString(f), v, t, mark, from, st);
      if (now.k !== "record" || !Object.hasOwn(now.fields, f)) throw new Unsupported(t, `'${t.getText()}' cannot be assigned`);
      if (o.k !== "ref") throw new Unsupported(t, `'${t.expression.getText()}' ${owned}`);
      const s = this.sortOfVal(now.fields[f]!, st.heap);
      const x = this.coerce(v, s, t, st, CODE);
      if (holdsAggregate(s) && [...this.refsIn(x, st.heap)].some((id) => id < mark) && !this.moved(from, x, st)) throw new Unsupported(from ?? t, "this could still be changed under its other name; put a copy in, such as { ...item } or items.slice()");
      st.heap.set(o.id, { ...now, fields: { ...now.fields, [f]: x } });
      this.touch(o.id, f);
      return;
    }
    if (!ts.isIdentifier(t)) throw new Unsupported(t, "this cannot be assigned");
    const s = resolveSymbol(this.checker, t)!;
    const old = st.env.get(s);
    if (!old) throw new Unsupported(t, `'${t.text}' is not a local variable`);
    // A `let` that began as an integer literal is an int; it keeps that sort.
    const next = this.coerce(v, this.sortOfVal(old, st.heap), t, st, CODE);
    if (this.loopVars.has(s) && this.refsIn(next, st.heap).size) {
      throw new Unsupported(t, `'${t.text}' would point to a different changeable array or object on each pass; change its contents instead`);
    }
    st.env.set(s, next);
  }

  /** Cases are tried in order; a match runs from there to the end, falling through until a break. */
  switch(s: ts.SwitchStatement, st: State): Outcome[] {
    const { clauses } = s.caseBlock;
    const subject = this.eval(s.expression, st, CODE);
    const runFrom = (i: number, from: State): Outcome[] =>
      this.block(clauses.slice(i).flatMap((c) => [...c.statements]), from).map((o) => (o.how === "break" ? { how: "next", st: o.st } : o));
    const out: Outcome[] = [];
    // `rest` is the state in which no case so far has matched.
    const rest = fork(st);
    clauses.forEach((c, i) => {
      if (!ts.isCaseClause(c)) return;
      const hit = this.equal(subject, this.eval(c.expression, rest, CODE), c.expression, rest, CODE);
      const matched = fork(rest);
      matched.facts.push(hit);
      rest.facts.push(`(not ${hit})`);
      out.push(...runFrom(i, matched));
    });
    // The default clause runs only when nothing matched, wherever it is written.
    const fallback = clauses.findIndex(ts.isDefaultClause);
    out.push(...(fallback < 0 ? [{ how: "next", st: rest } as Outcome] : runFrom(fallback, rest)));
    return out;
  }

  forOf(s: ts.ForOfStatement, st: State): Outcome[] {
    if (s.awaitModifier) throw new Unsupported(s, "for await is not supported");
    const d = ts.isVariableDeclarationList(s.initializer) && s.initializer.flags & ts.NodeFlags.BlockScoped ? s.initializer.declarations[0] : undefined;
    if (!d) throw new Unsupported(s.initializer, "write for (const item of array)");
    // `for (const [i, item] of xs.entries())` is the same loop, with a name for the position.
    const call = strip(s.expression);
    const entries = ts.isCallExpression(call) && ts.isPropertyAccessExpression(call.expression) && !call.questionDotToken && !call.expression.questionDotToken
      && call.expression.name.text === "entries" && call.arguments.length === 0 ? call.expression.expression : undefined;
    let name: ts.BindingName = d.name, position: ts.Symbol | undefined;
    const pair = (use: string): [ts.Identifier, ts.Identifier] => {
      const parts = ts.isArrayBindingPattern(name) ? name.elements.map((x) => (ts.isBindingElement(x) && !x.dotDotDotToken && !x.initializer && ts.isIdentifier(x.name) ? x.name : undefined)) : [];
      if (parts.length !== 2 || !parts[0] || !parts[1]) throw new Unsupported(name, `write ${use}`);
      return [parts[0], parts[1]];
    };
    const list = this.listed(s.expression, st, CODE);
    if (list) {
      const [key, value] = list.values ? pair("for (const [key, value] of map)") : [name, undefined];
      if (!ts.isIdentifier(key)) throw new Unsupported(name, "write for (const item of set)");
      const outer = st.index, value0 = value && { item: this.checker.getSymbolAtLocation(value)!, xs: list.values! };
      const out = this.loop(s, undefined, undefined, { ...st, env: new Map(st.env), index: "0" }, { item: this.checker.getSymbolAtLocation(key)!, value: value0, xs: list.items, ids: this.refsIn(list.source, st.heap) });
      for (const o of out) o.st.index = outer;
      return out;
    }
    if (entries) {
      const parts = pair("for (const [i, item] of array.entries())");
      position = this.checker.getSymbolAtLocation(parts[0])!;
      name = parts[1];
    }
    if (!ts.isIdentifier(name)) throw new Unsupported(name, "write for (const item of array)");
    const source = this.asList(this.eval(entries ?? s.expression, st, CODE), entries ?? s.expression, st, CODE, true);
    const xs = this.as(source, (x) => x.k === "array", s.expression, st, CODE);
    if (xs.k !== "array") throw new Unsupported(s.expression, `for...of works on arrays, not ${showSort(xs)}`);
    const outer = st.index;
    const start: State = { ...st, env: new Map(st.env), index: "0" };
    if (position) start.env.set(position, { k: "int", t: "0" });
    const out = this.loop(s, undefined, undefined, start, { item: this.checker.getSymbolAtLocation(name)!, position, xs, ids: this.refsIn(source, st.heap) });
    for (const o of out) {
      o.st.index = outer;
      if (position) o.st.env.delete(position);
    }
    return out;
  }

  loop(
    s: ts.WhileStatement | ts.ForStatement | ts.ForOfStatement, cond: ts.Expression | undefined, inc: ts.Expression | undefined, st: State,
    each?: Each & { ids: Set<number> },
  ): Outcome[] {
    const stmts = ts.isBlock(s.statement) ? [...s.statement.statements] : [s.statement];
    const invariants: ts.Expression[] = [];
    let measure: ts.Expression | undefined;
    while (stmts[0] && ts.isExpressionStatement(stmts[0])) {
      const c = contractName(this.checker, stmts[0].expression);
      if (c !== "invariant" && c !== "decreases") break;
      const arg = (stmts[0].expression as ts.CallExpression).arguments[0]!;
      if (c === "invariant") invariants.push(arg);
      else if (measure) throw new Unsupported(arg, "only one decreases clause is allowed");
      else measure = arg;
      stmts.shift();
    }
    // A for...of loop runs once per item of an array that does not change meanwhile, so it always ends.
    if (this.fn.total && !measure && !each) throw new Unsupported(s, "a loop in a total() function needs decreases(...)");

    const waits = (n: ts.Node): boolean => ts.isAwaitExpression(n) || !!ts.forEachChild(n, (c) => waits(c) || undefined);
    const stale = this.shares && waits(s);
    if (stale && each) throw new Unsupported(s, "other code could change what is looped over during an await; use an index, and check it after each await");
    for (const i of invariants) this.prove("invariant", `holds on entry: ${i.getText()}`, i, this.bool(i, st, CONTRACT), st);

    const changed = new Set([s.statement, cond, inc].flatMap((n) => (n ? [...this.assigned(n)] : [])));

    // Which arrays and objects change is found by running the body until no new ones turn up.
    const outerTouched = this.touched, outerVars = this.loopVars;
    this.inLoop++;
    this.loopVars = new Set([...outerVars, ...[...st.env.keys()].filter((x) => changed.has(x))]);
    let writes = new Map<number, Set<string>>();
    try {
      for (;;) {
        const goals = this.out.obligations.length, assumed = this.out.assumptions.length, threw = this.tries.at(-1)?.length ?? 0;
        this.touched = new Map();
        const out = this.pass(s, cond, inc, st, each, stmts, invariants, measure, changed, writes, stale);
        const fresh = [...this.touched].some(([id, parts]) => st.heap.has(id) && [...parts].some((p) => !writes.get(id)?.has(p)));
        if (!fresh) {
          for (const [id, parts] of this.touched) for (const p of parts) { if (!outerTouched.has(id)) outerTouched.set(id, new Set()); outerTouched.get(id)!.add(p); }
          return out;
        }
        const wider = new Map([...writes].map(([id, p]) => [id, new Set(p)] as const));
        for (const [id, parts] of this.touched) if (st.heap.has(id)) wider.set(id, new Set([...(wider.get(id) ?? []), ...parts]));
        if (each && [...each.ids].some((id) => wider.has(id))) throw new Unsupported(s, "the array being looped over changes inside the loop; loop over a copy or use an index");
        writes = wider;
        this.out.obligations.length = goals;
        this.out.assumptions.length = assumed;
        if (this.tries.length) this.tries.at(-1)!.length = threw;
      }
    } finally {
      this.inLoop--;
      this.touched = outerTouched;
      this.loopVars = outerVars;
    }
  }

  /** One arbitrary pass through a loop, knowing only the invariants about what it changes. */
  private pass(
    s: ts.Node, cond: ts.Expression | undefined, inc: ts.Expression | undefined, st: State, each: Each | undefined,
    stmts: ts.Statement[], invariants: ts.Expression[], measure: ts.Expression | undefined, changed: Set<ts.Symbol>, writes: Map<number, Set<string>>, stale: boolean,
  ): Outcome[] {
    const head = fork(st);
    head.summarized = true;
    for (const [sym, v] of st.env) {
      if (!changed.has(sym)) continue;
      if (this.refsIn(v, st.heap).size) throw new Unsupported(s, `'${sym.name}' would point to a different changeable array or object on each pass; change its contents instead`);
      head.env.set(sym, this.unknownNow(sym, this.sortOfVal(v, st.heap), head));
    }
    if (stale) this.stale(head, s);
    for (const [id, parts] of writes) this.forget(id, parts, head, s, true);
    if (each) {
      const i = this.freshVal({ k: "int" }, "index", head) as { t: string };
      head.index = i.t;
      if (each.position) head.env.set(each.position, { k: "int", t: i.t });
      head.facts.push(`(<= 0 ${i.t} ${each.xs.len})`);
    }
    for (const i of invariants) head.facts.push(this.bool(i, head, CONTRACT));

    const c = each ? `(< ${head.index} ${each.xs.len})` : cond ? this.bool(cond, head, CODE) : "true";
    const exit = fork(head);
    exit.facts.push(`(not ${c})`);
    const body = fork(head);
    body.facts.push(c);
    if (each) {
      const v = itemAt(each.xs, head.index!);
      body.facts.push(...this.known(v));
      body.env.set(each.item, v);
      if (each.value) {
        const x = itemAt(each.value.xs, head.index!);
        body.facts.push(...this.known(x));
        body.env.set(each.value.item, x);
      }
    }
    const before = measure && this.int(measure, body, CONTRACT);

    const out: Outcome[] = cond || each ? [{ how: "next", st: exit }] : [];
    for (const o of this.block(stmts, body)) {
      if (o.how === "return") out.push(o);
      else if (o.how === "break") out.push({ how: "next", st: o.st });
      else {
        if (inc) this.effect(inc, o.st);
        if (each) {
          o.st.index = `(+ ${head.index} 1)`;
          if (each.position) o.st.env.set(each.position, { k: "int", t: o.st.index });
        }
        for (const id of writes.keys()) this.settle(id, this.sortOfVal(head.heap.get(id)!, head.heap), o.st, s);
        for (const i of invariants) this.prove("invariant", `kept by each iteration: ${i.getText()}`, i, this.bool(i, o.st, CONTRACT), o.st);
        if (measure) {
          const after = this.int(measure, o.st, CONTRACT);
          this.prove("decreases", `loop measure falls: ${measure.getText()}`, measure, `(and (<= 0 ${before}) (< ${after} ${before}))`, o.st);
        }
      }
    }
    return out;
  }
}

/**
 * Goals saying that `next` may stand in for `prior`: it asks no more of callers and promises no less.
 * Used to compare versions of a function, and overrides with the method they replace.
 */
export const substitutes = (a: Exec, prior: Fn, b: Exec, next: Fn, measured = false): void => {
  if (prior.maker && next.maker) { resumes(a, prior, b, next); return; }
  const st = emptyState();
  const changes = (f: Fn, i: number): boolean => f.modifies.includes(f.params[i]!.symbol);
  const args = next.params.map((p, i) => {
    const v = b.freshVal(p.sort, p.name, st);
    if (!changes(prior, i) && !changes(next, i)) return v;
    const id = b.g.nextId++;
    st.heap.set(id, v as Held);
    return { k: "ref", id } as Val;
  });
  const envA = new Map(prior.params.map((p, i) => [p.symbol, args[i]!] as const));
  const envB = new Map(next.params.map((p, i) => [p.symbol, args[i]!] as const));
  a.entry = b.entry = envB;
  a.entryHeap = b.entryHeap = new Map(st.heap);
  const checkerA = a.g.p.checker;
  for (const r of needs(prior)) st.facts.push(a.bool(r, { ...st, env: envA, clause: true }, CONTRACT));
  for (const r of needs(next)) {
    const s: State = { ...st, env: envB, facts: [...st.facts], clause: true };
    b.prove("requires", `asks more of callers: requires ${r.getText()}`, r, b.bool(r, s, CONTRACT), s);
  }
  if (measured && prior.decreases && next.decreases) {
    const [was, now] = [a.int(prior.decreases, { ...st, env: envA, clause: true }, CONTRACT), b.int(next.decreases, { ...st, env: envB, clause: true }, CONTRACT)];
    b.prove("decreases", `starts no higher than ${prior.name}, whose measure callers rely on: decreases ${next.decreases.getText()}`, next.decreases, `(<= ${now} ${was})`, { ...st, env: envB, facts: [...st.facts] });
  }
  if (prior.throws.length || next.throws.length) {
    const at = next.throws[0] ?? next.node, was = anyOf(prior.throws.map((t) => a.bool(t, { ...st, env: envA, clause: true }, CONTRACT))), now = anyOf(next.throws.map((t) => b.bool(t, { ...st, env: envB, clause: true }, CONTRACT)));
    b.prove("throws", `throws in other cases than before: ${prior.throws.map((t) => t.getText()).join(" || ") || "never"}`, at, `(= ${was} ${now})`, { ...st, env: envB, facts: [...st.facts] });
    st.facts.push(`(not ${now})`);
  }
  const before = new Map(st.heap);
  next.params.forEach((p, i) => { if (changes(next, i)) st.heap.set((args[i] as { id: number }).id, b.freshVal(p.sort, p.name, st) as Held); });
  prior.params.forEach((p, i) => {
    const q = next.params[i]!.symbol, n = b.unknownNow(counterOf(p.symbol), { k: "int" }, st);
    if (prior.counted.has(p.symbol)) envA.set(counterOf(p.symbol), n);
    if (next.counted.has(q)) envB.set(counterOf(q), n);
  });
  if (prior.gives && next.gives) share(a, prior.gives, envA, b, next.gives, envB, st);
  const result = b.freshVal(next.ret, "result", st);
  // What a constructor makes is called `this` in its contract.
  if (ts.isConstructorDeclaration(next.node)) for (const env of [envA, envB]) env.set(THIS, result);
  b.assumeEnsures(next, envB, result, st, before);
  for (const e of promises(prior)) {
    const s: State = { ...st, env: new Map(envA), facts: [...st.facts], old: before, clause: true };
    if (e.parameters[0]) s.env.set(checkerA.getSymbolAtLocation(e.parameters[0].name)!, result);
    const goal = a.bool(e.body as ts.Expression, s, CONTRACT);
    b.prove("ensures", `no longer promises: ensures ${e.body.getText()}`, e.pos < 0 ? e.body : e, goal, { ...s, env: envB }, undefined, result.k === "void" ? [] : [{ label: "result", val: result }]);
  }
};

/** What two versions of a returned function keep. Variables with the same name and type are taken to be the same. */
const share = (a: Exec, prior: Fn, envA: Map<ts.Symbol, Val>, b: Exec, next: Fn, envB: Map<ts.Symbol, Val>, st: State): void => {
  const were = new Set(a.g.kept(prior).vars);
  for (const x of b.g.kept(next).vars) {
    const v = b.unknownNow(x.symbol, x.sort, st), same = [...were].find((w) => w.symbol.name === x.symbol.name && shapeOf(w.sort) === shapeOf(x.sort));
    envB.set(x.symbol, v);
    if (same) { envA.set(same.symbol, v); were.delete(same); }
  }
  const spoken = (n: ts.Node, s: ts.Symbol): boolean => (ts.isIdentifier(n) && resolveSymbol(a.g.p.checker, n) === s) || !!ts.forEachChild(n, (c) => spoken(c, s) || undefined);
  for (const w of were) {
    if ([...prior.facts, ...prior.requires, ...prior.ensures, ...prior.maker!.ensures].some((c) => spoken(c, w.symbol))) throw new Unsupported(next.node, `the contract spoke of '${w.symbol.name}', which the returned function no longer keeps with the same type`);
  }
};
/** What the new version may have changed after a call. Callers also rely on what the old one never changed, without being told. */
const changes = (a: Exec, prior: Fn, envA: Map<ts.Symbol, Val>, b: Exec, next: Fn, envB: Map<ts.Symbol, Val>, st: State): { name: string; same: string }[] => {
  const still: { name: string; same: string }[] = [];
  for (const x of b.g.kept(next).vars) {
    if (!x.changes) continue;
    const before = envB.get(x.symbol)!, v = b.unknownNow(x.symbol, x.sort, st);
    const was = a.g.kept(prior).vars.find((w) => w.symbol.name === x.symbol.name && shapeOf(w.sort) === shapeOf(x.sort));
    envB.set(x.symbol, v);
    if (!was) continue;
    envA.set(was.symbol, v);
    if (!was.changes) still.push({ name: x.symbol.name, same: simple(x.sort) ? b.identical(before, v) : "false" });
  }
  return still;
};
/** The same for two versions of a function that is returned. What was known between calls must still be. */
const resumes = (a: Exec, prior: Fn, b: Exec, next: Fn): void => {
  const makers = (f: Fn): Fn[] => (f.maker ? [...makers(f.maker), f.maker] : []), [were, are] = [makers(prior), makers(next)];
  if (were.some((f, i) => f.params.length !== are[i]!.params.length || f.params.some((p, n) => shapeOf(p.sort) !== shapeOf(are[i]!.params[n]!.sort)))) throw new Unsupported(next.node, `'${next.maker!.name}' takes different parameters`);
  const st = emptyState(), envA = new Map<ts.Symbol, Val>(), envB = new Map<ts.Symbol, Val>();
  const both = (p: Fn, n: Fn): void => n.params.forEach((q, i) => { const v = b.freshVal(q.sort, q.name, st); envA.set(p.params[i]!.symbol, v); envB.set(q.symbol, v); });
  were.forEach((f, i) => {
    both(f, are[i]!);
    for (const r of f.requires) st.facts.push(a.bool(r, { ...st, env: envA, clause: true }, CONTRACT));
  });
  share(a, prior, envA, b, next, envB, st);
  both(prior, next);
  a.entry = b.entry = new Map(envB);
  for (const c of next.facts) st.facts.push(b.bool(c, { ...st, env: envB, clause: true }, CONTRACT));
  for (const c of prior.facts) {
    const s: State = { ...st, env: envB, facts: [...st.facts], clause: true };
    b.prove("ensures", `no longer promises: invariant ${c.getText()}`, c, a.bool(c, { ...s, env: envA }, CONTRACT), s);
  }
  if (a.g.kept(prior).pure && !b.g.kept(next).pure) b.prove("ensures", "it now keeps something between calls or has conditions, so it can no longer be passed as a function", next.node, "false", { ...st, env: envB, facts: [...st.facts] });
  for (const r of prior.requires) st.facts.push(a.bool(r, { ...st, env: envA, clause: true }, CONTRACT));
  for (const r of next.requires) {
    const s: State = { ...st, env: envB, facts: [...st.facts], clause: true };
    b.prove("requires", `asks more of callers: requires ${r.getText()}`, r, b.bool(r, s, CONTRACT), s);
  }
  const [wasA, wasB] = [new Map(envA), new Map(envB)];
  const still = changes(a, prior, envA, b, next, envB, st);
  const result = b.freshVal(next.ret, "result", st);
  b.assumeEnsures(next, envB, result, st, st.heap, wasB);
  for (const x of still) b.prove("ensures", `it may now change '${x.name}', which stayed the same before`, next.node, x.same, { ...st, env: envB, facts: [...st.facts] });
  for (const e of prior.ensures) {
    const s: State = { ...st, env: new Map(envA), facts: [...st.facts], old: st.heap, before: wasA, clause: true };
    if (e.parameters[0]) s.env.set(a.g.p.checker.getSymbolAtLocation(e.parameters[0].name)!, result);
    const goal = a.bool(e.body as ts.Expression, s, CONTRACT);
    b.prove("ensures", `no longer promises: ensures ${e.body.getText()}`, e, goal, { ...s, env: envB }, undefined, result.k === "void" || result.k === "fn" ? [] : [{ label: "result", val: result }]);
  }
};
