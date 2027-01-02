import { createHash } from "node:crypto";
import ts from "typescript";
import { type Fn, type Project, baseClass, contractName, isEqualFn, resolveSymbol } from "./frontend.ts";
import { COMPOUND, Exec, type State, emptyState, substitutes } from "./exec.ts";
import { type Val, Unsupported, isScalar, leaves, sameSort, type Sort, assemble, smtScalar, couldBe, exactly, showSort } from "./values.ts";

export interface Obligation {
  kind: string;
  message: string;
  node: ts.Node;
  facts: string[];
  goal: string;
  /** Terms worth showing when the goal fails. */
  show: { label: string; val: Val }[];
  /** The path went through a loop or call summary, so a model may not be a reachable run. */
  summarized: boolean;
  /** The parameters alone, as they were on entry. */
  inputs: { label: string; val: Val }[];
  via?: ts.Node;
  /** The postcondition being proved, for writing a test from its counterexample. */
  clause?: ts.ArrowFunction;
}

/** Where values that may have more than their type says come from and go to. All types are those of arrays and objects. */
export interface Flow {
  /** What unknown values were used as here. */
  opened: Sort[];
  /** What was copied or compared here, other than what verified code made. */
  copies: { at: ts.Node; sort: Sort; how: "copied" | "compared" }[];
  /** What was given to other functions. */
  calls: { to: Fn; given: Sort[] }[];
  /** What a caller may get from this function. */
  gives: Sort[];
}

export interface FnGoals {
  fn: Fn;
  obligations: Obligation[];
  /** Preconditions, checked for satisfiability so that a contradiction cannot prove everything. */
  pre?: string[];
  /** Proved only if the postconditions hold whatever the function returns or changes, so they promise nothing. */
  trivial?: Obligation;
  decls: Map<string, string>;
  assumptions: ts.Node[];
  deps: Set<Fn>;
  flow?: Flow;
  error?: Unsupported;
}

/** `plain` is the same definition as an abbreviation, for a function that never calls itself. */
export interface SpecDef { fn: Fn; name: string; declare: string; define: string; plain?: string }

const K = ts.SyntaxKind;

/** What a returned function has from the one that made it, besides its parameters. `pure`: it keeps nothing that changes and accepts every input. */
export interface Kept { vars: { symbol: ts.Symbol; sort: Sort; changes: boolean }[]; pure: boolean }

/** Shared by all generators, so terms from two versions of a program can meet in one goal. */
let counter = 0;

/** A deliberate small change to one spot in a body, used to test whether a contract notices. */
export interface Mutation { node: ts.Node; from: string; to: string; op?: ts.SyntaxKind; literal?: number; call?: string }

const SWAPS: [ts.SyntaxKind, ts.SyntaxKind][] = [
  [K.LessThanToken, K.LessThanEqualsToken], [K.LessThanEqualsToken, K.LessThanToken],
  [K.GreaterThanToken, K.GreaterThanEqualsToken], [K.GreaterThanEqualsToken, K.GreaterThanToken],
  [K.LessThanToken, K.GreaterThanToken], [K.GreaterThanToken, K.LessThanToken],
  [K.PlusToken, K.MinusToken], [K.MinusToken, K.PlusToken], [K.AsteriskToken, K.PlusToken],
  [K.EqualsEqualsEqualsToken, K.ExclamationEqualsEqualsToken], [K.ExclamationEqualsEqualsToken, K.EqualsEqualsEqualsToken],
  [K.AmpersandToken, K.BarToken], [K.BarToken, K.AmpersandToken], [K.CaretToken, K.BarToken],
  [K.LessThanLessThanToken, K.GreaterThanGreaterThanToken], [K.GreaterThanGreaterThanToken, K.LessThanLessThanToken], [K.GreaterThanGreaterThanGreaterThanToken, K.GreaterThanGreaterThanToken],
  [K.AmpersandAmpersandToken, K.BarBarToken], [K.BarBarToken, K.AmpersandAmpersandToken],
];

export const mutations = (p: Project, fn: Fn): Mutation[] => {
  const out: Mutation[] = [];
  const visit = (n: ts.Node): void => {
    // A function that is returned is changed on its own.
    if (n === fn.gives?.node) return;
    if (contractName(p.checker, n)) return;
    if (ts.isBinaryExpression(n)) {
      const op = COMPOUND.get(n.operatorToken.kind) ?? n.operatorToken.kind;
      for (const [a, b] of SWAPS) if (a === op) out.push({ node: n, op: b, from: ts.tokenToString(a)!, to: ts.tokenToString(b)! });
    } else if (ts.isNumericLiteral(n) && Number.isSafeInteger(Number(n.text) + 1)) {
      out.push({ node: n, literal: Number(n.text) + 1, from: n.text, to: String(Number(n.text) + 1) });
    } else if (ts.isPropertyAccessExpression(n) && ts.isCallExpression(n.parent) && (n.name.text === "min" || n.name.text === "max")) {
      const to = n.name.text === "min" ? "max" : "min";
      out.push({ node: n, call: to, from: n.name.text, to });
    }
    ts.forEachChild(n, visit);
  };
  fn.body.forEach(visit);
  return out;
};

/** One name for the counts of each kind of array, shared so that two versions of a program can meet. */
const bags = new Map<string, string>();

/** Functions that using this name may run. A property can be read and written, so it stands for its getter and its setter. */
const behind = (p: Project, n: ts.Node): Fn[] => {
  const s = ts.isIdentifier(n) ? resolveSymbol(p.checker, n) : undefined, out = s ? [p.fns.get(s), p.fns.get(p.setters.get(s)!)] : [];
  // Making an object also runs the constructors of the classes above it.
  let c: ts.Node | undefined = s?.declarations?.find(ts.isClassLike);
  if (n.kind === K.SuperKeyword && ts.isCallExpression(n.parent)) for (c = n; c && !ts.isClassLike(c);) c = c.parent;
  for (let depth = 0; c && ts.isClassLike(c) && depth < 50; depth++) {
    c = baseClass(p.checker, c);
    const above = c && ts.isClassLike(c) && c.name && p.checker.getSymbolAtLocation(c.name);
    if (above) out.push(p.fns.get(above));
  }
  return out.filter((f) => !!f);
};

/** The name in `super.name`, which always means the parent's own version. */
const viaSuper = (n: ts.Node): boolean => ts.isPropertyAccessExpression(n.parent) && n.parent.name === n && n.parent.expression.kind === K.SuperKeyword;

/** `Math.random()`, the real one. */
export const isRandom = (p: Project, n: ts.Node): boolean => {
  if (!ts.isCallExpression(n) || n.arguments.length || !ts.isPropertyAccessExpression(n.expression) || n.expression.name.text !== "random" || !ts.isIdentifier(n.expression.expression) || n.expression.expression.text !== "Math") return false;
  const d = resolveSymbol(p.checker, n.expression.name)?.declarations ?? [];
  return d.length > 0 && d.every((x) => p.program.isSourceFileDefaultLibrary(x.getSourceFile()));
};

export class Generator {
  p: Project;
  /** Generic ones also have an entry for each set of types they are used with. */
  specs = new Map<Fn | string, SpecDef>();
  private specStack = new Set<Fn>();
  private recursive: Map<Fn, Set<Fn>>;
  mutation?: Mutation;
  /** Identities of changeable arrays and objects. */
  nextId = 0;

  constructor(p: Project) {
    this.p = p;
    this.recursive = this.recursionGroups();
  }

  /** The methods that may run when this one is called through its class. */
  private replacements = new Map<Fn, Fn[]>();

  /** For each function, the functions that can call back into it. */
  private recursionGroups(): Map<Fn, Set<Fn>> {
    const calls = new Map<Fn, Set<Fn>>();
    for (const fn of this.p.fns.values()) for (const base of fn.overrides) this.replacements.set(base, [...(this.replacements.get(base) ?? []), fn]);
    for (const fn of this.p.fns.values()) {
      const out = new Set<Fn>();
      const visit = (n: ts.Node): void => {
        if (n === fn.node.name) return;
        // A function that is only named here may be passed on and called from there, so it counts as a call.
        // A call to a method may reach any method that overrides it, except through super.
        for (const target of behind(this.p, n)) for (const f of [target, ...(viaSuper(n) ? [] : this.replacements.get(target) ?? [])]) out.add(f);
        ts.forEachChild(n, visit);
      };
      visit(fn.node);
      if (fn.gives) out.add(fn.gives);
      calls.set(fn, out);
    }
    const reach = (from: Fn): Set<Fn> => {
      const seen = new Set<Fn>();
      const todo = [...calls.get(from)!];
      while (todo.length) {
        const f = todo.pop()!;
        if (!seen.has(f)) { seen.add(f); todo.push(...calls.get(f)!); }
      }
      return seen;
    };
    const reached = new Map([...calls.keys()].map((f) => [f, reach(f)] as const));
    return new Map([...calls.keys()].map((f) => [f, new Set([...reached.get(f)!].filter((g) => reached.get(g)!.has(f)))]));
  }

  private replacing?: Set<Fn>;
  /** Whether calling this may put a different array or object into a field of something it changes. */
  replaces(fn: Fn): boolean {
    if (!this.replacing) {
      const { checker, fns } = this.p, all = [...fns.values()], { TypeFlags: F } = ts, simple = F.StringLike | F.NumberLike | F.BigIntLike | F.BooleanLike | F.ESSymbolLike | F.Null | F.Undefined | F.Void | F.Never;
      const plain = (t: ts.Type): boolean => (t.isUnion() ? t.types.every(plain) : !!(t.flags & simple));
      const out = new Set(all.filter((f) => f.trusted && f.modifies.length));
      const calls = new Map(all.map((f) => {
        const to = new Set<Fn>();
        const visit = (n: ts.Node): void => {
          if (ts.isBinaryExpression(n) && n.operatorToken.kind === K.EqualsToken) {
            let t: ts.Expression = n.left;
            while (ts.isParenthesizedExpression(t) || ts.isNonNullExpression(t)) t = t.expression;
            if (ts.isPropertyAccessExpression(t) && !plain(checker.getTypeAtLocation(t))) out.add(f);
          }
          for (const g of behind(this.p, n)) to.add(g);
          ts.forEachChild(n, visit);
        };
        f.body.forEach(visit);
        return [f, to] as const;
      }));
      // A call to a method may reach any method that overrides it.
      for (const f of all) for (const base of f.overrides) calls.get(base)?.add(f);
      for (let size = -1; size !== out.size;) {
        size = out.size;
        for (const [f, to] of calls) if (f.modifies.length && [...to].some((g) => out.has(g))) out.add(f);
      }
      this.replacing = out;
    }
    return this.replacing.has(fn);
  }

  private keeping = new Map<Fn, Kept | Unsupported>();
  /** What a returned function keeps. It is found by running the function that makes it up to the return. */
  kept(inner: Fn): Kept {
    let known = this.keeping.get(inner);
    if (!known) {
      const scratch: FnGoals = { fn: inner, obligations: [], decls: new Map(), assumptions: [], deps: new Set() };
      try { known = new Exec(this, inner, scratch).keeps(); } catch (e) {
        if (!(e instanceof Unsupported)) throw e;
        known = e;
      }
      // What a deliberate change leads to says nothing about the real code.
      if (!this.mutation) this.keeping.set(inner, known);
    }
    if (known instanceof Unsupported) throw new Unsupported(known.node, known.message);
    return known;
  }

  private varying?: Set<Fn>;
  /** Whether this goes through the keys of a Map, Set or object. Two with the same contents can have them in another order. */
  private lists(n: ts.Node): boolean {
    const unordered = (e: ts.Expression): boolean => {
      const t = this.p.checker.getTypeAtLocation(e);
      return (t.isUnion() ? t.types : [t]).some((x) => /^(Readonly)?(Map|Set)$/.test(x.symbol?.name ?? ""));
    };
    if (ts.isForOfStatement(n) || ts.isSpreadElement(n)) return unordered(n.expression);
    if (!ts.isPropertyAccessExpression(n) || !["keys", "values", "entries", "forEach"].includes(n.name.text)) return false;
    return unordered(n.expression) || (ts.isIdentifier(n.expression) && n.expression.text === "Object");
  }
  /** Whether calling this twice with equal arguments may give two results. */
  varies(fn: Fn): boolean {
    if (!this.varying) {
      const { checker, fns } = this.p, all = [...fns.values()], out = new Set(all.filter((f) => f.trusted && !isEqualFn(f)));
      const calls = new Map(all.map((f) => {
        const to = new Set<Fn>();
        const visit = (n: ts.Node): void => {
          if (isRandom(this.p, n) || this.lists(n)) out.add(f);
          for (const g of behind(this.p, n)) to.add(g);
          ts.forEachChild(n, visit);
        };
        f.body.forEach(visit);
        return [f, to] as const;
      }));
      for (const f of all) for (const base of f.overrides) calls.get(base)?.add(f);
      for (let size = -1; size !== out.size;) {
        size = out.size;
        for (const [f, to] of calls) if ([...to].some((g) => out.has(g))) out.add(f);
      }
      this.varying = out;
    }
    return this.varying.has(fn);
  }

  /** One name for each use, the same in every goal. */
  bagName(sort: string, use = sort): string {
    if (!bags.has(use)) bags.set(use, this.fresh("bag"));
    return bags.get(use)!;
  }

  /** Whether calling `b` from `a` may lead back to `a`. With `exact`, no other method can take the place of `b`. */
  sameGroup(a: Fn, b: Fn, exact = false): boolean {
    const group = this.recursive.get(a)!;
    return group.has(b) || (!exact && !!this.replacements.get(b)?.some((f) => group.has(f)));
  }

  fresh(base: string): string { return `${base.replace(/[^A-Za-z0-9_]/g, "_")}!${counter++}`; }

  goals(fn: Fn): FnGoals {
    const out: FnGoals = { fn, obligations: [], decls: new Map(), assumptions: [], deps: new Set() };
    if (fn.error) { out.error = fn.error; return out; }
    try {
      if (fn.spec) this.specFor(fn, fn.node, out);
      else new Exec(this, fn, out).run();
      for (const base of fn.overrides) this.override(base, fn, out);
    } catch (e) {
      if (!(e instanceof Unsupported)) throw e;
      out.error = e;
    }
    return out;
  }

  /**
   * A value that passed a type guard can have more fields than its type says, so it must not be copied or compared as if
   * it had no others. One body is checked while it is worked out. This follows such values from function to function,
   * by their types, and refuses the function that copies one.
   */
  follow(all: FnGoals[]): void {
    /** By type, the function that used an unknown value that way. `own` came from below and not from a caller. */
    interface Open { sort: Sort; from: Fn; own: boolean }
    const flows = new Map(all.flatMap((g) => (g.flow ? [[g.fn, g.flow] as const] : [])));
    const open = new Map([...flows].map(([fn, f]) => [fn, new Map(f.opened.map((sort): [string, Open] => [exactly(sort), { sort, from: fn, own: true }]))]));
    // A value is only taken where every required field is known to be there, so one way round is enough.
    const meets = (o: Open, parts: Sort[]): boolean => parts.some((p) => p.k === o.sort.k && couldBe(o.sort, p));
    let changed = true;
    const add = (fn: Fn, o: Open): void => {
      const has = open.get(fn), key = exactly(o.sort), old = has?.get(key);
      if (!has || (old && (old.own || !o.own))) return;
      has.set(key, o);
      changed = true;
    };
    while (changed) {
      changed = false;
      for (const [fn, f] of flows) for (const c of f.calls) for (const to of [c.to, ...(this.replacements.get(c.to) ?? [])]) {
        for (const o of [...open.get(fn)!.values()]) if (meets(o, c.given)) add(to, { ...o, own: false });
        // What a function was given its caller has already, so only what it made itself or got from below is new there.
        for (const o of [...open.get(to)?.values() ?? []]) if (o.own && meets(o, flows.get(to)!.gives)) add(fn, o);
      }
    }
    for (const g of all) for (const c of g.error ? [] : g.flow?.copies ?? []) {
      const o = [...open.get(g.fn)!.values()].find((x) => meets(x, [c.sort]));
      if (!o || g.error) continue;
      const fields = o.sort.k === "record" ? Object.keys(o.sort.fields) : [];
      g.error = new Unsupported(c.at, o.sort.k === "record"
        ? `this may be an object that '${o.from.name}' got from an unknown value, and then it can have more fields than its type says, so it cannot be ${c.how} here; in '${o.from.name}', write out the fields wherever it is passed on or used as ${showSort(o.sort)}, as in { ${fields.map((x) => `${x}: x.${x}`).join(", ")} }`
        : `this may be an array that '${o.from.name}' got from an unknown value, and then it can have more than its items, so it cannot be copied with structuredClone here; in '${o.from.name}', use xs.slice() wherever it is passed on`);
    }
  }

  /**
   * Goals saying that the mutated body returns what the original does, whatever the input.
   * Undefined when a loop or call summary hides the exact result.
   */
  sameResult(fn: Fn, m: Mutation): FnGoals | undefined {
    const out: FnGoals = { fn, obligations: [], decls: new Map(), assumptions: [], deps: new Set() };
    const a = new Exec(this, fn, out);
    if (fn.maker || fn.ret.k === "fn") return undefined; // What such a function gives cannot be compared.
    a.run();
    const b = new Exec(this, fn, out);
    this.mutation = m;
    try { b.run(a.entry, a.entryHeap); } finally { this.mutation = undefined; }
    if ([...a.outcomes, ...b.outcomes].some((o) => o.st.summarized) || a.sized || b.sized) return undefined;
    out.obligations = [];
    for (const x of a.outcomes) for (const y of b.outcomes) {
      const st: State = { ...x.st, facts: [...x.st.facts, ...y.st.facts], summarized: false };
      const same = [a.identical(a.snapshot(x.val!, x.st.heap), a.snapshot(y.val!, y.st.heap))];
      for (const p of fn.modifies) same.push(a.identical(a.snapshot(a.entry.get(p)!, x.st.heap), a.snapshot(a.entry.get(p)!, y.st.heap)));
      a.prove("same", "same result", fn.node, `(and ${same.join(" ")})`, st);
    }
    return out;
  }

  /** Callers may hold the parent type, so the override has to honour the parent's contract. */
  private override(base: Fn, fn: Fn, out: FnGoals): void {
    const fail = (why: string): never => { throw new Unsupported(fn.node, `this replaces ${base.name}, but ${why}`); };
    if (base.error) fail(`that is not usable: ${base.error.message}`);
    if (base.params.length !== fn.params.length) fail("takes different parameters");
    if (base.params.some((p, i) => i > 0 && !sameSort(p.sort, fn.params[i]!.sort)) || !sameSort(base.ret, fn.ret)) fail("has different types");
    if (base.total && !fn.total) fail("is not total()");
    if (base.fresh && !fn.fresh) fail("is not fresh()");
    if (!!base.async !== !!fn.async) fail(fn.async ? "is async" : "is not async");
    if (fn.params.some((p, i) => fn.modifies.includes(p.symbol) && !base.modifies.includes(base.params[i]!.symbol))) fail("changes more than it does");
    const from = out.obligations.length;
    // Callers prove that the measure of `base` falls, so this one must not start higher.
    substitutes(new Exec(this, base, out), base, new Exec(this, fn, out), fn, this.recursive.get(fn)!.size > 0);
    for (const o of out.obligations.slice(from)) {
      o.kind = "override";
      o.message = o.kind && o.message.replace("asks more of callers: requires", `asks no more than ${base.name}:`).replace("no longer promises: ensures", `keeps the promise of ${base.name}:`).replace("throws in other cases than before:", `throws exactly when ${base.name} does:`);
      o.summarized = true;
    }
  }

  /** A generic spec function for particular types. It was proved to end for any type, so this is only a definition. */
  specAt(fn: Fn, sorts: Sort[], at: ts.Node): SpecDef {
    const general = this.specFor(fn, at), layout = sorts.map((s) => leaves(s).join(" ")).join(", ");
    if (layout === fn.params.map((p) => leaves(p.sort).join(" ")).join(", ")) return general;
    // The same types always give the same name, so that two versions of a program can share it.
    const name = general.name.replace("!", `_${createHash("sha256").update(layout).digest("hex").slice(0, 12)}!`);
    return this.specs.get(name) ?? this.specFor(fn, at, undefined, { name, sorts });
  }

  specFor(fn: Fn, at: ts.Node, out?: FnGoals, use?: { name: string; sorts: Sort[] }): SpecDef {
    const known = use ? undefined : this.specs.get(fn);
    if (known && !out) return known;
    if (fn.error) throw new Unsupported(at, `spec function '${fn.name}' is not usable: ${fn.error.message}`);
    if (this.specStack.has(fn)) throw new Unsupported(at, "mutually recursive spec functions are not supported");
    this.specStack.add(fn);
    try {
      const body = fn.body[0];
      if (fn.body.length !== 1 || !body || !ts.isReturnStatement(body) || !body.expression) {
        throw new Unsupported(fn.node, "a spec function body must be a single return statement");
      }
      const goals: FnGoals = out ?? { fn, obligations: [], decls: new Map(), assumptions: [], deps: new Set() };
      const ex = new Exec(this, fn, goals);
      const st = emptyState();
      const args: string[] = [];
      for (const [n, p] of fn.params.entries()) {
        const sort = use?.sorts[n] ?? p.sort;
        if (sort.k !== "array" && sort.k !== "fn" && sort.k !== "opaque" && sort.k !== "map" && !isScalar(sort)) throw new Unsupported(fn.node, "spec parameters must be scalars, arrays, maps, sets or functions");
        const t = this.fresh(p.name);
        const bind = (name: string, sort: string): string => {
          goals.decls.set(name, sort);
          args.push(`(${name} ${sort})`);
          return name;
        };
        if (sort.k === "array") {
          const v: Val = { k: "array", elem: sort.elem, cols: leaves(sort.elem).map((l, i) => bind(i ? this.fresh(p.name) : t, `(Array Int ${l})`)), len: bind(`${t}_len`, "Int") };
          st.env.set(p.symbol, v);
        } else st.env.set(p.symbol, assemble({ ...sort, of: undefined } as Sort, leaves(sort).map((l, i) => bind(i ? this.fresh(p.name) : t, l))));
      }
      if (!isScalar(fn.ret)) {
        throw new Unsupported(fn.node, "a spec function must return int, number, boolean or string");
      }
      const name = use?.name ?? known?.name ?? this.fresh(`spec_${fn.name}`);
      const ret = smtScalar(fn.ret.k);
      ex.specSelf = { fn, name, types: use && new Map(fn.params.map((p, i) => [p.symbol, use.sorts[i]!])) };
      ex.entry = new Map(st.env);
      const mode = { contract: true, quant: false, specBody: true };
      const v = ex.coerce(ex.eval(body.expression, st, mode), fn.ret, body.expression, st, mode);
      const text = (v as { t: string }).t;
      const def: SpecDef = {
        fn, name,
        declare: `(declare-fun ${name} (${args.map((a) => a.slice(a.indexOf(" ") + 1, -1)).join(" ")}) ${ret})`,
        define: `(define-fun-rec ${name} (${args.join(" ")}) ${ret} ${text})`,
        plain: text.split(/[\s()]+/).includes(name) ? undefined : `(define-fun ${name} (${args.join(" ")}) ${ret} ${text})`,
      };
      if (!known) this.specs.set(use ? name : fn, def); // Insertion order is dependency order.
      return known ?? def;
    } finally {
      this.specStack.delete(fn);
    }
  }
}
