// Looks for false proofs. It writes random functions, runs them for real, and compares that with what tsproof says.
//
//   node scripts/fuzz.ts [--seed N] [--count N]
//
// Every function comes in two forms: TypeScript for tsproof, and JavaScript with checks that notice
// a bad index, a zero divisor or a lost digit. Each one gets three contracts:
//   same   for one input, the result is what the real run gave. Must be proved, unless a loop hides it.
//   other  for one input, the result is anything else. Must never be proved.
//   guess  a random promise about every input. If proved, no input may break it; if a counterexample
//          is called concrete, it must really break something.
import fs from "node:fs";
import path from "node:path";
import { parseArgs } from "node:util";
import { type FunctionReport, verify } from "../dist/api.js";

type Value = number | boolean | string | undefined | Value[] | Map<number, number> | Set<number> | { [k: string]: Value };
type Kind = "int" | "bool" | "number" | "string" | "ints" | "point" | "maybe" | "points" | "map" | "set";
/** The same piece of code, for tsproof and for the real run. */
interface Code { ts: string; js: string }
interface Variable { name: string; kind: Kind; param?: boolean; writable?: boolean; literal?: boolean }

const TYPES: Record<Kind, string> = { int: "int", bool: "boolean", number: "number", string: "string", ints: "int[]", point: "Point", maybe: "Point | undefined", points: "Point[]", map: "Map<int, int>", set: "Set<int>" };
const HEAD = `import { ensures, forall, fresh, type int, index, invariant, decreases, modifies, old, requires, total } from "tsproof";
interface Point { x: int; y: int }
const choose = <T>(c: boolean, x: T, y: T): T => { total(); ensures((r: T) => r === (c ? x : y)); return c ? x : y; };
const lastOf = <T>(xs: readonly T[], or: T): T => { total(); ensures((r: T) => r === (xs.length === 0 ? or : xs[xs.length - 1]!)); return xs.length === 0 ? or : xs[xs.length - 1]!; };
const swapEnds = <T>(xs: T[]): void => {
  total(); modifies(xs); requires(xs.length > 0);
  ensures(() => xs.length === old(xs).length && xs[0]! === old(xs)[xs.length - 1]! && xs[xs.length - 1]! === old(xs)[0]! && forall(1, xs.length - 1, (i) => xs[i]! === old(xs)[i]!));
  const x = xs[0]!; xs[0] = xs[xs.length - 1]!; xs[xs.length - 1] = x;
};
const mapped = <T, U>(xs: readonly T[], f: (x: T) => U): U[] => {
  total(); fresh(); ensures((r) => r.length === xs.length && forall(0, xs.length, (i) => r[i]! === f(xs[i]!)));
  const out: U[] = [];
  for (const x of xs) { invariant(out.length === index() && forall(0, index(), (i) => out[i]! === f(xs[i]!))); out.push(f(x)); }
  return out;
};`;

class Trap extends Error {}
const trap = (why: string): never => { throw new Trap(why); };
const RUNTIME = {
  $real: (e: unknown): void => { if (e instanceof Trap) throw e; },
  $int: (n: number): number => (Number.isSafeInteger(n) ? n : trap("overflow")),
  $at: <T>(xs: T[], i: number): T => (i >= 0 && i < xs.length ? xs[i]! : trap("bounds")),
  $put: <T>(xs: T[], i: number, v: T): void => { if (i < 0 || i >= xs.length) trap("bounds"); xs[i] = v; },
  $by: (n: number): number => (n === 0 ? trap("divisor") : n),
  choose: <T>(c: boolean, x: T, y: T): T => (c ? x : y),
  lastOf: <T>(xs: T[], or: T): T => (xs.length ? xs[xs.length - 1]! : or),
  swapEnds: <T>(xs: T[]): void => { if (!xs.length) trap("precondition"); const x = xs[0]!; xs[0] = xs[xs.length - 1]!; xs[xs.length - 1] = x; },
  mapped: <T, U>(xs: T[], f: (x: T) => U): U[] => xs.map((x) => f(x)),
  $some: <T>(v: T | undefined): T => (v === undefined ? trap("type") : v),
};

/** Small, fast and repeatable. */
const random = (seed: number) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};

class Writer {
  rand: () => number;
  vars: Variable[] = [];
  count = 0;
  loops = false;
  inLoop = 0;
  inCallback = false;
  inTry = 0;
  constructor(rand: () => number) { this.rand = rand; }

  int(lo: number, hi: number): number { return lo + Math.floor(this.rand() * (hi - lo + 1)); }
  chance(p: number): boolean { return this.rand() < p; }
  pick<T>(xs: readonly T[]): T { return xs[this.int(0, xs.length - 1)]!; }
  name(): string { return `v${this.count++}`; }
  has(kind: Kind, also: (v: Variable) => boolean = () => true): Variable[] { return this.vars.filter((v) => v.kind === kind && also(v)); }

  literal(kind: Kind): Value {
    switch (kind) {
      case "int": return this.chance(0.8) ? this.int(-6, 7) : this.pick([100, 255, 2 ** 31, -(2 ** 31), 2 ** 32 + 3, Number.MAX_SAFE_INTEGER, -Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER - 1]);
      case "bool": return this.chance(0.5);
      case "number": return this.pick([0, -0, 0.1, 0.5, -1.5, 3, 1e308, -1e308, 5e-324, NaN, Infinity, -Infinity]);
      case "string": return this.pick(["", "a", "ab", "ba", "aab", "é", "\ud83d\ude00", "\"\\"]);
      case "ints": return Array.from({ length: this.int(0, 4) }, () => this.literal("int"));
      case "points": return Array.from({ length: this.int(0, 3) }, () => this.literal("point"));
      case "map": return new Map(Array.from({ length: this.int(0, 3) }, () => [this.int(-2, 3), this.int(-6, 7)]));
      case "set": return new Set(Array.from({ length: this.int(0, 3) }, () => this.int(-2, 3)));
      case "point": return { x: this.literal("int"), y: this.literal("int") };
      case "maybe": return this.chance(0.4) ? undefined : this.literal("point");
    }
  }

  /** `fixed` rules out bare literals, which TypeScript would compare too cleverly. */
  expr(kind: Kind, depth: number, fixed = false): Code {
    const sub = (k: Kind, f = false): Code => this.expr(k, depth - 1, f);
    const choices: (() => Code)[] = [];
    for (const v of this.has(kind)) choices.push(() => ({ ts: v.name, js: v.name }));
    if (!fixed && (kind === "int" || kind === "bool" || kind === "number" || kind === "string")) {
      choices.push(() => { const c = source(this.literal(kind)); return { ts: `(${c})`, js: `(${c})` }; });
    }
    if (kind === "int") {
      for (const v of this.has("ints")) choices.push(() => ({ ts: `${v.name}.length`, js: `${v.name}.length` }));
      for (const v of this.has("string")) choices.push(() => ({ ts: `${v.name}.length`, js: `${v.name}.length` }));
      for (const v of this.has("point")) choices.push(() => { const f = this.pick(["x", "y"]); return { ts: `${v.name}.${f}`, js: `${v.name}.${f}` }; });
      for (const v of this.has("points")) {
        const f = this.pick(["x", "y"]);
        choices.push(() => ({ ts: `${v.name}.length`, js: `${v.name}.length` }));
        choices.push(() => { const i = this.index(v.name, 0); return { ts: `${v.name}[${i.ts}]!.${f}`, js: `$at(${v.name}, ${i.js}).${f}` }; });
        choices.push(() => { const t = `(${v.name}.find((p) => p.${f} > a)?.y ?? 0)`; return { ts: t, js: t }; });
      }
      for (const v of [...this.has("map"), ...this.has("set")]) choices.push(() => ({ ts: `${v.name}.size`, js: `${v.name}.size` }));
      for (const v of this.has("map")) {
        choices.push(() => { const k = this.mapKey(), d = sub("int"); return { ts: `(${v.name}.get(${k.ts}) ?? ${d.ts})`, js: `(${v.name}.get(${k.js}) ?? ${d.js})` }; });
        choices.push(() => { const k = this.mapKey(); return { ts: `${v.name}.get(${k.ts})!`, js: `$some(${v.name}.get(${k.js}))` }; });
      }
      for (const v of this.has("maybe")) {
        choices.push(() => { const f = this.pick(["x", "y"]); const d = sub("int"); return { ts: `(${v.name}?.${f} ?? ${d.ts})`, js: `(${v.name}?.${f} ?? ${d.js})` }; });
        choices.push(() => ({ ts: `${v.name}!.x`, js: `$some(${v.name}).x` }));
      }
    }
    if (kind === "bool") for (const v of [...this.has("map"), ...this.has("set")]) choices.push(() => { const k = this.mapKey(); return { ts: `${v.name}.has(${k.ts})`, js: `${v.name}.has(${k.js})` }; });
    if (depth > 0) {
      const two = (k: Kind, f: (a: Code, b: Code) => Code, fix = false) => () => f(sub(k, fix), sub(k));
      const same = (op: string) => (a: Code, b: Code): Code => ({ ts: `(${a.ts} ${op} ${b.ts})`, js: `(${a.js} ${op} ${b.js})` });
      if (kind === "int") {
        for (const op of ["+", "-", "*"]) choices.push(two("int", (a, b) => ({ ts: `(${a.ts} ${op} ${b.ts})`, js: `$int(${a.js} ${op} ${b.js})` })));
        choices.push(two("int", (a, b) => ({ ts: `(${a.ts} % ${b.ts})`, js: `(${a.js} % $by(${b.js}))` }), true));
        choices.push(two("int", (a, b) => { const f = this.pick(["floor", "ceil", "trunc"]); return { ts: `Math.${f}(${a.ts} / ${b.ts})`, js: `Math.${f}(${a.js} / $by(${b.js}))` }; }, true));
        choices.push(two("int", (a, b) => { const f = this.pick(["min", "max"]); return { ts: `Math.${f}(${a.ts}, ${b.ts})`, js: `Math.${f}(${a.js}, ${b.js})` }; }));
        choices.push(two("int", same(this.pick(["&", "|", "^", "<<", ">>", ">>>"]))));
        choices.push(() => { const a = sub("int"); return { ts: `(~${a.ts})`, js: `(~${a.js})` }; });
        for (const v of this.has("ints")) choices.push(() => { const i = this.index(v.name, depth - 1); return { ts: `${v.name}[${i.ts}]!`, js: `$at(${v.name}, ${i.js})` }; });
      }
      if (!this.inCallback) for (const v of this.has("ints")) {
        if (kind === "bool") choices.push(() => { const f = this.pick(["every", "some"]), g = this.callback("bool"); return { ts: `${v.name}.${f}(${g.ts})`, js: `${v.name}.${f}(${g.js})` }; });
        if (kind === "int") {
          choices.push(() => { const g = this.callback("bool"); return { ts: `${v.name}.findIndex(${g.ts})`, js: `${v.name}.findIndex(${g.js})` }; });
          choices.push(() => { const g = this.callback("bool"); return { ts: `(${v.name}.find(${g.ts}) ?? a)`, js: `(${v.name}.find(${g.js}) ?? a)` }; });
          choices.push(() => {
            this.loops = true;
            const s = this.name(), x = this.name(), f = this.pick(["max", "min"]);
            const text = `${v.name}.reduce((${s}, ${x}, i) => `;
            return { ts: `${text}{ invariant(${s} ${f === "max" ? ">=" : "<="} a); return Math.${f}(${s}, ${x}); }, a)`, js: `${text}Math.${f}(${s}, ${x}), a)` };
          });
        }
      }
      if (kind === "number") for (const op of ["+", "-", "*", "/"]) choices.push(two("number", same(op), true));
      if (kind === "string") {
        choices.push(two("string", same("+"), true));
        choices.push(() => { const a = sub("string", true), i = sub("int"), j = sub("int"); return { ts: `${a.ts}.slice(${i.ts}, ${j.ts})`, js: `${a.js}.slice(${i.js}, ${j.js})` }; });
        choices.push(() => { const a = sub("string", true), f = this.pick(["trim()", "trimStart()", "trimEnd()", 'replace("a", "xy")', 'replaceAll("a", "")', "padStart(3)", 'padEnd(4, "ab")', "repeat(2)"]); return { ts: `${a.ts}.${f}`, js: `${a.js}.${f}` }; });
        choices.push(() => { const a = sub("string", true), i = sub("int"); return { ts: `${a.ts}.charAt(${i.ts})`, js: `${a.js}.charAt(${i.js})` }; });
      }
      if (kind === "bool") {
        choices.push(two("int", same(this.pick(["<", "<=", ">", ">=", "===", "!=="])), true));
        if (this.has("number").length) choices.push(two("number", same(this.pick(["<", "<=", ">", ">=", "===", "!=="])), true));
        if (this.has("string").length) choices.push(two("string", same(this.pick(["===", "<", "<=", ">", ">="])), true));
        if (this.has("string").length) choices.push(() => { const a = sub("string", true), b = sub("string"), f = this.pick(["includes", "startsWith", "endsWith"]); return { ts: `${a.ts}.${f}(${b.ts})`, js: `${a.js}.${f}(${b.js})` }; });
        for (const v of this.has("maybe")) choices.push(() => ({ ts: `(${v.name} === undefined)`, js: `(${v.name} === undefined)` }));
        choices.push(two("bool", same(this.pick(["&&", "||"])), true));
        choices.push(() => { const a = sub("bool", true); return { ts: `(!${a.ts})`, js: `(!${a.js})` }; });
      }
      if (kind === "int" || kind === "string") choices.push(() => { const c = sub("bool", true), a = sub(kind, true), b = sub(kind, true); return { ts: `(${c.ts} ? ${a.ts} : ${b.ts})`, js: `(${c.js} ? ${a.js} : ${b.js})` }; });
    }
    if (depth > 0 && !this.inCallback) {
      if (kind === "int" || kind === "string" || kind === "number") choices.push(() => { const c = sub("bool", true), a = sub(kind, true), b = sub(kind, true); return { ts: `choose(${c.ts}, ${a.ts}, ${b.ts})`, js: `choose(${c.js}, ${a.js}, ${b.js})` }; });
      if (kind === "int") {
        for (const v of this.has("ints")) choices.push(() => { const d = sub("int", true); return { ts: `lastOf(${v.name}, ${d.ts})`, js: `lastOf(${v.name}, ${d.js})` }; });
        for (const v of this.has("points")) choices.push(() => { const d = sub("int"), f = this.pick(["x", "y"]); return { ts: `lastOf(${v.name}, { x: 1, y: ${d.ts} }).${f}`, js: `lastOf(${v.name}, { x: 1, y: ${d.js} }).${f}` }; });
      }
    }
    if (choices.length === 0) return this.fallback(kind);
    return this.pick(choices)();
  }

  /** `(x, i) => …`, for an array method. */
  private callback(kind: Kind): Code {
    const outer = this.vars, x = this.name(), i = this.name();
    this.inCallback = true;
    this.vars = [...outer, { name: x, kind: "int" }, { name: x, kind: "int" }, { name: i, kind: "int" }];
    const e = this.expr(kind, 1, true);
    this.vars = outer;
    this.inCallback = false;
    return { ts: `(${x}, ${i}) => ${e.ts}`, js: `(${x}, ${i}) => ${e.js}` };
  }

  /** Mostly a small number, so that it is often one that is there. */
  private mapKey(): Code {
    if (this.chance(0.3)) return this.expr("int", 0);
    const at = this.pick(["a", "0", "1", "2", "(-1)"]);
    return { ts: at, js: at };
  }

  /** Mostly near the ends of the array, where mistakes are. */
  private index(xs: string, depth: number): Code {
    if (this.chance(0.4)) return this.expr("int", depth);
    const at = this.pick([`${xs}.length`, `(${xs}.length - 1)`, "0", "(-1)", "1", "2"]);
    return { ts: at, js: at };
  }

  /** Something of this kind that is not a plain literal. Every function has an int parameter `a`. */
  private fallback(kind: Kind): Code {
    const c = source(this.literal(kind));
    if (kind === "ints" || kind === "point" || kind === "maybe" || kind === "points" || kind === "map" || kind === "set") return { ts: `(${c})`, js: `(${c})` };
    const d = source(this.literal(kind));
    return { ts: `(a > 0 ? ${c} : ${d})`, js: `(a > 0 ? ${c} : ${d})` };
  }

  /** New variables are visible only until the block ends. */
  block(size: number, depth: number, ret: Kind): Code {
    const outer = this.vars;
    this.vars = [...outer];
    const parts = Array.from({ length: size }, () => this.statement(depth, ret));
    this.vars = outer;
    return { ts: parts.map((p) => p.ts).join(" "), js: parts.map((p) => p.js).join(" ") };
  }

  statement(depth: number, ret: Kind): Code {
    const declare = (): Code => {
      const kind = this.pick<Kind>(["int", "int", "int", "bool", "string", "number", "ints", "point", "points", "map", "set"]);
      const made = kind === "map" || kind === "set" || kind === "ints" || kind === "point" || kind === "points";
      const v = made ? { ts: source(this.literal(kind)), js: "" } : this.expr(kind, 2);
      if (made) v.js = v.ts;
      const name = this.name();
      this.vars.push({ name, kind, writable: true });
      return { ts: `let ${name}: ${TYPES[kind]} = ${v.ts};`, js: `let ${name} = ${v.js};` };
    };
    const choices: (() => Code)[] = [declare, declare];
    const writable = (k: Kind): Variable[] => this.has(k, (v) => !!v.writable);
    for (const v of [...writable("int"), ...writable("bool"), ...writable("string")]) choices.push(() => { const e = this.expr(v.kind, 2); return { ts: `${v.name} = ${e.ts};`, js: `${v.name} = ${e.js};` }; });
    for (const v of writable("int")) choices.push(() => { const e = this.expr("int", 1); return { ts: `${v.name} += ${e.ts};`, js: `${v.name} = $int(${v.name} + ${e.js});` }; });
    for (const v of writable("ints")) {
      choices.push(() => { const i = this.index(v.name, 1), e = this.expr("int", 1); return { ts: `${v.name}[${i.ts}] = ${e.ts};`, js: `$put(${v.name}, ${i.js}, ${e.js});` }; });
      if (!v.param && !this.inLoop) choices.push(() => { const e = this.expr("int", 1); return { ts: `${v.name}.push(${e.ts});`, js: `${v.name}.push(${e.js});` }; });
    }
    for (const v of [...writable("map"), ...writable("set")]) {
      choices.push(() => { const k = this.mapKey(), e = this.expr("int", 1), [m, x] = v.kind === "map" ? ["set", [k, e]] as const : ["add", [k]] as const; return { ts: `${v.name}.${m}(${x.map((y) => y.ts).join(", ")});`, js: `${v.name}.${m}(${x.map((y) => y.js).join(", ")});` }; });
      choices.push(() => { const k = this.mapKey(), name = this.name(); this.vars.push({ name, kind: "bool" }); return { ts: `const ${name}: boolean = ${v.name}.delete(${k.ts});`, js: `const ${name} = ${v.name}.delete(${k.js});` }; });
      choices.push(() => ({ ts: `${v.name}.clear();`, js: `${v.name}.clear();` }));
    }
    for (const v of [...this.has("map"), ...this.has("set")]) {
      choices.push(() => { const name = this.name(), text = `new ${v.kind === "map" ? "Map" : "Set"}(${v.name})`; this.vars.push({ name, kind: v.kind, writable: true }); return { ts: `const ${name} = ${text};`, js: `const ${name} = ${text};` }; });
      // Nothing is known about the order, so what the run gives may be neither proved nor disproved.
      choices.push(() => { this.loops = true; const name = this.name(), text = `[...${v.name}${v.kind === "map" ? this.pick([".keys()", ".values()"]) : ""}]`; this.vars.push({ name, kind: "ints", writable: true }); return { ts: `const ${name} = ${text};`, js: `const ${name} = ${text};` }; });
    }
    // With some items repeated, the exact size is not known.
    for (const v of this.has("ints")) choices.push(() => { this.loops = true; const name = this.name(); this.vars.push({ name, kind: "set", writable: true }); return { ts: `const ${name} = new Set(${v.name});`, js: `const ${name} = new Set(${v.name});` }; });
    for (const v of writable("points")) {
      const item = (): Code => { const x = this.expr("int", 1), y = this.expr("int", 0); return { ts: `{ x: ${x.ts}, y: ${y.ts} }`, js: `{ x: ${x.js}, y: ${y.js} }` }; };
      choices.push(() => { const i = this.index(v.name, 0), e = item(); return { ts: `${v.name}[${i.ts}] = ${e.ts};`, js: `$put(${v.name}, ${i.js}, ${e.js});` }; });
      if (!v.param && !this.inLoop) choices.push(() => { const e = item(); return { ts: `${v.name}.push(${e.ts});`, js: `${v.name}.push(${e.js});` }; });
    }
    for (const v of [...writable("ints"), ...writable("points")]) choices.push(() => ({ ts: `swapEnds(${v.name});`, js: `swapEnds(${v.name});` }));
    for (const v of [...this.has("ints"), ...this.has("points")]) choices.push(() => {
      const name = this.name(), kind = this.pick<Kind>(["ints", "points"]), n = v.kind === "ints" ? "p" : `p.${this.pick(["x", "y"])}`, text = `mapped(${v.name}, (p) => ${kind === "ints" ? n : `({ x: ${n}, y: 3 })`})`;
      this.vars.push({ name, kind, writable: true });
      return { ts: `const ${name} = ${text};`, js: `const ${name} = ${text};` };
    });
    for (const v of this.has("points")) choices.push(() => {
      const name = this.name(), [m, t] = this.pick([["filter", "p.x > a"], ["map", "({ x: p.y, y: p.x })"], ["slice", ""]] as const), text = `${v.name}.${m}(${m === "slice" ? "1" : `(p) => ${t}`})`;
      this.vars.push({ name, kind: "points", writable: true });
      return { ts: `const ${name}: Point[] = ${text};`, js: `const ${name} = ${text};` };
    });
    for (const v of writable("point")) choices.push(() => { const f = this.pick(["x", "y"]), e = this.expr("int", 1); return { ts: `${v.name}.${f} = ${e.ts};`, js: `${v.name}.${f} = ${e.js};` }; });
    // Another name for the same object: writes through either must show in both.
    for (const v of [...writable("ints"), ...writable("point"), ...writable("points"), ...writable("map"), ...writable("set")]) if (!this.inLoop) choices.push(() => {
      const name = this.name();
      this.vars.push({ name, kind: v.kind, param: v.param, writable: true });
      return { ts: `const ${name} = ${v.name};`, js: `const ${name} = ${v.name};` };
    });
    for (const v of this.has("point")) choices.push(() => {
      const [x, y] = [this.name(), this.name()];
      this.vars.push({ name: x, kind: "int" }, { name: y, kind: "int" });
      return { ts: `const { x: ${x}, y: ${y} } = ${v.name};`, js: `const { x: ${x}, y: ${y} } = ${v.name};` };
    });
    for (const v of this.has("ints")) choices.push(() => {
      const f = this.pick(["map", "filter"]), g = this.callback(f === "map" ? "int" : "bool"), name = this.name();
      this.vars.push({ name, kind: "ints", writable: true });
      return { ts: `const ${name} = ${v.name}.${f}(${g.ts});`, js: `const ${name} = ${v.name}.${f}(${g.js});` };
    });
    for (const v of this.has("ints")) choices.push(() => {
      const x = this.name(), d = this.expr("int", 1);
      this.vars.push({ name: x, kind: "int" });
      return { ts: `const [${x} = ${d.ts}] = ${v.name};`, js: `const [${x} = ${d.js}] = ${v.name};` };
    });
    if (this.inTry) choices.push(() => { const c = this.expr("bool", 1, true); return { ts: `if (${c.ts}) throw new Error("x");`, js: `if (${c.js}) throw new Error("x");` }; });
    if (depth > 0) {
      choices.push(() => {
        this.inTry++;
        const a = this.block(this.int(1, 3), depth - 1, ret);
        this.inTry--;
        const b = this.block(this.int(0, 2), depth - 1, ret);
        return { ts: `try { ${a.ts} } catch { ${b.ts} }`, js: `try { ${a.js} } catch (e) { $real(e); ${b.js} }` };
      });
      choices.push(() => {
        const c = this.expr("bool", 2, true), a = this.block(this.int(1, 2), depth - 1, ret), b = this.block(this.int(0, 2), depth - 1, ret);
        return { ts: `if (${c.ts}) { ${a.ts} } else { ${b.ts} }`, js: `if (${c.js}) { ${a.js} } else { ${b.js} }` };
      });
      choices.push(() => { const c = this.expr("bool", 2, true), e = this.expr(ret, 1); return { ts: `if (${c.ts}) return ${e.ts};`, js: `if (${c.js}) return ${e.js};` }; });
      choices.push(() => {
        const e = this.chance(0.6) ? { ts: "a", js: "a" } : this.expr("int", 1, true), from = this.int(-1, 0);
        const cases = Array.from({ length: this.int(1, 3) }, (_, i) => ({ at: `case ${from + i}:`, body: this.block(1, depth - 1, ret), end: this.chance(0.6) ? " break;" : "" }));
        if (this.chance(0.6)) cases.splice(this.int(0, cases.length), 0, { at: "default:", body: this.block(1, depth - 1, ret), end: this.chance(0.6) ? " break;" : "" });
        const all = (k: "ts" | "js"): string => cases.map((c) => `${c.at} { ${c.body[k]} }${c.end}`).join(" ");
        return { ts: `switch (${e.ts}) { ${all("ts")} }`, js: `switch (${e.js}) { ${all("js")} }` };
      });
      for (const v of this.has("ints", (x) => !x.writable || !!x.param)) if (!this.inLoop) choices.push(() => {
        this.loops = true;
        this.inLoop++;
        const outer = this.vars, i = this.name(), x = this.name();
        // The array itself must not change while it is walked.
        this.vars = [...outer.filter((o) => o.kind !== "ints" || !o.writable), { name: i, kind: "int" }];
        const promise = this.expr("bool", 1, true);
        this.vars.push({ name: x, kind: "int" });
        const body = this.block(this.int(1, 2), depth - 1, ret), leave = this.chance(0.3) ? this.pick([" if (a > 2) break;", " if (a > 2) continue;"]) : "";
        this.vars = outer;
        this.inLoop--;
        // The run ignores the invariant: whether it holds is what tsproof has to find out.
        const head = `for (const [${i}, ${x}] of ${v.name}.entries())`;
        return { ts: `${head} { invariant(${this.chance(0.5) ? `${i} >= 0` : promise.ts}); ${body.ts}${leave} }`, js: `${head} { ${body.js}${leave} }` };
      });
    }
    return this.pick(choices)();
  }
}

/** A value as source code that keeps -0 and undefined. */
const source = (v: Value): string => {
  if (v === undefined) return "undefined";
  if (typeof v === "number") return Object.is(v, -0) ? "-0" : String(v);
  if (typeof v !== "object") return JSON.stringify(v);
  if (Array.isArray(v)) return `[${v.map(source).join(", ")}]`;
  if (v instanceof Map) return `new Map([${[...v].map(source).join(", ")}])`;
  if (v instanceof Set) return `new Set([${[...v].map(source).join(", ")}])`;
  return `{ ${Object.entries(v).map(([k, x]) => `${k}: ${source(x)}`).join(", ")} }`;
};

/** A condition saying that `e` is exactly this value. */
const equals = (e: string, kind: Kind, v: Value): string => {
  if (Array.isArray(v)) return `(${[`${e}.length === ${v.length}`, ...v.map((x, i) => equals(`${e}[${i}]!`, kind === "points" ? "point" : "int", x))].join(" && ")})`;
  if (v instanceof Map) return `(${[`${e}.size === ${v.size}`, ...[...v].map(([k, x]) => `${e}.get(${k}) === ${x}`), `forall(${e}, (k) => ${[...v.keys()].map((k) => `k === ${k}`).join(" || ") || "false"})`].join(" && ")})`;
  if (v instanceof Set) return `(${[`${e}.size === ${v.size}`, ...[...v].map((k) => `${e}.has(${k})`), `forall(${e}, (k) => ${[...v].map((k) => `k === ${k}`).join(" || ") || "false"})`].join(" && ")})`;
  if (kind === "maybe") return v === undefined ? `(${e} === undefined)` : `(${e} !== undefined && ${equals(e, "point", v)})`;
  if (kind === "point") { const p = v as { x: number; y: number }; return `(${e}.x === ${source(p.x)} && ${e}.y === ${source(p.y)})`; }
  if (kind === "number") return Number.isNaN(v) ? `Number.isNaN(${e})` : v === 0 ? `(${e} === 0 && 1 / ${e} === ${Object.is(v, -0) ? "-Infinity" : "Infinity"})` : `(${e} === ${source(v)})`;
  return `(${e} === ${source(v)})`;
};

/** How many inputs each function is pinned to. */
const INPUTS = 4;

type Run = { result: Value; after: Value[] } | { trap: string };
interface Case { name: string; line: string; what: "same" | "other" | "guess"; params: Variable[]; run: (args: Value[]) => Run; loops: boolean; holds?: (args: Value[], r: Extract<Run, { after: Value[] }>) => boolean; input?: Value[]; trapped?: boolean; writer: Writer }

/** Each function has to use one of these, in turn, so that nothing is left to luck. */
const FEATURES = [
  / \+ /, / - /, / \* /, / % /, /Math\.floor/, /Math\.ceil/, /Math\.trunc/, /Math\.m(in|ax)/, / & /, / \| /, / \^ /, /~/, / << /, / >> /, / >>> /, / (<<|>>|>>>) [a-d]/, /[a-d] << \(\d/, /[a-d] >> \(\d/, /[a-d] >>> \(\d/, /[a-d] [&|^] \(-?\d/,
  /\.length\]!/, /\[\(-1\)\]!/, /\]!/, /\?\./, /!\.x/, /\.slice/, /\.slice\(\(-\d/, /\.(trim|trimStart|trimEnd)\(/, /\.replace/, /\.(pad|repeat)/, /\.slice\([^,]*, \(-\d/, /(v\d+) = \w+\.map.*\1\.length/, /\.charAt/, /includes|With/, / \? /, /&&|\|\|/, / (===|!==) /, / (<|<=|>|>=) /,
  /switch \(a\).*case -?\d+: \{[^{}]*\} (case -?\d+|default): \{ if \([^{}]*return/, /default: .*case/, /\]!\.[xy]/, /\] = \{/, /push\(\{/, /Point\[\] = \w+\.(map|filter|slice)/, /find\(\(p\)/, /entries/, /entries.*(break|continue)/, /\.every/, /\.some/, /\.findIndex/, /\.find\(/, /\.reduce/, /(v\d+) = \w+\.map.*\1[.[]/, /(v\d+) = \w+\.filter.*\1\[/, /(v\d+) = \w+\.filter.*\1\.length/, /\.push/, /\] = [^m]/, /\.[xy] = /, /const v\d+ = [a-dv]\d*;.*(\] = |\.[xy] = )/, /const \{/, /const \[v\d+ = /, /\+= /, /if \(.*return.*return/,
  /\.get\([^)]*\) \?\?/, /\.get\(.*\)!/, /\.has\(/, /\.set\(.*\.size/, /\.add\(/, /\.delete\(.*(size|has)/, /\.clear\(\)/, /(v\d+) = new \w+\((v\d+)\);.* \1\.(set|add|delete|clear)\(.*\2\.(size|has|get)/, /(v\d+) = new \w+\((v\d+)\);.* \2\.(set|add|delete|clear)\(.*\1\.(size|has|get)/, /= new Set\(\w+\)/, /\[\.\.\.\w+\.keys/, /\[\.\.\.\w+\.values/, /\[\.\.\.\w+\]/,
  /try \{.*throw.*\} catch \{ \w/, /try \{ .*(=|push|set).*throw.*\} catch \{.*return/, /for .*try \{.*throw.*catch/,
  /choose\(/, /lastOf\(\w+, [^{]/, /lastOf\(\w+, \{/, /swapEnds\((\w+)\).*\1[.[]/, /(v\d+) = mapped\(.*\1[.[]/,
];

const generate = (rand: () => number, id: number): Case[] => {
  const feature = FEATURES[id % FEATURES.length]!;
  let w: Writer, params: Variable[], ret: Kind, body: Code;
  for (let tries = 0; ; tries++) {
    w = new Writer(rand);
    params = [{ name: "a", kind: "int", param: true }];
    for (const name of ["b", "c", "d"].slice(0, w.int(1, 3))) {
      const kind = w.pick<Kind>(["int", "bool", "number", "string", "ints", "ints", "point", "maybe", "points", "map", "set"]);
      params.push({ name, kind, param: true, writable: (kind === "ints" || kind === "point" || kind === "points" || kind === "map" || kind === "set") && w.chance(0.5) });
    }
    w.vars = [...params];
    ret = w.pick<Kind>(["int", "int", "int", "bool", "string", "number"]);
    // The last expression may use everything declared at the top, so the statements share its scope.
    const parts = Array.from({ length: w.pick([0, 0, 1, 2, 4]) }, () => w.statement(2, ret));
    const last = w.expr(ret, 2);
    body = { ts: `${parts.map((p) => p.ts).join(" ")} return ${last.ts};`, js: `${parts.map((p) => p.js).join(" ")} return ${last.js};` };
    // Long functions split into thousands of paths and rarely find more than short ones.
    if ((feature.test(body.ts) && body.ts.length < 260) || tries > 20000) break;
  }
  const real = new Function(...Object.keys(RUNTIME), `return (${params.map((p) => p.name).join(", ")}) => { ${body.js} };`)(...Object.values(RUNTIME)) as (...a: Value[]) => Value;
  const run = (args: Value[]): Run => {
    const after = structuredClone(args);
    try { return { result: real(...after), after }; } catch (e) { if (e instanceof Trap) return { trap: e.message }; throw e; }
  };
  const changed = params.filter((p) => p.writable).map((p) => p.name);
  const line = (name: string, contract: string): string =>
    `export const ${name} = (${params.map((p) => `${p.name}: ${TYPES[p.kind]}`).join(", ")}): ${TYPES[ret]} => { total(); ${changed.length ? `modifies(${changed.join(", ")}); ` : ""}${contract} ${body.ts} };`;
  const shared = { params, run, loops: w.loops, writer: w };

  const out: Case[] = [];
  for (let k = 0; k < INPUTS; k++) {
    // At least one negative, one positive and one that is anything.
    const input = params.map((p) => (p.kind === "int" && k < 2 ? w.int(1, w.pick([1, 9])) * (k ? 1 : -1) : w.literal(p.kind))), r = run(input);
    const pre = params.map((p, i) => `requires(${equals(p.name, p.kind, input[i])});`).join(" ");
    const other = `other${id}_${k}`, same = `same${id}_${k}`;
    if ("trap" in r) { out.push({ ...shared, name: other, what: "other", line: line(other, pre), input, trapped: true }); continue; }
    const post = [equals("r", ret, r.result), ...params.flatMap((p, i) => (p.writable ? [equals(p.name, p.kind, r.after[i])] : []))].join(" && ");
    out.push({ ...shared, name: same, what: "same", line: line(same, `${pre} ensures((r) => ${post});`), input });
    out.push({ ...shared, name: other, what: "other", line: line(other, `${pre} ensures((r) => !(${post}));`), input });
  }
  // A promise about the result, as an expression over the parameters and `r`.
  const g = new Writer(rand);
  g.vars = [...params.filter((p) => !p.writable && p.kind !== "ints" && p.kind !== "maybe" && p.kind !== "points" && p.kind !== "map" && p.kind !== "set"), { name: "r", kind: ret }];
  const small = g.pick([`r === ${ret === "int" ? g.pick(["a", "0"]) : "r"}`, ""]);
  const promise = small || g.expr("bool", 1, true).ts;
  // Contract arithmetic is exact, so promises that calculate are left out: running them would round.
  const usable = !/[-+*/%]|Math|<<|>>|[&|^~](?![&|])/.test(promise.replace(/\(-/g, "("));
  if (usable) {
    const limits = params.map((p) => (p.kind === "int" ? `requires(${p.name} >= -1000 && ${p.name} <= 1000);` : p.kind === "ints" || p.kind === "points" ? `requires(${p.name}.length <= 4);` : "")).join(" ");
    const judge = new Function(...params.map((p) => p.name), "r", `return ${promise.replace(/!(?=[.\s)])/g, "")};`) as (...a: Value[]) => boolean;
    out.push({ ...shared, name: `guess${id}`, what: "guess", line: line(`guess${id}`, `${limits} ensures((r) => ${promise});`), holds: (args, x) => judge(...args.map((v, i) => (params[i]!.writable ? x.after[i] : v)), x.result) });
  }
  return out;
};

const allowed = (params: Variable[], args: Value[]): boolean => params.every((p, i) => {
  const v = args[i];
  return p.kind === "int" ? Math.abs(v as number) <= 1000 : p.kind === "ints" ? (v as Value[]).length <= 4 : true;
});

export interface Outcome { seed: number; problems: string[]; counts: Record<string, number> }

export const fuzz = async (seed: number, count: number, dir: string): Promise<Outcome> => {
  const rand = random(seed);
  let cases = Array.from({ length: count }, (_, i) => generate(rand, i)).flat();
  const problems: string[] = [];
  const counts: Record<string, number> = { functions: cases.length, "not valid TypeScript": 0, proved: 0, disproved: 0, undecided: 0, unsupported: 0, "real runs": 0 };
  const file = path.join(dir, `fuzz-${process.pid}-${seed}.ts`);
  let functions: FunctionReport[] = [];
  try {
    // TypeScript rejects some of it, for example comparisons that can never be true. Those are dropped.
    for (let k = 0; k < 5; k++) {
      fs.mkdirSync(dir, { recursive: true });
      fs.writeFileSync(file, [HEAD, ...cases.map((c) => c.line)].join("\n"));
      const r = await verify([file], { timeout: 1500, cache: false });
      // The helpers come first, and must hold themselves.
      const helpers = r.functions.filter((f) => f.line <= HEAD.split("\n").length), wrong = helpers.find((f) => f.status !== "verified");
      if (wrong && r.errors.length === 0) throw new Error(`${wrong.name} is ${wrong.status}`);
      functions = r.functions.slice(helpers.length);
      if (r.errors.length === 0) break;
      const skip = HEAD.split("\n").length + 1;
      const bad = new Set(r.errors.map((e) => (e.line ?? 0) - skip));
      const kept = cases.filter((_, i) => !bad.has(i));
      if (kept.length === cases.length) throw new Error(r.errors[0]!.message);
      counts["not valid TypeScript"]! += cases.length - kept.length;
      cases = kept;
    }
  } finally {
    fs.rmSync(file, { force: true });
  }
  if (functions.length !== cases.length) throw new Error(`${functions.length} reports for ${cases.length} functions`);

  cases.forEach((c, i) => {
    const f = functions[i]!;
    const report = (why: string): void => void problems.push(`${why}\n  ${c.line}`);
    if (f.status === "unsupported") {
      counts.unsupported!++;
      if (process.env.FUZZ_VERBOSE) console.error(`refused: ${f.error!.message}`);
      return;
    }
    const real = f.goals.filter((g) => g.kind !== "trivial");
    const proved = real.every((g) => g.status === "proved");
    const undecided = !proved && real.every((g) => g.status !== "failed");
    counts[proved ? "proved" : undecided ? "undecided" : "disproved"]!++;
    if (c.what === "other" && proved) report(`FALSE PROOF: for ${source(c.input!)} the real run ${c.trapped ? `stops with ${JSON.stringify(c.run(c.input!))}` : "gives the result this contract rules out"}`);
    if (c.what === "same" && !c.loops && !proved && !undecided) {
      const g = real.find((x) => x.status === "failed")!;
      report(`WRONG MODEL: for ${source(c.input!)} the real run is fine, but ${g.kind} is disproved: ${g.message}`);
    }
    if (c.what === "guess" && proved) {
      for (let k = 0; k < 200; k++) {
        const args = c.params.map((p) => c.writer.literal(p.kind));
        if (!allowed(c.params, args)) continue;
        counts["real runs"]!++;
        const r = c.run(args);
        if ("trap" in r || !c.holds!(args, r)) { report(`FALSE PROOF: broken by ${source(args)}, which gives ${"trap" in r ? r.trap : source(r.result)}`); break; }
      }
    }
    if (c.what === "guess") for (const g of real) {
      // A made-up invariant may well be false. The program itself then does nothing wrong.
      if (g.status !== "failed" || !g.concrete || !g.inputs || g.kind === "invariant") continue;
      const args = g.inputs.map((x) => new Function(`return (${x.source});`)() as Value);
      counts["real runs"]!++;
      const r = c.run(args);
      if (g.kind === "ensures" ? !("trap" in r) && c.holds!(args, r) : !("trap" in r)) report(`WRONG COUNTEREXAMPLE: ${source(args)} does not break ${g.kind}: ${g.message}`);
    }
  });
  return { seed, problems, counts };
};

if (import.meta.main) {
  const { values } = parseArgs({ options: { seed: { type: "string" }, count: { type: "string", default: "150" } } });
  const seed = values.seed === undefined ? Math.floor(Math.random() * 1e9) : Number(values.seed);
  const r = await fuzz(seed, Number(values.count), path.join(import.meta.dirname, "../test/.tmp"));
  for (const p of r.problems) console.log(`${p}\n`);
  console.log(`seed ${seed}: ${r.problems.length} problem(s). ${Object.entries(r.counts).map(([k, n]) => `${n} ${k}`).join(", ")}`);
  process.exit(r.problems.length ? 1 : 0);
}
