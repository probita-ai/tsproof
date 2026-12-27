// False proofs that a review found before they were released. Each must stay refused.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { check, fn, mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("an object that is kept under a slightly different type", async () => assert.deepEqual(await mismatches(`
type A = { a: int; b: int }; type B = { b: int; a: int };
type Lit = { k: "a"; n: int }; type Wide = { k: string; n: int };
type Few = { n: int }; type Opt = { n: int; m?: int };
class Base { n: int = 0; wrap(): Base[] { total(); fresh(); ensures((out) => out.length === 1 && out[0]!.n === this.n); return [this]; } }
class Kid extends Base { extra: int = 0; }
class Holder { r: B; constructor(x: A) { total(); ensures(() => this.r.a === x.a); this.r = x; } }
const wrap = (r: A): B[] => { total(); fresh(); ensures((out) => out.length === 1 && out[0]!.a === r.a); return [r]; };
const wrapLit = (r: Lit): Wide[] => { total(); fresh(); ensures((out) => out.length === 1 && out[0]!.n === r.n); return [r]; };
const store = (out: B[], x: A): void => { total(); modifies(out); requires(out.length > 0); ensures(() => out.length === old(out).length && out[0]!.a === x.a); out[0] = x; };
const inMap = (r: A): Map<string, B> => { total(); fresh(); ensures((m) => m.has("x") && m.get("x")!.a === r.a); return new Map<string, B>([["x", r]]); };
export const no_order = (): int => { total(); ensures((n) => n === 1); const r: A = { a: 1, b: 2 }; const w = wrap(r); r.a = 5; return w[0]!.a; };
export const no_literal = (): int => { total(); ensures((n) => n === 1); const r: Lit = { k: "a", n: 1 }; const w = wrapLit(r); r.n = 5; return w[0]!.n; };
export const no_child = (r: Kid): int => { total(); modifies(r); requires(r.n === 1); ensures((n) => n === 1); const w = r.wrap(); r.n = 5; return w[0]!.n; };
export const no_constructor = (): int => { total(); ensures((n) => n === 1); const r: A = { a: 1, b: 2 }; const h = new Holder(r); r.a = 5; return h.r.a; };
export const no_store = (): int => { total(); ensures((n) => n === 1); const r: A = { a: 1, b: 2 }; const out: B[] = [{ a: 0, b: 0 }]; store(out, r); r.a = 5; return out[0]!.a; };
export const no_map = (): int => { total(); ensures((n) => n === 1); const r: A = { a: 1, b: 2 }; const m = inMap(r); r.a = 5; return m.get("x")!.a; };
export const ok_copy = (): int => { total(); ensures((n) => n === 1); const r: A = { a: 1, b: 2 }; const w = wrap({ ...r }); r.a = 5; return w[0]!.a; };
`), []));

test("a function that depends on the order of a set", async () => assert.deepEqual(await mismatches(`
const first = (s: Set<int>): int => { total(); ensures((r) => s.size === 0 || s.has(r)); for (const x of s) { invariant(index() === 0); return x; } return 0; };
const listed = (s: Set<int>): int => { total(); ensures((r) => s.size === 0 || s.has(r)); const xs = [...s]; return xs.length > 0 ? xs[0]! : 0; };
const viaKeys = (m: Map<int, int>): int => { total(); const xs = [...m.keys()]; return xs.length > 0 ? xs[0]! : 0; };
const indirect = (s: Set<int>): int => { total(); return listed(s); };
const size = (s: Set<int>): int => { total(); ensures((r) => r === s.size); return s.size; };
const both = (f: (s: Set<int>) => int, a: Set<int>, b: Set<int>): boolean => { total(); requires(T.equal(a, b)); ensures((r) => r); return f(a) === f(b); };
const any = <S>(f: (s: S) => int, a: S, b: S): boolean => { total(); requires(a === b); ensures((r) => r); return f(a) === f(b); };
const maps = (f: (m: Map<int, int>) => int): int => { total(); return 1; };
export const no_first = (): boolean => { total(); ensures((r) => r); return both(first, new Set([1, 2]), new Set([2, 1])); };
export const no_listed = (): boolean => { total(); ensures((r) => r); return both(listed, new Set([1, 2]), new Set([2, 1])); };
export const no_indirect = (): boolean => { total(); ensures((r) => r); return both(indirect, new Set([1, 2]), new Set([2, 1])); };
export const no_keys = (): int => { total(); return maps(viaKeys); };
export const no_generic = (a: Set<int>, b: Set<int>): boolean => { total(); requires(T.equal(a, b)); ensures((r) => r); return any(first, a, b); };
export const ok_size = (a: Set<int>, b: Set<int>): boolean => { total(); requires(T.equal(a, b)); ensures((r) => r); return both(size, a, b); };
`), []));

test("a callback that reads a changing array through { ys }", async () => assert.deepEqual(await mismatches(`
const bump = (ys: int[], f: (i: int) => int): void => { total(); modifies(ys); requires(ys.length === 2); ensures(() => ys.length === 2 && ys[1]! === f(0) && ys[0]! === 5); ys[0] = 5; ys[1] = f(0); };
export const no_shorthand = (): int => { total(); ensures((r) => r === 1); const ys: int[] = [1, 2]; bump(ys, (i) => ({ ys }).ys.length > 0 ? ({ ys }).ys[0]! : 0); return ys[1]!; };
export const no_plain = (): int => { total(); ensures((r) => r === 1); const ys: int[] = [1, 2]; bump(ys, (i) => ys.length > 0 ? ys[0]! : 0); return ys[1]!; };
export const ok_fixed = (): int => { total(); ensures((r) => r === 1); const ys: int[] = [1, 2], x = ys[0]!; bump(ys, (i) => x); return ys[1]!; };
`), []));

test("recursion that goes through an override", async () => {
  const r = await check(`
export class A { m(): int { total(); ensures((r) => r === 0); return this.n(); } n(): int { total(); ensures((r) => r === 0); return 0; } }
export class B extends A { override n(): int { total(); ensures((r) => r === 0); return this.m(); } }
export const go = (): int => { total(); ensures((r) => r === 0); return new B().m(); };`);
  assert.deepEqual(r.functions.map((f) => `${f.name} ${f.status}`), ["A.m unsupported", "A.n verified", "B.n unsupported", "go conditional"]);
  assert.match(fn(r, "A.m").error!.message, /recursion needs decreases/);
});

test("the initial value of a field that runs a getter", async () => assert.deepEqual(await mismatches(`
export class B { static get v(): int { total(); return 1; } static get r(): number { total(); return Math.random(); } }
export class no_A { y: int = B.v; z: int; constructor() { total(); ensures(() => this.z === 0); this.z = 0; } }
export class Plain { y: number = B.r; }
export const no_pick = (i: int): number => { total(); return new Plain().y; };
`), []));

test("fields called name and cls", async () => assert.deepEqual(await mismatches(`
export interface P { name: string; city: string }
export interface Q { city: string; name: string }
export interface N { name: int; cls: int }
export interface M { cls: int; name: int }
export const no_pick = (c: boolean, xs: readonly P[], ys: readonly Q[]): string => { total(); requires(!c && xs.length === 1 && ys.length === 1); ensures((r) => r === ys[0]!.city); const z = c ? xs : ys; return z[0]!.name; };
export const no_count = (xs: readonly N[], ys: readonly M[]): void => { total(); requires(xs.length === 1 && ys.length === 1 && xs[0]!.name === 1 && xs[0]!.cls === 2 && ys[0]!.name === 2 && ys[0]!.cls === 1); ensures(() => T.sameItems(xs, ys)); };
export const ok_same = (c: boolean, xs: readonly P[], ys: readonly P[]): int => { total(); ensures((r) => r === (c ? xs.length : ys.length)); const z = c ? xs : ys; return z.length; };
`), []));

test("zero with two minus signs, and goals the solver could not read", async () => assert.deepEqual(await mismatches(`
export const bad_ensures_zero = (): number => { total(); ensures((r) => Object.is(r, -(-0))); return -0.0; };
export const ok_zero = (): number => { total(); ensures((r) => Object.is(r, -0)); return -0.0; };
export const ok_map = (xs: readonly int[], f: (a: int, b: int) => int): int[] => { total(); fresh(); ensures((r) => implies(xs.length === 0, T.sameItems(r, xs))); return xs.map((x, i) => f(7, i)); };
export const bad_ensures_pop = (xs: string[]): void => { total(); modifies(xs); requires(xs.length < 5); ensures(() => 1 > 2 && T.sameItems(xs, old(xs))); xs.sort(); xs.pop(); xs.push("a"); const s = xs.join(); };
`, 4000), []));

test("overrides that are easy to miss", async () => {
  const A = "export class A { m(): int { total(); ensures((r) => r === 1); return 1; } call(): int { total(); ensures((r) => r === 1); return this.m(); } }\n";
  const errors = async (more: string): Promise<string> => (await check(A + more)).errors.map((e) => e.message).join();
  assert.match(await errors('export class B extends A { override ["m"](): int { return 2; } }'), /'m' replaces A.m, which has a contract/);
  assert.match(await errors('const k = "m"; export class B extends A { override [k](): int { return 2; } }'), /'m' replaces A.m, which has a contract/);
  assert.match(await errors("export const mk = (k: string) => class extends A { [k](): int { return 2; } };"), /only known at run time/);
  assert.match(await errors("const same = (c: typeof A): typeof A => c; export class B extends same(A) { override m(): int { return 2; } }"), /name the parent class directly/);
  assert.equal(await errors("export class B extends A { [Symbol.toStringTag] = 'b'; other(): int { return 2; } }"), "");
});

test("static getters are read through a class name", async () => assert.deepEqual(await mismatches(`
export class A { static get x(): int { total(); ensures((r) => r === 1); return 1; } static no_read(): int { total(); ensures((r) => r === 1); return this.x; } }
export class B extends A { static override get x(): int { return 2; } }
export const no_cast = (): int => { total(); ensures((r) => r === 1); return (B as typeof A).x; };
export const no_skipped = (xs: int[]): int => { total(); modifies(xs); requires(xs.length === 0); ensures((r) => r === 1 && xs.length === 0); return (xs.push(7), A).x; };
export const ok_name = (): int => { total(); ensures((r) => r === 1); return A.x; };
`), []));

test("a function that throws later is not caught where it is written", async () => assert.deepEqual(await mismatches(`
const boom = (x: int): undefined => { total(); throws(true); throw new Error("x"); };
const apply = (f: (x: int) => int): int => { total(); ensures((r) => r === f(0)); try { return f(0); } catch { return 7; } };
export const bad_throw_caught = (): int => { total(); ensures((r) => r === 0); try { return apply((x) => boom(x) ?? 0); } catch { return 0; } };
export const bad_throw_declared = (): int => { total(); throws(true); return apply((x) => boom(x) ?? 0); };
export const ok_inside = (): int => { total(); ensures((r) => r === 1); try { return apply((x) => (x > 0 ? 0 : 1)); } catch { return 0; } };
`), []));

test("a promise calls then() on what it is given", async () => assert.deepEqual(await mismatches(`
export class Box { v: int = 1; then(resolve: (x: any) => void): void { resolve(42); } }
export class Kid extends Box {}
export class Fine { v: int = 1; }
export const no_make = async (): Promise<Box> => { total(); fresh(); ensures((r) => r.v === 1); return new Box(); };
export const no_kid = async (): Promise<Kid> => { total(); fresh(); ensures((r) => r.v === 1); return new Kid(); };
export const ok_fine = async (): Promise<Fine> => { total(); fresh(); ensures((r) => r.v === 1); return new Fine(); };
`), []));

test("contracts learn nothing from beyond the end of an array", async () => assert.deepEqual(await mismatches(`
export const bad_ensures_popped = (xs: int[]): void => { total(); modifies(xs); requires(xs.length === 0); ensures(() => xs.length === 0 && xs[0] === 5); xs.push(5); xs.pop(); };
export const bad_ensures_fresh = (): int[] => { total(); fresh(); ensures((r) => r.length === 0 && r[0] === 5); const xs = [5]; xs.pop(); return xs; };
export const bad_ensures_empty = (): int[] => { total(); fresh(); ensures((r) => r[0] === 0); return []; };
export const bad_ensures_filled = (n: int): int[] => { total(); fresh(); requires(n >= 0 && n < 9); ensures((r) => r.length === n && r[n]! === 5); return new Array<int>(n).fill(5); };
export const bad_ensures_exists = (xs: int[]): void => { total(); modifies(xs); requires(xs.length === 0); ensures(() => exists(0, 1, (i) => xs[i]! === 5)); xs.push(5); xs.pop(); };
export const ok_filled = (n: int): int[] => { total(); fresh(); requires(n >= 0 && n < 9); ensures((r) => r.length === n && forall(0, n, (i) => r[i]! === 5)); return new Array<int>(n).fill(5); };
export const ok_popped = (xs: int[]): void => { total(); modifies(xs); requires(xs.length === 2); ensures(() => xs.length === 1 && xs[0] === old(xs)[0]); xs.pop(); };
export const ok_inside = (xs: readonly int[]): int[][] => { total(); fresh(); ensures((r) => forall(0, xs.length, (i) => r[i]!.length === 1 && r[i]![0]! === xs[i]!)); return xs.map((x) => [x]); };
const eq = <V>(a: V, b: V): boolean => { spec(); return T.equal(a, b); };
export const bad_ensures_differ = (): { p: int[]; q: int[] } => { total(); fresh(); ensures((r) => !eq<int[]>(r.p, r.q)); const p: int[] = [1]; const q: int[] = [1, 2]; q.pop(); return { p, q }; };
export const ok_alike = (): { p: int[]; q: int[] } => { total(); fresh(); ensures((r) => eq<int[]>(r.p, r.q) && T.equal(r.p, r.q)); const p: int[] = [1]; const q: int[] = [1, 2]; q.pop(); return { p, q }; };
export const bad_ensures_union = (c: boolean): { p: int | string; q: int | string } => { total(); fresh(); requires(!c); ensures((r) => !eq<int | string>(r.p, r.q)); const p: int | string = c ? 5 : "a"; const q: int | string = "a"; return { p, q }; };
`, 5000), []));

test("filling an array does not copy what it is filled with", async () => assert.deepEqual(await mismatches(`
type A = { a: int };
export const no_record = (): int => { total(); ensures((n) => n === 1); const r: A = { a: 1 }; const out: A[] = new Array<A>(1).fill(r); r.a = 5; return out[0]!.a; };
export const no_array = (): int => { total(); ensures((n) => n === 1); const r: int[] = [1]; const out: int[][] = new Array<int[]>(2).fill(r); r.push(2); return out[0]!.length; };
export const no_map = (): int => { total(); ensures((n) => n === 1); const r = new Map<int, int>([[1, 1]]); const out = new Array<Map<int, int>>(2).fill(r); r.set(2, 2); return out[0]!.size; };
export const no_param = (xs: int[]): int => { total(); modifies(xs); requires(xs.length === 1); ensures((n) => n === 1); const w = new Array<int[]>(1).fill(xs); xs.push(2); return w[0]!.length; };
export const no_inside = (): int => { total(); ensures((n) => n === 1); const r: int[] = [1]; const w = { p: new Array<int[]>(1).fill(r) }; r.push(2); return w.p[0]!.length; };
export const no_given = (r: int[]): int[][] => { total(); fresh(); modifies(r); ensures((o) => o.length === 1); return new Array<int[]>(1).fill(r); };
export const ok_new = (): A[] => { total(); fresh(); ensures((o) => o.length === 2 && o[1]!.a === 1); return new Array<A>(2).fill({ a: 1 }); };
export const ok_scalar = (): int[] => { total(); fresh(); ensures((o) => o.length === 2 && o[1] === 7); return new Array<int>(2).fill(7); };
`), []));

test("nothing left over makes two equal values differ", async () => assert.deepEqual(await mismatches(`
const eq = <V>(a: V, b: V): boolean => { spec(); return T.equal(a, b); };
type U = int | string;
type O = { m?: int };
type D = Record<string, int>;
export const bad_ensures_items = (c: boolean): { p: U[]; q: U[] } => { total(); fresh(); requires(!c); ensures((r) => !eq<U[]>(r.p, r.q)); const x: U = c ? 5 : "a"; return { p: [x], q: ["a"] }; };
export const bad_ensures_fill = (c: boolean): { p: U[]; q: U[] } => { total(); fresh(); requires(!c); ensures((r) => !eq<U[]>(r.p, r.q)); const x: U = c ? 5 : "a"; const y: U = "a"; return { p: new Array<U>(2).fill(x), q: new Array<U>(2).fill(y) }; };
export const bad_ensures_values = (c: boolean): { p: Map<int, U>; q: Map<int, U> } => { total(); fresh(); requires(!c); ensures((r) => !eq<Map<int, U>>(r.p, r.q)); const x: U = c ? 5 : "a"; return { p: new Map<int, U>([[1, x]]), q: new Map<int, U>([[1, "a"]]) }; };
export const bad_ensures_field = (c: boolean): { p: { a: U[] }; q: { a: U[] } } => { total(); fresh(); requires(!c); ensures((r) => !eq<{ a: U[] }>(r.p, r.q)); const x: U = c ? 5 : "a"; const a: U[] = [x]; const b: U[] = ["a"]; return { p: { a }, q: { a: b } }; };
export const bad_ensures_optional = (c: boolean): { p: O[]; q: O[] } => { total(); fresh(); requires(c); ensures((r) => !eq<O[]>(r.p, r.q)); const x: int | undefined = c ? undefined : 5; return { p: [{ m: x }], q: [{}] }; };
export const bad_ensures_undefined = (c: boolean): { p: (int | undefined)[]; q: (int | undefined)[] } => { total(); fresh(); requires(c); ensures((r) => !eq<(int | undefined)[]>(r.p, r.q)); const x: int | undefined = c ? undefined : 5; return { p: [x], q: [undefined] }; };
export const bad_ensures_deleted = (): { p: Map<int, int>; q: Map<int, int> } => { total(); fresh(); ensures((r) => !eq<Map<int, int>>(r.p, r.q)); const p = new Map<int, int>([[1, 2]]); p.delete(1); const q = new Map<int, int>([[1, 3]]); q.delete(1); return { p, q }; };
export const bad_ensures_dictionary = (): { p: D; q: D } => { total(); fresh(); ensures((r) => !eq<D>(r.p, r.q)); const p: D = { a: 2 }; delete p["a"]; const q: D = { a: 3 }; delete q["a"]; return { p, q }; };
export const bad_ensures_changed = (): { p: U[]; q: U[] } => { total(); fresh(); ensures((r) => !eq<U[]>(r.p, r.q)); const p: U[] = [5]; p[0] = "a"; return { p, q: ["a"] }; };
export const ok_items = (c: boolean): { p: U[]; q: U[] } => { total(); fresh(); requires(!c); ensures((r) => eq<U[]>(r.p, r.q)); const x: U = c ? 5 : "a"; return { p: [x], q: ["a"] }; };
export const ok_values = (c: boolean): { p: Map<int, U>; q: Map<int, U> } => { total(); fresh(); requires(!c); ensures((r) => eq<Map<int, U>>(r.p, r.q)); const x: U = c ? 5 : "a"; return { p: new Map<int, U>([[1, x]]), q: new Map<int, U>([[1, "a"]]) }; };
export const bad_ensures_missing = (): D => { total(); fresh(); ensures((r) => r["a"] === 0); return {}; };
export const bad_ensures_gone = (): D => { total(); fresh(); ensures((r) => r["a"]! === 0); const p: D = { a: 2 }; delete p["a"]; return p; };
export const bad_ensures_map_gone = (): Map<int, int> => { total(); fresh(); ensures((r) => r.get(1)! === 0); const p = new Map<int, int>([[1, 2]]); p.delete(1); return p; };
`, 5000), []));

test("a contract learns nothing from a value that is not there", async () => assert.deepEqual(await mismatches(`
type O = { m?: int };
const five = (m: ReadonlyMap<int, int>): boolean => { spec(); return m.get(1)! === 5; };
const zero = (m: ReadonlyMap<int, int>): boolean => { spec(); return m.get(1)! === 0; };
export const bad_ensures_left = (c: boolean): int | undefined => { total(); requires(c); ensures((r) => r! === 5); return c ? undefined : 5; };
export const bad_ensures_spec = (): Map<int, int> => { total(); fresh(); ensures((r) => zero(r)); const m = new Map<int, int>([[1, 5]]); m.delete(1); return m; };
export const bad_ensures_kind = (x: int | string | undefined): boolean => { total(); requires(x === undefined); ensures(() => typeof x! === "string"); return true; };
export const bad_ensures_item = (): (int | undefined)[] => { total(); fresh(); ensures((r) => r[0]! === 0); return [undefined]; };
export const bad_ensures_all = (): (int | undefined)[] => { total(); fresh(); ensures((r) => forall(0, 1, (i) => r[i]! === 0)); return [undefined]; };
export const bad_ensures_field = (): O => { total(); fresh(); ensures((r) => r.m! === 0); return {}; };
export const bad_ensures_never = (): Map<int, int> => { total(); fresh(); ensures((r) => r.get(1)! === 0); return new Map<int, int>(); };
export const ok_checked = (x: int | undefined): int => { total(); requires(x !== undefined && x > 3); ensures((r) => r > 3 && r === x!); return x!; };
export const ok_entry = (): Map<int, O> => { total(); fresh(); ensures((r) => r.has(1) && r.get(1)!.m === 5); return new Map<int, O>([[1, { m: 5 }]]); };
export const ok_spec = (): Map<int, int> => { total(); fresh(); ensures((r) => five(r)); return new Map<int, int>([[1, 5]]); };
`), []));

test("values that are not there never contradict each other", async () => assert.deepEqual(await mismatches(`
export const bad_throw_literals = (a: 1 | 2 | undefined, b: 3 | 4 | undefined): int => { total(); assert(a !== undefined || b !== undefined || ([{ v: a! }][0]!.v === [{ v: a! }][0]!.v && [{ v: b! }][0]!.v > 0)); if (a === undefined && b === undefined) throw new Error("boom"); return 0; };
export const bad_ensures_same = (a: 1 | 2 | undefined, b: 3 | 4 | undefined): boolean => { total(); requires(a === undefined && b === undefined); ensures((r) => ([{ v: a! }][0]!.v > 0 && [{ v: b! }][0]!.v > 0 && r)); return false; };
export const bad_ensures_text = (a: "x" | undefined, b: "y" | undefined): int => { total(); requires(a === undefined && b === undefined); ensures((r) => [{ v: a! }][0]!.v === "x" && [{ v: b! }][0]!.v === "y" && r === 5); return 0; };
export const bad_ensures_past = (): int => { total(); ensures((r) => r === 1); const xs: (1 | 2)[] = [1], ys: (3 | 4)[] = [3]; assert([{ v: xs[5]! }][0]!.v < 3 && [{ v: ys[5]! }][0]!.v > 2); return 0; };
export const bad_ensures_nothing = (a: int | undefined, c: int | null): int => { total(); requires(a === undefined && c === null); ensures((r) => a! - c! === r); return 0; };
export const bad_ensures_equal = (a: int | undefined, c: int | null): int => { total(); requires(a === undefined && c === null); ensures(() => a! === c!); return 0; };
export const ok_there = (a: 1 | 2 | undefined): int => { total(); requires(a !== undefined); ensures((r) => r === a! && a! < 3); return a!; };
`), []));

test("an item added in a contract is not limited to the literals before it", async () => assert.deepEqual(await mismatches(`
type R = { v: 1 | 2 };
export const bad_throw_int = (xs: (1 | 2)[], n: int): int => { total(); assert([...xs, n][xs.length] === n); if (n === 7) throw new Error("boom"); return 0; };
export const bad_ensures_int = (xs: (1 | 2)[], n: int): int => { total(); ensures((r) => [...xs, n][xs.length] === r); ensures((r) => r === 1 || r === 2); return n; };
export const bad_ensures_text = (xs: ("a" | "b")[], s: string): string => { total(); ensures((r) => [...xs, s][xs.length] === r); ensures((r) => r === "a" || r === "b"); return s; };
export const bad_ensures_maybe = (xs: (1 | 2 | undefined)[], n: int): int => { total(); ensures((r) => [...xs, n][xs.length] === r); ensures((r) => r === 1 || r === 2); return n; };
export const ok_seven = (xs: (1 | 2)[], n: int): int => { total(); requires([...xs, n][xs.length] === 7 && n === 7); ensures((r) => r === 7); return n; };
export const ok_same = (xs: (1 | 2)[]): (1 | 2)[] => { total(); fresh(); requires(xs.length < 9); ensures((r) => T.equal(r, [...xs, 1])); return [...xs, 1]; };
const past = (x: int): int => { spec(); return [x][5]!; };
export const bad_ensures_past = (x: int): int => { total(); ensures((r) => r === past(x)); return 0; };
`), []));

test("an object changed through a wider type", async () => assert.deepEqual(await mismatches(`
type P = { a: 1 | 2 };
type W = { a: int };
type Q = { a: int };
type N = { a: int | null };
export const bad_type_param = (p: P): void => { modifies(p); const o: W = p; o.a = 5; };
export const bad_type_null = (p: Q): void => { modifies(p); const o: N = p; o.a = null; };
export const bad_type_text = (p: { k: "x" | "y" }): void => { modifies(p); const o: { k: string } = p; o.k = "zzz"; };
export const bad_type_nested = (p: { q: P }): void => { modifies(p); const o: { q: W } = p; o.q = { a: 9 }; };
export const bad_type_thrown = (p: P): void => { modifies(p); throws(true); const o: W = p; o.a = 5; throw new Error("x"); };
export const bad_type_loop = (n: int): int => { requires(n === 1); ensures((r) => r === 1 || r === 2); const p: P = { a: 1 }; for (let i = 0; i < n; i++) { const o: W = p; o.a = 5; } return p.a; };
export const bad_type_loop_text = (c: boolean): string => { ensures((r) => r === "x" || r === "y"); const p = { k: c ? "x" : "y" }; for (let i = 0; i < 1; i++) { const o: { k: string } = p; o.k = "z"; } return p.k; };
export const ok_kept = (p: P): void => { modifies(p); ensures(() => p.a === 2); const o: W = p; o.a = 2; };
export const ok_put_back = (p: P): void => { modifies(p); const o: W = p; o.a = 5; o.a = 1; };
const look = (o: { a: int }): int => { total(); ensures((r) => r === o.a); return o.a; };
export const ok_looked = (p: P): int => { modifies(p); ensures((r) => r === 1); p.a = 1; return look(p); };
export const ok_new = (): int => { ensures((r) => r === 5); const p: P = { a: 1 }; const o: W = p; o.a = 5; return o.a; };
`), []));

test("literal types in contracts are neither assumed nor refused", async () => assert.deepEqual(await mismatches(`
const one = (x: 1 | 2): 1 | 2 => { spec(); return x; };
const flip = (s: "a" | "b"): "a" | "b" => { spec(); return s === "a" ? "b" : "a"; };
type L = { a: 1 | 2 };
export const ok_spec = (x: 1 | 2): int => { total(); ensures((r) => r === one(x)); return x; };
export const ok_twice = (s: "a" | "b"): string => { total(); ensures((r) => r === flip(flip(s))); return s; };
export const ok_choice = (c: boolean): int => { total(); ensures((r) => r === one(c ? 1 : 2)); return c ? 1 : 2; };
export const ok_facts = (n: int): int => { total(); requires(n === 1 || n === 2); ensures((r) => (n === 1 || n === 2) && one(n) === r); return n; };
export const ok_record = (n: int, x: L): int => { total(); requires(n === x.a); ensures((r) => r === n && T.equal({ a: n }, x) && T.equal(x, { a: n })); return n; };
export const ok_grid = (grid: (1 | 2)[][], n: int): int => { total(); requires(n === 1); ensures((r) => r === n && [...grid, [n]].length === grid.length + 1); return n; };
export const ok_longer = (xs: (1 | 2)[], n: int): int => { total(); requires(n === 3); ensures((r) => r === n && !T.equal([...xs, n], xs)); return n; };
export const bad_ensures_grid = (grid: (1 | 2)[][], n: int): int => { total(); ensures((r) => [...grid, [n]][grid.length]![0] === r); ensures((r) => r === 1 || r === 2); return n; };
export const ok_code = (c: boolean, s: string, u: { a: "x" } | null): int => { total(); ensures((r) => r === 0); const z = c ? u : { a: s }; return 0; };
`), []));

test("a method is called on an object that fits its class", async () => assert.deepEqual(await mismatches(`
type N = { a: 1 | 2 };
type W = { a: int };
export class C {
  w: N = { a: 1 };
  get(): int { total(); ensures((r) => r <= 2); return this.w.a; }
  get val(): int { total(); ensures((r) => r <= 2); return this.w.a; }
  keep(): void { modifies(this); }
}
export class D extends C { v: N = { a: 1 }; override get(): int { total(); ensures((r) => r <= 2); return this.v.a; } }
export const bad_type_method = (): int => { ensures((r) => r <= 2); const c = new C(); const o: W = c.w; o.a = 5; return c.get(); };
export const bad_type_getter = (): int => { ensures((r) => r <= 2); const c = new C(); const o: W = c.w; o.a = 5; return c.val; };
export const bad_type_moved = (): int => { ensures((r) => r <= 2); const s: N = { a: 1 }; const c = new C(); c.w = s; const o: W = c.w; o.a = 5; return c.get(); };
export const bad_type_restored = (n: int): int => { ensures((r) => r <= 2); const c = new C(); const o: W = c.w; o.a = n; const r: int = c.get(); o.a = 1; return r; };
export const bad_type_child = (): int => { ensures((r) => r <= 2); const d = new D(); const o: W = d.v; o.a = 5; return d.get(); };
export const bad_type_changes = (): void => { const c = new C(); const o: W = c.w; o.a = 5; c.keep(); };
export const ok_fits = (): int => { ensures((r) => r <= 2); const c = new C(); const o: W = c.w; o.a = 2; return c.get(); };
export const ok_child = (): int => { ensures((r) => r <= 2); const d = new D(); return d.get(); };
`), []));

test("two classes with the same fields are different types", async () => assert.deepEqual(await mismatches(`
export class A { constructor(public n: int) {} get(): int { total(); ensures((r) => r === 1); return 1; } }
export class B { constructor(public n: int) {} get(): int { total(); ensures((r) => r === 2); return 2; } }
export class H { x: A | null = null; read(): int { total(); ensures((r) => r === 1); return this.x === null ? 1 : this.x.get(); } }
const useA = (x: A | null): int => { total(); ensures((r) => r === 1); return x === null ? 1 : x.get(); };
const pick = (f: boolean): B | null => { total(); ensures((r) => (f ? r !== null : r === null)); return f ? new B(0) : null; };
export const bad_type_argument = (): int => { total(); ensures((r) => r === 1); return useA(pick(true)); };
export const bad_type_variable = (b: B | undefined): int => { total(); ensures((r) => r === 1); const a: A | undefined = b; return a === undefined ? 1 : a.get(); };
export const bad_type_result = (b: B | null): A | null => { total(); return b; };
export const bad_type_field = (h: H, b: B | null): void => { modifies(h); h.x = b; };
export const no_mixed = (c: boolean, a: A, b: B): int => { total(); ensures((r) => r === 1); const x = c ? a : b; return x.get(); };
export const no_items = (bs: (B | null)[]): int => { total(); ensures((r) => r === 1); const xs: readonly (A | null)[] = bs; return 1; };
export const ok_own = (a: A | null): int => { total(); ensures((r) => r === 1); return useA(a); };
export const ok_null = (): int => { total(); ensures((r) => r === 1); return useA(null); };
`), []));

test("equal() looks at contents, not at which alternative it is", async () => assert.deepEqual(await mismatches(`
export class A { constructor(public v: int) {} }
export class B { constructor(public v: int) {} }
const eq = <V>(a: V, b: V): boolean => { spec(); return T.equal(a, b); };
type S = { kind: "s"; r: int };
type C = { kind: "c"; r: int };
export const bad_ensures_classes_differ = (a: A, b: B): { l: A | B; s: A | B } => { total(); requires(a.v === 1 && b.v === 1); ensures((r) => !T.equal(r.l, r.s)); return { l: a, s: b }; };
export const no_generic = (a: A, b: B): { l: A | B; s: A | B } => { total(); requires(a.v === 1 && b.v === 1); ensures((r) => !eq<A | B>(r.l, r.s)); return { l: a, s: b }; };
export const no_optional = (a: { a: int }, b: { a: int; b?: int }): { l: { a: int } | { a: int; b?: int; c?: int }; s: { a: int } | { a: int; b?: int; c?: int } } => { total(); ensures((r) => !T.equal(r.l, r.s)); return { l: a, s: b }; };
export const bad_ensures_empty_differ = (a: int[], b: string[]): (int[] | string[])[] => { total(); requires(a.length === 0 && b.length === 0); ensures((r) => !T.equal(r[0]!, r[1]!)); return [a, b]; };
export const ok_kinds = (x: S | C): S | C => { total(); ensures((r) => T.equal(r, x)); return x; };
export const ok_kinds_generic = (x: S | C): S | C => { total(); ensures((r) => eq<S | C>(r, x)); return x; };
export const ok_simple = (x: int | string | null): int | string | null => { total(); ensures((r) => T.equal(r, x)); return x; };
export const ok_alike = (a: A, b: B): { l: A | B; s: A | B } => { total(); requires(a.v === b.v); ensures((r) => T.equal(r.l, r.s)); return { l: a, s: b }; };
export const ok_field = (x: A | B): int => { total(); ensures((r) => r === x.v); return x.v; };
`), []));

test("equal() on types that line up in more than one way", async () => assert.deepEqual(await mismatches(`
type I = { t: int };
type N = { t: number };
type A = { k: "p"; v: int };
type B = { k: "q"; v: int };
type D = Record<string, int | undefined>;
const eq = <V>(a: V, b: V): boolean => { spec(); return T.equal(a, b); };
const second = <V>(a: V, b: V): V => { total(); ensures((r) => r === b); return b; };
export const no_numbers = (a: I, b: N): (I | N)[] => { total(); requires(a.t === 1 && b.t === 1); ensures((r) => r.length === 2 && !T.equal(r[0]!, r[1]!)); return [a, b]; };
export const bad_ensures_swapped_differ = (x: A | B, y: B | A): boolean => { total(); requires(x.k === "p" && y.k === "p" && x.v === y.v); ensures((r) => r && !T.equal([x], [y])); return true; };
export const bad_ensures_swapped_map_differ = (x: Map<string, A | B>, y: Map<string, B | A>): boolean => { total(); requires(x.size === 0 && y.size === 0); ensures((r) => r && !T.equal(x, y)); return true; };
export const bad_ensures_unsure_differ = (s: string, y: A | B): boolean => { total(); requires(s === "q" && y.k === "q" && y.v === 1); ensures((r) => r && !T.equal({ k: s, v: 1 }, y)); return true; };
export const bad_ensures_missing_differ = (a: D, b: D): boolean => { total(); requires(Object.hasOwn(a, "k") && !Object.hasOwn(b, "k")); ensures((r) => r && !T.equal(a, b)); return true; };
export const no_missing_generic = (a: D, b: D): boolean => { total(); requires(Object.hasOwn(a, "k") && !Object.hasOwn(b, "k")); ensures((r) => r && !eq<D>(a, b)); return true; };
export const ok_literal = (): A | B => { total(); ensures((r) => T.equal(r, { k: "q", v: 3 }) && !T.equal(r, { k: "p", v: 3 })); return { k: "q", v: 3 }; };
export const ok_same = (x: A | B): (A | B)[] => { total(); fresh(); ensures((r) => T.equal(r, [x])); return [x]; };
export const ok_plain = (a: Record<string, int>, b: Record<string, int>): boolean => { total(); requires(Object.hasOwn(a, "k") && !Object.hasOwn(b, "k")); ensures((r) => r && !T.equal(a, b)); return true; };
export const ok_optional = (p: { a: int; b?: int }): int => { total(); ensures((r) => r === 7); const t = second(p, { a: 7 }); return t.a; };
`, 3000), []));

test("a missing value is not filled in by its type", async () => assert.deepEqual(await mismatches(`
type Q = { a: "q" };
export const bad_ensures_only = (c: boolean): "q" | undefined => { total(); requires(c); ensures((r) => r! === "q"); return c ? undefined : "q"; };
export const bad_ensures_only_field = (c: boolean): Q | null => { total(); requires(c); ensures((r) => r!.a === "q"); return c ? null : { a: "q" }; };
export const bad_ensures_listed = (a: "q" | undefined): boolean => { total(); requires(a === undefined); ensures((r) => r && [{ v: a! }][0]!.v === "q"); return true; };
export const bad_ensures_equal = (x: { a?: Q }, y: { a: Q }): boolean => { total(); requires(x.a === undefined); ensures((r) => r && T.equal(x, y)); return true; };
export const ok_unequal = (x: { a?: Q }, y: { a: Q }): boolean => { total(); requires(x.a === undefined); ensures((r) => r && !T.equal(x, y)); return true; };
export const ok_present = (r: "q" | undefined): string => { total(); requires(r !== undefined); ensures((s) => s === r! && r! === "q"); return r!; };
`), []));

test("choosing between arrays of different literal types keeps them apart", async () => assert.deepEqual(await mismatches(`
export const bad_ensures_not_array = (xs: "a"[] | undefined, ys: "b"[] | undefined): int => { total(); requires(ys !== undefined); ensures((r) => r === 0); const v = xs === undefined ? ys : xs; if (Array.isArray(v)) return 1; return 0; };
export const bad_ensures_not_array_contract = (c: boolean, xs: 1[] | undefined, ys: 2[] | undefined): boolean => { total(); ensures((r) => r && !Array.isArray(c ? xs : ys)); return true; };
export const bad_ensures_not_array_field = (c: boolean, x: { l: "a"[] | 1 }, y: { l: "b"[] | 2 }): boolean => { total(); ensures((r) => !r); const v = c ? x : y; return Array.isArray(v.l); };
export const ok_length = (c: boolean, xs: "a"[] | 1, ys: "b"[] | 2): boolean => { total(); ensures((r) => r); const v = c ? xs : ys; return typeof v === "number" || v.length >= 0; };
export const ok_size = (c: boolean, xs: Set<"a"> | undefined, ys: Set<"b"> | undefined): boolean => { total(); ensures((r) => r); const v = c ? xs : ys; return v === undefined || v.size >= 0; };
export const ok_has = (b: Set<"q"> | undefined): boolean => { total(); requires(b !== undefined && b.has("q")); ensures((r) => r && b!.has("q")); return true; };
export const ok_get = (b: Map<int, "q"> | undefined): boolean => { total(); requires(b !== undefined && b.has(1) && b.get(1) === "q"); ensures((r) => r); return true; };
export const ok_same = (c: boolean, xs: "a"[] | undefined, ys: "b"[] | undefined): "a"[] | "b"[] | undefined => { total(); ensures((r) => T.equal(r, c ? xs : ys)); return c ? xs : ys; };
`), []));

test("a contract does not guess which kind a value is", async () => assert.deepEqual(await mismatches(`
type A = { k: "a"; v: int } | { k: "b"; v: int };
type B = { k: "b"; v: int } | { k: "c"; v: int };
const eq = <V>(a: V, b: V): boolean => { spec(); return T.equal(a, b); };
export const bad_ensures_shared_kind = (c: boolean, a: A, b: B): boolean => { total(); requires(c && b.k === "b" && a.k === "b" && a.v === b.v); ensures((r) => r && !eq<A | B>(a, c ? b : a)); return true; };
export const bad_ensures_written_kind = (c: boolean, a: A, b: B): boolean => { total(); requires(c && b.k === "b" && b.v === 1); ensures((r) => r && !eq<A | B>({ k: "b", v: 1 }, c ? b : a)); return true; };
export const bad_ensures_chosen_kind = (c: boolean, a: A): boolean => { total(); requires(!c && a.k === "b" && a.v === 1); ensures((r) => r && !T.equal(a, { k: c ? "a" : "b", v: 1 })); return true; };
export const no_chosen_kind = (c: boolean, a: A): boolean => { total(); requires(!c && a.k === "b" && a.v === 1); ensures((r) => r && !eq<A>(a, { k: c ? "a" : "b", v: 1 })); return true; };
export const no_given_kind = (k: "a" | "b", a: A[]): boolean => { total(); requires(k === "b" && a.length === 1 && a[0]!.k === "b" && a[0]!.v === 1); ensures((r) => r && !eq<A[]>(a, [{ k, v: 1 }])); return true; };
export const ok_choice = (c: boolean, a: A, b: B): A | B => { total(); ensures((r) => r.v === (c ? b.v : a.v) && eq<A | B>(r, c ? b : a)); return c ? b : a; };
export const ok_choice_item = (c: boolean, a: A, b: B): int => { total(); ensures((r) => r === 1); const xs: (A | B)[] = [c ? b : a]; return xs.length; };
export const ok_choice_field = (c: boolean, a: { p: A | int }, b: { p: B | int }): int => { total(); ensures((r) => r === 1); const z: { p: A | B | int } = c ? a : b; return 1; };
export const ok_written = (a: A): boolean => { total(); requires(a.k === "b" && a.v === 1); ensures((r) => r && eq<A>(a, { k: "b", v: 1 })); return true; };
`), []));
