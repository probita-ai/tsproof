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
