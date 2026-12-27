// False proofs that a review found before they were released. Each must stay refused.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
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
