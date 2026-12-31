// Comparing contents in code, copies that stay apart, and merging.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { isDeepStrictEqual } from "node:util";
import * as std from "tsproof/std";
import { check, fn, mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const random = (n: number): number => Math.floor(Math.random() * n);

test("isEqual means what equal(...) does in a contract", async () => assert.deepEqual(await mismatches(`
import { isEqual, isEqualWith } from "tsproof/std";
interface P { x: int; y: int }
interface Q { p: P; tags: string[]; n?: string }
type A = { kind: "a"; v: int } | { kind: "b"; s: string };
class C { x: int; constructor(x: int) { total(); this.x = x; } }
export const ok_same = (a: Q, b: Q): boolean => { total(); ensures((r: boolean) => r === T.equal(a, b)); return isEqual(a, b); };
export const ok_reads = (a: Q, b: Q): boolean => { total(); ensures((r: boolean) => implies(r, a.p.x === b.p.x && a.tags.length === b.tags.length && a.n === b.n && forall(0, a.tags.length, (i) => a.tags[i]! === b.tags[i]!))); return isEqual(a, b); };
export const ok_copy = (a: Q): boolean => { total(); ensures((r: boolean) => r); return isEqual(structuredClone(a), a); };
export const ok_changed = (a: Q): boolean => { total(); ensures((r: boolean) => !r && T.equal(a, old(a))); requires(a.p.x === 1); const c = structuredClone(a); c.p.x = 5; return isEqual(c, a); };
export const ok_tagsapart = (a: Q): Q => { total(); fresh(); ensures((r: Q) => T.equal(a, old(a)) && r.tags.length === a.tags.length + 1); requires(a.tags.length < 5); const c = structuredClone(a); c.tags.push("x"); return c; };
export const bad_ensures_num = (a: number, b: number): boolean => { total(); ensures((r: boolean) => implies(r, Object.is(a, b))); return isEqual(a, b); };
export const ok_nan = (): boolean => { total(); ensures((r: boolean) => r); return isEqual(NaN, NaN) && isEqual<number>(0, -0); };
export const ok_union = (a: A, b: A): boolean => { total(); ensures((r: boolean) => implies(r, a.kind === b.kind)); return isEqual(a, b); };
export const ok_if = (a: P, b: P): int => { total(); ensures((r: int) => r === 0); if (isEqual(a, b)) return a.x - b.x === 0 ? 0 : 1; return a.x === b.x && a.y === b.y ? 1 : 0; };
export const bad_ensures_part = (a: P, b: P): boolean => { total(); ensures((r: boolean) => r === (a.x === b.x)); return isEqual(a, b); };
export const ok_every = (xs: readonly P[], p: P): boolean => { total(); ensures((r: boolean) => r === forall(0, xs.length, (i) => T.equal(xs[i]!, p))); return xs.every((x) => isEqual(x, p)); };
export const ok_loop = (xs: readonly P[], p: P): int => { total(); ensures((r: int) => r === -1 || (0 <= r && r < xs.length && xs[r]!.x === p.x)); for (const [i, x] of xs.entries()) { if (isEqual(x, p)) return i; } return -1; };
export const ok_with = (a: Record<string, P>, b: Record<string, P>): boolean => { total(); ensures((r: boolean) => implies(r, forall(a, (k) => k in b && a[k]!.x === b[k]!.x))); return isEqualWith(a, b, (x, y) => isEqual(x, y)); };
export const ok_dict = (a: Record<string, int>, b: Record<string, int>): boolean => { total(); ensures((r: boolean) => r === T.equal(a, b)); return isEqual(a, b); };
export const ok_map = (a: Map<int, string>): boolean => { total(); ensures((r: boolean) => r); return isEqual(new Map(a), a); };
export const ok_contract = (a: P): P => { total(); fresh(); ensures((r: P) => isEqual(r, a)); return { ...a }; };
export const ok_popped = (xs: readonly int[]): boolean => { total(); requires(xs.length < 9); ensures((r: boolean) => r); const c = xs.slice(); c.push(1); c.pop(); return isEqual(c, xs); };
export const ok_optional = (a: Q): boolean => { total(); ensures((r: boolean) => r); requires(a.n === undefined); return isEqual<Q>({ p: { ...a.p }, tags: a.tags.slice() }, a); };
export const no_generic = <V>(a: V, b: V): boolean => { total(); return isEqual(a, b); };
export const no_genericarr = <V>(a: V[], b: V[]): boolean => { total(); return isEqual(a, b); };
export const no_unknown = (a: unknown, b: unknown): boolean => { total(); return isEqual(a, b); };
export const no_class = (a: C, b: C): boolean => { total(); return isEqual(a, b); };
export const no_classin = (a: C[], b: C[]): boolean => { total(); return isEqual(a, b); };
export const no_fn = (a: (x: int) => int): boolean => { total(); return isEqual(a, a); };
export const no_types = (a: int, b: number): boolean => { total(); return isEqual(a, b); };
export const no_byname = (a: Record<string, int>): boolean => { total(); return isEqualWith(a, a, isEqual); };
export const isP = (x: unknown): x is P => { total(); ensures((r: boolean) => implies(r, typeof x === "object" && x !== null && "x" in x && typeof x.x === "number" && Number.isSafeInteger(x.x) && "y" in x && typeof x.y === "number" && Number.isSafeInteger(x.y))); return typeof x === "object" && x !== null && "x" in x && typeof x.x === "number" && Number.isSafeInteger(x.x) && "y" in x && typeof x.y === "number" && Number.isSafeInteger(x.y); };
export const no_guarded = (u: unknown): boolean => { total(); if (!isP(u)) return false; const p: P = u; return isEqual(p, { x: 1, y: 2 }); };
export const no_guarded2 = (u: unknown, q: P): boolean => { total(); if (isEqual(q, { x: 1, y: 2 })) return true; if (!isP(u)) return false; const p: P = u; return p.x === 1; };
export const no_spread = (a: P, b: { y?: int }): P => { total(); return { ...a, ...b }; };
export const ok_spread = (a: P, b: { y?: int }): P => { total(); fresh(); ensures((r: P) => r.x === a.x && r.y === (b.y ?? a.y)); return { ...a, y: b.y ?? a.y }; };
export const no_equal = (a: P, b: P): boolean => { total(); return T.equal(a, b); };
export const no_identity = (a: P, b: P): boolean => { total(); return a === b; };
`), []));

test("the error says what to use instead of ===, and the report lists uses of isEqual", async () => {
  const r = await check(`
import { isEqual } from "tsproof/std";
interface P { x: int }
export const used = (a: P, b: P): boolean => { total(); return isEqual(a, b); };
export const said = (a: P): P => { total(); fresh(); ensures((r: P) => isEqual(r, a)); return { ...a }; };
export const code = (a: P, b: P): boolean => { total(); return a === b; };
export const clause = (a: P, b: P): void => { total(); ensures(() => a === b); };`);
  assert.match(fn(r, "code").error!.message, /use isEqual\(a, b\) from tsproof\/std/);
  assert.deepEqual([fn(r, "used").status, fn(r, "used").assumptions.map((a) => a.text), fn(r, "said").assumptions], ["verified", ["isEqual(a, b), because the code of isEqual is tested and not proved"], []]);
  assert.match(fn(r, "clause").error!.message, /use equal\(a, b\)/);
});

/** Values of each type, written out. Every pair is compared by the verifier and by the shipped code. */
const VALUES: Record<string, string[]> = {
  "number": ["0", "-0", "0 / 0", "1.5"],
  "P": ["{ x: 1 }", "{ x: 1, n: undefined }", '{ x: 1, n: "" }', "{ x: 2 }"],
  "int[]": ["[0]", "[1, 2]", "[2, 1]", "[1, 2, 3]"],
  "P[]": ["[{ x: 1 }]", '[{ x: 1, n: "a" }]', "[{ x: 1 }, { x: 1 }]"],
  "Record<string, int>": ["{}", "{ a: 1 }", "{ b: 1 }", "{ a: 1, b: 1 }", "{ b: 1, a: 1 }", "{ toString: 1 }"],
  "Record<string, int | undefined>": ["{}", "{ a: undefined }", "{ toString: undefined }", "{ a: 1 }"],
  "Map<string, int>": ["new Map()", 'new Map([["a", 1]])', 'new Map([["a", 2]])', 'new Map([["b", 1]])'],
  "Set<int>": ["new Set()", "new Set([1])", "new Set([1, 1])", "new Set([2])"],
  "K": ['{ kind: "a", v: 1 }', '{ kind: "b", v: 1 }', '{ kind: "b", v: 1, w: 2 }'],
  "int[] | P | null": ["[1]", "{ x: 1 }", "null"],
};
test("the shipped isEqual gives what is proved about it", async () => {
  const pairs = Object.entries(VALUES).flatMap(([type, all]) => all.flatMap((a, i) => all.slice(i).map((b) => ({ type, a, b }))));
  const run = (code: string): unknown => new Function(`return (${code})`)();
  const bad = pairs.flatMap(({ type, a, b }, i) => {
    const r = std.isEqual(run(a), run(b));
    if (std.isEqual(run(b), run(a)) !== r) return [`${a} and ${b} depend on the order`];
    return [`export const ok_${i} = (): boolean => { total(); ensures((r: boolean) => r === ${r}); const a: ${type} = ${a}, b: ${type} = ${b}; return isEqual<${type}>(a, b) && isEqual<${type}>(b, a) === isEqual<${type}>(a, b); };`];
  });
  assert.deepEqual(await mismatches(`
import { isEqual } from "tsproof/std";
interface P { x: int; n?: string }
type K = { kind: "a"; v: int } | { kind: "b"; v: int; w?: int };
${bad.join("\n")}`), []);
});

test("isEqual on plain JavaScript values", () => {
  const make = (depth: number): unknown => {
    switch (random(depth ? 9 : 5)) {
      case 0: return random(2);
      case 1: return ["", "a"][random(2)];
      case 2: return null;
      case 3: return NaN;
      case 4: return random(2) === 0;
      case 5: case 6: return Array.from({ length: random(3) }, () => make(depth - 1));
      case 7: return new Map(Array.from({ length: random(3) }, (_, i) => [i, make(depth - 1)]));
      default: return Object.fromEntries(Array.from({ length: random(3) }, () => [["a", "b", "toString"][random(3)]!, make(depth - 1)]));
    }
  };
  let same = 0;
  for (let k = 0; k < 30000; k++) {
    const a = make(2), b = k % 3 ? make(2) : structuredClone(a), want = isDeepStrictEqual(a, b);
    if (want) same++;
    assert.equal(std.isEqual(a, b), want, JSON.stringify([a, b]));
  }
  assert.ok(same > 9000);
  assert.deepEqual([std.isEqual<unknown>(new Date(1), new Date(1)), std.isEqual(new Date(1), new Date(2)), std.isEqual<unknown>(new Date(1), {}), std.isEqual(/a/, /b/), std.isEqual(new Error("a"), new Error("b")), std.isEqual<unknown>([], {}), std.isEqual<unknown>(new Map(), new Set()), std.isEqual<unknown>({ a: undefined }, {}), std.isEqual(0, -0)], [true, false, false, false, false, false, false, true, true]);
});

test("comparing and merging dictionaries agrees with plain JavaScript", () => {
  type D = Record<string, number>;
  const names = ["a", "b", "c", "toString"], few = <V>(value: () => V): Record<string, V> => Object.fromEntries(names.filter(() => random(2)).map((n) => [n, value()]));
  for (let k = 0; k < 5000; k++) {
    const a = few(() => random(2)), b = few(() => random(2)), eq = (x: number, y: number): boolean => x === y, has = (o: object, n: string): boolean => Object.hasOwn(o, n);
    assert.equal(std.isEqualWith(a, b, eq), isDeepStrictEqual(a, b));
    assert.equal(std.isMatchWith(a, b, eq), isDeepStrictEqual({ ...a, ...b }, a));
    assert.deepEqual(std.assignWith(a, b, (x, y) => x * 10 + y), Object.fromEntries([...new Set([...Object.keys(a), ...Object.keys(b)])].map((n) => [n, has(a, n) && has(b, n) ? a[n]! * 10 + b[n]! : has(a, n) ? a[n] : b[n]])));
    const p = few(() => few(() => random(9))), q = few(() => few(() => random(9))), before = structuredClone([p, q]);
    const want: Record<string, D> = {};
    for (const o of [p, q]) for (const n of Object.keys(o)) want[n] = { ...(has(want, n) ? want[n] : {}), ...o[n] };
    const r = std.merge(p, q);
    assert.deepEqual(r, want);
    assert.deepEqual(std.defaultsDeep(q, p), want);
    for (const n of Object.keys(r)) r[n]!["new"] = 1;
    assert.deepEqual([p, q], before, "the result shares nothing with what was merged");
  }
});
