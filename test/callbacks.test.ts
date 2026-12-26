import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("every, some, find and findIndex", async () => {
  assert.deepEqual(await mismatches(`
export const ok_every = (xs: int[]): boolean => { total(); ensures((r) => r === forall(0, xs.length, (i) => xs[i]! > 0)); return xs.every((x) => x > 0); };
export const bad_ensures_every = (xs: int[]): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => xs[i]! > 0)); return xs.every((x) => x > 0); };
export const ok_some = (xs: int[], y: int): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => xs[i]! === y)); return xs.some((x) => { return x === y; }); };
export const bad_ensures_someEmpty = (xs: int[]): boolean => { total(); ensures((r) => r); return xs.some((x) => true); };
export const ok_inContract = (xs: int[]): boolean => { total(); ensures((r) => r === !xs.every((x) => x <= 0)); return xs.some((x) => x > 0); };
export const ok_position = (xs: int[]): boolean => { total(); return xs.every((x, i) => xs[i]! === x); };
export const bad_bounds_next = (xs: int[]): boolean => { total(); return xs.every((x, i) => x <= xs[i + 1]!); };
export const ok_next = (xs: int[]): boolean => { total(); return xs.every((x, i) => i + 1 >= xs.length || x <= xs[i + 1]!); };
export const ok_stopsEarly = (xs: int[], ys: int[]): boolean => { total(); requires(ys.length === 1); return xs.every((x, i) => i === 0 && ys[i]! > 0); };
export const ok_reachedOnlyIf = (xs: int[], ys: int[]): boolean => { total(); requires(xs.length > 1 && xs[0]! === 0 && ys.length === 1); return xs.some((x, i) => x === 0 || ys[i]! > 0); };
export const bad_bounds_allReached = (xs: int[], ys: int[]): boolean => { total(); requires(ys.length === 1); return xs.some((x, i) => x === 0 || ys[i]! > 0); };
export const bad_overflow_inside = (xs: int[]): boolean => { total(); return xs.every((x) => x + 1 > 0); };
export const ok_find = (xs: int[]): int => { total(); ensures((r) => r === -1 || (r > 5 && exists(0, xs.length, (i) => xs[i]! === r))); return xs.find((x) => x > 5) ?? -1; };
export const bad_ensures_find = (xs: int[]): int => { total(); ensures((r) => r > 5); return xs.find((x) => x > 5) ?? -1; };
export const bad_type_find = (xs: int[]): int => { total(); return xs.find((x) => x > 5)!; };
export const ok_findIndex = (xs: int[], y: int): int => { total(); ensures((r) => r === -1 ? forall(0, xs.length, (i) => xs[i]! !== y) : xs[r]! === y && forall(0, r, (i) => xs[i]! !== y)); return xs.findIndex((x) => x === y); };
export const bad_ensures_findLast = (xs: int[], y: int): int => { total(); ensures((r) => r === -1 || forall(r + 1, xs.length, (i) => xs[i]! !== y)); return xs.findIndex((x) => x === y); };
export const ok_nested = (xs: int[], ys: int[]): boolean => { total(); ensures((r) => r === forall(0, xs.length, (i) => exists(0, ys.length, (j) => xs[i]! === ys[j]!))); return xs.every((x) => ys.some((y) => x === y)); };
`), []);
});

test("map and filter", async () => {
  assert.deepEqual(await mismatches(`
export const ok_map = (xs: int[]): int[] => { total(); requires(xs.every((x) => x < 100)); ensures((r) => r.length === xs.length && forall(0, xs.length, (i) => r[i]! === xs[i]! + 1)); return xs.map((x) => x + 1); };
export const bad_ensures_map = (xs: int[]): int[] => { total(); ensures((r) => forall(0, xs.length, (i) => r[i]! === xs[0]!)); return xs.map((x) => x); };
export const bad_overflow_map = (xs: int[]): int[] => { total(); return xs.map((x) => x * 2); };
export const ok_mapFresh = (xs: readonly int[]): int[] => { total(); fresh(); ensures((r) => r.length === xs.length); return xs.map((x, i) => i); };
export const ok_mapType = (xs: int[]): boolean[] => { total(); ensures((r) => forall(0, xs.length, (i) => r[i]! === (xs[i]! > 0))); return xs.map((x) => x > 0); };
export const ok_mapCopy = (xs: readonly int[]): int => { total(); requires(xs.length > 0); ensures((r) => r === xs[0]!); const ys = xs.map((x) => x); ys[0] = 5; return xs[0]!; };
export const ok_filterPass = (xs: int[]): int[] => { total(); ensures((r) => r.length <= xs.length && forall(0, r.length, (i) => r[i]! > 0)); return xs.filter((x) => x > 0); };
export const ok_filterFrom = (xs: int[]): int[] => { total(); ensures((r) => forall(0, r.length, (i) => exists(0, xs.length, (j) => xs[j]! === r[i]!))); return xs.filter((x) => x > 0); };
export const ok_filterKeeps = (xs: int[]): int[] => { total(); ensures((r) => forall(0, xs.length, (i) => implies(xs[i]! > 0, exists(0, r.length, (j) => r[j]! === xs[i]!)))); return xs.filter((x) => x > 0); };
export const bad_ensures_filterAll = (xs: int[]): int[] => { total(); ensures((r) => r.length === xs.length); return xs.filter((x) => x > 0); };
export const bad_ensures_filterWrong = (xs: int[]): int[] => { total(); requires(xs.length === 1); ensures((r) => r.length === 0 || r[0]! > 1); return xs.filter((x) => x > 0); };
export const bad_bounds_filterFirst = (xs: int[]): int => { total(); requires(xs.length > 0); return xs.filter((x) => x > 0)[0]!; };
`), []);
});

test("reduce", async () => {
  assert.deepEqual(await mismatches(`
const sumTo = (xs: readonly int[], n: int): int => { spec(); decreases(n); return n <= 0 ? 0 : sumTo(xs, n - 1) + xs[n - 1]!; };
export const ok_sum = (xs: int[]): int => { total(); requires(xs.length <= 1000 && xs.every((x) => x >= 0 && x <= 1000)); ensures((r) => r === sumTo(xs, xs.length)); return xs.reduce((sum, x, i) => { invariant(sum === sumTo(xs, i)); invariant(sum >= 0 && sum <= 1000 * i); return sum + x; }, 0); };
export const bad_overflow_sum = (xs: int[]): int => { total(); return xs.reduce((sum, x) => sum + x, 0); };
export const bad_ensures_noInvariant = (xs: int[]): int => { total(); ensures((r) => r >= 0); return xs.reduce((m, x) => Math.max(m, x), 0); };
export const ok_max = (xs: int[]): int => { total(); ensures((r) => r >= 0 && forall(0, xs.length, (i) => xs[i]! <= r)); return xs.reduce((m, x) => { invariant(m >= 0 && forall(0, index(), (j) => xs[j]! <= m)); return Math.max(m, x); }, 0); };
export const bad_invariant_entry = (xs: int[]): int => { total(); return xs.reduce((m, x) => { invariant(m > 0); return Math.max(m, x); }, 0); };
export const bad_invariant_kept = (xs: int[]): int => { total(); return xs.reduce((m, x) => { invariant(m >= 0); return x; }, 0); };
export const ok_empty = (): int => { total(); ensures((r) => r === 4); const xs: int[] = []; return xs.reduce((m, x) => x, 4); };
export const bad_ensures_notEmpty = (xs: int[]): int => { total(); ensures((r) => r === 4); return xs.reduce((m, x) => x, 4); };
`), []);
});

test("functions given to array methods that are refused", async () => {
  assert.deepEqual(await mismatches(`
const isBig = (x: int): boolean => { total(); ensures((r) => r === (x > 5)); return x > 5; };
export const no_named = (xs: int[]): boolean => { total(); return xs.every(isBig); };
export const no_call = (xs: int[]): boolean => { total(); return xs.every((x) => isBig(x)); };
const at = (x: int): boolean => { total(); ensures((r) => implies(r, x > 5)); return x > 9; };
export const no_callNamedAt = (xs: int[]): boolean => { total(); return xs.every((x) => at(x)); };
export const no_write = (xs: int[]): int => { total(); let n = 0; xs.every((x) => { n = n + 1; return true; }); return n; };
export const no_writeInside = (xs: int[]): int => { total(); let n = 0; const b = xs.every((x) => (n = x) > 0); return n; };
export const no_push = (xs: int[]): int => { total(); const ys: int[] = []; const zs = xs.map((x) => ys.push(x)); return ys.length; };
export const no_noStart = (xs: int[]): int => { total(); requires(xs.length > 0); return xs.reduce((a, b) => a); };
export const no_invariantInMap = (xs: int[]): int[] => { total(); return xs.map((x) => { invariant(x > 0); return x; }); };
export const no_itemInInvariant = (xs: int[]): int => { total(); return xs.reduce((m, x) => { invariant(x > 0); return m; }, 0); };
export const no_mapOfMap = (xs: int[]): boolean => { total(); return xs.every((x) => xs.map((y) => y).length > 0); };
export const no_mapInContract = (xs: int[]): int => { total(); ensures((r) => xs.map((x) => x).length === r); return xs.length; };
`), []);
});
