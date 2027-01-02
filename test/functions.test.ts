// Functions that take a function as a parameter.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { check, fn, mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const COUNT = `
const countIf = (xs: readonly int[], p: (x: int) => boolean, n: int): int => { spec(); decreases(n); return n <= 0 ? 0 : countIf(xs, p, n - 1) + (p(xs[n - 1]!) ? 1 : 0); };
const count = (xs: readonly int[], p: (x: int) => boolean): int => { total(); ensures((r) => r === countIf(xs, p, xs.length) && r >= 0 && r <= xs.length); let c = 0; for (const x of xs) { invariant(c === countIf(xs, p, index()) && c >= 0 && c <= index()); if (p(x)) c++; } return c; };
const anyOf = (xs: readonly int[], p: (x: int) => boolean): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => p(xs[i]!))); for (const x of xs) { invariant(forall(0, index(), (i) => !p(xs[i]!))); if (p(x)) return true; } return false; };
const apply = (f: (x: int) => int, x: int): int => { total(); ensures((r) => r === f(x)); return f(x); };
`;

test("functions as parameters", async () => assert.deepEqual(await mismatches(`${COUNT}
export const ok_pass = (xs: int[]): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => xs[i]! > 5)); return anyOf(xs, (x) => x > 5); };
export const bad_ensures_pass = (xs: int[]): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => xs[i]! > 6)); return anyOf(xs, (x) => x > 5); };
export const ok_captures = (xs: int[], y: int): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => xs[i]! === y)); return anyOf(xs, (x) => x === y); };
export const ok_sameInContract = (xs: int[]): int => { total(); ensures((r) => r === countIf(xs, (x) => x > 0, xs.length)); return count(xs, (y) => y > 0); };
export const bad_ensures_otherInContract = (xs: int[]): int => { total(); ensures((r) => r === countIf(xs, (x) => x > 1, xs.length)); return count(xs, (y) => y > 0); };
export const ok_passOn = (xs: int[], p: (x: int) => boolean): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => p(xs[i]!))); return anyOf(xs, p); };
export const ok_same = (f: (x: int) => int, x: int): boolean => { total(); ensures((r) => r); return f(x) === f(x); };
export const bad_ensures_unknown = (f: (x: int) => int, x: int): int => { total(); ensures((r) => r >= 0); return f(x); };
export const bad_overflow_result = (f: (x: int) => int, x: int): int => { total(); return f(x) + 1; };
export const bad_overflow_everyInput = (): int => { total(); return apply((x) => x + 1, 3); };
export const ok_clamped = (): int => { total(); ensures((r) => r === 4); return apply((x) => Math.min(x, 100) + 1, 3); };
export const ok_two = (f: (a: int, b: string) => boolean): boolean => { total(); ensures((r) => r === f(1, "a")); return f(1, "a"); };
export const bad_ensures_swapped = (f: (a: int, b: int) => boolean): boolean => { total(); ensures((r) => r === f(2, 1)); return f(1, 2); };
export const ok_choice = (c: boolean, xs: int[]): boolean => { total(); requires(xs.length > 0 && xs[0]! === 3); ensures((r) => implies(!c, r)); return anyOf(xs, (x) => c ? x > 5 : x > 2); };
export const bad_ensures_either = (c: boolean, f: (x: int) => int, g: (x: int) => int): int => { total(); ensures((r) => r === f(1)); return apply(c ? f : g, 1); };
export const ok_inArrayMethod = (xs: int[], p: (x: int) => boolean): int[] => { total(); ensures((r) => forall(0, r.length, (i) => p(r[i]!))); return xs.filter((x) => p(x)); };
type Test = (x: int) => boolean;
export const ok_alias = (p: Test): boolean => { total(); ensures((r) => r === p(0)); return p(0); };
export const ok_array = (f: (xs: int[]) => int): int => { total(); ensures((r) => r === f([1, 2])); return f([1, 2]); };
export const bad_ensures_array = (f: (xs: int[]) => int): int => { total(); ensures((r) => r === f([1, 3])); return f([1, 2]); };
export const ok_object = (f: (p: { x: int; y: int }) => int): int => { total(); ensures((r) => r === f({ x: 1, y: 2 })); return f({ y: 2, x: 1 }); };
export const ok_gives = (f: (x: int) => { x: int }): int => { total(); ensures((r) => r === f(1).x && r >= Number.MIN_SAFE_INTEGER); return f(1).x; };
export const ok_kind = (p: Test): string => { total(); ensures((r) => r === "function"); return typeof p; };
`), []));

test("functions passed by name", async () => assert.deepEqual(await mismatches(`${COUNT}
const isBig = (x: int): boolean => { total(); ensures((r) => r === (x > 5)); return x > 5; };
const half = (x: int): int => { total(); requires(x >= 0); ensures((r) => r <= x && r >= 0); return Math.floor(x / 2); };
const vague = (x: int): int => { total(); ensures((r) => r >= x); return x; };
const slow = (x: int): boolean => { ensures((r) => r); return true; };
const outside = (x: int): boolean => { total(); trusted(); ensures((r) => r); return true; };
export const ok_named = (xs: int[]): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => xs[i]! > 5)); return anyOf(xs, isBig); };
export const bad_precondition_named = (): int => { total(); return apply(half, 4); };
export const ok_contractOnly = (): int => { total(); ensures((r) => r >= 3); return apply(vague, 3); };
export const bad_ensures_contractOnly = (): int => { total(); ensures((r) => r === 3); return apply(vague, 3); };
export const no_notTotal = (xs: int[]): boolean => { total(); return anyOf(xs, slow); };
export const no_trusted = (xs: int[]): boolean => { total(); return anyOf(xs, outside); };
export const no_recursion = (x: int): int => { total(); decreases(x); return apply(no_recursion, x); };
export const no_back = (x: int): int => { total(); return apply(no_forth, x); };
export const no_forth = (x: int): int => { total(); return no_back(x); };
`), []));

test("function parameters that are refused", async () => assert.deepEqual(await mismatches(`${COUNT}
const setFirst = (xs: int[], f: (x: int) => int): void => { total(); modifies(xs); requires(xs.length > 0); ensures(() => xs[0]! === f(1)); xs[0] = f(1); };
export const no_readsChanged = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 0); setFirst(xs, (x) => xs.length > 0 ? xs[0]! : x); };
export const ok_changes = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 0); ensures(() => xs[0]! === 1); setFirst(xs, (x) => x); };
export const no_compare = (f: (x: int) => int, g: (x: int) => int): boolean => { total(); return f === g; };
export const no_nested = (f: (g: (x: int) => int) => int): int => { total(); return 1; };
export const no_nothing = (f: (x: int) => void): int => { total(); return 1; };
export const ok_none = (f: () => int): int => { total(); ensures((r) => r === f()); return f(); };
export const bad_ensures_none = (f: () => int): int => { total(); ensures((r) => r === 0); return f(); };
export const ok_returned = (f: (x: int) => int): ((x: int) => int) => { total(); ensures((r: (x: int) => int) => r(3) === f(3)); return f; };
export const bad_ensures_returned = (f: (x: int) => int): ((x: int) => int) => { total(); ensures((r: (x: int) => int) => r(3) === 3); return f; };
export const no_field = (o: { f: (x: int) => int }): int => { total(); return o.f(1); };
export const no_maybe = (f: ((x: int) => int) | undefined): int => { total(); return 1; };
export const no_effect = (xs: int[]): boolean => { total(); let n = 0; const r = anyOf(xs, (x) => { n = x; return true; }); return r && n === 0; };
export const no_quant = (xs: int[]): boolean => { total(); ensures((r) => forall(0, 3, (k) => countIf(xs, (x) => x > k, 1) === 0)); return true; };
`), []));

test("a counterexample with a function in it", async () => {
  const r = await check(`export const f = (g: (x: int) => int): int => { total(); ensures((r) => r > 0); return g(1); };`);
  assert.equal(fn(r, "f").status, "failed");
});
