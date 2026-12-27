// Sorting, shuffling, and arrays with the same items in another order.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("the same items", async () => assert.deepEqual(await mismatches(`
export const ok_swap = (xs: int[], i: int, j: int): void => { total(); modifies(xs); requires(0 <= i && i < xs.length && 0 <= j && j < xs.length); ensures(() => T.sameItems(xs, old(xs))); const x = xs[i]!; xs[i] = xs[j]!; xs[j] = x; };
export const bad_ensures_overwrite = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 1); ensures(() => T.sameItems(xs, old(xs))); xs[0] = xs[1]!; };
export const ok_shift = <V>(xs: V[]): void => { total(); modifies(xs); requires(xs.length > 0); ensures(() => T.sameItems(xs, old(xs))); const last = xs.pop()!; xs.push(last); };
export const ok_literal = (): void => { total(); ensures(() => T.sameItems([1, 2, 2], [2, 1, 2])); };
export const bad_ensures_twice = (): void => { total(); ensures(() => T.sameItems([1, 1, 2], [2, 1, 2])); };
export const bad_ensures_length = (xs: readonly int[]): int[] => { total(); ensures((r) => T.sameItems(r, xs)); return [...xs, 1]; };
export const ok_contains = (xs: readonly int[], ys: readonly int[]): void => { total(); requires(T.sameItems(xs, ys) && xs.length > 0); ensures(() => exists(0, ys.length, (i) => ys[i]! === xs[0]!)); };
export const ok_missing = (xs: readonly int[], ys: readonly int[]): void => { total(); requires(T.sameItems(xs, ys) && forall(0, xs.length, (i) => xs[i]! > 0)); ensures(() => forall(0, ys.length, (i) => ys[i]! > 0)); };
export const bad_ensures_order = (xs: readonly int[], ys: readonly int[]): void => { total(); requires(T.sameItems(xs, ys) && xs.length > 0); ensures(() => xs[0]! === ys[0]!); };
export const bad_ensures_false = (xs: int[], ys: readonly int[]): void => { total(); modifies(xs); requires(T.sameItems(xs, ys) && xs.length > 2); ensures(() => 1 > 2); xs.pop(); xs[0] = 4; xs.push(3); };
export const no_types = (xs: readonly int[], ys: readonly number[]): void => { total(); ensures(() => T.sameItems<number>(xs, ys)); };
`, 3000), []));

test("sort", async () => assert.deepEqual(await mismatches(`
interface P { age: int; id: int }
export const ok_up = (xs: int[]): void => { total(); modifies(xs); ensures(() => T.sameItems(xs, old(xs)) && forall(0, xs.length, (j) => forall(0, j, (i) => xs[i]! <= xs[j]!))); xs.sort((a, b) => a - b); };
export const ok_down = (xs: readonly int[]): int[] => { total(); fresh(); ensures((r) => T.sameItems(r, xs) && forall(0, r.length, (j) => forall(0, j, (i) => r[i]! >= r[j]!))); return xs.slice().sort((a, b) => b - a); };
export const bad_ensures_wrongWay = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 1); ensures(() => xs[0]! <= xs[1]!); xs.sort((a, b) => b - a); };
export const bad_ensures_same = (xs: int[]): void => { total(); modifies(xs); ensures(() => T.equal(xs, old(xs))); xs.sort((a, b) => a - b); };
export const ok_people = (ps: P[]): void => { total(); modifies(ps); ensures(() => ps.length === old(ps).length && forall(0, ps.length, (j) => forall(0, j, (i) => ps[i]!.age <= ps[j]!.age))); ps.sort((x, y) => x.age - y.age); };
export const ok_stable = (ps: P[]): void => { total(); modifies(ps); requires(ps.length === 2 && ps[0]!.age === ps[1]!.age); ensures(() => T.equal(ps, old(ps))); ps.sort((x, y) => x.age - y.age); };
export const ok_every = (xs: readonly int[]): int[] => { total(); fresh(); requires(forall(0, xs.length, (i) => xs[i]! > 3)); ensures((r) => forall(0, r.length, (i) => r[i]! > 3)); return [...xs].sort((a, b) => a - b); };
export const bad_ensures_false = (xs: int[]): void => { total(); modifies(xs); requires(xs.length === 3); ensures(() => 1 > 2); xs.sort((a, b) => b - a); };
export const bad_bounds_key = (xss: int[][]): void => { total(); modifies(xss); xss.sort((a, b) => a[0]! - b[0]!); };
export const ok_alias = (): int => { total(); ensures((r) => r === 1); const xs = [2, 1], ys = xs; xs.sort((a, b) => a - b); return ys[0]!; };
export const no_param = (xs: int[]): void => { total(); xs.sort((a, b) => a - b); };
export const no_default = (xs: int[]): void => { total(); modifies(xs); xs.sort(); };
export const no_mixed = (ps: P[]): void => { total(); modifies(ps); ps.sort((x, y) => x.age - y.id); };
export const ok_constant = (xs: int[]): void => { total(); modifies(xs); xs.sort((a, b) => 1 - 1); };
export const no_double = (xs: number[]): void => { total(); modifies(xs); xs.sort((a, b) => a - b); };
export const no_inside = (xs: int[]): int => { total(); modifies(xs); return xs[0]! + xs.sort((a, b) => a - b).length; };
export const no_random = (xs: int[]): void => { total(); modifies(xs); xs.sort((a, b) => a * Math.floor(Math.random() * 3) - b * Math.floor(Math.random() * 3)); };
`, 3000), []));

test("cases that once looked right", async () => assert.deepEqual(await mismatches(`
interface P { age: int; id: int }
interface N { p: P; tags: string }
export const bad_ensures_aliasparam = (xs: int[], ys: int[]): void => { total(); modifies(xs); requires(ys.length === 2); ensures(() => ys[0]! <= ys[1]! || xs.length !== 2); xs.sort((a, b) => a - b); };
export const no_item = (): int => { total(); ensures((r) => r === 1); const a = { age: 1, id: 1 }, ps = [{ age: 5, id: 2 }, a]; ps.sort((x, y) => x.age - y.age); ps[0]!.age = 9; return a.age; };
export const bad_ensures_loop = (xs: int[], n: int): void => { total(); modifies(xs); requires(n > 0 && xs.length > 1); ensures(() => xs[0]! === old(xs)[0]!); for (let i = 0; i < n; i++) { invariant(i <= n && 0 <= i); decreases(n - i); xs.sort((a, b) => a - b); } };
export const ok_loop = (xs: int[], n: int): void => { total(); modifies(xs); requires(n > 0); ensures(() => T.sameItems(xs, old(xs))); for (let i = 0; i < n; i++) { invariant(i <= n && 0 <= i && T.sameItems(xs, old(xs))); decreases(n - i); xs.sort((a, b) => a - b); } };
export const bad_overflow_captured = (xs: int[], k: int): void => { total(); modifies(xs); requires(xs.length > 1); ensures(() => xs[0]! <= xs[1]!); xs.sort((a, b) => a * k - b * k); };
export const bad_overflow_captured2 = (xs: int[], k: int): void => { total(); modifies(xs); requires(xs.length > 1 && k > 0 && k < 10); ensures(() => xs[0]! * k <= xs[1]! * k); xs.sort((a, b) => a * k - b * k); };
export const bad_ensures_twice = (ps: P[]): void => { total(); modifies(ps); requires(ps.length > 1); ensures(() => ps[0]!.age <= ps[1]!.age); ps.sort((x, y) => x.age - y.age); ps.sort((x, y) => x.id - y.id); };
export const ok_twice = (ps: P[]): void => { total(); modifies(ps); requires(ps.length > 1); ensures(() => ps[0]!.age < ps[1]!.age || (ps[0]!.age === ps[1]!.age && ps[0]!.id <= ps[1]!.id)); ps.sort((x, y) => x.id - y.id); ps.sort((x, y) => x.age - y.age); };
export const bad_ensures_strings = (xs: string[]): void => { total(); modifies(xs); requires(xs.length > 1); ensures(() => xs[0]!.length >= xs[1]!.length); xs.sort((a, b) => a.length - b.length); };
export const ok_nested = (ns: N[]): void => { total(); modifies(ns); requires(ns.length > 1); ensures(() => ns[0]!.p.age <= ns[1]!.p.age); ns.sort((a, b) => a.p.age - b.p.age); };
export const no_optional = (xs: (int | undefined)[]): void => { total(); modifies(xs); requires(xs.length > 1); ensures(() => xs[0] !== undefined); xs.sort((a, b) => (a ?? 0) - (b ?? 0)); };
export const no_undefinedLast = (xs: (int | undefined)[]): void => { total(); modifies(xs); requires(xs.length === 2 && xs[0] === undefined && xs[1] === 5); ensures(() => xs[0] === undefined); xs.sort((a, b) => (a ?? 0) - (b ?? 0)); };
export const ok_swapback = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 0); ensures(() => T.sameItems(xs, old(xs))); const x = xs[0]!; xs[0] = 7; xs[0] = x; };
export const bad_ensures_pushsame = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 0 && xs[0] === 3); ensures(() => T.sameItems(xs, old(xs))); xs.pop(); xs.push(3); };
export const no_len0 = (xs: int[]): void => { total(); modifies(xs); ensures(() => T.sameItems(xs, [1])); xs.length === 0; };
export const bad_ensures_call = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 1); ensures(() => xs[0]! < xs[1]!); ok_loop(xs, 1); xs.sort((a, b) => a - b); };
export const bad_overflow_big = (xs: int[]): void => { total(); modifies(xs); ensures(() => xs.length < 2 || xs[0]! <= xs[1]!); xs.sort((a, b) => a * a * a - b * b * b); };
export const no_garbage = (xs: (int | undefined)[]): void => { total(); ensures(() => T.sameItems(xs, xs)); };
export const no_opt = (xs: { a: int; b?: int }[]): void => { total(); ensures(() => T.sameItems(xs, xs)); };
export const no_arr = (xs: int[][]): void => { total(); ensures(() => T.sameItems(xs, xs)); };
export const no_generic = <V>(xs: V[]): void => { total(); modifies(xs); xs.sort((a, b) => 1 - 1); };
export const ok_text = (xs: string[]): void => { total(); modifies(xs); requires(xs.length > 1); ensures(() => xs[0]! <= xs[1]! && T.sameItems(xs, old(xs))); xs.sort(); };
export const bad_ensures_map = (xs: int[]): int[] => { total(); fresh(); requires(forall(0, xs.length, (i) => xs[i]! < 9 && xs[i]! > 0)); ensures((r) => T.sameItems(r, xs)); return xs.map((x) => x + 1); };
export const bad_ensures_mapfield = (ps: P[], xs: int[]): int[] => { total(); fresh(); requires(T.sameItems(xs, xs) && ps.length === xs.length); ensures((r) => T.sameItems(r, xs)); return ps.map((p) => p.age); };
export const bad_ensures_const = (xs: int[], k: int): int[] => { total(); fresh(); ensures((r) => T.sameItems(r, xs)); return xs.map((x) => k); };
`, 3000), []));
