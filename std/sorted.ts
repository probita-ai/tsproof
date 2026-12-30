import { decreases, ensures, exists, forall, fresh, implies, index, type int, invariant, requires, sameItems, total } from "tsproof";
import { midpoint } from "./int.ts";

/**
 * Whether items never go down from one to the next.
 * @example isSorted([1, 2, 2, 5])
 */
export const isSorted = (xs: readonly int[]): boolean => {
  total();
  ensures((r: boolean) => r === forall(1, xs.length, (i) => xs[i - 1]! <= xs[i]!));
  for (let i = 1; i < xs.length; i++) {
    invariant(1 <= i);
    invariant(forall(1, i, (k) => k >= xs.length || xs[k - 1]! <= xs[k]!));
    decreases(xs.length - i);
    if (xs[i - 1]! > xs[i]!) return false;
  }
  return true;
};

/**
 * Lowest position where `value` can be inserted and keep the array sorted.
 * @example sortedIndex([10, 20, 20, 30], 20)
 */
export const sortedIndex = (xs: readonly int[], value: int): int => {
  total();
  requires(forall(0, xs.length, (j) => forall(0, j, (i) => xs[i]! <= xs[j]!)));
  ensures((r: int) => 0 <= r && r <= xs.length);
  ensures((r: int) => forall(0, r, (i) => xs[i]! < value));
  ensures((r: int) => forall(r, xs.length, (i) => xs[i]! >= value));
  let lo = 0;
  let hi = xs.length;
  while (lo < hi) {
    invariant(0 <= lo && lo <= hi && hi <= xs.length);
    invariant(forall(0, lo, (i) => xs[i]! < value));
    invariant(forall(hi, xs.length, (i) => xs[i]! >= value));
    decreases(hi - lo);
    const mid = midpoint(lo, hi);
    if (xs[mid]! < value) lo = mid + 1;
    else hi = mid;
  }
  return lo;
};

/**
 * Highest position where `value` can be inserted and keep the array sorted.
 * @example sortedLastIndex([10, 20, 20, 30], 20)
 */
export const sortedLastIndex = (xs: readonly int[], value: int): int => {
  total();
  requires(forall(0, xs.length, (j) => forall(0, j, (i) => xs[i]! <= xs[j]!)));
  ensures((r: int) => 0 <= r && r <= xs.length);
  ensures((r: int) => forall(0, r, (i) => xs[i]! <= value));
  ensures((r: int) => forall(r, xs.length, (i) => xs[i]! > value));
  let lo = 0;
  let hi = xs.length;
  while (lo < hi) {
    invariant(0 <= lo && lo <= hi && hi <= xs.length);
    invariant(forall(0, lo, (i) => xs[i]! <= value));
    invariant(forall(hi, xs.length, (i) => xs[i]! > value));
    decreases(hi - lo);
    const mid = midpoint(lo, hi);
    if (xs[mid]! <= value) lo = mid + 1;
    else hi = mid;
  }
  return lo;
};

/**
 * Position of the first item equal to `target` in a sorted array, or -1. Uses binary search.
 * @example sortedIndexOf([10, 20, 30], 30)
 */
export const sortedIndexOf = (xs: readonly int[], target: int): int => {
  total();
  requires(forall(0, xs.length, (j) => forall(0, j, (i) => xs[i]! <= xs[j]!)));
  ensures((r: int) => -1 <= r && r < xs.length);
  ensures((r: int) => implies(r >= 0, xs[r]! === target && forall(0, r, (i) => xs[i]! !== target)));
  ensures((r: int) => implies(r === -1, forall(0, xs.length, (i) => xs[i]! !== target)));
  const i = sortedIndex(xs, target);
  return i < xs.length && xs[i]! === target ? i : -1;
};

/**
 * Position of the last item equal to `target` in a sorted array, or -1. Uses binary search.
 * @example sortedLastIndexOf([10, 20, 20, 30], 20)
 */
export const sortedLastIndexOf = (xs: readonly int[], target: int): int => {
  total();
  requires(forall(0, xs.length, (j) => forall(0, j, (i) => xs[i]! <= xs[j]!)));
  ensures((r: int) => -1 <= r && r < xs.length);
  ensures((r: int) => implies(r >= 0, xs[r]! === target && forall(r + 1, xs.length, (i) => xs[i]! !== target)));
  ensures((r: int) => implies(r === -1, forall(0, xs.length, (i) => xs[i]! !== target)));
  const i = sortedLastIndex(xs, target) - 1;
  return i >= 0 && xs[i]! === target ? i : -1;
};

/**
 * A new array with each value of a sorted array once. Looks at each item only once, unlike `unique`.
 * @example sortedUnique([1, 1, 2, 5, 5])
 */
export const sortedUnique = (xs: readonly int[]): int[] => {
  total();
  fresh();
  requires(forall(0, xs.length, (j) => forall(0, j, (i) => xs[i]! <= xs[j]!)));
  ensures((r: int[]) => forall(0, r.length, (j) => forall(0, j, (i) => r[i]! < r[j]!)));
  ensures((r: int[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r: int[]) => forall(0, xs.length, (k) => exists(0, r.length, (i) => r[i]! === xs[k]!)));
  const out: int[] = [];
  for (const x of xs) {
    invariant(out.length <= index() && (index() === 0 || (out.length > 0 && out[out.length - 1]! === xs[index() - 1]!)));
    invariant(forall(0, out.length, (j) => forall(0, j, (i) => out[i]! < out[j]!)));
    invariant(forall(0, out.length, (i) => exists(0, index(), (k) => xs[k]! === out[i]!)));
    invariant(forall(0, index(), (k) => exists(0, out.length, (i) => out[i]! === xs[k]!)));
    if (out.length === 0 || out[out.length - 1]! !== x) out.push(x);
  }
  return out;
};

/**
 * A new array with the items of `xs` from low to high.
 * @example sort([10, 9, 1])
 */
export const sort = (xs: readonly int[]): int[] => {
  total();
  fresh();
  ensures((r: int[]) => sameItems(r, xs));
  ensures((r: int[]) => forall(0, r.length, (j) => forall(0, j, (i) => r[i]! <= r[j]!)));
  return xs.slice().sort((a, b) => a - b);
};

/**
 * A new array with the texts in `xs` in the order of their UTF-16 codes, so capital letters come first.
 * @example sortText(["b", "a", "B"])
 */
export const sortText = (xs: readonly string[]): string[] => {
  total();
  fresh();
  ensures((r: string[]) => sameItems(r, xs) && forall(0, r.length, (j) => forall(0, j, (i) => r[i]! <= r[j]!)));
  return xs.slice().sort();
};

/**
 * A new array with the items of `xs` from the lowest `value` to the highest. Items with equal values keep their order.
 * @example sortBy(["ccc", "a", "bb"], (x) => x.length)
 */
export const sortBy = <T>(xs: readonly T[], value: (x: T) => int): T[] => {
  total();
  fresh();
  ensures((r: T[]) => sameItems(r, xs));
  ensures((r: T[]) => forall(0, r.length, (j) => forall(0, j, (i) => value(r[i]!) <= value(r[j]!))));
  const keyed = xs.map((x) => ({ item: x, key: value(x) }));
  keyed.sort((a, b) => a.key - b.key);
  return keyed.map((x) => x.item);
};

/**
 * Like `sortBy`, from the highest `value` to the lowest.
 * @example sortByDescending(["ccc", "a", "bb"], (x) => x.length)
 */
export const sortByDescending = <T>(xs: readonly T[], value: (x: T) => int): T[] => {
  total();
  fresh();
  ensures((r: T[]) => sameItems(r, xs));
  ensures((r: T[]) => forall(0, r.length, (j) => forall(0, j, (i) => value(r[i]!) >= value(r[j]!))));
  const keyed = xs.map((x) => ({ item: x, key: value(x) }));
  keyed.sort((a, b) => b.key - a.key);
  return keyed.map((x) => x.item);
};
