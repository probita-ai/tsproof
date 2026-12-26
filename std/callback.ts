import { decreases, ensures, exists, forall, fresh, implies, index, type int, invariant, modifies, old, requires, spec, total } from "tsproof";
import { replaceAll } from "./array.ts";
import { midpoint } from "./int.ts";

/** How many of the first `n` items pass `test`. */
export const countIfTo = (xs: readonly int[], test: (x: int) => boolean, n: int): int => {
  spec();
  decreases(n);
  return n <= 0 ? 0 : countIfTo(xs, test, n - 1) + (test(xs[n - 1]!) ? 1 : 0);
};

/** Sum of what `value` gives for the first `n` items. */
export const sumByTo = (xs: readonly int[], value: (x: int) => int, n: int): int => {
  spec();
  decreases(n);
  return n <= 0 ? 0 : sumByTo(xs, value, n - 1) + value(xs[n - 1]!);
};

/**
 * Position of the last item that passes `test`, or -1.
 * @example findLastIndex([5, 8, 5, 2], (x) => x > 4)
 */
export const findLastIndex = (xs: readonly int[], test: (x: int) => boolean): int => {
  total();
  ensures((r) => -1 <= r && r < xs.length);
  ensures((r) => implies(r >= 0, test(xs[r]!)));
  ensures((r) => forall(r + 1, xs.length, (i) => !test(xs[i]!)));
  for (let i = xs.length - 1; i >= 0; i--) {
    invariant(-1 <= i && i < xs.length);
    invariant(forall(i + 1, xs.length, (k) => !test(xs[k]!)));
    decreases(i + 1);
    if (test(xs[i]!)) return i;
  }
  return -1;
};

/**
 * The last item that passes `test`, or undefined.
 * @example findLast([5, 8, 5, 2], (x) => x > 5)
 */
export const findLast = (xs: readonly int[], test: (x: int) => boolean): int | undefined => {
  total();
  ensures((r) => (r === undefined ? forall(0, xs.length, (i) => !test(xs[i]!)) : exists(0, xs.length, (k) => xs[k]! === r && test(xs[k]!) && forall(k + 1, xs.length, (i) => !test(xs[i]!)))));
  const i = findLastIndex(xs, test);
  return i < 0 ? undefined : xs[i]!;
};

/**
 * How many items pass `test`.
 * @example countIf([5, 8, 5, 2], (x) => x > 4)
 */
export const countIf = (xs: readonly int[], test: (x: int) => boolean): int => {
  total();
  ensures((r) => r === countIfTo(xs, test, xs.length));
  ensures((r) => 0 <= r && r <= xs.length);
  let n = 0;
  for (const x of xs) {
    invariant(n === countIfTo(xs, test, index()));
    invariant(0 <= n && n <= index());
    if (test(x)) n++;
  }
  return n;
};

/**
 * Adds up what `value` gives for each item. The limits keep the total exact.
 * @example sumBy([1, -2, 3], (x) => Math.max(Math.min(x, 1000), 0))
 */
export const sumBy = (xs: readonly int[], value: (x: int) => int): int => {
  total();
  requires(xs.length <= 1_000_000);
  requires(forall(0, xs.length, (i) => -1_000_000_000 <= value(xs[i]!) && value(xs[i]!) <= 1_000_000_000));
  ensures((r) => r === sumByTo(xs, value, xs.length));
  let acc = 0;
  for (const x of xs) {
    invariant(acc === sumByTo(xs, value, index()));
    invariant(-1_000_000_000 * index() <= acc && acc <= 1_000_000_000 * index());
    acc += value(x);
  }
  return acc;
};

/**
 * The item for which `value` is lowest, the first one if several are.
 * @example minBy([3, -7, 5], (x) => Math.abs(x))
 */
export const minBy = (xs: readonly int[], value: (x: int) => int): int => {
  total();
  requires(xs.length > 0);
  ensures((r) => forall(0, xs.length, (i) => value(r) <= value(xs[i]!)));
  ensures((r) => exists(0, xs.length, (k) => xs[k]! === r && forall(0, k, (i) => value(xs[i]!) !== value(r))));
  let at = 0;
  for (let i = 1; i < xs.length; i++) {
    invariant(1 <= i && i <= xs.length && 0 <= at && at < i);
    invariant(forall(0, i, (k) => value(xs[at]!) <= value(xs[k]!)));
    invariant(forall(0, at, (k) => value(xs[k]!) !== value(xs[at]!)));
    decreases(xs.length - i);
    if (value(xs[i]!) < value(xs[at]!)) at = i;
  }
  return xs[at]!;
};

/**
 * The item for which `value` is highest, the first one if several are.
 * @example maxBy([3, -7, 5], (x) => Math.abs(x))
 */
export const maxBy = (xs: readonly int[], value: (x: int) => int): int => {
  total();
  requires(xs.length > 0);
  ensures((r) => forall(0, xs.length, (i) => value(r) >= value(xs[i]!)));
  ensures((r) => exists(0, xs.length, (k) => xs[k]! === r && forall(0, k, (i) => value(xs[i]!) !== value(r))));
  let at = 0;
  for (let i = 1; i < xs.length; i++) {
    invariant(1 <= i && i <= xs.length && 0 <= at && at < i);
    invariant(forall(0, i, (k) => value(xs[at]!) >= value(xs[k]!)));
    invariant(forall(0, at, (k) => value(xs[k]!) !== value(xs[at]!)));
    decreases(xs.length - i);
    if (value(xs[i]!) > value(xs[at]!)) at = i;
  }
  return xs[at]!;
};

/**
 * A new array with the items from the start, up to the first that fails `test`.
 * @example takeWhile([1, 2, 9, 1], (x) => x < 5)
 */
export const takeWhile = (xs: readonly int[], test: (x: int) => boolean): int[] => {
  total();
  fresh();
  ensures((r) => r.length <= xs.length);
  ensures((r) => forall(0, r.length, (i) => r[i]! === xs[i]! && test(xs[i]!)));
  ensures((r) => implies(r.length < xs.length, !test(xs[r.length]!)));
  let n = 0;
  while (n < xs.length && test(xs[n]!)) {
    invariant(0 <= n && n <= xs.length);
    invariant(forall(0, n, (i) => test(xs[i]!)));
    decreases(xs.length - n);
    n++;
  }
  return xs.slice(0, n);
};

/**
 * A new array without the items at the start that pass `test`.
 * @example dropWhile([1, 2, 9, 1], (x) => x < 5)
 */
export const dropWhile = (xs: readonly int[], test: (x: int) => boolean): int[] => {
  total();
  fresh();
  ensures((r) => r.length <= xs.length);
  ensures((r) => forall(0, r.length, (i) => r[i]! === xs[xs.length - r.length + i]!));
  ensures((r) => forall(0, xs.length - r.length, (i) => test(xs[i]!)));
  ensures((r) => implies(r.length > 0, !test(r[0]!)));
  let n = 0;
  while (n < xs.length && test(xs[n]!)) {
    invariant(0 <= n && n <= xs.length);
    invariant(forall(0, n, (i) => test(xs[i]!)));
    decreases(xs.length - n);
    n++;
  }
  return xs.slice(n);
};

/**
 * A new array with the items at the end, back to the last that fails `test`.
 * @example takeRightWhile([9, 1, 2], (x) => x < 5)
 */
export const takeRightWhile = (xs: readonly int[], test: (x: int) => boolean): int[] => {
  total();
  fresh();
  ensures((r) => r.length <= xs.length);
  ensures((r) => forall(0, r.length, (i) => r[i]! === xs[xs.length - r.length + i]! && test(r[i]!)));
  ensures((r) => implies(r.length < xs.length, !test(xs[xs.length - r.length - 1]!)));
  return xs.slice(findLastIndex(xs, (x) => !test(x)) + 1);
};

/**
 * A new array without the items at the end that pass `test`.
 * @example dropRightWhile([9, 1, 2], (x) => x < 5)
 */
export const dropRightWhile = (xs: readonly int[], test: (x: int) => boolean): int[] => {
  total();
  fresh();
  ensures((r) => r.length <= xs.length);
  ensures((r) => forall(0, r.length, (i) => r[i]! === xs[i]!));
  ensures((r) => forall(r.length, xs.length, (i) => test(xs[i]!)));
  ensures((r) => implies(r.length > 0, !test(r[r.length - 1]!)));
  return xs.slice(0, findLastIndex(xs, (x) => !test(x)) + 1);
};

/**
 * A new array with the items that fail `test`, the opposite of `filter`.
 * @example reject([1, 2, 9, 1], (x) => x < 5)
 */
export const reject = (xs: readonly int[], test: (x: int) => boolean): int[] => {
  total();
  fresh();
  ensures((r) => r.length <= xs.length);
  ensures((r) => forall(0, r.length, (i) => !test(r[i]!) && exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r) => forall(0, xs.length, (k) => test(xs[k]!) || exists(0, r.length, (i) => r[i]! === xs[k]!)));
  const out: int[] = [];
  for (const x of xs) {
    invariant(out.length <= index());
    invariant(forall(0, out.length, (i) => !test(out[i]!) && exists(0, index(), (k) => xs[k]! === out[i]!)));
    invariant(forall(0, index(), (k) => test(xs[k]!) || exists(0, out.length, (i) => out[i]! === xs[k]!)));
    if (!test(x)) out.push(x);
  }
  return out;
};

/**
 * Removes the items that pass `test`, changing the array itself.
 * @example const xs = [1, 2, 9, 1]; remove(xs, (x) => x < 5); xs
 */
export const remove = (xs: int[], test: (x: int) => boolean): void => {
  total();
  modifies(xs);
  ensures(() => xs.length <= old(xs).length);
  ensures(() => forall(0, xs.length, (i) => !test(xs[i]!) && exists(0, old(xs).length, (k) => old(xs)[k]! === xs[i]!)));
  ensures(() => forall(0, old(xs).length, (k) => test(old(xs)[k]!) || exists(0, xs.length, (i) => xs[i]! === old(xs)[k]!)));
  replaceAll(xs, reject(xs, test));
};

/**
 * A new array with what `value` gives for 0, 1, 2 and so on, `n` items long.
 * @example times(4, (i) => Math.min(i, 2))
 */
export const times = (n: int, value: (i: int) => int): int[] => {
  total();
  fresh();
  requires(0 <= n && n <= 4_294_967_295);
  ensures((r) => r.length === n);
  ensures((r) => forall(0, n, (i) => r[i]! === value(i)));
  const out: int[] = [];
  for (let i = 0; i < n; i++) {
    invariant(0 <= i && i <= n && out.length === i);
    invariant(forall(0, i, (k) => out[k]! === value(k)));
    decreases(n - i);
    out.push(value(i));
  }
  return out;
};

/**
 * Whether `same` is true for `value` and any item.
 * @example includesWith([1, 2, 9], 8, (x, y) => Math.abs(Math.floor(x / 2) - Math.floor(y / 2)) <= 1)
 */
export const includesWith = (xs: readonly int[], value: int, same: (x: int, value: int) => boolean): boolean => {
  total();
  ensures((r) => r === exists(0, xs.length, (i) => same(xs[i]!, value)));
  for (const x of xs) {
    invariant(forall(0, index(), (i) => !same(xs[i]!, value)));
    if (same(x, value)) return true;
  }
  return false;
};

/**
 * A new array with the items of `xs` for which `ys` has none with an equal `key`.
 * @example differenceBy([1, -2, 3], [2], (x) => Math.abs(x))
 */
export const differenceBy = (xs: readonly int[], ys: readonly int[], key: (x: int) => int): int[] => {
  total();
  fresh();
  ensures((r) => r.length <= xs.length);
  ensures((r) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r) => forall(0, r.length, (i) => forall(0, ys.length, (k) => !(key(ys[k]!) === key(r[i]!)))));
  ensures((r) => forall(0, xs.length, (k) => exists(0, ys.length, (j) => key(ys[j]!) === key(xs[k]!)) || exists(0, r.length, (i) => r[i]! === xs[k]!)));
  const out: int[] = [];
  for (const x of xs) {
    invariant(out.length <= index());
    invariant(forall(0, out.length, (i) => exists(0, index(), (k) => xs[k]! === out[i]!)));
    invariant(forall(0, out.length, (i) => forall(0, ys.length, (k) => !(key(ys[k]!) === key(out[i]!)))));
    invariant(forall(0, index(), (k) => exists(0, ys.length, (j) => key(ys[j]!) === key(xs[k]!)) || exists(0, out.length, (i) => out[i]! === xs[k]!)));
    if (!includesWith(ys, x, (a, b) => key(a) === key(b))) out.push(x);
  }
  return out;
};

/**
 * A new array with the items of `xs`, leaving out each one with an equal `key` as one already kept.
 * @example uniqueBy([1, -1, 2], (x) => Math.abs(x))
 */
export const uniqueBy = (xs: readonly int[], key: (x: int) => int): int[] => {
  total();
  fresh();
  ensures((r) => r.length <= xs.length);
  ensures((r) => forall(0, r.length, (j) => forall(0, j, (i) => !(key(r[i]!) === key(r[j]!)))));
  ensures((r) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r) => forall(0, xs.length, (k) => exists(0, r.length, (i) => key(r[i]!) === key(xs[k]!))));
  const out: int[] = [];
  for (const x of xs) {
    invariant(out.length <= index());
    invariant(forall(0, out.length, (j) => forall(0, j, (i) => !(key(out[i]!) === key(out[j]!)))));
    invariant(forall(0, out.length, (i) => exists(0, index(), (k) => xs[k]! === out[i]!)));
    invariant(forall(0, index(), (k) => exists(0, out.length, (i) => key(out[i]!) === key(xs[k]!))));
    if (!includesWith(out, x, (a, b) => key(a) === key(b))) out.push(x);
  }
  return out;
};

/**
 * A new array with the items of `xs` for which `ys` has none that is the `same`.
 * @example differenceWith([1, -2, 3], [2], (x, y) => Math.abs(x) === Math.abs(y))
 */
export const differenceWith = (xs: readonly int[], ys: readonly int[], same: (x: int, y: int) => boolean): int[] => {
  total();
  fresh();
  ensures((r) => r.length <= xs.length);
  ensures((r) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r) => forall(0, r.length, (i) => forall(0, ys.length, (k) => !(same(ys[k]!, r[i]!)))));
  ensures((r) => forall(0, xs.length, (k) => exists(0, ys.length, (j) => same(ys[j]!, xs[k]!)) || exists(0, r.length, (i) => r[i]! === xs[k]!)));
  const out: int[] = [];
  for (const x of xs) {
    invariant(out.length <= index());
    invariant(forall(0, out.length, (i) => exists(0, index(), (k) => xs[k]! === out[i]!)));
    invariant(forall(0, out.length, (i) => forall(0, ys.length, (k) => !(same(ys[k]!, out[i]!)))));
    invariant(forall(0, index(), (k) => exists(0, ys.length, (j) => same(ys[j]!, xs[k]!)) || exists(0, out.length, (i) => out[i]! === xs[k]!)));
    if (!includesWith(ys, x, same)) out.push(x);
  }
  return out;
};

/**
 * A new array with the items of `xs`, leaving out each one that is the `same` as one already kept.
 * @example uniqueWith([1, -1, 2], (x, y) => Math.abs(x) === Math.abs(y))
 */
export const uniqueWith = (xs: readonly int[], same: (x: int, y: int) => boolean): int[] => {
  total();
  fresh();
  ensures((r) => r.length <= xs.length);
  ensures((r) => forall(0, r.length, (j) => forall(0, j, (i) => !(same(r[i]!, r[j]!)))));
  ensures((r) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r) => forall(0, xs.length, (k) => exists(0, r.length, (i) => r[i]! === xs[k]! || same(r[i]!, xs[k]!))));
  const out: int[] = [];
  for (const x of xs) {
    invariant(out.length <= index());
    invariant(forall(0, out.length, (j) => forall(0, j, (i) => !(same(out[i]!, out[j]!)))));
    invariant(forall(0, out.length, (i) => exists(0, index(), (k) => xs[k]! === out[i]!)));
    invariant(forall(0, index(), (k) => exists(0, out.length, (i) => out[i]! === xs[k]! || same(out[i]!, xs[k]!))));
    if (!includesWith(out, x, same)) out.push(x);
  }
  return out;
};

/**
 * Lowest position where `item` can be inserted and keep the array sorted by `key`.
 * @example sortedIndexBy([-1, 2, -5], 3, (x) => Math.abs(x))
 */
export const sortedIndexBy = (xs: readonly int[], item: int, key: (x: int) => int): int => {
  total();
  requires(forall(0, xs.length, (j) => forall(0, j, (i) => key(xs[i]!) <= key(xs[j]!))));
  ensures((r) => 0 <= r && r <= xs.length);
  ensures((r) => forall(0, r, (i) => key(xs[i]!) < key(item)));
  ensures((r) => forall(r, xs.length, (i) => key(xs[i]!) >= key(item)));
  const wanted = key(item);
  let lo = 0;
  let hi = xs.length;
  while (lo < hi) {
    invariant(0 <= lo && lo <= hi && hi <= xs.length);
    invariant(forall(0, lo, (i) => key(xs[i]!) < wanted));
    invariant(forall(hi, xs.length, (i) => key(xs[i]!) >= wanted));
    decreases(hi - lo);
    const mid = midpoint(lo, hi);
    if (key(xs[mid]!) < wanted) lo = mid + 1;
    else hi = mid;
  }
  return lo;
};
