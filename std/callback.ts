import { assert, decreases, ensures, exists, forall, fresh, implies, index, type int, invariant, modifies, old, requires, spec, total } from "tsproof";
import { concat, replaceAll } from "./array.ts";
import { midpoint } from "./int.ts";

/** How many of the first `n` items pass `test`. */
export const countIfTo = <T>(xs: readonly T[], test: (x: T) => boolean, n: int): int => {
  spec();
  decreases(n);
  return n <= 0 ? 0 : countIfTo(xs, test, n - 1) + (test(xs[n - 1]!) ? 1 : 0);
};

/** Sum of what `value` gives for the first `n` items. */
export const sumByTo = <T>(xs: readonly T[], value: (x: T) => int, n: int): int => {
  spec();
  decreases(n);
  return n <= 0 ? 0 : sumByTo(xs, value, n - 1) + value(xs[n - 1]!);
};

/**
 * Position of the last item that passes `test`, or -1.
 * @example findLastIndex([5, 8, 5, 2], (x) => x > 4)
 */
export const findLastIndex = <T>(xs: readonly T[], test: (x: T) => boolean): int => {
  total();
  ensures((r: int) => -1 <= r && r < xs.length);
  ensures((r: int) => implies(r >= 0, test(xs[r]!)));
  ensures((r: int) => forall(r + 1, xs.length, (i) => !test(xs[i]!)));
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
export const findLast = <T>(xs: readonly T[], test: (x: T) => boolean): T | undefined => {
  total();
  ensures((r: T | undefined) => (r === undefined ? forall(0, xs.length, (i) => !test(xs[i]!)) : exists(0, xs.length, (k) => xs[k]! === r && test(xs[k]!) && forall(k + 1, xs.length, (i) => !test(xs[i]!)))));
  const i = findLastIndex(xs, test);
  return i < 0 ? undefined : xs[i]!;
};

/**
 * How many items pass `test`.
 * @example countIf([5, 8, 5, 2], (x) => x > 4)
 */
export const countIf = <T>(xs: readonly T[], test: (x: T) => boolean): int => {
  total();
  ensures((r: int) => r === countIfTo(xs, test, xs.length));
  ensures((r: int) => 0 <= r && r <= xs.length);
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
export const sumBy = <T>(xs: readonly T[], value: (x: T) => int): int => {
  total();
  requires(xs.length <= 1_000_000);
  requires(forall(0, xs.length, (i) => -1_000_000_000 <= value(xs[i]!) && value(xs[i]!) <= 1_000_000_000));
  ensures((r: int) => r === sumByTo(xs, value, xs.length));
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
export const minBy = <T>(xs: readonly T[], value: (x: T) => int): T => {
  total();
  requires(xs.length > 0);
  ensures((r: T) => forall(0, xs.length, (i) => value(r) <= value(xs[i]!)));
  ensures((r: T) => exists(0, xs.length, (k) => xs[k]! === r && forall(0, k, (i) => value(xs[i]!) !== value(r))));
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
export const maxBy = <T>(xs: readonly T[], value: (x: T) => int): T => {
  total();
  requires(xs.length > 0);
  ensures((r: T) => forall(0, xs.length, (i) => value(r) >= value(xs[i]!)));
  ensures((r: T) => exists(0, xs.length, (k) => xs[k]! === r && forall(0, k, (i) => value(xs[i]!) !== value(r))));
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
export const takeWhile = <T>(xs: readonly T[], test: (x: T) => boolean): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length <= xs.length);
  ensures((r: T[]) => forall(0, r.length, (i) => r[i]! === xs[i]! && test(xs[i]!)));
  ensures((r: T[]) => implies(r.length < xs.length, !test(xs[r.length]!)));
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
export const dropWhile = <T>(xs: readonly T[], test: (x: T) => boolean): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length <= xs.length);
  ensures((r: T[]) => forall(0, r.length, (i) => r[i]! === xs[xs.length - r.length + i]!));
  ensures((r: T[]) => forall(0, xs.length - r.length, (i) => test(xs[i]!)));
  ensures((r: T[]) => implies(r.length > 0, !test(r[0]!)));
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
export const takeRightWhile = <T>(xs: readonly T[], test: (x: T) => boolean): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length <= xs.length);
  ensures((r: T[]) => forall(0, r.length, (i) => r[i]! === xs[xs.length - r.length + i]! && test(r[i]!)));
  ensures((r: T[]) => implies(r.length < xs.length, !test(xs[xs.length - r.length - 1]!)));
  return xs.slice(findLastIndex(xs, (x) => !test(x)) + 1);
};

/**
 * A new array without the items at the end that pass `test`.
 * @example dropRightWhile([9, 1, 2], (x) => x < 5)
 */
export const dropRightWhile = <T>(xs: readonly T[], test: (x: T) => boolean): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length <= xs.length);
  ensures((r: T[]) => forall(0, r.length, (i) => r[i]! === xs[i]!));
  ensures((r: T[]) => forall(r.length, xs.length, (i) => test(xs[i]!)));
  ensures((r: T[]) => implies(r.length > 0, !test(r[r.length - 1]!)));
  return xs.slice(0, findLastIndex(xs, (x) => !test(x)) + 1);
};

/**
 * A new array with the items that fail `test`, the opposite of `filter`.
 * @example reject([1, 2, 9, 1], (x) => x < 5)
 */
export const reject = <T>(xs: readonly T[], test: (x: T) => boolean): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length <= xs.length);
  ensures((r: T[]) => forall(0, r.length, (i) => !test(r[i]!) && exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r: T[]) => forall(0, xs.length, (k) => test(xs[k]!) || exists(0, r.length, (i) => r[i]! === xs[k]!)));
  const out: T[] = [];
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
export const remove = <T>(xs: T[], test: (x: T) => boolean): void => {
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
export const times = <T>(n: int, value: (i: int) => T): T[] => {
  total();
  fresh();
  requires(0 <= n && n <= 4_294_967_295);
  ensures((r: T[]) => r.length === n);
  ensures((r: T[]) => forall(0, n, (i) => r[i]! === value(i)));
  const out: T[] = [];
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
export const includesWith = <T>(xs: readonly T[], value: T, same: (x: T, value: T) => boolean): boolean => {
  total();
  ensures((r: boolean) => r === exists(0, xs.length, (i) => same(xs[i]!, value)));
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
export const differenceBy = <T>(xs: readonly T[], ys: readonly T[], key: (x: T) => int): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length <= xs.length);
  ensures((r: T[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r: T[]) => forall(0, r.length, (i) => forall(0, ys.length, (k) => !(key(ys[k]!) === key(r[i]!)))));
  ensures((r: T[]) => forall(0, xs.length, (k) => exists(0, ys.length, (j) => key(ys[j]!) === key(xs[k]!)) || exists(0, r.length, (i) => r[i]! === xs[k]!)));
  const out: T[] = [];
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
export const uniqueBy = <T>(xs: readonly T[], key: (x: T) => int): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length <= xs.length);
  ensures((r: T[]) => forall(0, r.length, (j) => forall(0, j, (i) => !(key(r[i]!) === key(r[j]!)))));
  ensures((r: T[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r: T[]) => forall(0, xs.length, (k) => exists(0, r.length, (i) => key(r[i]!) === key(xs[k]!))));
  const out: T[] = [];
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
export const differenceWith = <T>(xs: readonly T[], ys: readonly T[], same: (x: T, y: T) => boolean): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length <= xs.length);
  ensures((r: T[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r: T[]) => forall(0, r.length, (i) => forall(0, ys.length, (k) => !(same(ys[k]!, r[i]!)))));
  ensures((r: T[]) => forall(0, xs.length, (k) => exists(0, ys.length, (j) => same(ys[j]!, xs[k]!)) || exists(0, r.length, (i) => r[i]! === xs[k]!)));
  const out: T[] = [];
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
export const uniqueWith = <T>(xs: readonly T[], same: (x: T, y: T) => boolean): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length <= xs.length);
  ensures((r: T[]) => forall(0, r.length, (j) => forall(0, j, (i) => !(same(r[i]!, r[j]!)))));
  ensures((r: T[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r: T[]) => forall(0, xs.length, (k) => exists(0, r.length, (i) => r[i]! === xs[k]! || same(r[i]!, xs[k]!))));
  const out: T[] = [];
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
export const sortedIndexBy = <T>(xs: readonly T[], item: T, key: (x: T) => int): int => {
  total();
  requires(forall(0, xs.length, (j) => forall(0, j, (i) => key(xs[i]!) <= key(xs[j]!))));
  ensures((r: int) => 0 <= r && r <= xs.length);
  ensures((r: int) => forall(0, r, (i) => key(xs[i]!) < key(item)));
  ensures((r: int) => forall(r, xs.length, (i) => key(xs[i]!) >= key(item)));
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

/**
 * A new array with the items of `xs` for which `ys` has one with an equal `key`, leaving out repeats.
 * @example intersectionBy([1, -2, 2, 3], [2, 3], (x) => Math.abs(x))
 */
export const intersectionBy = <T>(xs: readonly T[], ys: readonly T[], key: (x: T) => int): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length <= xs.length);
  ensures((r: T[]) => forall(0, r.length, (j) => forall(0, j, (i) => !(key(r[i]!) === key(r[j]!)))));
  ensures((r: T[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!) && exists(0, ys.length, (k) => key(ys[k]!) === key(r[i]!))));
  ensures((r: T[]) => forall(0, xs.length, (k) => forall(0, ys.length, (j) => implies(key(ys[j]!) === key(xs[k]!), exists(0, r.length, (i) => key(r[i]!) === key(xs[k]!))))));
  const out: T[] = [];
  for (const x of xs) {
    invariant(out.length <= index());
    invariant(forall(0, out.length, (j) => forall(0, j, (i) => !(key(out[i]!) === key(out[j]!)))));
    invariant(forall(0, out.length, (i) => exists(0, index(), (k) => xs[k]! === out[i]!) && exists(0, ys.length, (k) => key(ys[k]!) === key(out[i]!))));
    invariant(forall(0, index(), (k) => forall(0, ys.length, (j) => implies(key(ys[j]!) === key(xs[k]!), exists(0, out.length, (i) => key(out[i]!) === key(xs[k]!))))));
    if (includesWith(ys, x, (a, b) => key(a) === key(b)) && !includesWith(out, x, (a, b) => key(a) === key(b))) out.push(x);
  }
  return out;
};

/**
 * A new array with the items of `xs` and then those of `ys`, leaving out each one with an equal `key` as one already kept.
 * @example unionBy([1, -2], [2, 3], (x) => Math.abs(x))
 */
export const unionBy = <T>(xs: readonly T[], ys: readonly T[], key: (x: T) => int): T[] => {
  total();
  fresh();
  requires(xs.length + ys.length <= 4_294_967_295);
  ensures((r: T[]) => forall(0, r.length, (j) => forall(0, j, (i) => !(key(r[i]!) === key(r[j]!)))));
  ensures((r: T[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!) || exists(0, ys.length, (k) => ys[k]! === r[i]!)));
  ensures((r: T[]) => forall(0, xs.length, (k) => exists(0, r.length, (i) => key(r[i]!) === key(xs[k]!))));
  ensures((r: T[]) => forall(0, ys.length, (k) => exists(0, r.length, (i) => key(r[i]!) === key(ys[k]!))));
  const all = concat(xs, ys);
  assert(forall(0, xs.length, (k) => all[k]! === xs[k]!));
  assert(forall(0, ys.length, (k) => all[xs.length + k]! === ys[k]!));
  return uniqueBy(all, key);
};

/**
 * A new array with the items that only one of `xs` and `ys` has, going by `key`, leaving out repeats.
 * @example xorBy([1, -2], [2, 3], (x) => Math.abs(x))
 */
export const xorBy = <T>(xs: readonly T[], ys: readonly T[], key: (x: T) => int): T[] => {
  total();
  fresh();
  requires(xs.length + ys.length <= 4_294_967_295);
  ensures((r: T[]) => forall(0, r.length, (j) => forall(0, j, (i) => !(key(r[i]!) === key(r[j]!)))));
  ensures((r: T[]) => forall(0, r.length, (i) => (exists(0, xs.length, (k) => xs[k]! === r[i]!) && forall(0, ys.length, (k) => !(key(ys[k]!) === key(r[i]!)))) || (exists(0, ys.length, (k) => ys[k]! === r[i]!) && forall(0, xs.length, (k) => !(key(xs[k]!) === key(r[i]!))))));
  ensures((r: T[]) => forall(0, xs.length, (k) => exists(0, ys.length, (j) => key(ys[j]!) === key(xs[k]!)) || exists(0, r.length, (i) => key(r[i]!) === key(xs[k]!))));
  ensures((r: T[]) => forall(0, ys.length, (k) => exists(0, xs.length, (j) => key(xs[j]!) === key(ys[k]!)) || exists(0, r.length, (i) => key(r[i]!) === key(ys[k]!))));
  return unionBy(differenceBy(xs, ys, key), differenceBy(ys, xs, key), key);
};

/**
 * Removes the items for which `values` has one with an equal `key`, changing the array itself.
 * @example const xs = [1, -2, 3]; pullAllBy(xs, [2], (x) => Math.abs(x)); xs
 */
export const pullAllBy = <T>(xs: T[], values: readonly T[], key: (x: T) => int): void => {
  total();
  modifies(xs);
  ensures(() => xs.length <= old(xs).length);
  ensures(() => forall(0, xs.length, (i) => exists(0, old(xs).length, (k) => old(xs)[k]! === xs[i]!)));
  ensures(() => forall(0, xs.length, (i) => forall(0, values.length, (k) => !(key(values[k]!) === key(xs[i]!)))));
  ensures(() => forall(0, old(xs).length, (k) => exists(0, values.length, (j) => key(values[j]!) === key(old(xs)[k]!)) || exists(0, xs.length, (i) => xs[i]! === old(xs)[k]!)));
  replaceAll(xs, differenceBy(xs, values, key));
};

/**
 * A new array with the items of `xs` for which `ys` has one that is the `same`, leaving out repeats.
 * @example intersectionWith([1, -2, 2, 3], [2, 3], (x, y) => Math.abs(x) === Math.abs(y))
 */
export const intersectionWith = <T>(xs: readonly T[], ys: readonly T[], same: (x: T, y: T) => boolean): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length <= xs.length);
  ensures((r: T[]) => forall(0, r.length, (j) => forall(0, j, (i) => !(same(r[i]!, r[j]!)))));
  ensures((r: T[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!) && exists(0, ys.length, (k) => same(ys[k]!, r[i]!))));
  ensures((r: T[]) => forall(0, xs.length, (k) => forall(0, ys.length, (j) => implies(same(ys[j]!, xs[k]!), exists(0, r.length, (i) => r[i]! === xs[k]! || same(r[i]!, xs[k]!))))));
  const out: T[] = [];
  for (const x of xs) {
    invariant(out.length <= index());
    invariant(forall(0, out.length, (j) => forall(0, j, (i) => !(same(out[i]!, out[j]!)))));
    invariant(forall(0, out.length, (i) => exists(0, index(), (k) => xs[k]! === out[i]!) && exists(0, ys.length, (k) => same(ys[k]!, out[i]!))));
    invariant(forall(0, index(), (k) => forall(0, ys.length, (j) => implies(same(ys[j]!, xs[k]!), exists(0, out.length, (i) => out[i]! === xs[k]! || same(out[i]!, xs[k]!))))));
    if (includesWith(ys, x, same) && !includesWith(out, x, same)) out.push(x);
  }
  return out;
};

// `push`, described one item at a time. The solver needs that where many facts mention the array.
const append = <T>(xs: T[], x: T): void => {
  total();
  modifies(xs);
  requires(xs.length < 4_294_967_295);
  ensures(() => xs.length === old(xs).length + 1 && xs[old(xs).length]! === x);
  ensures(() => forall(0, old(xs).length, (i) => xs[i]! === old(xs)[i]!));
  xs.push(x);
};

// One step of `unionWith`, on its own so that the solver sees fewer facts at once.
const addNew = <T>(out: T[], x: T, same: (x: T, y: T) => boolean): void => {
  total();
  modifies(out);
  requires(out.length < 4_294_967_295 && forall(0, out.length, (j) => forall(0, j, (i) => !same(out[i]!, out[j]!))));
  ensures(() => old(out).length <= out.length && out.length <= old(out).length + 1);
  ensures(() => forall(0, old(out).length, (i) => out[i]! === old(out)[i]!));
  ensures(() => forall(old(out).length, out.length, (i) => out[i]! === x));
  ensures(() => forall(0, out.length, (j) => forall(0, j, (i) => !same(out[i]!, out[j]!))));
  ensures(() => exists(0, out.length, (i) => out[i]! === x || same(out[i]!, x)));
  if (includesWith(out, x, same)) return;
  out.push(x);
  assert(out[out.length - 1]! === x);
};

/**
 * A new array with the items of `xs` and then those of `ys`, leaving out each one that is the `same` as one already kept.
 * @example unionWith([1, -2], [2, 3], (x, y) => Math.abs(x) === Math.abs(y))
 */
export const unionWith = <T>(xs: readonly T[], ys: readonly T[], same: (x: T, y: T) => boolean): T[] => {
  total();
  fresh();
  requires(xs.length + ys.length <= 4_294_967_295);
  ensures((r: T[]) => forall(0, r.length, (j) => forall(0, j, (i) => !(same(r[i]!, r[j]!)))));
  ensures((r: T[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!) || exists(0, ys.length, (k) => ys[k]! === r[i]!)));
  ensures((r: T[]) => forall(0, xs.length, (k) => exists(0, r.length, (i) => r[i]! === xs[k]! || same(r[i]!, xs[k]!))));
  ensures((r: T[]) => forall(0, ys.length, (k) => exists(0, r.length, (i) => r[i]! === ys[k]! || same(r[i]!, ys[k]!))));
  const out = uniqueWith(xs, same);
  for (const y of ys) {
    invariant(out.length <= xs.length + index());
    invariant(forall(0, out.length, (j) => forall(0, j, (i) => !(same(out[i]!, out[j]!)))));
    invariant(forall(0, out.length, (i) => exists(0, xs.length, (k) => xs[k]! === out[i]!) || exists(0, index(), (k) => ys[k]! === out[i]!)));
    invariant(forall(0, xs.length, (k) => exists(0, out.length, (i) => out[i]! === xs[k]! || same(out[i]!, xs[k]!))));
    invariant(forall(0, index(), (k) => exists(0, out.length, (i) => out[i]! === ys[k]! || same(out[i]!, ys[k]!))));
    addNew(out, y, same);
  }
  return out;
};

/**
 * A new array with the items that only one of `xs` and `ys` has, going by `same`, leaving out repeats.
 * @example xorWith([1, -2], [2, 3], (x, y) => Math.abs(x) === Math.abs(y))
 */
export const xorWith = <T>(xs: readonly T[], ys: readonly T[], same: (x: T, y: T) => boolean): T[] => {
  total();
  fresh();
  requires(xs.length + ys.length <= 4_294_967_295);
  ensures((r: T[]) => forall(0, r.length, (j) => forall(0, j, (i) => !(same(r[i]!, r[j]!)))));
  ensures((r: T[]) => forall(0, r.length, (i) => (exists(0, xs.length, (k) => xs[k]! === r[i]!) && forall(0, ys.length, (k) => !(same(ys[k]!, r[i]!)))) || (exists(0, ys.length, (k) => ys[k]! === r[i]!) && forall(0, xs.length, (k) => !(same(xs[k]!, r[i]!))))));
  ensures((r: T[]) => forall(0, xs.length, (k) => exists(0, ys.length, (j) => same(ys[j]!, xs[k]!)) || exists(0, r.length, (i) => r[i]! === xs[k]! || same(r[i]!, xs[k]!))));
  ensures((r: T[]) => forall(0, ys.length, (k) => exists(0, xs.length, (j) => same(xs[j]!, ys[k]!)) || exists(0, r.length, (i) => r[i]! === ys[k]! || same(r[i]!, ys[k]!))));
  return unionWith(differenceWith(xs, ys, same), differenceWith(ys, xs, same), same);
};

/**
 * Removes the items for which `values` has one that is the `same`, changing the array itself.
 * @example const xs = [1, -2, 3]; pullAllWith(xs, [2], (x, y) => Math.abs(x) === Math.abs(y)); xs
 */
export const pullAllWith = <T>(xs: T[], values: readonly T[], same: (x: T, y: T) => boolean): void => {
  total();
  modifies(xs);
  ensures(() => xs.length <= old(xs).length);
  ensures(() => forall(0, xs.length, (i) => exists(0, old(xs).length, (k) => old(xs)[k]! === xs[i]!)));
  ensures(() => forall(0, xs.length, (i) => forall(0, values.length, (k) => !(same(values[k]!, xs[i]!)))));
  ensures(() => forall(0, old(xs).length, (k) => exists(0, values.length, (j) => same(values[j]!, old(xs)[k]!)) || exists(0, xs.length, (i) => xs[i]! === old(xs)[k]!)));
  replaceAll(xs, differenceWith(xs, values, same));
};

/**
 * Highest position where `item` can be inserted and keep the array sorted by `key`.
 * @example sortedLastIndexBy([-1, 3, -5], 3, (x) => Math.abs(x))
 */
export const sortedLastIndexBy = <T>(xs: readonly T[], item: T, key: (x: T) => int): int => {
  total();
  requires(forall(0, xs.length, (j) => forall(0, j, (i) => key(xs[i]!) <= key(xs[j]!))));
  ensures((r: int) => 0 <= r && r <= xs.length);
  ensures((r: int) => forall(0, r, (i) => key(xs[i]!) <= key(item)));
  ensures((r: int) => forall(r, xs.length, (i) => key(xs[i]!) > key(item)));
  const wanted = key(item);
  let lo = 0;
  let hi = xs.length;
  while (lo < hi) {
    invariant(0 <= lo && lo <= hi && hi <= xs.length);
    invariant(forall(0, lo, (i) => key(xs[i]!) <= wanted));
    invariant(forall(hi, xs.length, (i) => key(xs[i]!) > wanted));
    decreases(hi - lo);
    const mid = midpoint(lo, hi);
    if (key(xs[mid]!) <= wanted) lo = mid + 1;
    else hi = mid;
  }
  return lo;
};

/**
 * A new array with the first item for each `key` of an array sorted by it. Looks at each item only once, unlike `uniqueBy`.
 * @example sortedUniqueBy([1, -1, 2, -5, 5], (x) => Math.abs(x))
 */
export const sortedUniqueBy = <T>(xs: readonly T[], key: (x: T) => int): T[] => {
  total();
  fresh();
  requires(forall(0, xs.length, (j) => forall(0, j, (i) => key(xs[i]!) <= key(xs[j]!))));
  ensures((r: T[]) => r.length <= xs.length);
  ensures((r: T[]) => forall(0, r.length, (j) => forall(0, j, (i) => key(r[i]!) < key(r[j]!))));
  ensures((r: T[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r: T[]) => forall(0, xs.length, (k) => exists(0, r.length, (i) => key(r[i]!) === key(xs[k]!))));
  const out: T[] = [];
  for (const x of xs) {
    invariant(out.length <= index() && (index() === 0 || (out.length > 0 && key(out[out.length - 1]!) === key(xs[index() - 1]!))));
    invariant(forall(0, out.length, (j) => forall(0, j, (i) => key(out[i]!) < key(out[j]!))));
    invariant(forall(0, out.length, (i) => exists(0, index(), (k) => xs[k]! === out[i]!)));
    invariant(forall(0, index(), (k) => exists(0, out.length, (i) => key(out[i]!) === key(xs[k]!))));
    if (out.length === 0 || key(out[out.length - 1]!) !== key(x)) append(out, x);
  }
  return out;
};

/**
 * Splits an array in two: the items that pass `test`, and the rest.
 * @example partition([1, 9, 2, 8], (x) => x < 5)
 */
export const partition = <T>(xs: readonly T[], test: (x: T) => boolean): { pass: T[]; fail: T[] } => {
  total();
  fresh();
  ensures((r: { pass: T[]; fail: T[] }) => r.pass.length === countIfTo(xs, test, xs.length) && r.pass.length + r.fail.length === xs.length);
  ensures((r: { pass: T[]; fail: T[] }) => forall(0, r.pass.length, (i) => test(r.pass[i]!) && exists(0, xs.length, (k) => xs[k]! === r.pass[i]!)));
  ensures((r: { pass: T[]; fail: T[] }) => forall(0, r.fail.length, (i) => !test(r.fail[i]!) && exists(0, xs.length, (k) => xs[k]! === r.fail[i]!)));
  ensures((r: { pass: T[]; fail: T[] }) => forall(0, xs.length, (k) => implies(test(xs[k]!), exists(0, r.pass.length, (i) => r.pass[i]! === xs[k]!))));
  ensures((r: { pass: T[]; fail: T[] }) => forall(0, xs.length, (k) => implies(!test(xs[k]!), exists(0, r.fail.length, (i) => r.fail[i]! === xs[k]!))));
  const pass: T[] = [];
  const fail: T[] = [];
  for (const x of xs) {
    invariant(pass.length === countIfTo(xs, test, index()) && pass.length + fail.length === index());
    invariant(forall(0, pass.length, (i) => test(pass[i]!) && exists(0, index(), (k) => xs[k]! === pass[i]!)));
    invariant(forall(0, fail.length, (i) => !test(fail[i]!) && exists(0, index(), (k) => xs[k]! === fail[i]!)));
    invariant(forall(0, index(), (k) => implies(test(xs[k]!), exists(0, pass.length, (i) => pass[i]! === xs[k]!))));
    invariant(forall(0, index(), (k) => implies(!test(xs[k]!), exists(0, fail.length, (i) => fail[i]! === xs[k]!))));
    if (test(x)) append(pass, x);
    else {
      append(fail, x);
      assert(fail[fail.length - 1]! === x && !test(fail[fail.length - 1]!));
      assert(forall(0, fail.length - 1, (i) => !test(fail[i]!) && exists(0, index(), (k) => xs[k]! === fail[i]!)));
    }
  }
  return { pass, fail };
};

/** What `f` makes of `start` and the items from position `from` on, beginning with the last. */
export const foldFrom = <T>(xs: readonly T[], f: (total: int, x: T) => int, start: int, from: int): int => {
  spec();
  decreases(from < xs.length ? xs.length - from : 0);
  return from >= xs.length ? start : f(foldFrom(xs, f, start, from + 1), xs[from]!);
};

/**
 * Like `reduce` for an integer, beginning with the last item.
 * @example reduceRight([1, 2, 10], (total, x) => x - total, 0)
 */
export const reduceRight = <T>(xs: readonly T[], f: (total: int, x: T) => int, start: int): int => {
  total();
  ensures((r: int) => r === foldFrom(xs, f, start, 0));
  let result = start;
  for (let i = xs.length - 1; i >= 0; i--) {
    invariant(-1 <= i && i < xs.length);
    invariant(result === foldFrom(xs, f, start, i + 1));
    decreases(i + 1);
    result = f(result, xs[i]!);
  }
  return result;
};
