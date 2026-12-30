import { assert, decreases, ensures, exists, forall, fresh, implies, index, type int, invariant, modifies, old, requires, sameItems, spec, total } from "tsproof";

/** Sum of the first `n` items. */
export const sumTo = (xs: readonly int[], n: int): int => {
  spec();
  decreases(n);
  return n <= 0 ? 0 : sumTo(xs, n - 1) + xs[n - 1]!;
};

/** How many of the first `n` items equal `target`. */
export const countTo = (xs: readonly int[], target: int, n: int): int => {
  spec();
  decreases(n);
  return n <= 0 ? 0 : countTo(xs, target, n - 1) + (xs[n - 1]! === target ? 1 : 0);
};

/**
 * First item.
 * @example first([4, 7, 9])
 */
export const first = <T>(xs: readonly T[]): T => {
  total();
  requires(xs.length > 0);
  ensures((r: T) => r === xs[0]!);
  return xs[0]!;
};

/**
 * Last item.
 * @example last([4, 7, 9])
 */
export const last = <T>(xs: readonly T[]): T => {
  total();
  requires(xs.length > 0);
  ensures((r: T) => r === xs[xs.length - 1]!);
  return xs[xs.length - 1]!;
};

/**
 * Item at `i`, counting back from the end when `i` is negative.
 * @example nth([4, 7, 9], -2)
 */
export const nth = <T>(xs: readonly T[], i: int): T => {
  total();
  requires(-xs.length <= i && i < xs.length);
  ensures((r: T) => r === (i >= 0 ? xs[i]! : xs[xs.length + i]!));
  return i >= 0 ? xs[i]! : xs[xs.length + i]!;
};

/**
 * Adds up all items. The limits keep the total exact.
 * @example sum([3, 4, 5])
 */
export const sum = (xs: readonly int[]): int => {
  total();
  requires(xs.length <= 1_000_000);
  requires(forall(0, xs.length, (i) => -1_000_000_000 <= xs[i]! && xs[i]! <= 1_000_000_000));
  ensures((r: int) => r === sumTo(xs, xs.length));
  let acc = 0;
  for (const x of xs) {
    invariant(acc === sumTo(xs, index()));
    invariant(-1_000_000_000 * index() <= acc && acc <= 1_000_000_000 * index());
    acc += x;
  }
  return acc;
};

/**
 * Smallest item.
 * @example min([4, -2, 9])
 */
export const min = (xs: readonly int[]): int => {
  total();
  requires(xs.length > 0);
  ensures((r: int) => forall(0, xs.length, (i) => r <= xs[i]!));
  ensures((r: int) => exists(0, xs.length, (i) => r === xs[i]!));
  return xs[indexOfMin(xs)]!;
};

/**
 * Largest item.
 * @example max([4, -2, 9])
 */
export const max = (xs: readonly int[]): int => {
  total();
  requires(xs.length > 0);
  ensures((r: int) => forall(0, xs.length, (i) => r >= xs[i]!));
  ensures((r: int) => exists(0, xs.length, (i) => r === xs[i]!));
  return xs[indexOfMax(xs)]!;
};

/**
 * Position of the smallest item, the first one if several are equal.
 * @example indexOfMin([4, -2, 9, -2])
 */
export const indexOfMin = (xs: readonly int[]): int => {
  total();
  requires(xs.length > 0);
  ensures((r: int) => 0 <= r && r < xs.length);
  ensures((r: int) => forall(0, xs.length, (i) => xs[r]! <= xs[i]!));
  ensures((r: int) => forall(0, r, (i) => xs[r]! < xs[i]!));
  let best = 0;
  for (let i = 1; i < xs.length; i++) {
    invariant(0 <= best && best < i && i <= xs.length);
    invariant(forall(0, i, (k) => xs[best]! <= xs[k]!));
    invariant(forall(0, best, (k) => xs[best]! < xs[k]!));
    decreases(xs.length - i);
    if (xs[i]! < xs[best]!) best = i;
  }
  return best;
};

/**
 * Position of the largest item, the first one if several are equal.
 * @example indexOfMax([4, 9, 1, 9])
 */
export const indexOfMax = (xs: readonly int[]): int => {
  total();
  requires(xs.length > 0);
  ensures((r: int) => 0 <= r && r < xs.length);
  ensures((r: int) => forall(0, xs.length, (i) => xs[r]! >= xs[i]!));
  ensures((r: int) => forall(0, r, (i) => xs[r]! > xs[i]!));
  let best = 0;
  for (let i = 1; i < xs.length; i++) {
    invariant(0 <= best && best < i && i <= xs.length);
    invariant(forall(0, i, (k) => xs[best]! >= xs[k]!));
    invariant(forall(0, best, (k) => xs[best]! > xs[k]!));
    decreases(xs.length - i);
    if (xs[i]! > xs[best]!) best = i;
  }
  return best;
};

/**
 * Position of the first item equal to `target`, or -1.
 * @example indexOf([5, 8, 5], 5)
 */
export const indexOf = (xs: readonly int[], target: int): int => {
  total();
  ensures((r: int) => -1 <= r && r < xs.length);
  ensures((r: int) => implies(r >= 0, xs[r]! === target && forall(0, r, (i) => xs[i]! !== target)));
  ensures((r: int) => implies(r === -1, forall(0, xs.length, (i) => xs[i]! !== target)));
  for (let i = 0; i < xs.length; i++) {
    invariant(0 <= i && i <= xs.length);
    invariant(forall(0, i, (k) => xs[k]! !== target));
    decreases(xs.length - i);
    if (xs[i]! === target) return i;
  }
  return -1;
};

/**
 * Position of the last item equal to `target`, or -1.
 * @example lastIndexOf([5, 8, 5], 5)
 */
export const lastIndexOf = (xs: readonly int[], target: int): int => {
  total();
  ensures((r: int) => -1 <= r && r < xs.length);
  ensures((r: int) => implies(r >= 0, xs[r]! === target && forall(r + 1, xs.length, (i) => xs[i]! !== target)));
  ensures((r: int) => implies(r === -1, forall(0, xs.length, (i) => xs[i]! !== target)));
  for (let i = xs.length - 1; i >= 0; i--) {
    invariant(-1 <= i && i < xs.length);
    invariant(forall(i + 1, xs.length, (k) => xs[k]! !== target));
    decreases(i);
    if (xs[i]! === target) return i;
  }
  return -1;
};

/**
 * Whether any item equals `target`.
 * @example includes([5, 8], 8)
 */
export const includes = (xs: readonly int[], target: int): boolean => {
  total();
  ensures((r: boolean) => r === exists(0, xs.length, (i) => xs[i]! === target));
  for (const x of xs) {
    invariant(forall(0, index(), (i) => xs[i]! !== target));
    if (x === target) return true;
  }
  return false;
};

/**
 * How many items equal `target`.
 * @example count([5, 8, 5], 5)
 */
export const count = (xs: readonly int[], target: int): int => {
  total();
  ensures((r: int) => r === countTo(xs, target, xs.length));
  ensures((r: int) => 0 <= r && r <= xs.length);
  let n = 0;
  for (const x of xs) {
    invariant(n === countTo(xs, target, index()));
    invariant(0 <= n && n <= index());
    if (x === target) n++;
  }
  return n;
};

/**
 * Whether both arrays hold the same items in the same order.
 * @example equals([1, 2], [1, 2])
 */
export const equals = (xs: readonly int[], ys: readonly int[]): boolean => {
  total();
  ensures((r: boolean) => r === (xs.length === ys.length && forall(0, xs.length, (i) => xs[i]! === ys[i]!)));
  return xs.length === ys.length && startsWith(xs, ys);
};

/**
 * Whether `xs` begins with all the items of `prefix`.
 * @example startsWith([1, 2, 3], [1, 2])
 */
export const startsWith = (xs: readonly int[], prefix: readonly int[]): boolean => {
  total();
  ensures((r: boolean) => r === (prefix.length <= xs.length && forall(0, prefix.length, (i) => xs[i]! === prefix[i]!)));
  if (prefix.length > xs.length) return false;
  for (let i = 0; i < prefix.length; i++) {
    invariant(0 <= i && i <= prefix.length);
    invariant(forall(0, i, (k) => xs[k]! === prefix[k]!));
    decreases(prefix.length - i);
    if (xs[i]! !== prefix[i]!) return false;
  }
  return true;
};

/**
 * Whether no two items are equal. Compares every pair, so it suits short arrays.
 * @example isUnique([1, 2, 1])
 */
export const isUnique = (xs: readonly int[]): boolean => {
  total();
  ensures((r: boolean) => r === forall(0, xs.length, (j) => forall(0, j, (i) => xs[i]! !== xs[j]!)));
  for (let j = 0; j < xs.length; j++) {
    invariant(0 <= j && j <= xs.length);
    invariant(forall(0, j, (b) => forall(0, b, (a) => xs[a]! !== xs[b]!)));
    decreases(xs.length - j);
    for (let i = 0; i < j; i++) {
      invariant(0 <= i && i <= j);
      invariant(forall(0, i, (a) => xs[a]! !== xs[j]!));
      decreases(j - i);
      if (xs[i]! === xs[j]!) return false;
    }
  }
  return true;
};

/**
 * A new array with the first `n` items, or all of them if there are fewer.
 * @example take([4, 7, 9], 2)
 */
export const take = <T>(xs: readonly T[], n: int): T[] => {
  total();
  fresh();
  requires(n >= 0);
  ensures((r: T[]) => r.length === Math.min(n, xs.length));
  ensures((r: T[]) => forall(0, r.length, (i) => r[i]! === xs[i]!));
  return xs.slice(0, n);
};

/**
 * A new array without the first `n` items.
 * @example drop([4, 7, 9], 2)
 */
export const drop = <T>(xs: readonly T[], n: int): T[] => {
  total();
  fresh();
  requires(n >= 0);
  ensures((r: T[]) => r.length === Math.max(xs.length - n, 0));
  ensures((r: T[]) => forall(0, r.length, (i) => r[i]! === xs[n + i]!));
  return xs.slice(n);
};

/**
 * A new array with the items of `xs` and then those of `ys`.
 * @example concat([1, 2], [3])
 */
export const concat = <T>(xs: readonly T[], ys: readonly T[]): T[] => {
  total();
  fresh();
  requires(xs.length + ys.length <= 4_294_967_295);
  ensures((r: T[]) => r.length === xs.length + ys.length);
  ensures((r: T[]) => forall(0, xs.length, (i) => r[i]! === xs[i]!));
  ensures((r: T[]) => forall(0, ys.length, (i) => r[xs.length + i]! === ys[i]!));
  const out = xs.slice();
  for (const y of ys) {
    invariant(out.length === xs.length + index());
    invariant(forall(0, xs.length, (i) => out[i]! === xs[i]!));
    invariant(forall(0, index(), (i) => out[xs.length + i]! === ys[i]!));
    out.push(y);
  }
  return out;
};

/**
 * A new array with each value once, in the order they first appear. Compares every pair, so it suits short arrays.
 * @example unique([5, 8, 5, 2])
 */
export const unique = (xs: readonly int[]): int[] => {
  total();
  fresh();
  ensures((r: int[]) => r.length <= xs.length);
  ensures((r: int[]) => forall(0, r.length, (j) => forall(0, j, (i) => r[i]! !== r[j]!)));
  ensures((r: int[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r: int[]) => forall(0, xs.length, (k) => exists(0, r.length, (i) => r[i]! === xs[k]!)));
  const out: int[] = [];
  for (const x of xs) {
    invariant(out.length <= index());
    invariant(forall(0, out.length, (j) => forall(0, j, (i) => out[i]! !== out[j]!)));
    invariant(forall(0, out.length, (i) => exists(0, index(), (k) => xs[k]! === out[i]!)));
    invariant(forall(0, index(), (k) => exists(0, out.length, (i) => out[i]! === xs[k]!)));
    if (!includes(out, x)) out.push(x);
  }
  return out;
};

/**
 * Sets every item to `value`, changing the array itself.
 * @example const xs = [4, 7, 9]; fill(xs, 0); xs
 */
export const fill = <T>(xs: T[], value: T): void => {
  total();
  modifies(xs);
  ensures(() => xs.length === old(xs).length);
  ensures(() => forall(0, xs.length, (i) => xs[i]! === value));
  for (let i = 0; i < xs.length; i++) {
    invariant(0 <= i && i <= xs.length && xs.length === old(xs).length);
    invariant(forall(0, i, (k) => xs[k]! === value));
    decreases(xs.length - i);
    xs[i] = value;
  }
};

/**
 * Exchanges the items at `i` and `j`, changing the array itself.
 * @example const xs = [4, 7, 9]; swap(xs, 0, 2); xs
 */
export const swap = <T>(xs: T[], i: int, j: int): void => {
  total();
  modifies(xs);
  requires(0 <= i && i < xs.length && 0 <= j && j < xs.length);
  ensures(() => xs.length === old(xs).length);
  ensures(() => xs[i]! === old(xs)[j]! && xs[j]! === old(xs)[i]!);
  ensures(() => forall(0, xs.length, (k) => k === i || k === j || xs[k]! === old(xs)[k]!));
  const held = xs[i]!;
  xs[i] = xs[j]!;
  xs[j] = held;
};

/**
 * A new array with everything but the first item. Empty if there is nothing left.
 * @example tail([4, 7, 9])
 */
export const tail = <T>(xs: readonly T[]): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length === Math.max(xs.length - 1, 0));
  ensures((r: T[]) => forall(0, r.length, (i) => r[i]! === xs[i + 1]!));
  return xs.slice(1);
};

/**
 * A new array with everything but the last item. Empty if there is nothing left.
 * @example initial([4, 7, 9])
 */
export const initial = <T>(xs: readonly T[]): T[] => {
  total();
  fresh();
  ensures((r: T[]) => r.length === Math.max(xs.length - 1, 0));
  ensures((r: T[]) => forall(0, r.length, (i) => r[i]! === xs[i]!));
  return dropRight(xs, 1);
};

/**
 * A new array with the last `n` items, or all of them if there are fewer.
 * @example takeRight([4, 7, 9], 2)
 */
export const takeRight = <T>(xs: readonly T[], n: int): T[] => {
  total();
  fresh();
  requires(n >= 0);
  ensures((r: T[]) => r.length === Math.min(n, xs.length));
  ensures((r: T[]) => forall(0, r.length, (i) => r[i]! === xs[xs.length - r.length + i]!));
  return xs.slice(Math.max(xs.length - n, 0));
};

/**
 * A new array without the last `n` items.
 * @example dropRight([4, 7, 9], 2)
 */
export const dropRight = <T>(xs: readonly T[], n: int): T[] => {
  total();
  fresh();
  requires(n >= 0);
  ensures((r: T[]) => r.length === Math.max(xs.length - n, 0));
  ensures((r: T[]) => forall(0, r.length, (i) => r[i]! === xs[i]!));
  return xs.slice(0, Math.max(xs.length - n, 0));
};

/**
 * A new array without the items equal to `value`.
 * @example without([5, 8, 5, 2], 5)
 */
export const without = (xs: readonly int[], value: int): int[] => {
  total();
  fresh();
  ensures((r: int[]) => r.length === xs.length - countTo(xs, value, xs.length));
  ensures((r: int[]) => forall(0, r.length, (i) => r[i]! !== value && exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r: int[]) => forall(0, xs.length, (k) => xs[k]! === value || exists(0, r.length, (i) => r[i]! === xs[k]!)));
  const out: int[] = [];
  for (const x of xs) {
    invariant(out.length === index() - countTo(xs, value, index()) && out.length <= index());
    invariant(forall(0, out.length, (i) => out[i]! !== value));
    invariant(forall(0, out.length, (i) => exists(0, index(), (k) => xs[k]! === out[i]!)));
    invariant(forall(0, index(), (k) => implies(xs[k]! !== value, exists(0, out.length, (i) => out[i]! === xs[k]!))));
    if (x === value) continue;
    out.push(x);
    assert(out[out.length - 1]! === x);
    assert(exists(0, out.length, (i) => out[i]! === x));
    assert(forall(0, index(), (k) => implies(xs[k]! !== value, exists(0, out.length, (i) => out[i]! === xs[k]!))));
  }
  return out;
};

/**
 * A new array without the zeros.
 * @example compact([0, 4, 0, 7])
 */
export const compact = (xs: readonly int[]): int[] => {
  total();
  fresh();
  ensures((r: int[]) => r.length === xs.length - countTo(xs, 0, xs.length));
  ensures((r: int[]) => forall(0, r.length, (i) => r[i]! !== 0 && exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r: int[]) => forall(0, xs.length, (k) => xs[k]! === 0 || exists(0, r.length, (i) => r[i]! === xs[k]!)));
  return without(xs, 0);
};

/**
 * A new array with the items of `xs` that are not in `ys`.
 * @example difference([1, 2, 3, 2], [2])
 */
export const difference = (xs: readonly int[], ys: readonly int[]): int[] => {
  total();
  fresh();
  ensures((r: int[]) => r.length <= xs.length);
  ensures((r: int[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r: int[]) => forall(0, r.length, (i) => forall(0, ys.length, (k) => ys[k]! !== r[i]!)));
  ensures((r: int[]) => forall(0, xs.length, (k) => exists(0, ys.length, (j) => ys[j]! === xs[k]!) || exists(0, r.length, (i) => r[i]! === xs[k]!)));
  const out: int[] = [];
  for (const x of xs) {
    invariant(out.length <= index());
    invariant(forall(0, out.length, (i) => exists(0, index(), (k) => xs[k]! === out[i]!)));
    invariant(forall(0, out.length, (i) => forall(0, ys.length, (k) => ys[k]! !== out[i]!)));
    invariant(forall(0, index(), (k) => exists(0, ys.length, (j) => ys[j]! === xs[k]!) || exists(0, out.length, (i) => out[i]! === xs[k]!)));
    if (!includes(ys, x)) out.push(x);
  }
  return out;
};

/**
 * A new array with each value that is in both `xs` and `ys`, once.
 * @example intersection([2, 1, 2], [2, 3])
 */
export const intersection = (xs: readonly int[], ys: readonly int[]): int[] => {
  total();
  fresh();
  ensures((r: int[]) => forall(0, r.length, (j) => forall(0, j, (i) => r[i]! !== r[j]!)));
  ensures((r: int[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r: int[]) => forall(0, r.length, (i) => exists(0, ys.length, (k) => ys[k]! === r[i]!)));
  ensures((r: int[]) => forall(0, xs.length, (k) => forall(0, ys.length, (j) => implies(xs[k]! === ys[j]!, exists(0, r.length, (i) => r[i]! === xs[k]!)))));
  const out: int[] = [];
  for (const x of xs) {
    invariant(out.length <= index());
    invariant(forall(0, out.length, (j) => forall(0, j, (i) => out[i]! !== out[j]!)));
    invariant(forall(0, out.length, (i) => exists(0, index(), (k) => xs[k]! === out[i]!)));
    invariant(forall(0, out.length, (i) => exists(0, ys.length, (k) => ys[k]! === out[i]!)));
    invariant(forall(0, index(), (k) => forall(0, ys.length, (j) => implies(xs[k]! === ys[j]!, exists(0, out.length, (i) => out[i]! === xs[k]!)))));
    if (includes(ys, x) && !includes(out, x)) out.push(x);
  }
  return out;
};

/**
 * A new array with each value that is in `xs`, in `ys` or in both, once.
 * @example union([2, 1], [2, 3])
 */
export const union = (xs: readonly int[], ys: readonly int[]): int[] => {
  total();
  fresh();
  requires(xs.length + ys.length <= 4_294_967_295);
  ensures((r: int[]) => forall(0, r.length, (j) => forall(0, j, (i) => r[i]! !== r[j]!)));
  ensures((r: int[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!) || exists(0, ys.length, (k) => ys[k]! === r[i]!)));
  ensures((r: int[]) => forall(0, xs.length, (k) => exists(0, r.length, (i) => r[i]! === xs[k]!)));
  ensures((r: int[]) => forall(0, ys.length, (k) => exists(0, r.length, (i) => r[i]! === ys[k]!)));
  const all = concat(xs, ys);
  assert(forall(0, xs.length, (k) => all[k]! === xs[k]!));
  assert(forall(0, ys.length, (k) => all[xs.length + k]! === ys[k]!));
  const out = unique(all);
  assert(forall(0, all.length, (k) => exists(0, out.length, (i) => out[i]! === all[k]!)));
  return out;
};

/**
 * A new array with each value that is in only one of `xs` and `ys`, once.
 * @example xor([2, 1], [2, 3])
 */
export const xor = (xs: readonly int[], ys: readonly int[]): int[] => {
  total();
  fresh();
  requires(xs.length + ys.length <= 4_294_967_295);
  ensures((r: int[]) => forall(0, r.length, (j) => forall(0, j, (i) => r[i]! !== r[j]!)));
  ensures((r: int[]) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!) !== exists(0, ys.length, (k) => ys[k]! === r[i]!)));
  ensures((r: int[]) => forall(0, xs.length, (k) => exists(0, ys.length, (j) => ys[j]! === xs[k]!) || exists(0, r.length, (i) => r[i]! === xs[k]!)));
  ensures((r: int[]) => forall(0, ys.length, (k) => exists(0, xs.length, (j) => xs[j]! === ys[k]!) || exists(0, r.length, (i) => r[i]! === ys[k]!)));
  return union(difference(xs, ys), difference(ys, xs));
};

/**
 * Integers from `start` up to but not including `end`.
 * @example range(2, 6)
 */
export const range = (start: int, end: int): int[] => {
  total();
  fresh();
  requires(end - start <= 4_294_967_295);
  ensures((r: int[]) => r.length === Math.max(end - start, 0));
  ensures((r: int[]) => forall(0, r.length, (i) => r[i]! === start + i));
  const out: int[] = [];
  for (let x = start; x < end; x++) {
    invariant(x >= start && (x <= end || x === start));
    invariant(out.length === x - start);
    invariant(forall(0, out.length, (i) => out[i]! === start + i));
    decreases(end - x);
    out.push(x);
  }
  return out;
};

/**
 * Puts the items in the opposite order, changing the array itself.
 * @example const xs = [4, 7, 9]; reverse(xs); xs
 */
export const reverse = <T>(xs: T[]): void => {
  total();
  modifies(xs);
  ensures(() => xs.length === old(xs).length);
  ensures(() => forall(0, xs.length, (i) => xs[i]! === old(xs)[xs.length - 1 - i]!));
  let lo = 0;
  let hi = xs.length - 1;
  while (lo < hi) {
    invariant(xs.length === old(xs).length && 0 <= lo && lo + hi === xs.length - 1 && lo <= hi + 1);
    invariant(forall(0, xs.length, (i) => xs[i]! === (lo <= i && i <= hi ? old(xs)[i]! : old(xs)[xs.length - 1 - i]!)));
    decreases(hi - lo + 1);
    const held = xs[lo]!;
    xs[lo] = xs[hi]!;
    xs[hi] = held;
    lo++;
    hi--;
  }
};

/**
 * Integers from `end - 1` down to `start`.
 * @example rangeRight(2, 6)
 */
export const rangeRight = (start: int, end: int): int[] => {
  total();
  fresh();
  requires(end - start <= 4_294_967_295);
  ensures((r: int[]) => r.length === Math.max(end - start, 0));
  ensures((r: int[]) => forall(0, r.length, (i) => r[i]! === end - 1 - i));
  const out = range(start, end);
  reverse(out);
  return out;
};

/**
 * A new array with the items at the given positions, in that order.
 * @example at([4, 7, 9], [2, 0])
 */
export const at = <T>(xs: readonly T[], positions: readonly int[]): T[] => {
  total();
  fresh();
  requires(forall(0, positions.length, (i) => 0 <= positions[i]! && positions[i]! < xs.length));
  ensures((r: T[]) => r.length === positions.length);
  ensures((r: T[]) => forall(0, r.length, (i) => r[i]! === xs[positions[i]!]!));
  return positions.map((p) => xs[p]!);
};

/**
 * Replaces everything in `xs` with the items of `next`, changing the array itself.
 * @example const xs = [4, 7, 9]; replaceAll(xs, [1, 2]); xs
 */
export const replaceAll = <T>(xs: T[], next: readonly T[]): void => {
  total();
  modifies(xs);
  ensures(() => xs.length === next.length);
  ensures(() => forall(0, xs.length, (i) => xs[i]! === next[i]!));
  while (xs.length > next.length) {
    decreases(xs.length);
    xs.pop();
  }
  for (let i = 0; i < xs.length; i++) {
    invariant(0 <= i && i <= xs.length && xs.length <= next.length);
    invariant(forall(0, i, (k) => xs[k]! === next[k]!));
    decreases(xs.length - i);
    xs[i] = next[i]!;
  }
  while (xs.length < next.length) {
    invariant(xs.length <= next.length);
    invariant(forall(0, xs.length, (k) => xs[k]! === next[k]!));
    decreases(next.length - xs.length);
    xs.push(next[xs.length]!);
  }
};

/**
 * Removes the items equal to `value`, changing the array itself.
 * @example const xs = [5, 8, 5, 2]; pull(xs, 5); xs
 */
export const pull = (xs: int[], value: int): void => {
  total();
  modifies(xs);
  ensures(() => xs.length === old(xs).length - countTo(old(xs), value, old(xs).length));
  ensures(() => forall(0, xs.length, (i) => xs[i]! !== value && exists(0, old(xs).length, (k) => old(xs)[k]! === xs[i]!)));
  ensures(() => forall(0, old(xs).length, (k) => old(xs)[k]! === value || exists(0, xs.length, (i) => xs[i]! === old(xs)[k]!)));
  replaceAll(xs, without(xs, value));
};

/**
 * Removes the items that are in `values`, changing the array itself.
 * @example const xs = [5, 8, 5, 2]; pullAll(xs, [5, 2]); xs
 */
export const pullAll = (xs: int[], values: readonly int[]): void => {
  total();
  modifies(xs);
  ensures(() => xs.length <= old(xs).length);
  ensures(() => forall(0, xs.length, (i) => exists(0, old(xs).length, (k) => old(xs)[k]! === xs[i]!)));
  ensures(() => forall(0, xs.length, (i) => forall(0, values.length, (k) => values[k]! !== xs[i]!)));
  ensures(() => forall(0, old(xs).length, (k) => exists(0, values.length, (j) => values[j]! === old(xs)[k]!) || exists(0, xs.length, (i) => xs[i]! === old(xs)[k]!)));
  replaceAll(xs, difference(xs, values));
};

/**
 * Removes the item at `position` and returns it, changing the array itself.
 * @example removeAt([4, 7, 9], 1)
 */
export const removeAt = <T>(xs: T[], position: int): T => {
  total();
  modifies(xs);
  requires(0 <= position && position < xs.length);
  ensures((r: T) => r === old(xs)[position]!);
  ensures(() => xs.length === old(xs).length - 1);
  ensures(() => forall(0, position, (i) => xs[i]! === old(xs)[i]!));
  ensures(() => forall(position, xs.length, (i) => xs[i]! === old(xs)[i + 1]!));
  const removed = xs[position]!;
  for (let i = position; i < xs.length - 1; i++) {
    invariant(position <= i && i < xs.length && xs.length === old(xs).length);
    invariant(forall(0, position, (k) => xs[k]! === old(xs)[k]!));
    invariant(forall(position, i, (k) => xs[k]! === old(xs)[k + 1]!));
    invariant(forall(i, xs.length, (k) => xs[k]! === old(xs)[k]!));
    decreases(xs.length - i);
    xs[i] = xs[i + 1]!;
  }
  xs.pop();
  return removed;
};

/**
 * One item of `xs`, picked at random.
 * @example sample(["only"])
 */
export const sample = <T>(xs: readonly T[]): T => {
  total();
  requires(xs.length > 0);
  ensures((r: T) => exists(0, xs.length, (i) => r === xs[i]!));
  return xs[Math.floor(Math.random() * xs.length)]!;
};

/**
 * A new array with the items of `xs` in random order.
 * @example shuffle([7, 7, 7])
 */
export const shuffle = <T>(xs: readonly T[]): T[] => {
  total();
  fresh();
  ensures((r: T[]) => sameItems(r, xs));
  const out = xs.slice();
  for (let i = out.length - 1; i > 0; i--) {
    invariant(i < out.length && sameItems(out, xs));
    decreases(i);
    const j = Math.floor(Math.random() * (i + 1)), x = out[i]!;
    out[i] = out[j]!;
    out[j] = x;
  }
  return out;
};

/**
 * `n` items of `xs` picked at random, no position twice, or all of them if there are fewer.
 * @example sampleSize([7, 7, 7], 2)
 */
export const sampleSize = <T>(xs: readonly T[], n: int): T[] => {
  total();
  fresh();
  requires(n >= 0);
  ensures((r: T[]) => r.length === (n < xs.length ? n : xs.length));
  ensures((r: T[]) => forall(0, r.length, (i) => exists(0, xs.length, (j) => r[i]! === xs[j]!)));
  const mixed = shuffle(xs);
  return mixed.slice(0, n);
};
