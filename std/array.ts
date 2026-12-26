import { decreases, ensures, exists, forall, fresh, implies, index, type int, invariant, modifies, old, requires, spec, total } from "tsproof";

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
export const first = (xs: readonly int[]): int => {
  total();
  requires(xs.length > 0);
  ensures((r) => r === xs[0]!);
  return xs[0]!;
};

/**
 * Last item.
 * @example last([4, 7, 9])
 */
export const last = (xs: readonly int[]): int => {
  total();
  requires(xs.length > 0);
  ensures((r) => r === xs[xs.length - 1]!);
  return xs[xs.length - 1]!;
};

/**
 * Item at `i`, counting back from the end when `i` is negative.
 * @example nth([4, 7, 9], -2)
 */
export const nth = (xs: readonly int[], i: int): int => {
  total();
  requires(-xs.length <= i && i < xs.length);
  ensures((r) => r === (i >= 0 ? xs[i]! : xs[xs.length + i]!));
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
  ensures((r) => r === sumTo(xs, xs.length));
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
  ensures((r) => forall(0, xs.length, (i) => r <= xs[i]!));
  ensures((r) => exists(0, xs.length, (i) => r === xs[i]!));
  return xs[indexOfMin(xs)]!;
};

/**
 * Largest item.
 * @example max([4, -2, 9])
 */
export const max = (xs: readonly int[]): int => {
  total();
  requires(xs.length > 0);
  ensures((r) => forall(0, xs.length, (i) => r >= xs[i]!));
  ensures((r) => exists(0, xs.length, (i) => r === xs[i]!));
  return xs[indexOfMax(xs)]!;
};

/**
 * Position of the smallest item, the first one if several are equal.
 * @example indexOfMin([4, -2, 9, -2])
 */
export const indexOfMin = (xs: readonly int[]): int => {
  total();
  requires(xs.length > 0);
  ensures((r) => 0 <= r && r < xs.length);
  ensures((r) => forall(0, xs.length, (i) => xs[r]! <= xs[i]!));
  ensures((r) => forall(0, r, (i) => xs[r]! < xs[i]!));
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
  ensures((r) => 0 <= r && r < xs.length);
  ensures((r) => forall(0, xs.length, (i) => xs[r]! >= xs[i]!));
  ensures((r) => forall(0, r, (i) => xs[r]! > xs[i]!));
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
  ensures((r) => -1 <= r && r < xs.length);
  ensures((r) => implies(r >= 0, xs[r]! === target && forall(0, r, (i) => xs[i]! !== target)));
  ensures((r) => implies(r === -1, forall(0, xs.length, (i) => xs[i]! !== target)));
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
  ensures((r) => -1 <= r && r < xs.length);
  ensures((r) => implies(r >= 0, xs[r]! === target && forall(r + 1, xs.length, (i) => xs[i]! !== target)));
  ensures((r) => implies(r === -1, forall(0, xs.length, (i) => xs[i]! !== target)));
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
  ensures((r) => r === exists(0, xs.length, (i) => xs[i]! === target));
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
  ensures((r) => r === countTo(xs, target, xs.length));
  ensures((r) => 0 <= r && r <= xs.length);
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
  ensures((r) => r === (xs.length === ys.length && forall(0, xs.length, (i) => xs[i]! === ys[i]!)));
  return xs.length === ys.length && startsWith(xs, ys);
};

/**
 * Whether `xs` begins with all the items of `prefix`.
 * @example startsWith([1, 2, 3], [1, 2])
 */
export const startsWith = (xs: readonly int[], prefix: readonly int[]): boolean => {
  total();
  ensures((r) => r === (prefix.length <= xs.length && forall(0, prefix.length, (i) => xs[i]! === prefix[i]!)));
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
  ensures((r) => r === forall(0, xs.length, (j) => forall(0, j, (i) => xs[i]! !== xs[j]!)));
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
export const take = (xs: readonly int[], n: int): int[] => {
  total();
  fresh();
  requires(n >= 0);
  ensures((r) => r.length === Math.min(n, xs.length));
  ensures((r) => forall(0, r.length, (i) => r[i]! === xs[i]!));
  return xs.slice(0, n);
};

/**
 * A new array without the first `n` items.
 * @example drop([4, 7, 9], 2)
 */
export const drop = (xs: readonly int[], n: int): int[] => {
  total();
  fresh();
  requires(n >= 0);
  ensures((r) => r.length === Math.max(xs.length - n, 0));
  ensures((r) => forall(0, r.length, (i) => r[i]! === xs[n + i]!));
  return xs.slice(n);
};

/**
 * A new array with the items of `xs` and then those of `ys`.
 * @example concat([1, 2], [3])
 */
export const concat = (xs: readonly int[], ys: readonly int[]): int[] => {
  total();
  fresh();
  requires(xs.length + ys.length <= 4_294_967_295);
  ensures((r) => r.length === xs.length + ys.length);
  ensures((r) => forall(0, xs.length, (i) => r[i]! === xs[i]!));
  ensures((r) => forall(0, ys.length, (i) => r[xs.length + i]! === ys[i]!));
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
  ensures((r) => forall(0, r.length, (j) => forall(0, j, (i) => r[i]! !== r[j]!)));
  ensures((r) => forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k]! === r[i]!)));
  ensures((r) => forall(0, xs.length, (k) => exists(0, r.length, (i) => r[i]! === xs[k]!)));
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
export const fill = (xs: int[], value: int): void => {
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
export const swap = (xs: int[], i: int, j: int): void => {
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
