import { decreases, ensures, exists, forall, type int, implies, invariant, requires, total } from "tsproof";

/** Index of `target` in a sorted array, or -1. */
export const binarySearch = (xs: readonly int[], target: int): int => {
  total();
  requires(forall(0, xs.length, (i) => forall(i, xs.length, (j) => xs[i]! <= xs[j]!)));
  ensures((r: int) => -1 <= r && r < xs.length);
  ensures((r: int) => implies(r >= 0, xs[r]! === target));
  ensures((r: int) => implies(r === -1, forall(0, xs.length, (i) => xs[i]! !== target)));
  let lo = 0;
  let hi = xs.length;
  while (lo < hi) {
    invariant(0 <= lo && lo <= hi && hi <= xs.length);
    invariant(forall(0, lo, (i) => xs[i]! < target));
    invariant(forall(hi, xs.length, (i) => xs[i]! > target));
    decreases(hi - lo);
    const mid = Math.floor((lo + hi) / 2);
    const x = xs[mid]!;
    if (x === target) return mid;
    if (x < target) lo = mid + 1;
    else hi = mid;
  }
  return -1;
};

export const largest = (xs: readonly int[]): int => {
  total();
  requires(xs.length > 0);
  ensures((r: int) => forall(0, xs.length, (i) => xs[i]! <= r));
  ensures((r: int) => exists(0, xs.length, (i) => xs[i]! === r));
  let best = xs[0]!;
  for (let i = 1; i < xs.length; i++) {
    invariant(1 <= i && i <= xs.length);
    invariant(forall(0, i, (k) => xs[k]! <= best));
    invariant(exists(0, i, (k) => xs[k]! === best));
    decreases(xs.length - i);
    if (xs[i]! > best) best = xs[i]!;
  }
  return best;
};
