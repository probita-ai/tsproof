import { assert, decreases, ensures, forall, fresh, index, type int, invariant, requires, spec, total } from "tsproof";

/** How many items the first `n` arrays hold together. */
export const sizeTo = (xss: readonly (readonly int[])[], n: int): int => {
  spec();
  decreases(n);
  return n <= 0 ? 0 : sizeTo(xss, n - 1) + xss[n - 1]!.length;
};

/**
 * Splits an array into parts of `size` items. The last part has what is left.
 * @example chunk([1, 2, 3, 4, 5], 2)
 */
export const chunk = (xs: readonly int[], size: int): int[][] => {
  total();
  fresh();
  requires(size > 0);
  ensures((r) => xs.length <= r.length * size && (r.length === 0 || (r.length - 1) * size < xs.length));
  ensures((r) => forall(0, r.length, (i) => r[i]!.length === Math.min(size, xs.length - i * size)));
  ensures((r) => forall(0, r.length, (i) => forall(0, r[i]!.length, (j) => r[i]![j]! === xs[i * size + j]!)));
  const out: int[][] = [];
  let at = 0;
  while (at < xs.length) {
    invariant(0 <= at && at <= xs.length && out.length <= at);
    invariant(at === xs.length || at === out.length * size);
    invariant(at <= out.length * size && (out.length === 0 || (out.length - 1) * size < at));
    invariant(forall(0, out.length, (i) => out[i]!.length === Math.min(size, xs.length - i * size)));
    invariant(forall(0, out.length, (i) => forall(0, out[i]!.length, (j) => out[i]![j]! === xs[i * size + j]!)));
    decreases(xs.length - at);
    const end = size < xs.length - at ? at + size : xs.length;
    out.push(xs.slice(at, end));
    at = end;
  }
  return out;
};

/**
 * Pairs up items at the same position. Stops at the end of the shorter array.
 * @example zip([1, 2, 3], [4, 5])
 */
export const zip = (xs: readonly int[], ys: readonly int[]): int[][] => {
  total();
  fresh();
  ensures((r) => r.length === Math.min(xs.length, ys.length));
  ensures((r) => forall(0, r.length, (i) => r[i]!.length === 2 && r[i]![0]! === xs[i]! && r[i]![1]! === ys[i]!));
  const out: int[][] = [];
  for (let i = 0; i < xs.length && i < ys.length; i++) {
    invariant(0 <= i && i <= xs.length && i <= ys.length && out.length === i);
    invariant(forall(0, i, (k) => out[k]!.length === 2 && out[k]![0]! === xs[k]! && out[k]![1]! === ys[k]!));
    decreases(xs.length - i);
    out.push([xs[i]!, ys[i]!]);
  }
  return out;
};

/**
 * Like `zip`, but gives what `join` makes of each pair.
 * @example zipWith([1, 2, 3], [4, 5, 0], (x, y) => Math.max(x, y))
 */
export const zipWith = (xs: readonly int[], ys: readonly int[], join: (x: int, y: int) => int): int[] => {
  total();
  fresh();
  ensures((r) => r.length === Math.min(xs.length, ys.length));
  ensures((r) => forall(0, r.length, (i) => r[i]! === join(xs[i]!, ys[i]!)));
  const out: int[] = [];
  for (let i = 0; i < xs.length && i < ys.length; i++) {
    invariant(0 <= i && i <= xs.length && i <= ys.length && out.length === i);
    invariant(forall(0, i, (k) => out[k]! === join(xs[k]!, ys[k]!)));
    decreases(xs.length - i);
    out.push(join(xs[i]!, ys[i]!));
  }
  return out;
};

/**
 * One column of a table: the item at `position` in each row.
 * @example column([[1, 4], [2, 5]], 1)
 */
export const column = (rows: readonly (readonly int[])[], position: int): int[] => {
  total();
  fresh();
  requires(position >= 0 && forall(0, rows.length, (i) => position < rows[i]!.length));
  ensures((r) => r.length === rows.length);
  ensures((r) => forall(0, r.length, (i) => r[i]! === rows[i]![position]!));
  return rows.map((row) => row[position]!);
};

/**
 * Turns rows of `width` items into `width` columns. Undoes `zip` when `width` is 2.
 * @example unzip([[1, 4], [2, 5], [3, 6]], 2)
 */
export const unzip = (rows: readonly (readonly int[])[], width: int): int[][] => {
  total();
  fresh();
  requires(0 <= width && width <= 4_294_967_295 && forall(0, rows.length, (i) => rows[i]!.length === width));
  ensures((r) => r.length === width);
  ensures((r) => forall(0, r.length, (j) => r[j]!.length === rows.length && forall(0, rows.length, (i) => r[j]![i]! === rows[i]![j]!)));
  const out: int[][] = [];
  for (let j = 0; j < width; j++) {
    invariant(0 <= j && j <= width && out.length === j);
    invariant(forall(0, j, (k) => out[k]!.length === rows.length && forall(0, rows.length, (i) => out[k]![i]! === rows[i]![k]!)));
    decreases(width - j);
    out.push(column(rows, j));
  }
  return out;
};

/**
 * Joins arrays into one, in order.
 * @example flatten([[1, 2], [], [3]])
 */
export const flatten = (xss: readonly (readonly int[])[]): int[] => {
  total();
  fresh();
  requires(forall(0, xss.length + 1, (n) => sizeTo(xss, n) <= 4_294_967_295));
  ensures((r) => r.length === sizeTo(xss, xss.length));
  ensures((r) => forall(0, xss.length, (i) => forall(0, xss[i]!.length, (j) => r[sizeTo(xss, i) + j]! === xss[i]![j]!)));
  const out: int[] = [];
  for (let n = 0; n < xss.length; n++) {
    invariant(0 <= n && n <= xss.length && out.length === sizeTo(xss, n));
    invariant(forall(0, n, (i) => 0 <= sizeTo(xss, i) && sizeTo(xss, i) + xss[i]!.length <= out.length));
    invariant(forall(0, n, (i) => forall(0, xss[i]!.length, (j) => out[sizeTo(xss, i) + j]! === xss[i]![j]!)));
    decreases(xss.length - n);
    const row = xss[n]!;
    const start = out.length;
    assert(sizeTo(xss, n + 1) === start + row.length);
    for (const x of row) {
      invariant(out.length === start + index());
      invariant(forall(0, n, (i) => forall(0, xss[i]!.length, (j) => out[sizeTo(xss, i) + j]! === xss[i]![j]!)));
      invariant(forall(0, index(), (j) => out[start + j]! === row[j]!));
      out.push(x);
    }
  }
  return out;
};
