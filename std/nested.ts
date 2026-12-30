import { assert, decreases, ensures, forall, fresh, index, type int, invariant, requires, spec, total } from "tsproof";

/** How many items the first `n` arrays hold together. */
export const sizeTo = <T>(xss: readonly (readonly T[])[], n: int): int => {
  spec();
  decreases(n);
  return n <= 0 ? 0 : sizeTo(xss, n - 1) + xss[n - 1]!.length;
};

/**
 * Splits an array into parts of `size` items. The last part has what is left.
 * @example chunk([1, 2, 3, 4, 5], 2)
 */
export const chunk = <T>(xs: readonly T[], size: int): T[][] => {
  total();
  fresh();
  requires(size > 0);
  ensures((r: T[][]) => xs.length <= r.length * size && (r.length === 0 || (r.length - 1) * size < xs.length));
  ensures((r: T[][]) => forall(0, r.length, (i) => r[i]!.length === Math.min(size, xs.length - i * size)));
  ensures((r: T[][]) => forall(0, r.length, (i) => forall(0, r[i]!.length, (j) => r[i]![j]! === xs[i * size + j]!)));
  const out: T[][] = [];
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
export const zip = <T>(xs: readonly T[], ys: readonly T[]): T[][] => {
  total();
  fresh();
  ensures((r: T[][]) => r.length === Math.min(xs.length, ys.length));
  ensures((r: T[][]) => forall(0, r.length, (i) => r[i]!.length === 2 && r[i]![0]! === xs[i]! && r[i]![1]! === ys[i]!));
  const out: T[][] = [];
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
export const zipWith = <A, B, C>(xs: readonly A[], ys: readonly B[], join: (x: A, y: B) => C): C[] => {
  total();
  fresh();
  ensures((r: C[]) => r.length === Math.min(xs.length, ys.length));
  ensures((r: C[]) => forall(0, r.length, (i) => r[i]! === join(xs[i]!, ys[i]!)));
  const out: C[] = [];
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
export const column = <T>(rows: readonly (readonly T[])[], position: int): T[] => {
  total();
  fresh();
  requires(position >= 0 && forall(0, rows.length, (i) => position < rows[i]!.length));
  ensures((r: T[]) => r.length === rows.length);
  ensures((r: T[]) => forall(0, r.length, (i) => r[i]! === rows[i]![position]!));
  return rows.map((row) => row[position]!);
};

/**
 * Turns rows of `width` items into `width` columns. Undoes `zip` when `width` is 2.
 * @example unzip([[1, 4], [2, 5], [3, 6]], 2)
 */
export const unzip = <T>(rows: readonly (readonly T[])[], width: int): T[][] => {
  total();
  fresh();
  requires(0 <= width && width <= 4_294_967_295 && forall(0, rows.length, (i) => rows[i]!.length === width));
  ensures((r: T[][]) => r.length === width);
  ensures((r: T[][]) => forall(0, r.length, (j) => r[j]!.length === rows.length && forall(0, rows.length, (i) => r[j]![i]! === rows[i]![j]!)));
  const out: T[][] = [];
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
export const flatten = <T>(xss: readonly (readonly T[])[]): T[] => {
  total();
  fresh();
  requires(forall(0, xss.length + 1, (n) => sizeTo(xss, n) <= 4_294_967_295));
  ensures((r: T[]) => r.length === sizeTo(xss, xss.length));
  ensures((r: T[]) => forall(0, xss.length, (i) => forall(0, xss[i]!.length, (j) => r[sizeTo(xss, i) + j]! === xss[i]![j]!)));
  const out: T[] = [];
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

/** How many items `make` gives for the first `n` items together. */
export const sizeByTo = <T, U>(xs: readonly T[], make: (x: T) => U[], n: int): int => {
  spec();
  decreases(n);
  return n <= 0 ? 0 : sizeByTo(xs, make, n - 1) + make(xs[n - 1]!).length;
};

/**
 * Joins the arrays that `make` gives for each item, in order.
 * @example flatMap([1, 2, 3], (x) => [x, Math.max(x, 2)])
 */
export const flatMap = <T, U>(xs: readonly T[], make: (x: T) => U[]): U[] => {
  total();
  fresh();
  requires(forall(0, xs.length + 1, (n) => sizeByTo(xs, make, n) <= 4_294_967_295));
  ensures((r: U[]) => r.length === sizeByTo(xs, make, xs.length));
  ensures((r: U[]) => forall(0, xs.length, (i) => forall(0, make(xs[i]!).length, (j) => r[sizeByTo(xs, make, i) + j]! === make(xs[i]!)[j]!)));
  const out: U[] = [];
  for (let n = 0; n < xs.length; n++) {
    invariant(0 <= n && n <= xs.length && out.length === sizeByTo(xs, make, n));
    invariant(forall(0, n, (i) => 0 <= sizeByTo(xs, make, i) && sizeByTo(xs, make, i) + make(xs[i]!).length <= out.length));
    invariant(forall(0, n, (i) => forall(0, make(xs[i]!).length, (j) => out[sizeByTo(xs, make, i) + j]! === make(xs[i]!)[j]!)));
    decreases(xs.length - n);
    const row = make(xs[n]!);
    const start = out.length;
    assert(sizeByTo(xs, make, n + 1) === start + row.length);
    for (const x of row) {
      invariant(out.length === start + index());
      invariant(forall(0, n, (i) => forall(0, make(xs[i]!).length, (j) => out[sizeByTo(xs, make, i) + j]! === make(xs[i]!)[j]!)));
      invariant(forall(0, index(), (j) => out[start + j]! === row[j]!));
      out.push(x);
    }
  }
  return out;
};
