import { decreases, ensures, index, type int, invariant, requires, spec, total } from "tsproof";

/** Sum of the first `n` items, added from left to right and rounded after each step as `+` does. */
export const addTo = (xs: readonly number[], n: int): number => {
  spec();
  decreases(n);
  return n <= 0 ? 0 : addTo(xs, n - 1) + xs[n - 1]!;
};

/** Like `addTo`, for what `value` gives for each item. */
export const addByTo = <T>(xs: readonly T[], value: (x: T) => number, n: int): number => {
  spec();
  decreases(n);
  return n <= 0 ? 0 : addByTo(xs, value, n - 1) + value(xs[n - 1]!);
};

/**
 * The average of `xs`. Each addition and the division are rounded, and one NaN makes it NaN.
 * @example mean([4, 2, 8, 6])
 */
export const mean = (xs: readonly number[]): number => {
  total();
  requires(xs.length > 0);
  ensures((r: number) => Object.is(r, addTo(xs, xs.length) / xs.length));
  let sum: number = 0;
  for (const x of xs) {
    invariant(Object.is(sum, addTo(xs, index())));
    sum += x;
  }
  return sum / xs.length;
};

/**
 * The average of what `value` gives for each item.
 * @example meanBy(["a", "bbb"], (x) => x.length)
 */
export const meanBy = <T>(xs: readonly T[], value: (x: T) => number): number => {
  total();
  requires(xs.length > 0);
  ensures((r: number) => Object.is(r, addByTo(xs, value, xs.length) / xs.length));
  let sum: number = 0;
  for (const x of xs) {
    invariant(Object.is(sum, addByTo(xs, value, index())));
    sum += value(x);
  }
  return sum / xs.length;
};

/**
 * `x` rounded to the nearest multiple of `1 / parts`, so 100 gives two decimals. Halves go up.
 * It works on the number that is stored: 1.005 is stored as slightly less, so it gives 1 and not 1.01.
 * @example roundTo(3.14159, 100)
 */
export const roundTo = (x: number, parts: number): number => {
  total();
  requires(parts >= 1);
  ensures((r: number) => Object.is(r, Math.round(x * parts) / parts));
  return Math.round(x * parts) / parts;
};

/**
 * `x` rounded down to a multiple of `1 / parts`, so 100 gives two decimals.
 * @example floorTo(3.14159, 100)
 */
export const floorTo = (x: number, parts: number): number => {
  total();
  requires(parts >= 1);
  ensures((r: number) => Object.is(r, Math.floor(x * parts) / parts));
  return Math.floor(x * parts) / parts;
};

/**
 * `x` rounded up to a multiple of `1 / parts`, so 100 gives two decimals.
 * @example ceilTo(3.14159, 100)
 */
export const ceilTo = (x: number, parts: number): number => {
  total();
  requires(parts >= 1);
  ensures((r: number) => Object.is(r, Math.ceil(x * parts) / parts));
  return Math.ceil(x * parts) / parts;
};
