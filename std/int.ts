import { assert, ensures, type int, requires, total } from "tsproof";

/**
 * Limits `x` to the range from `lo` to `hi`.
 * @example clamp(12, 0, 10)
 */
export const clamp = (x: int, lo: int, hi: int): int => {
  total();
  requires(lo <= hi);
  ensures((r: int) => lo <= r && r <= hi);
  ensures((r: int) => r === (x < lo ? lo : x > hi ? hi : x));
  if (x < lo) return lo;
  return x > hi ? hi : x;
};

/**
 * Whether `x` is at least `lo` and below `hi`.
 * @example inRange(10, 0, 10)
 */
export const inRange = (x: int, lo: int, hi: int): boolean => {
  total();
  ensures((r: boolean) => r === (lo <= x && x < hi));
  return lo <= x && x < hi;
};

/**
 * -1, 0 or 1, by the sign of `x`.
 * @example sign(-7)
 */
export const sign = (x: int): int => {
  total();
  ensures((r: int) => r === (x < 0 ? -1 : x === 0 ? 0 : 1));
  if (x < 0) return -1;
  return x === 0 ? 0 : 1;
};

/**
 * Whether `x` is even, including for negative numbers.
 * @example isEven(-4)
 */
export const isEven = (x: int): boolean => {
  total();
  ensures((r: boolean) => r === (2 * Math.floor(x / 2) === x));
  return x % 2 === 0;
};

/**
 * Whether `x` is odd, including for negative numbers, where `x % 2 === 1` is wrong.
 * @example isOdd(-3)
 */
export const isOdd = (x: int): boolean => {
  total();
  ensures((r: boolean) => r === (2 * Math.floor(x / 2) !== x));
  return x % 2 !== 0;
};

/**
 * Remainder that is never negative, unlike `%`. Wraps an index around a length.
 * @example wrap(-1, 5)
 */
export const wrap = (x: int, size: int): int => {
  total();
  requires(size > 0);
  ensures((r: int) => 0 <= r && r < size);
  ensures((r: int) => r === x - size * Math.floor(x / size));
  const rest = x % size;
  const wrapped = rest < 0 ? rest + size : rest;
  const turns = rest < 0 ? Math.trunc(x / size) - 1 : Math.trunc(x / size);
  assert(0 <= wrapped && wrapped < size);
  assert(x === size * turns + wrapped);
  assert(Math.floor((size * turns + wrapped) / size) === turns);
  return wrapped;
};

/**
 * Halfway between `lo` and `hi`, rounded down, without overflowing on the way.
 * @example midpoint(3, 8)
 */
export const midpoint = (lo: int, hi: int): int => {
  total();
  requires(0 <= lo && lo <= hi);
  ensures((r: int) => lo <= r && r <= hi);
  ensures((r: int) => r === Math.floor((lo + hi) / 2));
  return lo + Math.floor((hi - lo) / 2);
};

/**
 * A random integer from `lo` to `hi`, both included. For games and sampling, not for secrets.
 * @example random(5, 5)
 */
export const random = (lo: int, hi: int): int => {
  total();
  requires(lo <= hi);
  requires(hi - lo < Number.MAX_SAFE_INTEGER);
  ensures((r: int) => lo <= r && r <= hi);
  return lo + Math.floor(Math.random() * (hi - lo + 1));
};
