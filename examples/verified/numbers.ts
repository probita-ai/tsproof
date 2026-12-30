import { assert, decreases, ensures, type int, invariant, requires, spec, total } from "tsproof";

export const max = (a: int, b: int): int => {
  total();
  ensures((r: int) => r >= a && r >= b);
  ensures((r: int) => r === a || r === b);
  return a > b ? a : b;
};

export const min = (a: int, b: int): int => {
  total();
  ensures((r: int) => r <= a && r <= b);
  ensures((r: int) => r === a || r === b);
  return a < b ? a : b;
};

export const abs = (n: int): int => {
  total();
  ensures((r: int) => r >= 0);
  ensures((r: int) => r === n || r === -n);
  return n < 0 ? -n : n;
};

export const clamp = (x: int, lo: int, hi: int): int => {
  total();
  requires(lo <= hi);
  ensures((r: int) => lo <= r && r <= hi);
  ensures((r: int) => (lo <= x && x <= hi ? r === x : r === lo || r === hi));
  return max(lo, min(x, hi));
};

/** Plain `number` means IEEE doubles, so NaN has to be ruled out. */
export const maxNumber = (a: number, b: number): number => {
  total();
  requires(!Number.isNaN(a) && !Number.isNaN(b));
  ensures((r: number) => r >= a && r >= b);
  return a > b ? a : b;
};

export const divide = (a: int, b: int): int => {
  total();
  requires(a >= 0 && b > 0);
  ensures((q: int) => q * b <= a && a < (q + 1) * b);
  return Math.floor(a / b);
};

/** 0 + 1 + … + (n-1) */
export const sum = (n: int): int => {
  total();
  requires(n >= 0 && n <= 1_000_000);
  ensures((r: int) => 2 * r === n * (n - 1));
  let result = 0;
  let i = 0;
  while (i < n) {
    invariant(0 <= i && i <= n);
    invariant(2 * result === i * (i - 1));
    decreases(n - i);
    assert(i * (i - 1) <= 1_000_000 * 1_000_000);
    result += i;
    i++;
  }
  return result;
};

const fact = (n: int): int => {
  spec();
  decreases(n);
  return n <= 0 ? 1 : n * fact(n - 1);
};

/** 18! is the largest factorial that is a safe integer. */
export const factorial = (n: int): int => {
  total();
  requires(n >= 0 && n <= 18);
  decreases(n);
  ensures((r: int) => r === fact(n));
  ensures((r: int) => r >= 1);
  if (n === 0) return 1;
  assert(fact(18) === 6402373705728000);
  return n * factorial(n - 1);
};
