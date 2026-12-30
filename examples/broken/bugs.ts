import { ensures, type int, invariant, requires, total } from "tsproof";

/** The comparison is the wrong way round. */
export const max = (a: int, b: int): int => {
  total();
  ensures((r: int) => r >= a && r >= b);
  return a < b ? a : b;
};

/** Looks right, but NaN compares false with everything. */
export const maxNumber = (a: number, b: number): number => {
  total();
  ensures((r: number) => r >= a && r >= b);
  return a > b ? a : b;
};

/** Doubles round, so adding and then subtracting the same amount is not exact. */
export const addThenSubtract = (a: number, b: number): number => {
  total();
  requires(a >= 0 && a <= 100 && b >= 0 && b <= 100);
  ensures((r: number) => r === a);
  return a + b - b;
};

/** Reads one past the end. */
export const last = (xs: readonly int[]): int => {
  total();
  requires(xs.length > 0);
  return xs[xs.length]!;
};

/** The balance can go negative. */
export const withdraw = (balance: int, amount: int): int => {
  total();
  requires(balance >= 0 && amount > 0);
  ensures((r: int) => r >= 0);
  return balance - amount;
};

/** The invariant says nothing about `result`, so the postcondition does not follow. */
export const count = (n: int): int => {
  requires(n >= 0 && n <= 1000);
  ensures((r: int) => r === n);
  let result = 0;
  for (let i = 0; i < n; i++) {
    invariant(i <= n && result <= 1000);
    result++;
  }
  return result;
};
