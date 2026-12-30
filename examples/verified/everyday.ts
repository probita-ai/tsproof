import { ensures, exists, forall, index, type int, invariant, requires, total } from "tsproof";

export const contains = (xs: readonly int[], target: int): boolean => {
  total();
  ensures((r: boolean) => r === exists(0, xs.length, (i) => xs[i]! === target));
  for (const x of xs) {
    invariant(forall(0, index(), (i) => xs[i]! !== target));
    if (x === target) return true;
  }
  return false;
};

export const smallest = (xs: readonly int[]): int => {
  total();
  requires(xs.length > 0);
  ensures((r: int) => forall(0, xs.length, (i) => r <= xs[i]!));
  ensures((r: int) => exists(0, xs.length, (i) => r === xs[i]!));
  let best = xs[0]!;
  for (const x of xs) {
    invariant(forall(0, index(), (i) => best <= xs[i]!));
    invariant(exists(0, xs.length, (i) => best === xs[i]!));
    if (x < best) best = x;
  }
  return best;
};

export const daysInMonth = (month: int, leapYear: boolean): int => {
  total();
  requires(month >= 1 && month <= 12);
  ensures((r: int) => r >= 28 && r <= 31);
  ensures((r: int) => (r < 30) === (month === 2));
  ensures((r: int) => (r === 30) === (month === 4 || month === 6 || month === 9 || month === 11));
  ensures((r: int) => (r === 29) === (month === 2 && leapYear));
  switch (month) {
    case 2:
      return leapYear ? 29 : 28;
    case 4:
    case 6:
    case 9:
    case 11:
      return 30;
    default:
      return 31;
  }
};
