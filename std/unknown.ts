import { ensures, forall, index, type int, invariant, total } from "tsproof";

/**
 * Whether `x` is a string.
 * @example isString("a")
 */
export const isString = (x: unknown): x is string => {
  total();
  ensures((r: boolean) => r === (typeof x === "string"));
  return typeof x === "string";
};

/**
 * Whether `x` is a number, including NaN and infinities.
 * @example isNumber(0 / 0)
 */
export const isNumber = (x: unknown): x is number => {
  total();
  ensures((r: boolean) => r === (typeof x === "number"));
  return typeof x === "number";
};

/**
 * Whether `x` is true or false.
 * @example isBoolean(0)
 */
export const isBoolean = (x: unknown): x is boolean => {
  total();
  ensures((r: boolean) => r === (typeof x === "boolean"));
  return typeof x === "boolean";
};

/**
 * Whether `x` is null or undefined.
 * @example isNullish(null)
 */
export const isNullish = (x: unknown): x is null | undefined => {
  total();
  ensures((r: boolean) => r === (x === null || x === undefined));
  return x === null || x === undefined;
};

/**
 * Whether `x` is an object or array. `typeof null` is "object" too, but null does not count here.
 * @example isObject(null)
 */
export const isObject = (x: unknown): x is object => {
  total();
  ensures((r: boolean) => r === (typeof x === "object" && x !== null));
  return typeof x === "object" && x !== null;
};

/**
 * `x` if it is a string, or else `other`.
 * @example stringOr(5, "none")
 */
export const stringOr = (x: unknown, other: string): string => {
  total();
  ensures((r: string) => r === (typeof x === "string" ? x : other));
  return typeof x === "string" ? x : other;
};

/**
 * `x` if it is a number other than NaN and the infinities, or else `other`.
 * @example finiteOr(1 / 0, 7)
 */
export const finiteOr = (x: unknown, other: number): number => {
  total();
  ensures((r: number) => Object.is(r, typeof x === "number" && Number.isFinite(x) ? x : other));
  return typeof x === "number" && Number.isFinite(x) ? x : other;
};

/**
 * `x` if it is a whole number in the safe range, or else `other`. Text such as "5" is not converted.
 * @example intOr("5", 0)
 */
export const intOr = (x: unknown, other: int): int => {
  total();
  ensures((r: int) => (typeof x === "number" && Number.isSafeInteger(x) ? r === x : r === other));
  if (typeof x === "number" && Number.isSafeInteger(x)) return x;
  return other;
};

/**
 * Whether `x` is an array with only strings in it. An array with holes is not.
 * @example isStrings(["a", 1])
 */
export const isStrings = (x: unknown): x is string[] => {
  total();
  ensures((r: boolean) => r === (Array.isArray(x) && forall(0, x.length, (i) => typeof x[i] === "string")));
  if (!Array.isArray(x)) return false;
  for (const item of x) {
    invariant(forall(0, index(), (i) => typeof x[i] === "string"));
    if (typeof item !== "string") return false;
  }
  return true;
};

/**
 * Whether `x` is an array with only numbers in it. An array with holes is not.
 * @example isNumbers([1, 2.5])
 */
export const isNumbers = (x: unknown): x is number[] => {
  total();
  ensures((r: boolean) => r === (Array.isArray(x) && forall(0, x.length, (i) => typeof x[i] === "number")));
  if (!Array.isArray(x)) return false;
  for (const item of x) {
    invariant(forall(0, index(), (i) => typeof x[i] === "number"));
    if (typeof item !== "number") return false;
  }
  return true;
};
