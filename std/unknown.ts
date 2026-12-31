import { ensures, forall, implies, index, type int, invariant, spec, total } from "tsproof";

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

/**
 * `x` itself if it is an array, or else an array with only `x` in it.
 * @example castArray("a")
 */
export const castArray = (x: unknown): readonly unknown[] => {
  total();
  ensures((r: readonly unknown[]) => (Array.isArray(x) ? r.length === x.length && forall(0, r.length, (i) => typeof r[i] === typeof x[i]) : r.length === 1 && typeof r[0] === typeof x));
  return Array.isArray(x) ? x : [x];
};

/**
 * Whether `x` can be the length of an array: a whole number from 0 to 2^53 - 1.
 * @example isLength(-1)
 */
export const isLength = (x: unknown): x is int => {
  total();
  ensures((r: boolean) => r === (typeof x === "number" && Number.isSafeInteger(x) && x >= 0));
  return typeof x === "number" && Number.isSafeInteger(x) && x >= 0;
};

/**
 * Whether `x` is an object, not a function, with a `length` that passes `isLength`. Arrays are.
 * @example isArrayLikeObject({ length: 2 })
 */
export const isArrayLikeObject = (x: unknown): boolean => {
  total();
  ensures((r: boolean) => r === (typeof x === "object" && x !== null && "length" in x && typeof x.length === "number" && Number.isSafeInteger(x.length) && x.length >= 0));
  return typeof x === "object" && x !== null && "length" in x && isLength(x.length);
};

/**
 * Whether `x` is a string, or passes `isArrayLikeObject`.
 * @example isArrayLike("abc")
 */
export const isArrayLike = (x: unknown): boolean => {
  total();
  ensures((r: boolean) => r === (typeof x === "string" || (typeof x === "object" && x !== null && "length" in x && typeof x.length === "number" && Number.isSafeInteger(x.length) && x.length >= 0)));
  return typeof x === "string" || isArrayLikeObject(x);
};

/** `n` without NaN and infinities: 0 for NaN, and the largest number there is, with the same sign, for an infinity. */
export const finiteOf = (n: number): number => {
  spec();
  return Number.isNaN(n) ? 0 : n === Infinity ? 1.7976931348623157e308 : n === -Infinity ? -1.7976931348623157e308 : n;
};

/**
 * `x` as a number, by the rules of `Number(x)`. Anything that is no number, string, boolean or null gives NaN, also an
 * object, because its own code could run otherwise.
 * @example toNumber(" 12.5 ")
 */
export const toNumber = (x: unknown): number => {
  total();
  ensures((r: number) => Object.is(r, typeof x === "number" ? x : typeof x === "string" || typeof x === "boolean" || x === null ? Number(x) : NaN));
  if (typeof x === "number") return x;
  return typeof x === "string" || typeof x === "boolean" || x === null ? Number(x) : NaN;
};

/**
 * `toNumber(x)`, but 0 for NaN and the largest number there is for an infinity.
 * @example toFinite("1e999")
 */
export const toFinite = (x: unknown): number => {
  total();
  ensures((r: number) => Object.is(r, finiteOf(typeof x === "number" ? x : typeof x === "string" || typeof x === "boolean" || x === null ? Number(x) : NaN)));
  const n = toNumber(x);
  if (Number.isNaN(n)) return 0;
  return n === Infinity ? 1.7976931348623157e308 : n === -Infinity ? -1.7976931348623157e308 : n;
};

/**
 * `toFinite(x)` without its fraction. The result can be too large for an `int`, so its type is `number`.
 * @example toInteger("-3.7")
 */
export const toInteger = (x: unknown): number => {
  total();
  ensures((r: number) => Object.is(r, Math.trunc(finiteOf(typeof x === "number" ? x : typeof x === "string" || typeof x === "boolean" || x === null ? Number(x) : NaN))));
  return Math.trunc(toFinite(x));
};

/**
 * `toInteger(x)` as an `int`: anything beyond the safe range becomes the end of it.
 * @example toSafeInteger(Infinity)
 */
export const toSafeInteger = (x: unknown): int => {
  total();
  ensures((r: int) => implies(typeof x === "number" && Number.isSafeInteger(x), r === x));
  ensures((r: int) => implies(typeof x === "number" && x >= 9007199254740991, r === 9007199254740991));
  ensures((r: int) => implies(typeof x === "number" && x <= -9007199254740991, r === -9007199254740991));
  ensures((r: int) => implies((typeof x === "number" && Number.isNaN(x)) || typeof x === "object" || typeof x === "undefined", r === 0));
  const n = toInteger(x);
  if (n === 0) return 0;
  if (n >= 9007199254740991) return 9007199254740991;
  if (n <= -9007199254740991) return -9007199254740991;
  return intOr(n, 0);
};

/**
 * `toSafeInteger(x)` between 0 and 4294967295, the greatest length of an array.
 * @example toLength(-5)
 */
export const toLength = (x: unknown): int => {
  total();
  ensures((r: int) => 0 <= r && r <= 4294967295);
  ensures((r: int) => implies(typeof x === "number" && Number.isSafeInteger(x) && x >= 0 && x <= 4294967295, r === x));
  const n = toSafeInteger(x);
  return n < 0 ? 0 : n > 4294967295 ? 4294967295 : n;
};
