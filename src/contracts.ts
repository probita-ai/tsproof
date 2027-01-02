/**
 * The contract vocabulary. These are ordinary functions so that annotated code
 * still type-checks and runs under any TypeScript toolchain. At run time they do
 * nothing: all checking happens in `tsproof check`, and `tsproof build` erases them.
 */

/** An integer in the safe range, -(2^53-1) to 2^53-1. The verifier proves arithmetic stays inside it. */
export type int = number;

/** Precondition. Every verified caller must prove it; the body may rely on it. */
export const requires = (_condition: boolean): void => {};

/**
 * Postcondition over the return value: `ensures((r: int) => r >= 0)`. Write the return type of the function, which
 * `tsproof check` compares. TypeScript cannot work it out from here, so without it the result is `any`.
 */
export const ensures = (_predicate: (result: any) => boolean): void => {};

/**
 * The function throws exactly when this holds of its arguments, and returns otherwise. A caller has to rule it out,
 * catch it, or have a `throws` of its own. With several, it throws when any of them holds.
 */
export const throws = (_condition: boolean): void => {};

/**
 * Fact that holds each time the loop condition is about to be evaluated. Goes at the top of a loop body.
 * In a constructor, a fact about `this` that holds for every object of the class, before and after each method.
 */
export const invariant = (_condition: boolean): void => {};

/** Integer measure that stays non-negative and strictly falls on each iteration or recursive call. */
export const decreases = (_measure: int): void => {};

/** The function always terminates. Loops and recursion then need `decreases`. */
export const total = (): void => {};

/** Proof-only function over unbounded integers. Only contracts may call it. */
export const spec = (): void => {};

/** The body is not checked; the contract is taken as an axiom and listed in the report. */
export const trusted = (): void => {};

/** The arrays or objects (parameters, or `this`) that the function may change. Nothing else passed in may be the same object. */
export const modifies = (..._targets: unknown[]): void => {};

/** The result is a new array or object that nothing else refers to, so a caller may change it. */
export const fresh = (): void => {};

/** The value when the function was called: `ensures(() => xs.length === old(xs).length)`. Contracts only. */
export const old = <T>(value: T): T => value;

/** Prove a fact here, then use it below. */
export const assert = (_condition: boolean): void => {};

/** Take a fact without proof. Listed in the report as an assumption. */
export const assume = (_condition: boolean): void => {};

/** Over the integers i with lo <= i < hi, or over the keys of a `Map` or dictionary, or the items of a `Set`. */
export interface Quantifier {
  (lo: int, hi: int, p: (i: int) => boolean): boolean;
  <M extends ReadonlyMap<any, unknown> | ReadonlySet<any> | Readonly<Record<string, unknown>>>(map: M, p: (key: KeyOf<M>) => boolean): boolean;
}
/** The type of the keys. A result without a type in `ensures((r) => …)` is any, and so are its keys. */
export type KeyOf<M> = 0 extends 1 & M ? any : M extends ReadonlyMap<infer K, unknown> ? K : M extends ReadonlySet<infer K> ? K : string;

/** True when `p` holds for every integer i with lo <= i < hi, or for every key of a `Map` or `Set`. Contracts only. */
export const forall: Quantifier = (): boolean => {
  return true;
};

/** True when `p` holds for some integer i with lo <= i < hi, or for some key of a `Map` or `Set`. Contracts only. */
export const exists: Quantifier = (): boolean => {
  return true;
};

/**
 * Position of the current item in the innermost for...of loop. In an invariant, that is the number
 * of items already handled. Contracts only.
 */
export const index = (): int => 0;

/** True when two values have the same contents, however deep. NaN equals NaN, and the order in a `Map` or `Set` does not count. Contracts only. */
export const equal = <T>(_a: T, _b: T): boolean => true;

/** True when two arrays hold the same items, each as often, in any order. Contracts only. */
export const sameItems = <T>(_a: readonly T[], _b: readonly T[]): boolean => true;

/**
 * How often the function that this body belongs to has called `f`, one of its parameters. In a function that is returned,
 * the calls since it was made, by it and by the function that made it. Contracts only.
 */
export const calls = (_f: (...args: any[]) => unknown): int => 0;

/** Logical implication. Contracts only. */
export const implies = (p: boolean, q: boolean): boolean => {
  return !p || q;
};
