import { calls, ensures, forall, implies, type int, invariant, old, requires, total } from "tsproof";

/**
 * A function that always gives `x`.
 * @example constant(5)()
 */
export const constant = <T>(x: T): (() => T) => {
  total();
  return (): T => {
    total();
    ensures((r: T) => r === x);
    return x;
  };
};

/**
 * A function that passes what `test` does not.
 * @example [5, 8, 2].filter(negate((x) => x > 4))
 */
export const negate = <T>(test: (x: T) => boolean): ((x: T) => boolean) => {
  total();
  return (x: T): boolean => {
    total();
    ensures((r: boolean) => r === !test(x));
    return !test(x);
  };
};

/**
 * A function that passes what both tests do. The second is only asked when the first passes.
 * @example [5, 8, 2].filter(both((x) => x > 4, (x) => x < 8))
 */
export const both = <T>(first: (x: T) => boolean, second: (x: T) => boolean): ((x: T) => boolean) => {
  total();
  return (x: T): boolean => {
    total();
    ensures((r: boolean) => r === (first(x) && second(x)));
    return first(x) && second(x);
  };
};

/**
 * A function that passes what at least one of two tests does. The second is only asked when the first does not pass.
 * @example [5, 8, 2].filter(either((x) => x > 7, (x) => x < 5))
 */
export const either = <T>(first: (x: T) => boolean, second: (x: T) => boolean): ((x: T) => boolean) => {
  total();
  return (x: T): boolean => {
    total();
    ensures((r: boolean) => r === (first(x) || second(x)));
    return first(x) || second(x);
  };
};

/**
 * A function that gives `then(x)` when `x` passes `test`, and `otherwise(x)` when it does not.
 * @example [5, -8].map(branch((x) => x < 0, (x) => -x, (x) => x))
 */
export const branch = <A, R>(test: (x: A) => boolean, then: (x: A) => R, otherwise: (x: A) => R): ((x: A) => R) => {
  total();
  return (x: A): R => {
    total();
    ensures((r: R) => r === (test(x) ? then(x) : otherwise(x)));
    return test(x) ? then(x) : otherwise(x);
  };
};

/**
 * A function that does `first`, and then `second` with what that gave.
 * @example flow((x) => x + 1, (x) => x * 2)(5)
 */
export const flow = <A, B, C>(first: (x: A) => B, second: (x: B) => C): ((x: A) => C) => {
  total();
  return (x: A): C => {
    total();
    ensures((r: C) => r === second(first(x)));
    return second(first(x));
  };
};

/**
 * Like `flow`, with the function that runs last written first.
 * @example flowRight((x) => x * 2, (x) => x + 1)(5)
 */
export const flowRight = <A, B, C>(second: (x: B) => C, first: (x: A) => B): ((x: A) => C) => {
  total();
  return (x: A): C => {
    total();
    ensures((r: C) => r === second(first(x)));
    return second(first(x));
  };
};

/**
 * A function that changes both arguments with `change` before it gives them to `f`.
 * @example overArgs((a, b) => a + b, (x) => x * x)(3, 4)
 */
export const overArgs = <A, B, R>(f: (a: B, b: B) => R, change: (x: A) => B): ((a: A, b: A) => R) => {
  total();
  return (a: A, b: A): R => {
    total();
    ensures((r: R) => r === f(change(a), change(b)));
    return f(change(a), change(b));
  };
};

/**
 * The same function with its two parameters the other way round.
 * @example flip((a, b) => a - b)(1, 10)
 */
export const flip = <A, B, R>(f: (a: A, b: B) => R): ((b: B, a: A) => R) => {
  total();
  return (b: B, a: A): R => {
    total();
    ensures((r: R) => r === f(a, b));
    return f(a, b);
  };
};

/**
 * A function that gives `f` its first argument only, for when `f` would do something with more.
 * @example ["10", "10"].map(unary(parseInt))
 */
export const unary = <A, R>(f: (x: A) => R): ((x: A) => R) => {
  total();
  return (x: A): R => {
    total();
    ensures((r: R) => r === f(x));
    return f(x);
  };
};

/**
 * `f` with its first argument filled in.
 * @example partial((a, b) => a - b, 10)(1)
 */
export const partial = <A, B, R>(f: (a: A, b: B) => R, a: A): ((b: B) => R) => {
  total();
  return (b: B): R => {
    total();
    ensures((r: R) => r === f(a, b));
    return f(a, b);
  };
};

/**
 * `f` with its second argument filled in.
 * @example partialRight((a, b) => a - b, 10)(1)
 */
export const partialRight = <A, B, R>(f: (a: A, b: B) => R, b: B): ((a: A) => R) => {
  total();
  return (a: A): R => {
    total();
    ensures((r: R) => r === f(a, b));
    return f(a, b);
  };
};

/**
 * `f` with its two arguments given one at a time.
 * @example curry((a, b) => a - b)(10)(1)
 */
export const curry = <A, B, R>(f: (a: A, b: B) => R): ((a: A) => (b: B) => R) => {
  total();
  return (a: A): ((b: B) => R) => {
    total();
    return (b: B): R => {
      total();
      ensures((r: R) => r === f(a, b));
      return f(a, b);
    };
  };
};

/**
 * Like `curry`, with the second argument given first.
 * @example curryRight((a, b) => a - b)(10)(1)
 */
export const curryRight = <A, B, R>(f: (a: A, b: B) => R): ((b: B) => (a: A) => R) => {
  total();
  return (b: B): ((a: A) => R) => {
    total();
    return (a: A): R => {
      total();
      ensures((r: R) => r === f(a, b));
      return f(a, b);
    };
  };
};

/**
 * A function that calls `make` the first time, and gives that same result every time.
 * @example const id = once(() => "a" + "b"); [id(), id()]
 */
export const once = <T>(make: () => T): (() => T) => {
  total();
  ensures(() => !done && calls(make) === 0);
  let done = false;
  let value: T | undefined = undefined;
  return (): T => {
    total();
    invariant(calls(make) === (done ? 1 : 0));
    invariant(implies(done, value !== undefined && value! === make()));
    ensures((r: T) => r === make());
    ensures(() => done && calls(make) === 1);
    if (!done) {
      value = make();
      done = true;
    }
    return value!;
  };
};

/**
 * `f` for text, remembering what it gave, so that it is called at most once for each `key`.
 * @example const size = memoize((text) => text.length); [size("abc"), size("abc")]
 */
export const memoize = <V>(f: (key: string) => V): ((key: string) => V) => {
  total();
  ensures(() => forall(known, () => false) && calls(f) === 0);
  const known = new Map<string, V>();
  return (key: string): V => {
    total();
    invariant(forall(known, (k: string) => known.get(k)! === f(k)));
    ensures((r: V) => r === f(key));
    ensures(() => known.has(key) && forall(old(known), (k: string) => known.has(k)));
    ensures(() => calls(f) === old(calls(f)) + (old(known).has(key) ? 0 : 1));
    if (known.has(key)) return known.get(key)!;
    const value = f(key);
    known.set(key, value);
    return value;
  };
};

/**
 * The same as `memoize`, for whole numbers.
 * @example const square = memoizeInt((n) => n * n); [square(4), square(4)]
 */
export const memoizeInt = <V>(f: (key: int) => V): ((key: int) => V) => {
  total();
  ensures(() => forall(known, () => false) && calls(f) === 0);
  const known = new Map<int, V>();
  return (key: int): V => {
    total();
    invariant(forall(known, (k: int) => known.get(k)! === f(k)));
    ensures((r: V) => r === f(key));
    ensures(() => known.has(key) && forall(old(known), (k: int) => known.has(k)));
    ensures(() => calls(f) === old(calls(f)) + (old(known).has(key) ? 0 : 1));
    if (known.has(key)) return known.get(key)!;
    const value = f(key);
    known.set(key, value);
    return value;
  };
};

/**
 * A function that calls `f` from its call number `n` on, and gives undefined before that.
 * @example const third = afterCalls(3, (x) => x); [third(1), third(2), third(3), third(4)]
 */
export const afterCalls = <A, R>(n: int, f: (x: A) => R): ((x: A) => R | undefined) => {
  total();
  ensures(() => left === (n > 1 ? n - 1 : 0));
  let left = n > 1 ? n - 1 : 0;
  return (x: A): R | undefined => {
    total();
    invariant(left >= 0);
    ensures((r: R | undefined) => (old(left) === 0 ? r !== undefined && r! === f(x) : r === undefined));
    ensures(() => left === (old(left) === 0 ? 0 : old(left) - 1));
    if (left === 0) return f(x);
    left--;
    return undefined;
  };
};

/**
 * A function that calls `f` fewer than `n` times, and then goes on giving the last result.
 * @example const twice = beforeCalls(3, (x) => x); [twice(1), twice(2), twice(3), twice(4)]
 */
export const beforeCalls = <A, R>(n: int, f: (x: A) => R): ((x: A) => R | undefined) => {
  total();
  ensures(() => left === (n > 1 ? n - 1 : 0) && latest === undefined && calls(f) === 0);
  let left = n > 1 ? n - 1 : 0;
  let latest: R | undefined = undefined;
  return (x: A): R | undefined => {
    total();
    invariant(left >= 0);
    invariant(calls(f) + left === (n > 1 ? n - 1 : 0));
    ensures((r: R | undefined) => (old(left) > 0 ? r !== undefined && r! === f(x) : r === old(latest)));
    ensures((r: R | undefined) => r === latest);
    ensures(() => left === (old(left) > 0 ? old(left) - 1 : 0));
    if (left > 0) {
      left--;
      latest = f(x);
    }
    return latest;
  };
};

/**
 * A function that gives the next number each time, counting up from `start`. After the largest safe integer it begins again.
 * @example const id = counter(7); [id(), id(), id()]
 */
export const counter = (start: int): (() => int) => {
  total();
  ensures(() => next === start);
  let next = start;
  return (): int => {
    total();
    ensures((r: int) => r === old(next));
    ensures(() => next === (old(next) < Number.MAX_SAFE_INTEGER ? old(next) + 1 : start));
    const now = next;
    next = now < Number.MAX_SAFE_INTEGER ? now + 1 : start;
    return now;
  };
};
