import { assert, decreases, ensures, exists, forall, fresh, implies, index, type int, invariant, requires, spec, total } from "tsproof";

/**
 * Whether `key` was put in `object`. Names such as "toString", which every object has, do not count.
 * @example has({ a: 1 }, "toString")
 */
export const has = <V>(object: Readonly<Record<string, V>>, key: string): boolean => {
  total();
  ensures((r: boolean) => r === (key in object));
  return Object.hasOwn(object, key);
};

/**
 * The value under `key`, or `other` if it is not there.
 * @example get({ a: 1 }, "b", 0)
 */
export const get = <V>(object: Readonly<Record<string, V>>, key: string, other: V): V => {
  total();
  ensures((r: V) => r === (key in object ? object[key]! : other));
  return Object.hasOwn(object, key) ? object[key]! : other;
};

/**
 * The keys of `object`, each once.
 * @example keys({ a: 1, b: 2 })
 */
export const keys = <V>(object: Readonly<Record<string, V>>): string[] => {
  total();
  fresh();
  ensures((r: string[]) => forall(0, r.length, (i) => r[i]! in object));
  ensures((r: string[]) => forall(object, (k) => exists(0, r.length, (i) => r[i]! === k)));
  ensures((r: string[]) => forall(0, r.length, (j) => forall(0, j, (i) => r[i]! !== r[j]!)));
  return Object.keys(object);
};

/**
 * The values of `object`.
 * @example values({ a: 1, b: 2 })
 */
export const values = <V>(object: Readonly<Record<string, V>>): V[] => {
  total();
  fresh();
  ensures((r: V[]) => forall(0, r.length, (i) => exists(object, (k) => object[k]! === r[i]!)));
  ensures((r: V[]) => forall(object, (k) => exists(0, r.length, (i) => r[i]! === object[k]!)));
  return Object.values(object);
};

/**
 * Whether `object` has no keys.
 * @example isEmpty({})
 */
export const isEmpty = <V>(object: Readonly<Record<string, V>>): boolean => {
  total();
  ensures((r: boolean) => r === forall(object, (_k) => false));
  return Object.keys(object).length === 0;
};

/**
 * Everything in `a` and `b`. Where both have a key, `b` wins.
 * @example assign({ a: 1, b: 1 }, { b: 2 })
 */
export const assign = <V>(a: Readonly<Record<string, V>>, b: Readonly<Record<string, V>>): Record<string, V> => {
  total();
  fresh();
  requires(!("__proto__" in b));
  ensures((r: Record<string, V>) => forall(r, (k) => k in a || k in b));
  ensures((r: Record<string, V>) => forall(b, (k) => k in r && r[k] === b[k]));
  ensures((r: Record<string, V>) => forall(a, (k) => k in r && (k in b || r[k] === a[k])));
  const out: Record<string, V> = { ...a }, names = Object.keys(b);
  for (const name of names) {
    invariant(forall(out, (k) => k in a || k in b) && forall(a, (k) => k in out && (k in b || out[k] === a[k])));
    invariant(forall(0, index(), (i) => names[i]! in out && out[names[i]!] === b[names[i]!]));
    out[name] = b[name]!;
  }
  return out;
};

/**
 * `object` with what is missing filled in from `other`.
 * @example defaults({ a: 1 }, { a: 5, b: 5 })
 */
export const defaults = <V>(object: Readonly<Record<string, V>>, other: Readonly<Record<string, V>>): Record<string, V> => {
  total();
  fresh();
  requires(!("__proto__" in object));
  ensures((r: Record<string, V>) => forall(r, (k) => k in object || k in other));
  ensures((r: Record<string, V>) => forall(object, (k) => k in r && r[k] === object[k]));
  ensures((r: Record<string, V>) => forall(other, (k) => k in r && (k in object || r[k] === other[k])));
  return assign(other, object);
};

/**
 * The entries of `object` whose key is in `names`.
 * @example pick({ a: 1, b: 2, c: 3 }, ["a", "c"])
 */
export const pick = <V>(object: Readonly<Record<string, V>>, names: readonly string[]): Record<string, V> => {
  total();
  fresh();
  requires(forall(0, names.length, (i) => names[i]! !== "__proto__"));
  ensures((r: Record<string, V>) => forall(r, (k) => k in object && r[k] === object[k] && exists(0, names.length, (i) => names[i]! === k)));
  ensures((r: Record<string, V>) => forall(0, names.length, (i) => implies(names[i]! in object, names[i]! in r)));
  const out: Record<string, V> = {};
  for (const name of names) {
    invariant(forall(out, (k) => k in object && out[k] === object[k] && exists(0, index(), (i) => names[i]! === k)));
    invariant(forall(0, index(), (i) => implies(names[i]! in object, names[i]! in out)));
    if (Object.hasOwn(object, name)) out[name] = object[name]!;
  }
  return out;
};

/**
 * The entries of `object` whose key is not in `names`.
 * @example omit({ a: 1, b: 2, c: 3 }, ["a", "c"])
 */
export const omit = <V>(object: Readonly<Record<string, V>>, names: readonly string[]): Record<string, V> => {
  total();
  fresh();
  ensures((r: Record<string, V>) => forall(r, (k) => k in object && r[k] === object[k]) && forall(0, names.length, (i) => !(names[i]! in r)));
  ensures((r: Record<string, V>) => forall(object, (k) => k in r || exists(0, names.length, (i) => names[i]! === k)));
  const out: Record<string, V> = { ...object };
  for (const name of names) {
    invariant(forall(out, (k) => k in object && out[k] === object[k]) && forall(0, index(), (i) => !(names[i]! in out)));
    invariant(forall(object, (k) => k in out || exists(0, index(), (i) => names[i]! === k)));
    delete out[name];
  }
  return out;
};

/**
 * The entries of `object` whose value passes `test`.
 * @example pickBy({ a: 1, b: 5 }, (v) => v > 2)
 */
export const pickBy = <V>(object: Readonly<Record<string, V>>, test: (value: V) => boolean): Record<string, V> => {
  total();
  fresh();
  requires(!("__proto__" in object));
  ensures((r: Record<string, V>) => forall(r, (k) => k in object && r[k] === object[k] && test(object[k]!)));
  ensures((r: Record<string, V>) => forall(object, (k) => implies(test(object[k]!), k in r)));
  const out: Record<string, V> = {}, names = Object.keys(object);
  for (const name of names) {
    invariant(forall(out, (k) => k in object && out[k] === object[k] && test(object[k]!)));
    invariant(forall(0, index(), (i) => implies(test(object[names[i]!]!), names[i]! in out)));
    if (test(object[name]!)) out[name] = object[name]!;
  }
  return out;
};

/**
 * The entries of `object` whose value does not pass `test`.
 * @example omitBy({ a: 1, b: 5 }, (v) => v > 2)
 */
export const omitBy = <V>(object: Readonly<Record<string, V>>, test: (value: V) => boolean): Record<string, V> => {
  total();
  fresh();
  requires(!("__proto__" in object));
  ensures((r: Record<string, V>) => forall(r, (k) => k in object && r[k] === object[k] && !test(object[k]!)));
  ensures((r: Record<string, V>) => forall(object, (k) => test(object[k]!) || k in r));
  const out: Record<string, V> = {}, names = Object.keys(object);
  for (const name of names) {
    invariant(forall(out, (k) => k in object && out[k] === object[k] && !test(object[k]!)));
    invariant(forall(0, index(), (i) => test(object[names[i]!]!) || names[i]! in out));
    if (!test(object[name]!)) out[name] = object[name]!;
  }
  return out;
};

/**
 * A new object with the same keys, where each value went through `change`.
 * @example mapValues({ a: 1, b: 2 }, (v) => v * 10)
 */
export const mapValues = <V, R>(object: Readonly<Record<string, V>>, change: (value: V) => R): Record<string, R> => {
  total();
  fresh();
  requires(!("__proto__" in object));
  ensures((r: Record<string, R>) => forall(r, (k) => k in object && r[k] === change(object[k]!)) && forall(object, (k) => k in r));
  const out: Record<string, R> = {}, names = Object.keys(object);
  for (const name of names) {
    invariant(forall(out, (k) => k in object && out[k] === change(object[k]!)));
    invariant(forall(0, index(), (i) => names[i]! in out));
    out[name] = change(object[name]!);
  }
  return out;
};

/**
 * Keys become values and values become keys. If two keys have the same value, one of them is kept.
 * @example invert({ a: "x", b: "y" })
 */
export const invert = (object: Readonly<Record<string, string>>): Record<string, string> => {
  total();
  fresh();
  requires(forall(object, (k) => object[k]! !== "__proto__"));
  ensures((r: Record<string, string>) => forall(r, (k) => r[k]! in object && object[r[k]!] === k) && forall(object, (k) => object[k]! in r));
  const out: Record<string, string> = {}, names = Object.keys(object);
  for (const name of names) {
    invariant(forall(out, (k) => out[k]! in object && object[out[k]!] === k));
    invariant(forall(0, index(), (i) => object[names[i]!]! in out));
    out[object[name]!] = name;
  }
  return out;
};

/**
 * A key whose value passes `test`, or undefined.
 * @example findKey({ a: 1, b: 5 }, (v) => v > 2)
 */
export const findKey = <V>(object: Readonly<Record<string, V>>, test: (value: V) => boolean): string | undefined => {
  total();
  ensures((r: string | undefined) => (r === undefined ? forall(object, (k) => !test(object[k]!)) : r in object && test(object[r]!)));
  const names = Object.keys(object);
  for (const name of names) {
    invariant(forall(0, index(), (i) => !test(object[names[i]!]!)));
    if (test(object[name]!)) return name;
  }
  return undefined;
};

/**
 * An object with `names` as keys and the values at the same positions. For a name that comes twice, the last one counts.
 * @example zipObject(["a", "b"], [1, 2])
 */
export const zipObject = <V>(names: readonly string[], values: readonly V[]): Record<string, V> => {
  total();
  fresh();
  requires(names.length <= values.length && forall(0, names.length, (i) => names[i]! !== "__proto__"));
  ensures((r: Record<string, V>) => forall(0, names.length, (i) => names[i]! in r));
  ensures((r: Record<string, V>) => forall(r, (k) => exists(0, names.length, (i) => names[i]! === k && r[k] === values[i]!)));
  const out: Record<string, V> = {};
  for (let n = 0; n < names.length; n++) {
    invariant(0 <= n && n <= names.length && forall(0, n, (i) => names[i]! in out));
    invariant(forall(out, (k) => exists(0, n, (i) => names[i]! === k && out[k] === values[i]!)));
    decreases(names.length - n);
    out[names[n]!] = values[n]!;
  }
  return out;
};

/** How many of the first `n` items have the name `key`. */
export const countNameTo = <T>(xs: readonly T[], name: (x: T) => string, key: string, n: int): int => {
  spec();
  decreases(n);
  return n <= 0 ? 0 : countNameTo(xs, name, key, n - 1) + (name(xs[n - 1]!) === key ? 1 : 0);
};

/**
 * How many items have each name.
 * @example countBy(["one", "two", "three"], (x) => String(x.length))
 */
export const countBy = <T>(xs: readonly T[], name: (x: T) => string): Record<string, int> => {
  total();
  fresh();
  requires(forall(0, xs.length, (i) => name(xs[i]!) !== "__proto__"));
  ensures((r: Record<string, int>) => forall(0, xs.length, (i) => name(xs[i]!) in r && r[name(xs[i]!)] === countNameTo(xs, name, name(xs[i]!), xs.length)));
  ensures((r: Record<string, int>) => forall(r, (k) => r[k]! > 0 && exists(0, xs.length, (i) => name(xs[i]!) === k)));
  const out: Record<string, int> = {};
  for (const x of xs) {
    invariant(forall(0, index(), (i) => name(xs[i]!) in out));
    invariant(forall(out, (k) => 1 <= out[k]! && out[k]! <= index() && exists(0, index(), (i) => name(xs[i]!) === k)));
    invariant(forall(0, xs.length, (i) => countNameTo(xs, name, name(xs[i]!), index()) === (name(xs[i]!) in out ? out[name(xs[i]!)]! : 0)));
    const k = name(x);
    out[k] = (Object.hasOwn(out, k) ? out[k]! : 0) + 1;
  }
  return out;
};

/**
 * The items under their names. If two have the same name, the last one is kept.
 * @example keyBy(["a", "bb", "cc"], (x) => String(x.length))
 */
export const keyBy = <T>(xs: readonly T[], name: (x: T) => string): Record<string, T> => {
  total();
  fresh();
  requires(forall(0, xs.length, (i) => name(xs[i]!) !== "__proto__"));
  ensures((r: Record<string, T>) => forall(0, xs.length, (i) => name(xs[i]!) in r));
  ensures((r: Record<string, T>) => forall(r, (k) => name(r[k]!) === k && exists(0, xs.length, (i) => xs[i]! === r[k]!)));
  const out: Record<string, T> = {};
  for (const x of xs) {
    invariant(forall(0, index(), (i) => name(xs[i]!) in out));
    invariant(forall(out, (k) => name(out[k]!) === k && exists(0, index(), (i) => xs[i]! === out[k]!)));
    out[name(x)] = x;
  }
  return out;
};

/**
 * The items in groups, each under the name that its items have.
 * @example groupBy(["one", "two", "three"], (x) => String(x.length))
 */
export const groupBy = <T>(xs: readonly T[], name: (x: T) => string): Record<string, T[]> => {
  total();
  fresh();
  requires(forall(0, xs.length, (i) => name(xs[i]!) !== "__proto__"));
  ensures((r: Record<string, T[]>) => forall(0, xs.length, (i) => name(xs[i]!) in r));
  ensures((r: Record<string, T[]>) => forall(r, (k) => forall(0, r[k]!.length, (j) => name(r[k]![j]!) === k)));
  ensures((r: Record<string, T[]>) => forall(0, xs.length, (i) => exists(0, r[name(xs[i]!)]!.length, (j) => r[name(xs[i]!)]![j]! === xs[i]!)));
  const out: Record<string, T[]> = {};
  for (const x of xs) {
    invariant(forall(0, index(), (i) => name(xs[i]!) in out));
    invariant(forall(out, (k) => out[k]!.length <= index()));
    invariant(forall(out, (k) => forall(0, out[k]!.length, (j) => name(out[k]![j]!) === k)));
    invariant(forall(0, index(), (i) => exists(0, out[name(xs[i]!)]!.length, (j) => out[name(xs[i]!)]![j]! === xs[i]!)));
    const k = name(x);
    if (Object.hasOwn(out, k)) {
      const size = out[k]!.length;
      out[k] = [...out[k]!, x];
      assert(out[k]![size]! === x);
    } else {
      out[k] = [x];
      assert(out[k]![0]! === x);
    }
    assert(forall(0, index(), (i) => exists(0, out[name(xs[i]!)]!.length, (j) => out[name(xs[i]!)]![j]! === xs[i]!)));
  }
  return out;
};
