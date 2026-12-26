// Generic functions are proved once for every type. These check that a caller never learns too much from that.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { check, fn, mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const LIB = `
interface Item { price: int; name: string }
interface Box<T> { value: T; n: int }
type Shape = { kind: "dot" } | { kind: "box"; size: int };
const first = <T>(xs: readonly T[]): T => { total(); requires(xs.length > 0); ensures((r) => r === xs[0]!); return xs[0]!; };
const last = <T>(xs: readonly T[]): T | undefined => { total(); ensures((r) => xs.length === 0 ? r === undefined : r === xs[xs.length - 1]!); return xs.length === 0 ? undefined : xs[xs.length - 1]!; };
const same = <T>(x: T): T => { total(); ensures((r) => r === x); return x; };
const wrap = <T>(x: T): T[] => { total(); fresh(); ensures((r) => r.length === 1 && r[0]! === x); return [x]; };
const boxed = <T>(x: T): Box<T> => { total(); ensures((r) => r.value === x && r.n === 0); return { value: x, n: 0 }; };
const newBox = <T>(x: T): Box<T> => { total(); fresh(); ensures((r) => r.value === x); return { value: x, n: 0 }; };
const put = <T>(xs: T[], i: int, x: T): void => { total(); modifies(xs); requires(0 <= i && i < xs.length); ensures(() => xs.length === old(xs).length && xs[i]! === x && forall(0, xs.length, (k) => k === i || xs[k]! === old(xs)[k]!)); xs[i] = x; };
const setBox = <T>(b: Box<T>, x: T): void => { total(); modifies(b); ensures(() => b.value === x && b.n === old(b).n); b.value = x; };
const pair = <A, B>(a: A, b: B): { a: A; b: B } => { total(); ensures((r) => r.a === a && r.b === b); return { a, b }; };
const pick = <T>(c: boolean, x: T, y: T): T => { total(); ensures((r) => r === (c ? x : y)); return c ? x : y; };
const none = <T>(): T[] => { total(); fresh(); ensures((r) => r.length === 0); const out: T[] = []; return out; };
const orElse = <T>(x: T | undefined, y: T): T => { total(); ensures((r) => r === (x ?? y)); return x ?? y; };
`;

test("inside a generic function", async () => assert.deepEqual(await mismatches(`${LIB}
export const ok_first = <T>(xs: T[]): T => { total(); requires(xs.length > 1); ensures((r) => r === xs[1]!); return first(xs.slice(1)); };
export const bad_ensures_other = <T>(xs: T[]): T => { total(); requires(xs.length > 1); ensures((r) => r === xs[0]!); return xs[1]!; };
export const bad_ensures_twoTypes = <T>(x: T, y: T): T => { total(); ensures((r) => r === y); return x; };
export const ok_reverse = <T>(xs: readonly T[]): T[] => { total(); fresh(); ensures((r) => r.length === xs.length && forall(0, xs.length, (i) => r[i]! === xs[xs.length - 1 - i]!)); const out: T[] = []; for (let i = xs.length; i > 0; i--) { invariant(0 <= i && i <= xs.length && out.length === xs.length - i); invariant(forall(0, out.length, (k) => out[k]! === xs[xs.length - 1 - k]!)); decreases(i); out.push(xs[i - 1]!); } return out; };
export const ok_calls = <T>(x: T): T => { total(); ensures((r) => r === x); return first(wrap(same(x))); };
export const ok_two = <A, B>(a: A, b: B): B => { total(); ensures((r) => r === b); return pair(a, b).b; };
export const no_compare = <T>(x: T, y: T): boolean => { total(); return x === y; };
export const no_compareLiteral = <T>(x: T): boolean => { total(); return x === 1; };
export const no_contractLiteral = <T>(x: T): boolean => { total(); ensures((r) => r === (x === 1)); return false; };
export const no_typeof = <T>(x: T): boolean => { total(); return typeof x === "object"; };
export const no_typeofMaybe = <T>(x: T | string): boolean => { total(); return typeof x === "string"; };
export const no_twoParameters = <A, B>(a: A, b: B): boolean => { total(); ensures((r) => r === (a as unknown === b)); return true; };
export const ok_missing = <T>(x: T | undefined): boolean => { total(); ensures((r) => r === (x === undefined)); return x === undefined; };
export const ok_swap = <T>(xs: T[]): void => { total(); modifies(xs); requires(xs.length > 1); ensures(() => xs[0]! === old(xs)[1]! && xs[1]! === old(xs)[0]!); const t = xs[0]!; xs[0] = xs[1]!; xs[1] = t; };
export const no_freshIsParameter = <T>(b: Box<T>): Box<T> => { total(); fresh(); return b; };
`), []));

test("using a generic function", async () => assert.deepEqual(await mismatches(`${LIB}
export const ok_int = (xs: int[]): int => { total(); requires(xs.length > 0 && xs[0]! < 5); ensures((r) => r === xs[0]! + 1); return first(xs) + 1; };
export const bad_precondition_int = (xs: int[]): int => { total(); return first(xs); };
export const bad_overflow_int = (xs: int[]): int => { total(); requires(xs.length > 0); return first(xs) + 1; };
export const ok_object = (xs: Item[]): int => { total(); requires(xs.length > 0); ensures((r) => r === xs[0]!.price); return first(xs).price; };
export const bad_ensures_object = (xs: Item[]): int => { total(); requires(xs.length > 1); ensures((r) => r === xs[1]!.price); return first(xs).price; };
export const ok_union = (xs: Shape[]): boolean => { total(); requires(xs.length > 0 && xs[0]!.kind === "dot"); ensures((r) => r); return first(xs).kind === "dot"; };
export const ok_rows = (g: int[][]): int => { total(); requires(g.length > 0); ensures((r) => r === g[0]!.length); return first(g).length; };
export const ok_maybe = (xs: string[]): string => { total(); requires(xs.length === 2); ensures((r) => r === xs[1]!); return last(xs) ?? ""; };
export const ok_maybeUnion = (xs: Shape[]): boolean => { total(); requires(xs.length === 1 && xs[0]!.kind === "dot"); ensures((r) => r); const s = last(xs); return s !== undefined && s.kind === "dot"; };
export const bad_ensures_maybeUnion = (xs: Shape[]): boolean => { total(); requires(xs.length === 1); ensures((r) => r); const s = last(xs); return s !== undefined && s.kind === "dot"; };
export const ok_notANumber = (): boolean => { total(); ensures((r) => r); return Number.isNaN(first([NaN])); };
export const bad_ensures_notANumber = (x: number): number => { total(); ensures((r) => r === x); return same(x); };
export const bad_assert_notANumber = (x: number): void => { total(); const y = same(x); assert(y === x); };
export const bad_assert_contradiction = (): void => { total(); const y = same(NaN); assert(false); };
export const bad_assert_zero = (): void => { total(); const y = same(-0.5 * 0); assert(false); };
export const ok_put = (): int => { total(); ensures((r) => r === 7); const xs = [1, 2]; put(xs, 0, 5); return xs[0]! + xs[1]!; };
export const bad_ensures_putForgets = (): int => { total(); ensures((r) => r === 1); const xs = [1, 2]; put(xs, 0, 5); return xs[0]!; };
export const ok_boxed = (s: string): string => { total(); ensures((r) => r === s); return boxed(s).value; };
export const ok_setBox = (b: Box<Item>): void => { total(); modifies(b); ensures(() => b.value.price === 3 && b.n === old(b).n); setBox(b, { price: 3, name: "" }); };
export const bad_ensures_setBox = (b: Box<Item>): void => { total(); modifies(b); ensures(() => b.value.price === old(b).value.price); setBox(b, { price: 3, name: "" }); };
export const ok_pair = (): int => { total(); ensures((r) => r === 3); const p = pair("abc", 3); return p.b; };
export const ok_pick = (c: boolean): string => { total(); ensures((r) => r === (c ? "a" : "b")); return pick(c, "a", "b"); };
export const ok_written = (): int[] => { total(); ensures((r) => r.length === 0); return none<int>(); };
export const ok_wanted = (): Item[] => { total(); ensures((r) => r.length === 0); return none(); };
export const no_unclear = (): int => { total(); const xs = none(); return xs.length; };
export const ok_orElse = (x: int | undefined): int => { total(); ensures((r) => implies(x === undefined, r === 4)); return orElse(x, 4); };
export const ok_orElseUnion = (x: Shape | undefined): boolean => { total(); requires(x === undefined); ensures((r) => r); return orElse(x, { kind: "dot" }).kind === "dot"; };
export const no_undefined = (xs: (int | undefined)[]): boolean => { total(); requires(xs.length > 0); return last(xs) === undefined; };
export const no_null = (x: string | null): boolean => { total(); return same(x) === null; };
`), []));

test("objects passed as a type parameter cannot change unseen", async () => assert.deepEqual(await mismatches(`${LIB}
export const no_result = (): int => { total(); ensures((r) => r === 1); const p: Item = { price: 1, name: "" }; const q = same(p); p.price = 2; return q.price; };
export const no_wrapped = (): int => { total(); ensures((r) => r === 1); const p: Item = { price: 1, name: "" }; const q = wrap(p); p.price = 2; return q[0]!.price; };
export const no_boxed = (): int => { total(); ensures((r) => r === 1); const p: Item = { price: 1, name: "" }; const q = boxed(p); p.price = 2; return q.value.price; };
export const no_newBox = (): int => { total(); ensures((r) => r === 1); const p: Item = { price: 1, name: "" }; const q = newBox(p); p.price = 2; return q.value.price; };
export const no_newBoxOther = (p: Item): int => { total(); requires(p.price === 1); ensures((r) => r === 1); const q = newBox(p); q.value.price = 2; return p.price; };
export const no_put = (xs: Item[]): int => { total(); modifies(xs); requires(xs.length > 0); ensures((r) => r === 1); const p: Item = { price: 1, name: "" }; put(xs, 0, p); p.price = 2; return xs[0]!.price; };
export const no_setBox = (b: Box<Item>): int => { total(); modifies(b); const p: Item = { price: 1, name: "" }; setBox(b, p); p.price = 2; return b.value.price; };
export const no_setBoxOld = (): int => { total(); ensures((r) => r === 2); const p: Item = { price: 1, name: "" }; const b: Box<Item> = { value: p, n: 0 }; setBox(b, { price: 5, name: "" }); p.price = 2; return p.price; };
const both = <T>(xs: T[], ys: T[]): void => { total(); modifies(xs); requires(xs.length > 0); ensures(() => xs.length === old(xs).length - 1); const x = xs.pop(); };
export const bad_alias_same = (): void => { total(); const ys = [1]; both(ys, ys); };
export const ok_plain = (p: Item): int => { total(); ensures((r) => r === p.price); return same(p).price; };
`), []));

test("generic spec functions", async () => assert.deepEqual(await mismatches(`${LIB}
const countTo = <T>(xs: readonly T[], x: T, n: int): int => { spec(); decreases(n); return n <= 0 ? 0 : countTo(xs, x, n - 1) + (xs[n - 1]! === x ? 1 : 0); };
const sizeTo = <T>(g: readonly (readonly T[])[], n: int): int => { spec(); decreases(n); return n <= 0 ? 0 : sizeTo(g, n - 1) + g[n - 1]!.length; };
export const bad_decreases_forever = <T>(xs: readonly T[], n: int): int => { spec(); decreases(n); return bad_decreases_forever(xs, n + 1); };
export const ok_general = <T>(x: T): T[] => { total(); ensures((r) => countTo(r, x, 1) === 1); return [x]; };
export const ok_int = (): int[] => { total(); ensures((r) => countTo(r, 4, 2) === 2 && countTo(r, 5, 2) === 0); return [4, 4]; };
export const bad_ensures_int = (): int[] => { total(); ensures((r) => countTo(r, 4, 2) === 1); return [4, 4]; };
export const ok_text = (): string[] => { total(); ensures((r) => countTo(r, "a", 2) === 1); return ["a", "b"]; };
export const ok_rows = (a: int[], b: int[]): int[][] => { total(); ensures((r) => sizeTo(r, 2) === a.length + b.length); return [a, b]; };
const counted = <T>(x: T): T[] => { total(); ensures((r) => r.length === 1 && countTo(r, x, 1) === 1); return [x]; };
export const ok_carried = (x: int): int[] => { total(); ensures((r) => countTo(r, x, 1) === 1); return counted(x); };
`), []));

test("functions that take and give a type parameter", async () => assert.deepEqual(await mismatches(`${LIB}
const mapped = <T, U>(xs: readonly T[], f: (x: T) => U): U[] => { total(); fresh(); ensures((r) => r.length === xs.length && forall(0, xs.length, (i) => r[i]! === f(xs[i]!))); const out: U[] = []; for (const x of xs) { invariant(out.length === index() && forall(0, index(), (i) => out[i]! === f(xs[i]!))); out.push(f(x)); } return out; };
const found = <T>(xs: readonly T[], p: (x: T) => boolean): T | undefined => { total(); ensures((r) => r === undefined || p(r)); ensures((r) => implies(r === undefined, forall(0, xs.length, (i) => !p(xs[i]!)))); for (const x of xs) { invariant(forall(0, index(), (i) => !p(xs[i]!))); if (p(x)) return x; } return undefined; };
const has = <T>(xs: readonly T[], x: T, eq: (a: T, b: T) => boolean): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => eq(xs[i]!, x))); for (const y of xs) { invariant(forall(0, index(), (i) => !eq(xs[i]!, x))); if (eq(y, x)) return true; } return false; };
export const ok_int = (xs: int[]): boolean[] => { total(); ensures((r) => r.length === xs.length && forall(0, xs.length, (i) => r[i]! === (xs[i]! > 2))); return mapped(xs, (x) => x > 2); };
export const bad_ensures_int = (xs: int[]): boolean[] => { total(); requires(xs.length > 0); ensures((r) => r[0]! === (xs[0]! > 3)); return mapped(xs, (x) => x > 2); };
export const ok_prices = (xs: Item[]): int[] => { total(); ensures((r) => r.length === xs.length && forall(0, xs.length, (i) => r[i]! === xs[i]!.price)); return mapped(xs, (x) => x.price); };
export const ok_make = (xs: int[]): Item[] => { total(); requires(xs.length > 0); ensures((r) => r[0]!.price === xs[0]! && r[0]!.name === "n"); return mapped(xs, (x) => ({ price: x, name: "n" })); };
export const ok_found = (xs: Item[]): int => { total(); ensures((r) => r > 4); const x = found(xs, (i) => i.price > 4); return x === undefined ? 5 : x.price; };
export const bad_ensures_found = (xs: Item[]): int => { total(); ensures((r) => r > 5); const x = found(xs, (i) => i.price > 4); return x === undefined ? 6 : x.price; };
export const ok_foundUnion = (xs: Shape[]): int => { total(); ensures((r) => r > 1 || r === 0); const x = found(xs, (s) => s.kind === "box" && s.size > 1); return x === undefined || x.kind === "dot" ? 0 : x.size; };
export const ok_has = (xs: string[]): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => xs[i]! === "a")); return has(xs, "a", (p, q) => p === q); };
export const ok_hasItem = (xs: Item[], y: Item): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => xs[i]!.name === y.name)); return has(xs, y, (p, q) => p.name === q.name); };
export const no_capture = (xs: int[]): int => { total(); requires(xs.length > 0); ensures((r) => r === 1); const p: Item = { price: 1, name: "" }; const ys = mapped(xs, (x) => p); p.price = 2; return ys[0]!.price; };
export const no_giveBack = (f: (p: Item) => Item): int => { total(); const p: Item = { price: 1, name: "" }; const q = f(p); p.price = 2; return q.price; };
export const ok_giveBackCopy = (f: (p: Item) => Item): int => { total(); ensures((r) => r === f({ price: 1, name: "" }).price); const p: Item = { price: 1, name: "" }; const q = f({ ...p }); p.price = 2; return q.price; };
const isBig = (p: Item): boolean => { total(); ensures((r) => r === (p.price > 9)); return p.price > 9; };
export const ok_named = (xs: Item[]): boolean => { total(); ensures((r) => implies(!r, forall(0, xs.length, (i) => xs[i]!.price <= 9))); return found(xs, isBig) !== undefined; };
export const no_namedGeneric = (xs: int[]): int[] => { total(); return mapped(xs, same); };
`), []));

test("a counterexample with values of an unknown type", async () => {
  const r = await check(`export const f = <T>(x: T, y: T): T => { total(); ensures((r) => r === x); return y; };`);
  const g = fn(r, "f").goals.find((x) => x.status !== "proved")!;
  assert.match(g.counterexample!.find((v) => v.label === "x")!.value, /^T#\d+$/);
  assert.equal(g.inputs, undefined);
});

test("the library works on any type", async () => {
  const r = await check(`import { chunk, concat, countIf, flatten, minBy, removeAt, reverse, take, uniqueBy, zipWith } from "tsproof/std";
interface Item { price: int; name: string }
export const cheapest = (xs: Item[]): Item => { total(); requires(xs.length > 0); ensures((r) => forall(0, xs.length, (i) => r.price <= xs[i]!.price)); return minBy(xs, (x) => x.price); };
export const two = (xs: Item[]): Item[] => { total(); requires(xs.length > 2); ensures((r) => r.length === 2 && r[1]!.name === xs[1]!.name); return take(xs, 2); };
export const words = (): string[] => { total(); ensures((r) => r.length === 3 && r[2]! === "c"); return concat(["a", "b"], ["c"]); };
export const pages = (xs: string[]): string[][] => { total(); requires(xs.length === 5); ensures((r) => r.length === 3 && r[2]![0]! === xs[4]!); return chunk(xs, 2); };
export const joined = (a: Item[], b: Item[]): Item[] => { total(); requires(a.length < 9 && b.length < 9 && a.length > 0); ensures((r) => r.length === a.length + b.length); return concat(a, b); };
export const backwards = (xs: Item[]): void => { total(); modifies(xs); requires(xs.length > 0); ensures(() => xs[0]!.price === old(xs)[xs.length - 1]!.price); reverse(xs); };
export const labels = (xs: Item[], ns: int[]): string[] => { total(); requires(xs.length === ns.length); ensures((r) => r.length === xs.length && forall(0, r.length, (i) => r[i]! === (ns[i]! > 1 ? xs[i]!.name : ""))); return zipWith(xs, ns, (x, n) => (n > 1 ? x.name : "")); };
export const bad = (xs: Item[]): int => { total(); ensures((r) => r < xs.length); return countIf(xs, (x) => x.price > 3); };
`);
  assert.deepEqual(r.errors, []);
  for (const f of r.functions) assert.equal(f.status, f.name === "bad" ? "failed" : "verified", `${f.name}: ${f.error?.message ?? JSON.stringify(f.goals.filter((g) => g.status !== "proved").map((g) => g.message))}`);
});
