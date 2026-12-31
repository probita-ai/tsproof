import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("contracts that promise nothing are refused, and ones that say something are not", async () => {
  assert.deepEqual(await mismatches(`
interface Box { n: int }
export const bad_trivial_same = (a: int): int => { total(); ensures((r) => r === r); return a; };
export const bad_trivial_type = (xs: int[]): int[] => { total(); fresh(); ensures((r) => r.length >= 0); return [1]; };
export const bad_trivial_bool = (a: int): boolean => { total(); ensures((r) => r || !r); return a > 0; };
export const bad_trivial_given = (a: int): int => { total(); requires(a > 0); ensures(() => a > 0); return a; };
export const bad_trivial_both = (a: int): int => { total(); ensures((r) => r >= r); ensures((r) => r <= r); return a; };
export const bad_trivial_changed = (b: Box): void => { total(); modifies(b); requires(b.n < 9); ensures(() => b.n === b.n); b.n = b.n + 1; };
export const bad_trivial_before = (b: Box): void => { total(); modifies(b); requires(b.n < 9); ensures(() => old(b.n) < 9); b.n = b.n + 1; };
export const ok_nan = (a: number): number => { total(); requires(a === a); ensures((r) => r === r); return a; };
export const ok_oneSaysMore = (xs: int[]): int => { total(); ensures((r) => r >= 0); ensures((r) => r === r); return xs.length; };
export const ok_none = (a: int): int => { total(); return a; };
export const ok_fact = (a: int): void => { total(); requires(a > 1 && a < 1000); ensures(() => a * a > a); };
export const ok_changed = (b: Box): void => { total(); modifies(b); requires(b.n < 9); ensures(() => b.n > old(b.n)); b.n = b.n + 1; };
export const ok_unchanged = (b: Box): void => { total(); modifies(b); ensures(() => b.n === old(b.n)); };
export const ok_order = (xs: int[]): void => { total(); modifies(xs); requires(xs.length === 1); ensures(() => forall(0, xs.length, (i) => xs[i]! === 7)); xs[0] = 7; };`), []);
});

test("the result in a contract can have its type, which must be the return type", async () => {
  assert.deepEqual(await mismatches(`
interface Box { n: int; tags: string[] }
class Counter { n: int; constructor(n: int) { total(); ensures(() => this.n === n); this.n = n; } get(): int { total(); ensures((r: int) => r === this.n); return this.n; } no_wrong(): int { total(); ensures((r: string) => r === "a"); return this.n; } }
export const ok_int = (a: int): int => { total(); ensures((r: int) => r === a); return a; };
export const ok_any = (a: int): int => { total(); ensures((r: any) => r === a); return a; };
export const ok_inner = (xs: int[]): int[] => { total(); fresh(); ensures((r: int[]) => r.length === xs.length && r.every((y, i) => y === xs[i]!)); return xs.slice(); };
export const ok_readonly = (xs: readonly int[]): readonly int[] => { total(); ensures((r: readonly int[]) => r.length === xs.length); return xs; };
export const ok_record = (b: Box): Box => { total(); ensures((r: Box) => r.n === b.n && r.tags.length === b.tags.length); return b; };
export const ok_maybe = (xs: int[]): int | undefined => { total(); ensures((r: int | undefined) => r === (xs.length === 0 ? undefined : xs[0]!)); return xs.length === 0 ? undefined : xs[0]!; };
export const ok_map = (k: string): Map<string, int> => { total(); fresh(); ensures((r: Map<string, int>) => r.get(k) === 1 && forall(r, (x) => x === k)); const m = new Map<string, int>(); m.set(k, 1); return m; };
export const ok_guard = (x: unknown): x is string => { total(); ensures((r: boolean) => r === (typeof x === "string")); return typeof x === "string"; };
export const ok_generic = <T>(x: T, c: boolean): T => { total(); ensures((r: T) => r === x); return x; };
export const ok_average = (xs: number[]): number => { total(); requires(xs.length > 0); ensures((r: number) => Object.is(r, xs[0]! / xs.length)); return xs[0]! / xs.length; };
export const ok_later = async (a: int): Promise<int> => { total(); ensures((r: int) => r === a); return a; };
export const bad_ensures_int = (a: int): int => { total(); ensures((r: int) => r > a); return a; };
export const no_string = (a: int): int => { total(); ensures((r: string) => r === "a"); return a; };
export const no_number = (a: int): int => { total(); ensures((r: number) => r === a); return a; };
export const no_wider = (a: int): int => { total(); ensures((r: int | string) => r === a); return a; };
export const no_unknown = (a: int): int => { total(); ensures((r: unknown) => r === a); return a; };
export const no_narrower = (a: int): int | undefined => { total(); ensures((r: int) => r === a); return a; };
export const no_generic = <T, U>(x: T, y: U): T => { total(); ensures((r: U) => r === y); return x; };
export const no_promise = async (a: int): Promise<int> => { total(); ensures((r: Promise<int>) => true); return a; };
export const no_void = (a: int): void => { total(); ensures((r: int) => r > a); };
export const no_default = (a: int): int => { total(); ensures((r: int = 5) => r === a); return a; };
export const no_parts = (b: Box): Box => { total(); ensures(({ n }: Box) => n === b.n); return b; };`), []);
});

test("the compiler finds a mistake in a contract whose result has its type", async () => {
  const errors = await mismatches(`export const f = (a: int): int => { total(); ensures((r: int) => r === "a" || r >= a); return a; };`);
  assert.match(errors.join(), /TS2367/);
});

test("a spec function that never calls itself can be looked into, and also be left alone", async () => {
  const table = "ÀÁÂÃÄÅÇÈÉÊËÌÍÎÏÐÑÒÓÔÕÖØÙÚÛÜÝàáâãäåçèéêëìíîïðñòóôõöøùúûüýÿĀāĂăĄąĆćĈĉĊċČčĎďĐđĒēĔĕĖėĘęĚěĜĝĞğĠġĢģĤĥĦħĨĩĪīĬĭĮįİı";
  const body = `c !== "" && TABLE.includes(c) ? TABLE.charAt(TABLE.length - 1 - TABLE.indexOf(c)) : c`;
  assert.deepEqual(await mismatches(`
const TABLE = "${table}";
const other = (c: string): string => { spec(); return ${body}; };
const others = (t: string, n: int): string => { spec(); decreases(n); return n <= 0 ? "" : others(t, n - 1) + other(t.charAt(n - 1)); };
export const ok_one = (c: string): string => { total(); ensures((r: string) => r === other(c)); return ${body}; };
export const ok_all = (t: string): string => { total(); ensures((r: string) => r === others(t, t.length)); let out = ""; for (let i = 0; i < t.length; i++) { invariant(0 <= i && i <= t.length); invariant(out === others(t, i)); decreases(t.length - i); out = out + ok_one(t.charAt(i)); } return out; };
const twice = (n: int): int => { spec(); return n * 2; };
const four = (n: int): int => { spec(); return twice(twice(n)); };
export const ok_nested = (n: int): int => { total(); requires(0 <= n && n < 1000); ensures((r: int) => r === four(n)); return n * 4; };
export const bad_ensures_nested = (n: int): int => { total(); requires(0 <= n && n < 1000); ensures((r: int) => r === four(n)); return n * 3; };
export const bad_ensures_mixed = (t: string): string => { total(); ensures((r: string) => r === others(t, t.length)); return t; };
const f = (n: int): int => { spec(); return 1; };
const f1 = (n: int): int => { spec(); return f(n) + 1; };
export const ok_names = (n: int): int => { total(); ensures((r: int) => r === f1(n)); return 2; };
export const bad_ensures_names = (n: int): int => { total(); ensures((r: int) => r === f1(n)); return 1; };`), []);
});

test("a contract learns nothing from a value that is not what it is read as", async () => {
  assert.deepEqual(await mismatches(`
export const bad_ensures_field = (x: int): int | string => { total(); ensures((r) => r === x && r.length >= 0); return x; };
export const ok_tested = (x: int): int | string => { total(); ensures((r: int | string) => typeof r === "string" ? r.length >= 0 : r === x); return x; };
export const ok_untyped = (x: int): int | string => { total(); ensures((r) => typeof r === "string" ? r.length >= 0 : r === x); return x; };
export const no_claimed = (x: unknown): unknown => { total(); requires(Array.isArray(x)); ensures((r: unknown) => Array.isArray(r) && r.every((y: unknown): y is string => true) && forall(0, r.length, (i) => r[i]!.length >= 0)); return x; };
export const no_claimedUnion = (xs: (int | string)[]): (int | string)[] => { total(); requires(xs.length === 1); ensures((r: (int | string)[]) => r.length === 1 && r.every((y): y is string => true) && r[0]!.length >= 0); return xs; };
export const no_claimedInAssert = (xs: (int | string)[]): int => { total(); requires(xs.length === 1); assert(xs.every((y): y is string => true)); return 1; };
export const no_parameter = (x: unknown, test: (v: unknown) => v is string): unknown => { total(); requires(test(x)); ensures((r: unknown) => test(r) && r.length >= 0); return x; };
export const ok_inferred = (xs: unknown[]): boolean => { total(); ensures((r: boolean) => r === xs.every((y) => typeof y === "string")); return xs.every((y) => typeof y === "string"); };
export const ok_guardInCode = (xs: (int | string)[]): int => { total(); ensures((r: int) => r >= 0); return xs.length > 0 && xs.every((y): y is string => typeof y === "string") ? xs[0]!.length : 0; };
export const bad_type_guardInCode = (xs: (int | string)[]): int => { total(); ensures((r: int) => r >= 0); return xs.length > 0 && xs.every((y): y is string => true) ? xs[0]!.length : 0; };
export const no_cloneList = (x: unknown): boolean => { total(); if (Array.isArray(x) && x.every((y: unknown) => typeof y === "string")) { const xs: string[] = x; const c = structuredClone(xs); return true; } return true; };
export const ok_cloneList = (xs: string[]): string[] => { total(); fresh(); ensures((r: string[]) => r.length === xs.length); return structuredClone(xs); };
export const ok_order = (x: int): int | string => { total(); ensures((r: string | int) => r === x); return x; };`), []);
});
