// Values of unknown type: only what was tested is known about them.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("unknown values and type guards", async () => assert.deepEqual(await mismatches(`
interface User { name: string; age: number }
export const ok_isString = (x: unknown): x is string => { total(); ensures((r) => r === (typeof x === "string")); return typeof x === "string"; };
export const bad_ensures_isString = (x: unknown): x is string => { total(); ensures((r) => r === (typeof x === "string")); return typeof x === "number"; };
export const ok_text = (x: unknown, other: string): string => { total(); ensures((r) => r === (typeof x === "string" ? x : other)); return typeof x === "string" ? x : other; };
export const ok_guarded = (x: unknown): string => { total(); return ok_isString(x) ? x : ""; };
export const liar = (x: unknown): x is string => { total(); ensures((r) => r === (typeof x === "number")); return typeof x === "number"; };
export const bad_type_liar = (x: unknown): string => { total(); return liar(x) ? x : ""; };
export const no_cast = (x: unknown): string => { total(); return x as string; };
export const ok_number = (x: unknown): number => { total(); ensures((r) => r >= 0); return typeof x === "number" && x >= 0 ? x : 0; };
export const bad_ensures_nan = (x: unknown): number => { total(); ensures((r) => r >= 0 || r <= 0); return typeof x === "number" ? x : 0; };
export const ok_null = (x: unknown): boolean => { total(); ensures((r) => r === (x === null)); return typeof x === "object" && !(typeof x === "object" && x !== null); };
export const bad_ensures_nullIsObject = (x: unknown): boolean => { total(); requires(typeof x === "object"); ensures((r) => r); return x !== null; };
export const ok_kinds = (x: unknown): boolean => { total(); ensures((r) => r); const k = typeof x; return k === "number" || k === "string" || k === "boolean" || k === "undefined" || k === "object" || k === "function" || k === "symbol" || k === "bigint"; };
export const bad_ensures_function = (x: unknown): boolean => { total(); ensures((r) => r); return typeof x !== "function"; };
export const ok_pass = (): string => { total(); ensures((r) => r === "ab"); return ok_text("a", "z") + ok_text(3, "b"); };
export const ok_undef = (): string => { total(); ensures((r) => r === "zz"); return ok_text(undefined, "z") + ok_text(null, "z"); };
export const no_object = (u: User): string => { total(); return ok_text(u, "z"); };
export const no_int = (n: int): string => { total(); return ok_text(n, "z"); };
export const ok_array = (x: unknown): boolean => { total(); ensures((r) => implies(r, typeof x !== "string" && x !== null)); return Array.isArray(x); };
export const bad_ensures_array = (x: unknown): boolean => { total(); requires(typeof x === "object" && x !== null); ensures((r) => r); return Array.isArray(x); };
export const bad_type_items = (x: unknown): int => { total(); return Array.isArray(x) ? x.length : 0; };
export const ok_or = (x: int[] | string): int => { total(); return Array.isArray(x) ? x.length : 1; };
export const no_same = (x: unknown, y: unknown): boolean => { total(); return x === y; };
export const ok_vsText = (x: unknown): boolean => { total(); ensures((r) => implies(r, typeof x === "string")); return x === "yes"; };
const id = <V>(x: V): V => { total(); ensures((r) => r === x); return x; };
export const no_generic = (x: unknown): boolean => { total(); return typeof id(x) === "string"; };
export const no_asserts = (x: unknown): asserts x is string => { total(); if (typeof x !== "string") throw new Error("a"); };
export const ok_list = (xs: readonly unknown[]): int => { total(); ensures((r) => 0 <= r && r <= xs.length); let n = 0; for (const x of xs) { invariant(0 <= n && n <= index()); if (typeof x === "string") n++; } return n; };
export const bad_ensures_false = (x: unknown, y: unknown): void => { total(); ensures(() => 1 > 2); const a = typeof x, b = Array.isArray(y); };
export const no_any = (x: any): int => { total(); return 1; };
export const ok_filter = (xs: readonly unknown[]): unknown[] => { total(); fresh(); ensures((r) => r.length <= xs.length); return xs.filter((x) => x !== null); };
export const no_filterKind = (xs: readonly unknown[]): unknown[] => { total(); fresh(); return xs.filter((x) => typeof x === "object"); };
export const ok_orZero = (x: number | undefined): number => { total(); ensures((r) => implies(x === undefined, Object.is(r, 0))); return x === undefined ? 0 : x; };
`), []));
