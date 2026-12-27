// split and join, and numbers that meet a length or are rounded.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("split and join", async () => assert.deepEqual(await mismatches(`
export const ok_split = (s: string): string[] => { total(); fresh(); ensures((r) => r.join(",") === s && forall(0, r.length, (i) => !r[i]!.includes(","))); return s.split(","); };
export const ok_replace = (s: string): string => { total(); ensures((r) => s.includes(",") || r === s); return s.split(",").join(";"); };
export const bad_ensures_same = (s: string): string => { total(); ensures((r) => r === s); return s.split(",").join(";"); };
export const bad_argument_empty = (s: string, sep: string): string[] => { total(); return s.split(sep); };
export const ok_literal = (): string => { total(); ensures((r) => r === "a-b-c"); return ["a", "b", "c"].join("-"); };
export const ok_empty = (): string => { total(); ensures((r) => r === ""); const xs: string[] = []; return xs.join("-"); };
export const ok_default = (a: string, b: string): string => { total(); ensures((r) => r === a + "," + b); return [a, b].join(); };
export const ok_push = (xs: string[], x: string): void => { total(); modifies(xs); requires(xs.length > 0 && xs.length < 100); ensures(() => xs.join(" ") === T.old(xs).join(" ") + " " + x); xs.push(x); };
export const bad_ensures_push = (xs: string[], x: string): void => { total(); modifies(xs); requires(xs.length < 100); ensures(() => xs.join(" ") === T.old(xs).join(" ") + " " + x); xs.push(x); };
export const bad_ensures_overwrite = (xs: string[]): void => { total(); modifies(xs); requires(xs.length > 0); ensures(() => xs.join(" ") === T.old(xs).join(" ")); xs[0] = "q"; };
export const bad_ensures_false = (s: string): void => { total(); ensures(() => 1 > 2); const p = s.split("ab"); p.push("x"); const q = p.join("ab"); const z = q.split("ab"); };
export const bad_ensures_count = (s: string): int => { total(); ensures((r) => r === 2); return s.split(",").length; };
export const no_ints = (xs: int[]): string => { total(); return xs.join(","); };
export const no_inside = (xss: string[]): void => { total(); ensures(() => forall(0, 2, (i) => xss.join(",") === "")); };
export const ok_build = (xs: readonly string[]): string => { total(); ensures((r) => implies(xs.length === 0, r === "")); return xs.join("/"); };
`, 5000), []));

test("numbers", async () => assert.deepEqual(await mismatches(`
export const ok_average = (): number => { total(); ensures((r) => r === 2); const xs: number[] = [1.5, 2.5]; return (xs[0]! + xs[1]!) / xs.length; };
export const ok_averageOf = (xs: readonly number[]): number => { total(); requires(xs.length > 0); ensures((r) => Object.is(r, xs[0]! / xs.length)); return xs[0]! / xs.length; };
export const ok_text = (s: string): number => { total(); ensures((r) => r >= 0.5); return s.length + 0.5; };
export const no_int = (x: number, n: int): number => { total(); return x / n; };
export const no_field = (x: number, o: { length: int }): number => { total(); return x / o.length; };
export const ok_half = (): number => { total(); ensures((r) => Object.is(r, -2)); return Math.round(-2.5); };
export const ok_zero = (): number => { total(); ensures((r) => Object.is(r, -0.0)); return Math.round(-0.5); };
export const ok_almost = (): number => { total(); ensures((r) => Object.is(r, 0.0)); return Math.round(0.49999999999999994); };
export const bad_ensures_zero = (x: number): number => { total(); requires(x > -0.5 && x < 0.5); ensures((r) => Object.is(r, 0.0)); return Math.round(x); };
export const ok_nan = (): number => { total(); ensures((r) => Object.is(r, 0.0 / 0.0)); return Math.round(0.0 / 0.0); };
export const bad_ensures_same = (x: number): boolean => { total(); ensures((r) => r === (x === x)); return Object.is(x, 0.0 / 0.0); };
export const no_isInt = (x: int): boolean => { total(); return Object.is(x, x); };
`, 5000), []));
