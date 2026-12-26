import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const TYPES = `
interface P { x: int; y: int }
interface Deep { p?: P; items: int[]; note: string | null }
`;

test("destructuring", async () => {
  assert.deepEqual(await mismatches(`${TYPES}
export const ok_object = (p: P): int => { total(); ensures((r) => r === p.y); const { x, y } = p; return y; };
export const bad_ensures_object = (p: P): int => { total(); ensures((r) => r === p.x); const { x, y } = p; return y; };
export const ok_renamed = (p: P): int => { total(); ensures((r) => r === p.x); const { x: y } = p; return y; };
export const ok_array = (xs: int[]): int => { total(); requires(xs.length >= 2); ensures((r) => r === xs[1]!); const [, b] = xs; return b!; };
export const bad_bounds_array = (xs: int[]): int => { total(); requires(xs.length >= 1); const [a, b] = xs; return a!; };
export const ok_arrayDefault = (xs: int[]): int => { total(); ensures((r) => r === (xs.length > 0 ? xs[0]! : 7)); const [a = 7] = xs; return a; };
export const bad_ensures_arrayDefault = (xs: int[]): int => { total(); ensures((r) => r === xs[0]!); const [a = 7] = xs; return a; };
export const ok_default = (d: { a?: int }): int => { total(); ensures((r) => implies(d.a === undefined, r === 3)); const { a = 3 } = d; return a; };
export const bad_ensures_default = (d: { a?: int }): int => { total(); ensures((r) => r === 3); const { a = 3 } = d; return a; };
export const ok_defaultLazy = (d: { a?: int }, xs: int[]): int => { total(); requires(d.a !== undefined || xs.length > 0); const { a = xs[0]! } = d; return a; };
export const bad_bounds_defaultEager = (d: { a?: int }, xs: int[]): int => { total(); requires(d.a === undefined || xs.length > 0); const { a = xs[0]! } = d; return a; };
export const bad_type_nullDefault = (d: Deep): string => { total(); const { note = "x" } = d; return note!; };
export const ok_nested = (d: { p: P }): int => { total(); ensures((r) => r === d.p.y); const { p: { y } } = d; return y; };
export const ok_copy = (p: P): int => { total(); ensures((r) => r === 1); const q = { ...p }; q.x = 1; const { x } = q; q.x = 2; return x; };
export const ok_alias = (): int => { total(); ensures((r) => r === 5); const d = { items: [1] }; const { items } = d; items[0] = 5; return d.items[0]!; };
export const bad_ensures_alias = (): int => { total(); ensures((r) => r === 1); const d = { items: [1] }; const { items } = d; items[0] = 5; return d.items[0]!; };
export const bad_type_maybe = (p: P | undefined): int => { total(); const { x } = p!; return x; };
export const ok_length = (s: string): int => { total(); ensures((r) => r === s.length); const { length } = s; return length; };
`), []);
});

test("optional chaining", async () => {
  assert.deepEqual(await mismatches(`${TYPES}
export const ok_or = (p: P | undefined): int => { total(); ensures((r) => r === (p === undefined ? 0 : p.x)); return p?.x ?? 0; };
export const bad_ensures_or = (p: P | undefined): int => { total(); ensures((r) => r !== 0); return p?.x ?? 0; };
export const ok_null = (p: P | null): boolean => { total(); ensures((r) => r === (p === null)); return p?.x === undefined; };
export const bad_ensures_nullIsUndefined = (p: P | null): boolean => { total(); ensures((r) => !r); return p?.x === undefined; };
export const ok_chain = (d: Deep | undefined): int => { total(); ensures((r) => implies(d !== undefined && d.p !== undefined, r === d!.p!.y)); return d?.p?.y ?? -1; };
export const ok_short = (d: { p: P } | undefined): int => { total(); ensures((r) => implies(d === undefined, r === 4)); return d?.p.y ?? 4; };
export const bad_type_notShort = (d: { p: P } | undefined): int => { total(); return (d?.p)!.y; };
export const bad_type_inner = (d: Deep | undefined): int => { total(); return d?.p!.y ?? 0; };
export const ok_index = (xs: int[] | undefined): int => { total(); requires(xs === undefined || xs.length > 0); return xs?.[0] ?? 0; };
export const bad_bounds_index = (xs: int[] | undefined): int => { total(); return xs?.[0] ?? 0; };
export const ok_indexLazy = (xs: int[] | undefined, ys: int[]): int => { total(); requires(xs === undefined || (ys.length > 0 && ys[0]! >= 0 && ys[0]! < xs.length)); return xs?.[ys[0]!] ?? 0; };
export const ok_length = (s: string | null): int => { total(); ensures((r) => r >= 0); return s?.length ?? 0; };
export const ok_contract = (p: P | undefined): boolean => { total(); ensures((r) => r === (p?.x === 3)); return p !== undefined && p.x === 3; };
export const ok_narrowed = (p: P | undefined): int => { total(); if (p?.x === 3) return p.y; return 0; };
`), []);
});

test("bitwise operators", async () => {
  assert.deepEqual(await mismatches(`
export const ok_mask = (a: int): int => { total(); ensures((r) => 0 <= r && r <= 255); return a & 255; };
export const ok_ring = (i: int): int => { total(); requires(i >= 0); ensures((r) => r === i % 8); return i & 7; };
export const ok_truncate = (a: int): int => { total(); requires(a >= -100 && a <= 100); ensures((r) => r === a); return a | 0; };
export const bad_ensures_truncate = (a: int): int => { total(); ensures((r) => r === a); return a | 0; };
export const ok_unsigned = (a: int): int => { total(); ensures((r) => r >= 0 && r < 4294967296); return a >>> 0; };
export const bad_ensures_signed = (a: int): int => { total(); ensures((r) => r >= 0); return a >> 0; };
export const ok_half = (lo: int, hi: int): int => { total(); requires(0 <= lo && lo <= hi && hi <= 1000); ensures((r) => lo <= r && r <= hi); return (lo + hi) >> 1; };
export const bad_ensures_double = (a: int): int => { total(); requires(a >= 0); ensures((r) => r === 2 * a); return a << 1; };
export const ok_and = (a: int, b: int): int => { total(); requires(a >= 0 && b >= 0 && b < 1000); ensures((r) => 0 <= r && r <= b); return a & b; };
export const ok_or = (a: int, b: int): int => { total(); requires(a >= 0 && a < 1000 && b >= 0 && b < 1000); ensures((r) => r >= a && r >= b); return a | b; };
export const ok_index = (xs: int[], i: int): int => { total(); requires(xs.length === 16); return xs[i & 15]!; };
export const bad_bounds_index = (xs: int[], i: int): int => { total(); requires(xs.length === 16); return xs[i & 31]!; };
export const ok_not = (a: int): int => { total(); requires(a >= 0 && a < 1000); ensures((r) => r === -a - 1); return ~a; };
export const ok_assign = (a: int): int => { total(); ensures((r) => 0 <= r && r < 16); let x = a; x >>>= 4; x &= 15; return x; };
export const ok_contract = (a: int): boolean => { total(); ensures((r) => r === ((a & 1) === 1)); return a % 2 !== 0; };
`), []);
});
