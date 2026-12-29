// Random values, comparing and merging objects, and numbers as text.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("random values", async () => assert.deepEqual(await mismatches(`
export const ok_range = (): number => { total(); ensures((r) => r >= 0 && r < 1); return Math.random(); };
export const bad_ensures_half = (): number => { total(); ensures((r) => r < 0.5); return Math.random(); };
export const bad_ensures_same = (): boolean => { total(); ensures((r) => r); return Math.random() === Math.random(); };
export const ok_dice = (): int => { total(); ensures((r) => 1 <= r && r <= 6); return Math.floor(Math.random() * 6) + 1; };
export const bad_ensures_dice = (): int => { total(); ensures((r) => 1 <= r && r <= 5); return Math.floor(Math.random() * 6) + 1; };
export const bad_ensures_low = (): int => { total(); ensures((r) => r > 1); return 1 + Math.floor(6 * Math.random()); };
export const ok_between = (lo: int, hi: int): int => { total(); requires(-1000 <= lo && lo <= hi && hi <= 1000); ensures((r) => lo <= r && r <= hi); return lo + Math.floor(Math.random() * (hi - lo + 1)); };
export const ok_sample = (xs: readonly string[]): string => { total(); requires(xs.length > 0); ensures((r) => exists(0, xs.length, (i) => xs[i]! === r)); return xs[Math.floor(Math.random() * xs.length)]!; };
export const bad_bounds_sample = (xs: readonly string[]): string => { total(); return xs[Math.floor(Math.random() * xs.length)]!; };
export const ok_zero = (): int => { total(); ensures((r) => r === 0); return Math.floor(Math.random() * 0); };
export const ok_negative = (): int => { total(); ensures((r) => -3 <= r && r <= 0); return Math.floor(Math.random() * -3); };
export const no_contract = (): int => { total(); ensures((r) => Math.random() < 1); return 1; };
export const no_inArrow = (xs: readonly int[]): int[] => { total(); return xs.map((x) => Math.floor(Math.random() * 3)); };
`), []));

test("a function whose result varies is not taken for a fixed one", async () => assert.deepEqual(await mismatches(`
const twice = (f: (x: int) => int, x: int): boolean => { total(); ensures((r) => r); return f(x) === f(x); };
const outside = (): int => { total(); trusted(); ensures((r) => r >= 0); return Date.now(); };
const roll = (x: int): int => { total(); ensures((r) => r >= 0); return Math.floor(Math.random() * 6); };
const viaRoll = (x: int): int => { total(); ensures((r) => r >= 0); return roll(x); };
const viaTrusted = (x: int): int => { total(); ensures((r) => r >= 0); return outside(); };
const fixed = (x: int): int => { total(); ensures((r) => r === 1); return 1; };
export const ok_fixed = (): boolean => { total(); ensures((r) => r); return twice(fixed, 1); };
export const no_random = (): boolean => { total(); ensures((r) => r); return twice(roll, 1); };
export const no_viaRandom = (): boolean => { total(); ensures((r) => r); return twice(viaRoll, 1); };
export const no_viaTrusted = (): boolean => { total(); ensures((r) => r); return twice(viaTrusted, 1); };
`), []));

test("equal contents", async () => assert.deepEqual(await mismatches(`
interface Point { x: int; y: int; label?: string }
interface Shape { at: Point; sizes: int[] }
class Box { constructor(public n: int) {} }
export const ok_copy = (p: Shape): Shape => { total(); fresh(); ensures((r) => T.equal(r, p)); return { at: { ...p.at }, sizes: p.sizes.slice() }; };
export const bad_ensures_deep = (p: Shape): Shape => { total(); ensures((r) => T.equal(r, p)); return { at: { ...p.at, x: 1 }, sizes: p.sizes }; };
export const bad_ensures_items = (xs: readonly int[]): int[] => { total(); ensures((r) => T.equal(r, xs)); return [...xs, 1]; };
export const ok_kept = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 0); ensures(() => T.equal(xs, old(xs))); const x = xs[0]!; xs[0] = 5; xs[0] = x; };
export const ok_literal = (): Point => { total(); ensures((r) => T.equal(r, { x: 1, y: 2 })); return { x: 1, y: 2 }; };
export const bad_ensures_optional = (): Point => { total(); ensures((r) => T.equal(r, { x: 1, y: 2 })); return { x: 1, y: 2, label: "a" }; };
export const ok_nan = (a: number): boolean => { total(); ensures((r) => implies(T.equal(a, NaN), !r)); return a === a; };
export const ok_map = (m: ReadonlyMap<string, int>): Map<string, int> => { total(); fresh(); ensures((r) => T.equal(r, m)); return new Map(m); };
export const bad_ensures_map = (m: ReadonlyMap<string, int>): Map<string, int> => { total(); fresh(); ensures((r) => T.equal(r, m)); const c = new Map(m); c.set("a", 1); return c; };
export const ok_generic = <V>(xs: readonly V[]): V[] => { total(); fresh(); ensures((r) => T.equal(r, xs)); return xs.slice(); };
export const bad_ensures_types = (a: int, b: string): boolean => { total(); ensures(() => T.equal<unknown>(a, b)); return true; };
export const bad_ensures_class = (a: Box, p: { n: int }): boolean => { total(); ensures(() => T.equal(a, p)); return true; };
export const no_inCode = (a: int): boolean => { total(); return T.equal(a, 1); };
`), []));

test("merging objects", async () => assert.deepEqual(await mismatches(`
interface A { x: int; y: int } interface B { y: int; z: int } interface C { y?: int }
export const ok_merge = (a: A, b: B): { x: int; y: int; z: int } => { total(); fresh(); ensures((r) => r.x === a.x && r.y === b.y && r.z === b.z); return { ...a, ...b }; };
export const bad_ensures_merge = (a: A, b: B): { x: int; y: int; z: int } => { total(); ensures((r) => r.y === a.y); return { ...a, ...b }; };
export const ok_defaults = (b: B): { x: int; y: int; z: int } => { total(); ensures((r) => r.x === 1 && r.y === b.y); return { x: 1, ...b }; };
export const ok_after = (a: A, b: B): { x: int; y: int; z: int } => { total(); ensures((r) => r.y === 5); return { ...a, ...b, y: 5 }; };
export const ok_apart = (a: A): int => { total(); ensures((r) => r === 1); const p = { x: 1, y: 1 }; const q = { ...p, ...a }; q.x = 9; return p.x; };
export const no_maybe = (a: A, c: C): { x: int; y: int | undefined } => { total(); return { ...a, ...c }; };
export const no_shared = (a: A): int => { total(); const p = { n: [1] }, q = { ...p, x: 1 }; const all = [q]; p.n[0] = 5; return all[0]!.n[0]!; };
`), []));

test("numbers as text", async () => assert.deepEqual(await mismatches(`
export const ok_literal = (): string => { total(); ensures((r) => r === "-12 0 true 7"); const a = -12, b = 0; return String(a) + " " + b.toString() + \` \${true} \${7}\`; };
export const ok_text = (n: int): string => { total(); ensures((r) => implies(n === -5, r === "n=-5") && implies(n === 120, r === "n=120")); return \`n=\${n}\`; };
export const ok_max = (): boolean => { total(); ensures((r) => r); const n = Number.MAX_SAFE_INTEGER; return String(n) === "9007199254740991"; };
export const ok_flag = (b: boolean): string => { total(); ensures((r) => r === (b ? "true" : "false")); return String(b); };
export const bad_ensures_text = (n: int): string => { total(); ensures((r) => r !== "7"); return String(n); };
export const no_double = (n: number): string => { total(); return String(n); };
export const no_radix = (n: int): string => { total(); return n.toString(2); };
export const no_array = (xs: readonly int[]): string => { total(); return xs.toString(); };
`), []));

test("structuredClone", async () => assert.deepEqual(await mismatches(`
interface Part { a: int; b: string } interface Doc { id: int; part: Part; tags: string[]; note?: string }
interface Two { x: Part; y: Part } interface Deep { first: Part; all: Part[] }
class K { constructor(public n: int) {} }
export const ok_copy = (d: Doc): Doc => { total(); fresh(); ensures((r) => equal(r, d)); return structuredClone(d); };
export const ok_apart = (d: Doc): Doc => { total(); requires(d.tags.length < 9); modifies(d); fresh(); ensures((r) => r.part.a === 5 && d.part.a === old(d.part.a) && d.id === old(d.id) && d.tags.length === old(d.tags).length); const c = structuredClone(d); c.part.a = 5; c.id = 1; c.tags.push("x"); return c; };
export const bad_ensures_apart = (d: Doc): int => { total(); ensures((r) => r === 5); const c = structuredClone(d); c.part.a = 5; return d.part.a; };
export const ok_list = (xs: readonly Part[]): Part[] => { total(); fresh(); ensures((r) => equal(r, xs)); return structuredClone(xs) as Part[]; };
export const no_two = (t: Two): Two => { total(); fresh(); return structuredClone(t); };
export const no_deep = (t: Deep): Deep => { total(); fresh(); return structuredClone(t); };
export const no_class = (k: K): int => { total(); const c = structuredClone(k); return c.n; };
export const no_any = <T>(x: T): T => { total(); return structuredClone(x); };
export const no_contract = (d: Doc): int => { total(); ensures((r) => structuredClone(d).id === r); return d.id; };
`.replaceAll("equal(", "T.equal(").replace("structuredClone(xs) as Part[]", "structuredClone([...xs])")), []));
