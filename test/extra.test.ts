// An object that passed a type guard can have more fields than its type says. Copying one is refused, also in another function.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { check, fn, mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const BOX = `
import { isEqual } from "tsproof/std";
interface Box { x: int }
const isBox = (v: unknown): v is Box => { total(); ensures((r: boolean) => r === (typeof v === "object" && v !== null && "x" in v && v.x === 1)); return typeof v === "object" && v !== null && "x" in v && v.x === 1; };
const isTexts = (v: unknown): v is string[] => { total(); ensures((r: boolean) => r === (Array.isArray(v) && forall(0, v.length, (i) => typeof v[i] === "string"))); if (!Array.isArray(v)) return false; for (const x of v) { invariant(forall(0, index(), (i) => typeof v[i] === "string")); if (typeof x !== "string") return false; } return true; };
`;

/** Each program has one function that must be refused, and it is the one that copies. */
const REFUSED: Record<string, string> = {
  "an argument": `
export const no_spread = (q: { x: int }): int => { total(); ensures((r: int) => r === 5); const o = { y: 5, ...q }; return o.y; };
export const ok_check = (v: unknown): int => { total(); return isBox(v) ? no_spread(v) : 5; };`,
  "two calls down": `
export const no_spread = (q: Box): int => { total(); const o = { y: 5, ...q }; return o.y; };
export const ok_between = (q: Box): int => { total(); return no_spread(q); };
export const ok_check = (v: unknown): int => { total(); return isBox(v) ? ok_between(v) : 5; };`,
  "compared": `
export const no_isOne = (q: Box): boolean => { total(); ensures((r: boolean) => r === (q.x === 1)); return isEqual(q, { x: 1 }); };
export const ok_check = (v: unknown): boolean => { total(); return isBox(v) ? no_isOne(v) : true; };`,
  "a result": `
const get = (v: unknown): Box | null => { total(); return isBox(v) ? v : null; };
export const no_copy = (v: unknown): int => { total(); const b = get(v); if (b === null) return 5; const c: Box = b, o = { y: 5, ...c }; return o.y; };`,
  "a result, then an argument": `
const get = (v: unknown): Box | null => { total(); return isBox(v) ? v : null; };
export const no_copy = (b: Box): Box => { total(); fresh(); return structuredClone(b); };
export const ok_both = (v: unknown): int => { total(); const b = get(v); return b === null ? 0 : no_copy(b).x; };`,
  "inside an object": `
export const no_copy = (p: { box: Box }): int => { total(); const o = { y: 5, ...p.box }; return o.y; };
export const ok_check = (v: unknown): int => { total(); return isBox(v) ? no_copy({ box: v }) : 5; };`,
  "inside an array": `
export const no_copy = (bs: readonly Box[]): int => { total(); requires(bs.length > 0); const o = { y: 5, ...bs[0]! }; return o.y; };
export const ok_check = (v: unknown): int => { total(); return isBox(v) ? no_copy([v]) : 5; };`,
  "inside a fresh array": `
const list = (v: unknown): Box[] => { total(); fresh(); const out: Box[] = []; if (isBox(v)) out.push(v); return out; };
export const no_copy = (v: unknown): int => { total(); const bs = list(v); if (bs.length === 0) return 5; const o = { y: 5, ...bs[0]! }; return o.y; };`,
  "put in an array that was given": `
const add = (v: unknown, bs: Box[]): void => { total(); modifies(bs); requires(bs.length < 5); if (isBox(v)) bs.push(v); };
export const no_copy = (v: unknown): int => { total(); const bs: Box[] = []; add(v, bs); if (bs.length === 0) return 5; const o = { y: 5, ...bs[0]! }; return o.y; };`,
  "given to a function parameter": `
const use = (v: unknown, f: (b: Box) => int): int => { total(); return isBox(v) ? f(v) : 5; };
export const no_copy = (v: unknown): int => { total(); return use(v, (b) => ({ y: 5, ...b }).y); };`,
  "given to a named function": `
const use = (v: unknown, f: (b: Box) => int): int => { total(); return isBox(v) ? f(v) : 5; };
export const no_copy = (b: Box): int => { total(); const o = { y: 5, ...b }; return o.y; };
export const ok_named = (v: unknown): int => { total(); return use(v, no_copy); };`,
  "kept in a class": `
class Shelf { box: Box; constructor(b: Box) { total(); this.box = b; } take(): Box { total(); return this.box; } }
const shelve = (v: unknown): Shelf | null => { total(); return isBox(v) ? new Shelf(v) : null; };
export const no_copy = (v: unknown): int => { total(); const s = shelve(v); if (s === null) return 5; const o = { y: 5, ...s.box }; return o.y; };`,
  "through an override": `
class A { read(b: Box): int { total(); return b.x; } }
class B extends A { override read(b: Box): int { total(); const o = { y: 5, ...b }; return o.y; } }
export const ok_read = (a: A, v: unknown): int => { total(); return isBox(v) ? a.read(v) : 5; };`,
  "a generic function in between": `
const same = <V>(x: V): V => { total(); return x; };
export const no_copy = (b: Box): int => { total(); const o = { y: 5, ...b }; return o.y; };
export const ok_check = (v: unknown): int => { total(); if (!isBox(v)) return 5; const b: Box = v; return no_copy(same(b)); };`,
  "an array that is cloned": `
export const no_clone = (xs: string[]): string[] => { total(); fresh(); return structuredClone(xs); };
export const ok_check = (v: unknown): int => { total(); return isTexts(v) ? no_clone(v).length : 0; };`,
  "awaited": `
const get = async (v: unknown): Promise<Box[]> => { total(); fresh(); const out: Box[] = []; if (isBox(v)) out.push(v); return out; };
export const no_copy = async (v: unknown): Promise<int> => { total(); const bs = await get(v); if (bs.length === 0) return 5; const o = { y: 5, ...bs[0]! }; return o.y; };`,
};
test("a checked value is not copied or compared in another function", async () => {
  const bad = await Promise.all(Object.entries(REFUSED).map(async ([what, code]) => {
    const r = await check(BOX + code), wrong = r.functions.filter((f) => f.status !== "verified" && f.status !== "conditional").map((f) => `${f.name}: ${f.error?.message ?? f.status}`);
    const right = wrong.length === 1 && /^(no_|B\.read)/.test(wrong[0]!) && /from an unknown value/.test(wrong[0]!);
    return right ? [] : [{ what, errors: r.errors, wrong }];
  }));
  assert.deepEqual(bad.flat(), []);
});

test("the message says where the value came from and which fields to write", async () => {
  const r = await check(`${BOX}
interface Item { id: int; name: string }
const isItem = (v: unknown): v is Item => { total(); ensures((r: boolean) => implies(r, typeof v === "object" && v !== null && "id" in v && typeof v.id === "number" && Number.isSafeInteger(v.id) && "name" in v && typeof v.name === "string")); return typeof v === "object" && v !== null && "id" in v && typeof v.id === "number" && Number.isSafeInteger(v.id) && "name" in v && typeof v.name === "string"; };
const copy = (i: Item): Item => { total(); fresh(); return { ...i }; };
export const load = (v: unknown): int => { total(); return isItem(v) ? copy(v).id : 0; };`);
  assert.match(fn(r, "copy").error!.message, /'load' got from an unknown value.*\{ id: x\.id, name: x\.name \}/);
  assert.equal(fn(r, "load").status, "conditional");
});

test("everything else is still allowed", async () => assert.deepEqual(await mismatches(`${BOX}
interface Settings { size: int; tags: string[] }
const isSettings = (v: unknown): v is Settings => { total(); ensures((r: boolean) => implies(r, typeof v === "object" && v !== null && "size" in v && typeof v.size === "number" && Number.isSafeInteger(v.size))); ensures((r: boolean) => implies(r, typeof v === "object" && v !== null && "tags" in v && Array.isArray(v.tags) && v.tags.every((t: unknown) => typeof t === "string"))); return typeof v === "object" && v !== null && "size" in v && typeof v.size === "number" && Number.isSafeInteger(v.size) && "tags" in v && Array.isArray(v.tags) && v.tags.every((t) => typeof t === "string"); };
const parse = (v: unknown): Settings => { total(); fresh(); if (!isSettings(v)) return { size: 1, tags: [] }; const tags: readonly string[] = v.tags; return { size: v.size, tags: tags.slice() }; };
const read = (s: Settings): int => { total(); return s.size; };
export const ok_larger = (s: Settings): Settings => { total(); fresh(); ensures((r: Settings) => r.size === 9 && T.equal(r.tags, s.tags)); const c = structuredClone(s); c.size = 9; return c; };
export const ok_flow = (v: unknown): int => { total(); const s = parse(v), l = ok_larger(s); return isEqual(s, l) ? read(l) : 0; };
export const ok_reads = (v: unknown): int => { total(); return isSettings(v) ? read(v) : 0; };
export const ok_wide = (b: Box): int => { total(); ensures((r: int) => r === 5); const o = { y: 5, ...b }; return o.y; };
export const ok_written = (v: unknown): int => { total(); return isBox(v) ? ok_wide({ x: v.x }) : 5; };
export const ok_mine = (b: Box): int => { total(); return isEqual(b, { x: 1 }) ? 1 : 0; };
interface User { x: int; name: string }
export const ok_rename = (u: User): User => { total(); fresh(); return { ...u, name: "x" }; };
export const ok_other = (v: unknown, u: User): int => { total(); return isBox(v) && ok_box(v) > 0 ? ok_rename(u).x : 0; };
const ok_box = (b: Box): int => { total(); return b.x; };
export const ok_direct = (n: int): int => { total(); return ok_mine({ x: n }) === 1 ? ok_wide({ x: n }) : 0; };
`), []));
