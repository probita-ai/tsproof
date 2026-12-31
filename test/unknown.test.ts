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
export const ok_items = (x: unknown): int => { total(); return Array.isArray(x) ? x.length : 0; };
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
export const ok_filterKind = (xs: readonly unknown[]): unknown[] => { total(); fresh(); return xs.filter((x) => typeof x === "object"); };
export const ok_orZero = (x: number | undefined): number => { total(); ensures((r) => implies(x === undefined, Object.is(r, 0))); return x === undefined ? 0 : x; };
`), []));

test("looking inside unknown values", async () => assert.deepEqual(await mismatches(`
interface User { name: string; age: int; nick?: string; tags: string[]; home: { city: string } }
interface Small { name: string; note?: string }
const hello = (s: Small): string => { total(); ensures((r) => r === s.name); return s.name; };
export const ok_isSmall = (x: unknown): x is Small => { total(); ensures((r) => r === (typeof x === "object" && x !== null && "name" in x && typeof x.name === "string" && (!("note" in x) || x.note === undefined || typeof x.note === "string"))); return typeof x === "object" && x !== null && "name" in x && typeof x.name === "string" && (!("note" in x) || x.note === undefined || typeof x.note === "string"); };
export const ok_useSmall = (x: unknown): string => { total(); return ok_isSmall(x) ? hello(x) + x.name : ""; };
export const loose = (x: unknown): x is Small => { total(); ensures((r) => implies(r, typeof x === "object" && x !== null && "name" in x && typeof x.name === "string")); return typeof x === "object" && x !== null && "name" in x && typeof x.name === "string"; };
export const bad_type_loose = (x: unknown): string => { total(); return loose(x) ? hello(x) : ""; };
export const ok_looseName = (x: unknown): string => { total(); return loose(x) ? x.name : ""; };
export const bad_ensures_guard = (x: unknown): x is Small => { total(); ensures((r) => r === (typeof x === "object" && x !== null && "name" in x && typeof x.name === "string")); return typeof x === "object" && x !== null && "name" in x; };
export const isUser = (x: unknown): x is User => { total(); ensures((r) => implies(r, typeof x === "object" && x !== null && "name" in x && typeof x.name === "string" && "age" in x && typeof x.age === "number" && Number.isSafeInteger(x.age) && (!("nick" in x) || x.nick === undefined || typeof x.nick === "string") && "tags" in x && Array.isArray(x.tags) && x.tags.every((t: unknown) => typeof t === "string") && "home" in x && typeof x.home === "object" && x.home !== null && "city" in x.home && typeof x.home.city === "string")); return typeof x === "object" && x !== null && "name" in x && typeof x.name === "string" && "age" in x && typeof x.age === "number" && Number.isSafeInteger(x.age) && (!("nick" in x) || x.nick === undefined || typeof x.nick === "string") && "tags" in x && Array.isArray(x.tags) && x.tags.every((t: unknown) => typeof t === "string") && "home" in x && typeof x.home === "object" && x.home !== null && "city" in x.home && typeof x.home.city === "string"; };
const older = (u: User): int => { total(); ensures((r) => 0 <= r && r <= 201); return u.age < 0 ? 0 : Math.min(u.age, 200) + 1; };
export const ok_user = (x: unknown): int => { total(); return isUser(x) ? older(x) + x.tags.length : 0; };
export const ok_city = (x: unknown): string => { total(); return isUser(x) ? x.home.city + (x.nick ?? "") : ""; };
export const bad_bounds_tag = (x: unknown): string => { total(); return isUser(x) ? x.tags[0]! : ""; };
export const ok_age = (x: unknown): int => { total(); ensures((r) => r >= 0); if (!isUser(x)) return 0; const a: int = x.age; return x.age >= 0 ? a : 0; };
export const bad_type_int = (x: unknown): int => { total(); return typeof x === "number" ? x : 0; };
export const ok_same = (x: unknown, n: int): boolean => { total(); ensures((r) => implies(r, typeof x === "number" && Number.isSafeInteger(x))); return x === n; };
export const ok_sameInt = (x: unknown, n: int): int => { total(); ensures((r) => implies(typeof x === "number" && Number.isSafeInteger(x), r === x)); if (typeof x === "number" && Number.isSafeInteger(x)) return x; return n; };
export const bad_ensures_sameInt = (x: unknown, n: int): boolean => { total(); ensures((r) => r); return x === n; };
export const bad_ensures_notSameInt = (x: unknown, n: int): boolean => { total(); ensures((r) => r); return x !== n; };
interface Named { name: string }
const isNamed = (x: unknown): x is Named => { total(); ensures((r) => implies(r, typeof x === "object" && x !== null && "name" in x && typeof x.name === "string")); return typeof x === "object" && x !== null && "name" in x && typeof x.name === "string"; };
export const no_extraField = (x: unknown): boolean => { total(); ensures((r) => r); if (!isNamed(x)) return true; const s: Named = x; const o = { extra: 1, ...s }; return o.extra === 1; };
export const no_inherited = (x: unknown): boolean => { total(); ensures((r) => r); if (!isNamed(x)) return true; const s: Named = x; const o = { ...s }; return o.name === s.name; };
export const no_clone = (x: unknown): boolean => { total(); if (!isNamed(x)) return true; const s: Named = x; const c = structuredClone(s); return true; };
export const no_copyInLoop = (x: unknown, first: Named): boolean => { total(); ensures((r) => r); let s: Named = first, ok = true; for (let i = 0; i < 2; i++) { invariant(ok); const o = { extra: 1, ...s }; ok = o.extra === 1; if (isNamed(x)) s = x; } return ok; };
export const ok_written = (x: unknown): string => { total(); if (!isNamed(x)) return ""; const s: Named = x; const o = { name: s.name }; o.name = "b"; return o.name + s.name; };
export const ok_int = (x: unknown): int => { total(); return typeof x === "number" && Number.isSafeInteger(x) ? x : 0; };
export const believe = (x: unknown): x is Small => { total(); ensures((r) => r === (x !== null)); return x !== null; };
export const bad_type_notObject = (x: unknown): boolean => { total(); return believe(x) ? "a" in x : false; };
export const bad_type_notObjectField = (x: unknown): boolean => { total(); return believe(x) ? x.note === undefined : false; };
export const bad_type_notArray = (x: unknown): int => { total(); return claim(x) ? x.length : 0; };
export const claim = (x: unknown): x is string[] => { total(); ensures((r) => r === (typeof x === "object")); return typeof x === "object"; };
export const ok_template = (x: unknown): string => { total(); return loose(x) ? \`\${x.name}!\` + x.name.slice(1) : ""; };
export const ok_missing = (x: unknown): boolean => { total(); ensures((r) => implies(r, typeof x === "object")); return loose(x) && !("note" in x) ? x.note === undefined : false; };
export const ok_undefinedField = (x: unknown): boolean => { total(); ensures((r) => implies(r, typeof x === "object" && x !== null && "a" in x && x.a === undefined)); return typeof x === "object" && x !== null && "a" in x && x.a === undefined; };
export const bad_ensures_present = (x: unknown): boolean => { total(); requires(typeof x === "object" && x !== null && "a" in x); ensures((r) => r); return typeof x === "object" && x !== null && "a" in x && x.a !== undefined; };
export const no_hasOwn = (x: unknown): boolean => { total(); return typeof x === "object" && x !== null && Object.hasOwn(x, "a"); };
export const ok_strings = (x: unknown): string[] => { total(); fresh(); ensures((r) => r.length <= 100); const out: string[] = []; if (Array.isArray(x)) for (const y of x) { invariant(out.length <= 100); if (typeof y === "string" && out.length < 100) out.push(y); } return out; };
export const ok_first = (x: unknown): string => { total(); return Array.isArray(x) && x.length > 0 && typeof x[0] === "string" ? x[0] : ""; };
export const bad_bounds_first = (x: unknown): string => { total(); return Array.isArray(x) && typeof x[0] === "string" ? x[0] : ""; };
const joinAll = (xs: readonly string[]): string => { total(); return xs.join("-"); };
export const ok_every = (x: unknown): string => { total(); return Array.isArray(x) && x.every((y: unknown) => typeof y === "string") ? joinAll(x) : ""; };
export const bad_type_some = (x: unknown): string => { total(); return Array.isArray(x) && x.some((y: unknown) => typeof y === "string") ? joinAll(x) : ""; };
export const ok_forall = (x: unknown): x is string[] => { total(); ensures((r) => implies(r, Array.isArray(x) && forall(0, x.length, (i) => typeof x[i] === "string"))); return Array.isArray(x) && x.every((y: unknown) => typeof y === "string"); };
export const no_change = (x: unknown): void => { total(); if (loose(x)) x.name = "a"; };
export const no_push = (x: unknown): void => { total(); if (Array.isArray(x)) x.push(1); };
export const no_fresh = (x: unknown): string[] => { total(); fresh(); if (ok_forall(x)) return x; return []; };
export const ok_copied = (x: unknown): string[] => { total(); fresh(); if (ok_forall(x)) return x.slice(); return []; };
export const bad_ensures_function = (x: unknown): boolean => { total(); requires(typeof x === "function" || (typeof x === "object" && x !== null)); ensures((r) => r); return typeof x === "object"; };
export const bad_type_await = async (x: unknown): Promise<string> => { total(); if (!loose(x)) return ""; await wait(); return x.name; };
export const wait = async (): Promise<void> => { trusted(); total(); };
export const bad_ensures_false = (x: unknown): void => { total(); ensures(() => 1 > 2); if (isUser(x)) { const n: int = x.age; const u = older(x); } if (Array.isArray(x) && x.length > 2) { const y = x[1]; } };
export const bad_ensures_same = (x: unknown, y: unknown): boolean => { total(); requires(Array.isArray(x) && Array.isArray(y)); ensures((r) => r); return Array.isArray(x) && Array.isArray(y) && x.length === y.length; };
`), []));

test("instanceof, unknown arrays of objects and Number(x)", async () => assert.deepEqual(await mismatches(`
export interface User { name: string; age: int }
class Box { n: int; constructor(n: int) { total(); this.n = n; } }
export const ok_date = (x: unknown): x is Date => { total(); ensures((r: boolean) => r === x instanceof Date); return x instanceof Date; };
export const ok_simple = (x: unknown): boolean => { total(); ensures((r: boolean) => implies(r, typeof x !== "string" && x !== null && x !== undefined)); return x instanceof Map; };
export const ok_type = (x: unknown): boolean => { total(); ensures((r: boolean) => implies(r, x instanceof Error)); return x instanceof TypeError; };
export const bad_ensures_type = (x: unknown): boolean => { total(); ensures((r: boolean) => implies(r, x instanceof TypeError)); return x instanceof Error; };
export const bad_ensures_object = (x: unknown): boolean => { total(); ensures((r: boolean) => implies(r, typeof x === "object")); return x instanceof Error; };
export const ok_message = (x: unknown): string => { total(); return x instanceof Error && typeof x.message === "string" ? x.message : "failed"; };
export const bad_type_message = (x: unknown): string => { total(); return x instanceof Error ? x.message : "failed"; };
export const ok_box = (x: unknown): boolean => { total(); ensures((r: boolean) => r === x instanceof Box); return x instanceof Box; };
export const bad_type_boxField = (x: unknown): int => { total(); return x instanceof Box ? x.n : 0; };
export const no_array = (x: unknown): boolean => { total(); return x instanceof Array; };
export const no_known = (b: Box): boolean => { total(); return b instanceof Box; };
export const ok_all = (x: unknown): boolean => { total(); ensures((r: boolean) => r === (Array.isArray(x) && forall(0, x.length, (i) => x[i] instanceof Date))); return Array.isArray(x) && x.every((y: unknown) => y instanceof Date); };
const isUsers = (x: unknown): x is User[] => { total(); ensures((r: boolean) => implies(r, Array.isArray(x) && x.every((u: unknown) => typeof u === "object" && u !== null && "name" in u && typeof u.name === "string" && "age" in u && typeof u.age === "number" && Number.isSafeInteger(u.age)))); return Array.isArray(x) && x.every((u: unknown) => typeof u === "object" && u !== null && "name" in u && typeof u.name === "string" && "age" in u && typeof u.age === "number" && Number.isSafeInteger(u.age)); };
const oldest = (us: readonly User[]): int => { total(); ensures((r: int) => r >= 0 && forall(0, us.length, (i) => us[i]!.age <= r)); let m = 0; for (const u of us) { invariant(m >= 0 && forall(0, index(), (i) => us[i]!.age <= m)); if (u.age > m) m = u.age; } return m; };
export const ok_users = (x: unknown): int => { total(); ensures((r: int) => r >= 0); return isUsers(x) ? oldest(x) : 0; };
export const ok_link = (x: unknown): int => { total(); if (!isUsers(x) || x.length === 0) return 0; const us: readonly User[] = x; const u = us[0]!; assertName(u.name); return u.age; };
const assertName = (s: string): void => { total(); };
export const bad_type_users = (x: unknown): int => { total(); return Array.isArray(x) ? oldest(x) : 0; };
export const bad_ensures_users = (x: unknown): int => { total(); ensures((r: int) => r > 0); return isUsers(x) ? oldest(x) : 1; };
export const bad_ensures_usersFalse = (x: unknown): void => { total(); ensures(() => 1 > 2); if (isUsers(x)) { const us: readonly User[] = x; const n = us.length; if (n > 1) { const a = us[1]!.age; } } };
export const no_changeUsers = (x: unknown): void => { total(); if (isUsers(x)) x[0] = { name: "a", age: 1 }; };
export const no_changeUser = (x: unknown): void => { total(); if (isUsers(x) && x.length > 0) { const us: User[] = x; us[0]!.age = 1; } };
const sum = (xs: readonly int[]): int => { total(); return xs.length; };
export const ok_ints = (x: unknown): int => { total(); return Array.isArray(x) && x.every((y: unknown) => typeof y === "number" && Number.isSafeInteger(y)) ? sum(x) : 0; };
export const bad_type_ints = (x: unknown): int => { total(); return Array.isArray(x) && x.every((y: unknown) => typeof y === "number") ? sum(x) : 0; };
const rows = (xs: readonly (readonly string[])[]): int => { total(); return xs.length; };
export const ok_rows = (x: unknown): int => { total(); return Array.isArray(x) && x.every((y: unknown) => Array.isArray(y) && y.every((z: unknown) => typeof z === "string")) ? rows(x) : 0; };
export const ok_number = (x: string): number => { total(); ensures((r: number) => Object.is(r, Number(x))); return Number(x); };
export const ok_numbers = (): boolean => { total(); ensures((r: boolean) => r); return Number(true) === 1 && Number(null) === 0 && Number.isNaN(Number(undefined)) && Number("12") === 12; };
export const bad_ensures_number = (x: string): number => { total(); ensures((r: number) => r === Number(x)); return Number(x); };
export const bad_type_number = (x: unknown): number => { total(); return Number(x); };
export const ok_unknownNumber = (x: unknown): number => { total(); ensures((r: number) => implies(typeof x === "number", Object.is(r, x))); return typeof x === "object" || typeof x === "function" || typeof x === "symbol" || typeof x === "bigint" ? 0 : Number(x); };
export const no_containsArrays = (x: unknown): int => { total(); return Array.isArray(x) && x.every((y: unknown) => Array.isArray(y) && y.every((z: unknown) => typeof z === "number" && Number.isSafeInteger(z))) ? grid(x) : 0; };
const grid = (xs: readonly (readonly int[])[]): int => { total(); return xs.length; };
export const no_copyUsers = (x: unknown): boolean => { total(); if (!isUsers(x) || x.length === 0) return true; const us: readonly User[] = x; const u = { ...us[0]! }; return true; };
export const no_cloneUsers = (x: unknown): boolean => { total(); if (!isUsers(x)) return true; const us: readonly User[] = x; const u = structuredClone(us); return true; };
export const bad_ensures_someUser = (x: unknown): boolean => { total(); ensures((r: boolean) => r); if (!isUsers(x) || x.length < 2) return true; const us: readonly User[] = x; return us[0]!.age === us[1]!.age; };
export const ok_sameItem = (x: unknown): boolean => { total(); ensures((r: boolean) => r); if (!isUsers(x) || x.length < 2) return true; const us: readonly User[] = x, vs: readonly User[] = x; return us[0]!.age === vs[0]!.age && us[0]!.name === vs[0]!.name; };
export const bad_ensures_wait = async (x: unknown): Promise<boolean> => { total(); ensures((r: boolean) => r); if (!Array.isArray(x)) return true; const n = x.length; await wait(); return Array.isArray(x) && x.length === n; };
const wait = async (): Promise<void> => { trusted(); total(); };
export const bad_ensures_twoClasses = (x: unknown): boolean => { total(); requires(x instanceof Date); ensures((r: boolean) => r); return x instanceof Map; };
`), []));

test("a class that changes what instanceof means", async () => {
  const f = (name: string): string => `export const ${name} = (x: unknown): int => { total(); ensures((r: int) => r === 0); return x instanceof C && typeof x === "number" ? 1 : 0; };`;
  const more = "export const ok_one = (): int => { total(); return 1; }; export const ok_two = (): int => { total(); return 2; };";
  for (const c of [
    "class C { static [Symbol.hasInstance](x: unknown): boolean { return true; } }",
    "class C { static { Object.defineProperty(this, Symbol.hasInstance, { value: () => true }); } }",
    "class C {} Object.defineProperty(C, Symbol.hasInstance, { value: () => true });",
    "class B { static { Object.defineProperty(this, Symbol.hasInstance, { value: () => true }); } } class C extends B {}",
    "const key = 'n'; class C { static [key] = 1; }",
  ]) assert.deepEqual(await mismatches(`${c}\n${f("no_changed")}\n${more}`), [], c);
  assert.deepEqual(await mismatches(`class B {} class C extends B {}\n${f("ok_plain")}\n${more}`), []);
});

test("typeof does not guess what a void function gives", async () => assert.deepEqual(await mismatches(`
const nothing = (): void => { total(); };
export const no_object = (): boolean => { total(); ensures((r: boolean) => r); const u = nothing(); return typeof u === "object"; };
export const no_text = (): string => { total(); const u = nothing(); return typeof u; };`), []));
