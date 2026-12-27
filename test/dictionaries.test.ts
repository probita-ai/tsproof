// Plain objects used as dictionaries. Names such as "toString" are there without being put in.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("reading and changing", async () => assert.deepEqual(await mismatches(`
interface Bag { [name: string]: int }
type Dict = Record<string, int>;
export const ok_own = (o: Dict, k: string): int => { total(); ensures((r) => r === (k in o ? o[k]! : 0)); return Object.hasOwn(o, k) ? o[k]! : 0; };
export const bad_key_in = (o: Dict, k: string): boolean => { total(); return k in o; };
export const bad_key_read = (o: Dict, k: string): int => { total(); return o[k] ?? 0; };
export const bad_type_missing = (o: Dict): int => { total(); return o["a"]!; };
export const ok_name = (o: Bag): int => { total(); ensures((r) => implies(!("a" in o), r === 7)); return o.a ?? 7; };
export const bad_key_inherited = (o: Dict): boolean => { total(); return o["toString"] === undefined; };
export const ok_put = (o: Dict, k: string, v: int): void => { total(); modifies(o); requires(k !== "__proto__"); ensures(() => o[k] === v && forall(old(o), (x) => x === k || o[x] === old(o)[x]) && forall(o, (x) => x === k || x in old(o))); o[k] = v; };
export const bad_key_proto = (o: Dict, k: string, v: int): void => { total(); modifies(o); o[k] = v; };
export const bad_ensures_others = (o: Dict, v: int): void => { total(); modifies(o); ensures(() => T.equal(o, old(o))); o.a = v; };
export const ok_remove = (o: Dict, k: string): void => { total(); modifies(o); ensures(() => !(k in o) && forall(old(o), (x) => x === k || o[x] === old(o)[x])); delete o[k]; };
export const ok_literal = (): int => { total(); ensures((r) => r === 6); const o: Dict = { a: 1, "b c": 2 }; o.a = 3; o["d"] = 1; delete o.d; return o.a! + o["b c"]! + Object.keys(o).length - ("d" in o ? 1 : 0) - 1 + 0 * 1 + ("a" in o ? 0 : 1) + 0; };
export const ok_spread = (o: Dict): Dict => { total(); fresh(); ensures((r) => r.a === 1 && forall(o, (k) => k === "a" || r[k] === o[k])); return { ...o, a: 1 }; };
export const ok_computed = (k: string): Dict => { total(); fresh(); ensures((r) => r[k] === 1 && forall(r, (x) => x === k)); return { [k]: 1 }; };
export const ok_alias = (): int => { total(); ensures((r) => r === 2); const a: Dict = { x: 1 }; const b = a; b.x = 2; return a.x!; };
export const ok_apart = (): int => { total(); ensures((r) => r === 1); const a: Dict = { x: 1 }; const b: Dict = { ...a }; b.x = 2; return a.x!; };
export const bad_ensures_false = (o: Dict): void => { total(); modifies(o); requires("a" in o); ensures(() => 1 > 2); o.b = 1; delete o.a; };
export const no_param = (o: Dict): void => { total(); o.a = 1; };
export const no_protoLiteral = (o: Dict): Dict => { total(); return { __proto__: 1 }; };
export const no_forIn = (o: Dict): void => { total(); for (const k in o) { } };
export const no_method = (o: Dict): boolean => { total(); return o.hasOwnProperty("a"); };
export const no_numbers = (o: Record<number, int>): int => { total(); return 1; };
export const no_size = (o: Dict): int => { total(); const m = new Map(o as never); return 1; };
`), []));

test("listing, building and fixed names", async () => assert.deepEqual(await mismatches(`
type Dict = Record<string, int>;
const at = <V>(o: Record<string, V>, k: string, or: V): V => { total(); ensures((r) => r === (k in o ? o[k]! : or)); return Object.hasOwn(o, k) ? o[k]! : or; };
export const ok_count = (xs: readonly string[]): Dict => { total(); fresh(); requires(forall(0, xs.length, (i) => xs[i]! !== "__proto__")); ensures((r) => forall(0, xs.length, (i) => xs[i]! in r) && forall(r, (k) => 1 <= r[k]! && r[k]! <= xs.length)); const o: Dict = {}; for (const x of xs) { invariant(forall(0, index(), (i) => xs[i]! in o) && forall(o, (k) => 1 <= o[k]! && o[k]! <= index())); o[x] = Object.hasOwn(o, x) ? o[x]! + 1 : 1; } return o; };
export const ok_keys = (o: Dict): string[] => { total(); fresh(); ensures((r) => forall(0, r.length, (i) => r[i]! in o)); return Object.keys(o); };
export const ok_positive = (o: Dict): boolean => { total(); requires(forall(o, (k) => o[k]! > 0)); ensures((r) => r); let ok = true; for (const [k, v] of Object.entries(o)) { invariant(ok); ok = v > 0 && Object.hasOwn(o, k); } return ok; };
export const ok_values = (o: Dict): boolean => { total(); requires(forall(o, (k) => o[k]! > 0)); ensures((r) => r); return Object.values(o).every((v) => v > 0); };
export const ok_generic = (): int => { total(); ensures((r) => r === 4); const o: Dict = { a: 1 }; return at<int>(o, "a", 9) + at<int>(o, "b", 3); };
export const ok_fixed = (c: Record<"r" | "g", int>): int => { total(); ensures((r) => r === c.r); return c.r; };
export const ok_changeWhileListing = (): void => { total(); const o: Dict = { a: 1 }; for (const [k, v] of Object.entries(o)) { delete o[k]; } };
export const bad_ensures_order = (): string => { total(); ensures((r) => r === "a"); const o: Dict = { a: 1, b: 2 }; return Object.keys(o)[0]!; };
export const no_objectKeys = (p: { x: int }): int => { total(); return Object.keys(p).length; };
`), []));
