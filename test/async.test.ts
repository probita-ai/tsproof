// Async functions. Other code runs during an await, so nothing that it could change may be relied on.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("async functions", async () => assert.deepEqual(await mismatches(`
interface Item { price: int; tags: string }
export const load = async (id: int): Promise<int> => { trusted(); total(); requires(id > 0); ensures((r) => r >= 0 && r < 1000); return id; };
export const loadItem = async (id: int): Promise<Item> => { trusted(); total(); fresh(); ensures((r) => r.price > 0 && r.price < 1000); return { price: 1, tags: "" }; };
export const ok_plain = async (n: int): Promise<int> => { total(); ensures((r) => r === n); return n; };
export const ok_two = async (a: int): Promise<int> => { total(); requires(a > 0); ensures((r) => r >= 0); const x = await load(a); const y = await load(a); return x + y; };
export const bad_ensures_two = async (a: int): Promise<boolean> => { total(); requires(a > 0); ensures((r) => r); return (await load(a)) === (await load(a)); };
export const bad_precondition_zero = async (a: int): Promise<int> => { total(); return await load(a); };
export const ok_item = async (): Promise<int> => { total(); ensures((r) => r === 5); const i = await loadItem(1); i.price = 5; const j = await loadItem(1); return i.price; };
export const ok_loop = async (n: int): Promise<int[]> => { total(); fresh(); requires(n > 0 && n < 100); ensures((r) => r.length === n); const out: int[] = []; for (let i = 0; i < n; i++) { invariant(0 <= i && i <= n && out.length === i); decreases(n - i); out.push(await load(i + 1)); } return out; };
export const no_floating = async (a: int): Promise<int> => { total(); load(1); return a; };
export const no_unawaited = async (a: int): Promise<int> => { total(); return load(1); };
export const no_array = async (xs: readonly int[]): Promise<int> => { total(); return xs.length; };
export const no_shared = async (a: int): Promise<Item> => { total(); return { price: a, tags: "" }; };
export const no_trustedShared = async (a: int): Promise<Item> => { trusted(); return { price: a, tags: "" }; };
export const no_value = async (a: int): Promise<int> => { total(); return await a; };
export const no_sync = (a: int): int => { total(); const p = load(1); return a; };
export class C { n: int = 0; async no_method(): Promise<int> { total(); return this.n; } static async ok_static(a: int): Promise<int> { total(); ensures((r) => r === a); return a; } }
export const ok_callStatic = async (): Promise<int> => { total(); ensures((r) => r === 3); return await C.ok_static(3); };
export const reject = async (a: int): Promise<int> => { total(); throws(a < 0); ensures((r) => r === a); if (a < 0) throw new Error("x"); return a; };
export const bad_throw_reject = async (a: int): Promise<int> => { total(); return await reject(a); };
export const ok_catch = async (a: int): Promise<int> => { total(); ensures((r) => r >= 0); try { return await reject(a); } catch { return 0; } };
export const no_catchLate = async (a: int): Promise<int> => { total(); ensures((r) => r >= 0); try { return reject(a); } catch { return 0; } };
export const bad_decreases_forever = async (a: int): Promise<int> => { total(); decreases(a); return await bad_decreases_forever(a); };
export const ok_void = async (a: int): Promise<void> => { total(); requires(a > 0); await load(a); };
const apply = (f: (x: int) => unknown): int => { total(); return 1; };
export const no_named = (): int => { total(); return apply(load); };
export const no_lambda = (): int => { total(); return apply(async (x) => x); };
export const bad_ensures_false = async (a: int): Promise<void> => { total(); requires(a > 0); ensures(() => 1 > 2); await load(a); };
export async function ok_declared(a: int): Promise<string | null> { total(); ensures((r) => (r === null) === (a < 0)); return a < 0 ? null : "x"; }
export const no_all = async (): Promise<int> => { total(); const xs = await Promise.all([load(1), load(2)]); return 1; };
export const no_gen = async function* (a: int): AsyncGenerator<int> { total(); yield a; };
export const bad_ensures_random = async (): Promise<number> => { total(); ensures((r) => r > 0.5); return Math.random(); };
export const no_captured = async (a: int): Promise<int> => { total(); let n = 0; const f = async (): Promise<void> => { n = 5; }; await f(); return n; };
`), []));
