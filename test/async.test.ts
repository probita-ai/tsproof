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
export const ok_array = async (xs: readonly int[]): Promise<int> => { total(); return xs.length; };
export const no_shared = async (a: int): Promise<Item> => { total(); return { price: a, tags: "" }; };
export const no_trustedShared = async (a: int): Promise<Item> => { trusted(); return { price: a, tags: "" }; };
export const no_value = async (a: int): Promise<int> => { total(); return await a; };
export const no_sync = (a: int): int => { total(); const p = load(1); return a; };
export class C { n: int = 0; async ok_method(): Promise<int> { total(); return this.n; } static async ok_static(a: int): Promise<int> { total(); ensures((r) => r === a); return a; } }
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

test("async code that shares arrays and objects", async () => assert.deepEqual(await mismatches(`
interface Bag { n: int; items: int[] }
export const load = async (id: int): Promise<int> => { trusted(); total(); ensures((r) => r >= 0 && r < 1000); return id; };
export const reject = async (a: int): Promise<int> => { total(); throws(a < 0); ensures((r) => r === a); if (a < 0) throw new Error("x"); return a; };
export const ok_before = async (xs: readonly int[]): Promise<int> => { total(); ensures((r) => r === xs.length); const n = xs.length; await load(1); return n; };
export const bad_ensures_after = async (xs: readonly int[]): Promise<int> => { total(); ensures((r) => r === xs.length); await load(1); return xs.length; };
export const bad_bounds_after = async (xs: readonly int[]): Promise<int> => { total(); requires(xs.length > 0); await load(1); return xs[0]!; };
export const ok_checked = async (xs: readonly int[]): Promise<int> => { total(); await load(1); return xs.length > 0 ? xs[0]! : 0; };
export const bad_bounds_alias = async (b: Bag): Promise<int> => { total(); requires(b.items.length > 0); const ys = b.items; await load(1); return ys[0]!; };
export const bad_ensures_field = async (b: Bag): Promise<int> => { total(); requires(b.n === 1); ensures((r) => r === 1); await load(1); return b.n; };
export const bad_ensures_inMine = async (b: Bag): Promise<int> => { total(); requires(b.items.length === 2); ensures((r) => r === 2); const mine = { b, k: 1 }; await load(1); return mine.b.items.length; };
export const bad_ensures_inList = async (b: Bag): Promise<int> => { total(); requires(b.n === 2); ensures((r) => r === 2); const mine = [b]; await load(1); return mine[0]!.n; };
export const ok_mine = async (b: Bag): Promise<int> => { total(); modifies(b); ensures((r) => r === 7); const mine = [7]; const o = { k: 1 }; o.k = 2; await load(1); assert(o.k === 2); return mine[0]!; };
export const ok_write = async (b: Bag): Promise<void> => { total(); modifies(b); ensures(() => b.n >= 5); const x = await load(1); b.n = x + 5; };
export const bad_ensures_write = async (b: Bag): Promise<void> => { total(); modifies(b); ensures(() => b.n === 5); b.n = 5; await load(1); };
export const bad_ensures_caller = async (b: Bag): Promise<void> => { total(); modifies(b); ensures(() => b.n >= 5); await ok_write(b); };
export const ok_own = async (): Promise<int> => { total(); ensures((r) => r >= 5); const b: Bag = { n: 0, items: [] }; await ok_write(b); return b.n; };
export const bad_ensures_catch = async (b: Bag): Promise<int> => { total(); requires(b.n === 1); ensures((r) => r === 1); try { await reject(-1); return 1; } catch { return b.n; } };
export const no_order = async (b: Bag): Promise<int> => { total(); requires(b.n === 1); return b.n + (await load(1)); };
export const no_orderWrite = async (xs: int[], b: Bag): Promise<void> => { total(); modifies(xs); xs[b.n] = await load(1); };
export const no_forOf = async (xs: readonly int[]): Promise<void> => { total(); for (const x of xs) { await load(x); } };
export const bad_bounds_loop = async (xs: readonly int[]): Promise<void> => { total(); const n = xs.length; for (let i = 0; i < n; i++) { invariant(0 <= i); decreases(n - i); const x = xs[i]!; await load(x); } };
export const bad_bounds_loopAlias = async (b: Bag): Promise<void> => { total(); requires(b.items.length === 3); const ys = b.items; for (let i = 0; i < 3; i++) { invariant(0 <= i && i <= 3); decreases(3 - i); const x = ys[i]!; await load(x); } };
export const ok_loop = async (xs: readonly int[]): Promise<void> => { total(); const n = xs.length; for (let i = 0; i < n; i++) { invariant(0 <= i); decreases(n - i); if (i < xs.length) { const x = xs[i]!; await load(x); } } };
export const bad_ensures_fn = async (f: (x: int) => int): Promise<int> => { total(); ensures((r) => r === f(1)); await load(1); return f(1); };
export const ok_fn = async (f: (x: int) => int): Promise<int> => { total(); ensures((r) => r === f(1)); const n = f(1); await load(1); return n; };
export const bad_ensures_map = async (m: Map<string, int>): Promise<boolean> => { total(); requires(m.has("a")); ensures((r) => r); await load(1); return m.has("a"); };
export const bad_ensures_false = async (b: Bag): Promise<void> => { total(); modifies(b); ensures(() => 1 > 2 && b.n > 0); await ok_write(b); await load(1); b.n = 1; };
`), []));

test("async methods", async () => assert.deepEqual(await mismatches(`
export const load = async (id: int): Promise<int> => { trusted(); total(); ensures((r) => r >= 0 && r < 1000); return id; };
export class Stock {
  constructor(public count: int) { total(); requires(count >= 0); ensures(() => this.count === count); invariant(this.count >= 0); }
  async ok_take(): Promise<boolean> { total(); modifies(this); const n = await load(1); if (this.count < n || n < 0) { this.count = 0; return false; } this.count = this.count - n; return true; }
  async bad_ensures_stale(): Promise<void> { total(); modifies(this); const had = this.count; if (had < 1000) return; const n = await load(1); this.count = this.count - n; }
  async bad_ensures_kept(): Promise<int> { total(); ensures((r) => r === this.count); await load(1); return this.count; }
  async bad_precondition_again(): Promise<void> { total(); modifies(this); await this.ok_take(); await this.ok_take(); }
  async ok_again(): Promise<void> { total(); modifies(this); await this.ok_take(); if (this.count >= 0) { await this.ok_take(); } this.count = 0; }
}
class P { async m(a: int): Promise<int> { total(); ensures((r) => r >= 0); return 0; } }
export class Q extends P { async m(a: int): Promise<int> { total(); ensures((r) => r >= 1); const x = await super.m(a); return Math.min(x, 5) + 1; } }
`), []));

test("Promise.all", async () => assert.deepEqual(await mismatches(`
export const load = async (id: int): Promise<int> => { trusted(); total(); requires(id > 0); ensures((r) => r >= id && r < 1000); return id; };
export const name = async (id: int): Promise<string> => { trusted(); total(); ensures((r) => r !== ""); return "a"; };
export const reject = async (a: int): Promise<int> => { total(); throws(a < 0); ensures((r) => r === a); if (a < 0) throw new Error("x"); return a; };
export const size = async (xs: readonly int[]): Promise<int> => { total(); ensures((r) => r >= 0); return xs.length; };
export const ok_both = async (): Promise<boolean> => { total(); ensures((r) => r); const [a, b] = await Promise.all([load(1), name(2)]); return a >= 1 && b !== ""; };
export const ok_skip = async (): Promise<int> => { total(); ensures((r) => r >= 7); const [, b] = await Promise.all([load(1), load(7)]); await Promise.all([load(3)]); return b; };
export const bad_ensures_same = async (): Promise<boolean> => { total(); ensures((r) => r); const [a, b] = await Promise.all([load(1), load(1)]); return a === b; };
export const bad_precondition_second = async (): Promise<void> => { total(); await Promise.all([load(1), load(0)]); };
export const bad_throw_second = async (n: int): Promise<void> => { total(); await Promise.all([reject(1), reject(n)]); };
export const ok_catch = async (n: int): Promise<int> => { total(); ensures((r) => r >= 0); try { const [a] = await Promise.all([reject(n), reject(1)]); return a; } catch { return 0; } };
export const check = async (n: int): Promise<int> => { total(); throws(n < 0); ensures((r) => r === n && n >= 0); if (n < 0) throw new Error("x"); return n; };
export const count = async (n: int): Promise<int> => { total(); requires(n >= 0); ensures((r) => r === n); let i = 0; while (i !== n) { invariant(0 <= i && i <= n); decreases(n - i); i++; } return i; };
export const bad_precondition_started = async (n: int): Promise<int> => { total(); throws(n < 0); ensures((r) => r === n); const [a, b] = await Promise.all([check(n), count(n)]); return a; };
export const hang = async (n: int): Promise<int> => { ensures(() => 1 > 2); for (;;) { await load(1); } };
export const bad_ensures_hang = async (n: int): Promise<int> => { requires(n === -1); ensures((r) => r === 1); try { const [a, b] = await Promise.all([hang(1), reject(n)]); return 1; } catch { return 0; } };
export const item = async (n: int): Promise<int[]> => { total(); fresh(); ensures((r) => r.length === 1 && r[0]! === n); return [n]; };
export const ok_fresh = async (): Promise<int> => { total(); ensures((r) => r === 9); const [a, b] = await Promise.all([item(4), item(5)]); a[0] = 4; b.push(1); return a[0]! + b[0]!; };
export const bad_ensures_loop = async (b: { n: int }): Promise<int> => { total(); requires(b.n === 1); ensures((r) => r === 1); let r = 1; for (let i = 0; i < 3; i++) { invariant(0 <= i && i <= 3 && r === 1); decreases(3 - i); r = b.n; await Promise.all([load(1), load(2)]); } return b.n; };
export const no_array = async (xs: int[]): Promise<void> => { total(); await Promise.all([size(xs), size(xs)]); };
export const no_list = async (): Promise<void> => { total(); const ps = [1, 2]; await Promise.all(ps.map((p) => load(p))); };
export const no_nested = async (): Promise<void> => { total(); await Promise.all([load(1), load(await load(1))]); };
export const bad_ensures_shared = async (b: { n: int }): Promise<int> => { total(); requires(b.n === 1); ensures((r) => r === 1); await Promise.all([load(1), load(2)]); return b.n; };
`), []));
