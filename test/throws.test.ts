// Functions that throw on purpose. The condition must be exact in both directions.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const HEAD = `
const root = (n: int): int => { total(); requires(n < 1000); throws(n < 0); ensures((r) => r === n + 1); if (n < 0) throw new RangeError(\`negative: \${n}\`); return n + 1; };`;

test("when a function throws", async () => assert.deepEqual(await mismatches(`${HEAD}
export const ok_exact = (n: int): int => { total(); throws(n < 0); ensures((r) => r === n && r >= 0); if (n < 0) throw new Error("negative"); return n; };
export const bad_throws_more = (n: int): int => { total(); throws(n < 0); if (n <= 0) throw new Error("x"); return n; };
export const bad_throws_less = (n: int): int => { total(); throws(n <= 0); if (n < 0) throw new Error("x"); return n; };
export const bad_throws_never = (n: int): int => { total(); throws(n < 0); return n; };
export const bad_throw_undeclared = (n: int): int => { total(); if (n < 0) throw new Error("x"); return n; };
export const ok_two = (n: int): int => { total(); throws(n < 0); throws(n > 9); ensures((r) => 0 <= r && r <= 9); if (n < 0 || n > 9) throw new RangeError(); return n; };
export const ok_entry = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 0); throws(xs[0]! < 0); ensures(() => xs[0]! === 7); const x = xs[0]!; xs[0] = 7; if (x < 0) throw new Error("late"); };
export const ok_loop = (xs: readonly int[]): int => { total(); throws(exists(0, xs.length, (i) => xs[i]! < 0)); ensures(() => forall(0, xs.length, (i) => xs[i]! >= 0)); for (const x of xs) { invariant(forall(0, index(), (i) => xs[i]! >= 0)); if (x < 0) throw new Error("negative"); } return 1; };
export const ok_always = (): int => { total(); throws(true); throw new Error("no"); };
const name = (): string => "a";
export const no_effect = (n: int): int => { total(); throws(n < 0); if (n < 0) throw new Error(name()); return n; };
export const no_other = (n: int): int => { total(); throws(n < 0); if (n < 0) throw "text"; return n; };
`), []));

test("calling one", async () => assert.deepEqual(await mismatches(`${HEAD}
const each = (xs: readonly int[], f: (x: int) => int): int => { total(); ensures((r) => r === 0); return 0; };
const neg = (n: int): int => { total(); throws(n < 0); if (n < 0) throw new Error("x"); return n; };
const push = (xs: int[], x: int): void => { total(); modifies(xs); requires(xs.length < 10); throws(x < 0); ensures(() => xs.length === old(xs).length + 1); xs.push(x); if (x < 0) throw new Error("negative"); };
export const bad_throw_open = (n: int): int => { total(); requires(n < 9); return root(n); };
export const ok_ruledOut = (n: int): int => { total(); requires(0 <= n && n < 9); ensures((r) => r === n + 1); return root(n); };
export const ok_passedOn = (n: int): int => { total(); requires(n < 9); throws(n < 0); ensures((r) => r === n + 1); return root(n); };
export const bad_throws_passedOn = (n: int): int => { total(); requires(n < 9); throws(n < -1); return root(n); };
export const ok_caught = (n: int): int => { total(); requires(n < 9); ensures((r) => r === (n < 0 ? 0 : n + 1)); try { return root(n); } catch { return 0; } };
export const bad_ensures_caught = (n: int): int => { total(); requires(n < 9); ensures((r) => r === n + 1); try { return root(n); } catch { return 0; } };
export const ok_partWay = (n: int): int => { total(); requires(n < 9); ensures((r) => r === (n < 0 ? 5 : n + 1)); let a = 1; try { a = 5; a = root(n); a = a + 0; } catch { return a; } return a; };
export const bad_ensures_partWay = (n: int): int => { total(); requires(n < 9); ensures((r) => implies(n < 0, r === 1)); let a = 1; try { a = 5; a = root(n); } catch { return a; } return a; };
export const bad_ensures_changes = (n: int): int => { total(); requires(n < 9); ensures((r) => r === (n < 0 ? 0 : 1)); const xs: int[] = []; try { push(xs, n); } catch { return xs.length; } return xs.length; };
export const ok_own = (n: int): int => { total(); ensures((r) => r === (n > 3 ? 1 : 2)); try { if (n > 3) throw new Error("big"); } catch { return 1; } return 2; };
export const ok_nested = (n: int): int => { total(); requires(n < 9); ensures((r) => r === (n < 0 ? 2 : 1)); try { try { root(n); } catch { throw new Error("again"); } } catch { return 2; } return 1; };
export const bad_throw_inCatch = (n: int): int => { total(); requires(n < 9); try { return root(n); } catch { throw new Error("again"); } };
export const ok_inLoop = (xs: readonly int[]): int => { total(); requires(forall(0, xs.length, (i) => xs[i]! < 9)); ensures((r) => 0 <= r && r <= xs.length); let bad = 0; for (const x of xs) { invariant(0 <= bad && bad <= index()); try { root(x); } catch { bad++; } } return bad; };
export const ok_loopInside = (xs: readonly int[]): boolean => { total(); requires(forall(0, xs.length, (i) => xs[i]! < 9)); ensures((r) => r === forall(0, xs.length, (i) => xs[i]! >= 0)); try { for (const x of xs) { invariant(forall(0, index(), (i) => xs[i]! >= 0)); root(x); } } catch { return false; } return true; };
export const bad_precondition_inTry = (n: int): int => { total(); try { return root(n); } catch { return 0; } };
export const bad_ensures_condition = (n: int): int => { total(); requires(n < 9); ensures((r) => r === 1); try { return n > 5 ? root(n - 9) : 1; } catch { return 0; } };
export const no_named = (xs: readonly int[]): int => { total(); return each(xs, neg); };
export const no_finally = (n: int): int => { total(); try { return 1; } finally { } };
export const no_caughtValue = (n: int): boolean => { total(); requires(n < 9); try { root(n); } catch (e) { return e instanceof Error; } return true; };
`), []));

test("classes and overrides", async () => assert.deepEqual(await mismatches(`${HEAD}
export class Age { constructor(public n: int) { total(); throws(n < 0); ensures(() => this.n === n && n >= 0); if (n < 0) throw new RangeError("age"); } }
export const ok_make = (n: int): int => { total(); ensures((r) => r === (n < 0 ? 0 : n)); try { return new Age(n).n; } catch { return 0; } };
export const bad_throw_make = (n: int): int => { total(); return new Age(n).n; };
class Base { x: int = 0; ok_f(n: int): int { total(); throws(n < 0); if (n < 0) throw new Error("a"); return 1; } ok_g(n: int): int { total(); return 1; } }
class Same extends Base { ok_f(n: int): int { total(); throws(n <= -1); if (n < 0) throw new Error("b"); return 2; } }
export const ok_last = (): int => { total(); ensures((r) => r === 1); return 1; };
`), []));

test("an override may not throw where its parent does not", async () => {
  const { check, fn } = await import("./helpers.ts");
  const r = await check(`class A { x: int = 0; f(n: int): int { total(); return 1; } }
class B extends A { f(n: int): int { total(); throws(n < 0); if (n < 0) throw new Error("b"); return 2; } }`);
  assert.ok(fn(r, "B.f").goals.some((g) => g.kind === "override" && g.status === "failed" && /throws exactly when A\.f does: never/.test(g.message)), JSON.stringify(fn(r, "B.f")));
});
