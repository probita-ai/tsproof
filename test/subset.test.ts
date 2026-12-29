// What is outside the subset must be refused, and what is inside must be accepted.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { check } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const outside: Record<string, string> = {
  "array mutation": `export function f(xs: int[]): int { requires(xs.length > 0); xs[0] = 1; return xs[0]!; }`,
  "object mutation": `interface A { b: int } export function f(a: A, c: A): int { ensures((r) => r === c.b); a.b = 0; return c.b; }`,
  "assignment inside an expression": `export function f(a: int): int { total(); let x = 0; const y = (x = 1) + x; return y; }`,
  "call without a contract": `function g(): int { return 1; } export function f(): int { total(); return g(); }`,
  "int mixed with number": `export function f(a: int, b: number): number { total(); return a + b; }`,
  "number returned as int": `export function f(a: number): int { total(); return a; }`,
  "cast": `export function f(a: number): int { total(); return a as int; }`,
  "int / int": `export function f(a: int): int { total(); return a / 2; }`,
  "record identity": `interface A { b: int } export function f(a: A, c: A): boolean { total(); return a === c; }`,
  "closure": `export function f(a: int): int { total(); const g = () => 1; return a; }`,
  "await while reading a shared array": `async function g(): Promise<int> { total(); ensures((r) => r === 1); return 1; } export async function f(xs: int[]): Promise<int> { total(); requires(xs.length < 9); return xs.length + (await g()); }`,
  "shadowed Math": `const Math = { abs: (n: number) => -1 }; export function f(a: int): int { ensures((r) => r >= 0); return Math.abs(a); }`,
  "shared mutable global": `let g = 0; export function f(): int { ensures((r) => r === 0); return g; } export function h(): void { g = 1; }`,
  "total calling non-total": `function g(): int { ensures((r) => true); return 1; } export function f(): int { total(); return g(); }`,
  "total loop with no measure": `export function f(n: int): int { total(); while (n > 0) {} return n; }`,
  "spec called from code": `function s(n: int): int { spec(); return n + 1; } export function f(n: int): int { total(); return s(n); }`,
  "spec with no measure": `function s(n: int): int { spec(); return s(n) + 1; } export function f(): int { ensures((r) => s(0) === 1); return 0; }`,
  "bitwise operator on number": `export function f(n: number): number { total(); return n | 0; }`,
  "rest when destructuring": `export const f = (xs: int[]): int => { total(); const [a, ...rest] = xs; return rest.length; };`,
  "computed name when destructuring": `interface A { b: int } export const f = (a: A): int => { total(); const { ["b"]: x } = a; return x; };`,
  "destructuring assignment": `export const f = (a: int, b: int): int => { total(); let x: int = a; let y: int = b; [x, y] = [y, x]; return x; };`,
  "call in an optional chain": `export const f = (s: string | undefined): boolean => { total(); return s?.startsWith("a") ?? false; };`,
  "for...of over a string": `export const f = (): int => { total(); let n = 0; for (const c of "abc") { n = 1; } return n; };`,
  "for...of destructuring": `export const f = (xs: int[]): int => { total(); for (const { length } of [xs]) { } return 0; };`,
  "entries without destructuring": `export function f(xs: readonly int[]): int { total(); let n = 0; for (const e of xs.entries()) { invariant(true); n = 1; } return n; }`,
  "entries item in an invariant": `export const f = (xs: int[]): int => { total(); for (const [i, x] of xs.entries()) { invariant(x > 0); } return 0; };`,
  "entries with holes": `export const f = (xs: int[]): int => { total(); for (const [i = 1, x] of xs.entries()) { } return 0; };`,
  "entries of an array that changes": `export const f = (): int => { total(); const xs = [1]; for (const [i, x] of xs.entries()) { xs[i] = 2; } return 0; };`,
  "for...of item in an invariant": `export const f = (xs: int[]): int => { total(); for (const x of xs) { invariant(x > 0); } return 0; };`,
  "index outside a loop": `export const f = (xs: int[]): int => { total(); ensures((r) => r === index()); for (const x of xs) { return 0; } return 0; };`,
  "index after the loop": `export const f = (xs: int[]): int => { total(); for (const x of xs) { } assert(index() === 0); return 0; };`,
  "index in code": `export const f = (xs: int[]): int => { total(); for (const x of xs) { return index(); } return 0; };`,
  "switch on a record": `interface A { b: int } export const f = (a: A): int => { total(); switch (a) { case a: return 1; default: return 0; } };`,
  "same names, wrong library": `export function f(a: int): int { T.total(); T.ensures((r) => r > a); return eval("a"); }`,
};
for (const [name, source] of Object.entries(outside)) {
  test(`refuses to guess: ${name}`, async () => {
    const r = await check(source);
    assert.deepEqual(r.errors, []);
    assert.equal(r.ok, false);
    assert.ok(r.functions.some((f) => f.status === "unsupported"), JSON.stringify(r.functions, null, 1));
  });
}

test("accepts correct loops and switches", async () => {
  const r = await check(`
export const count = (xs: int[]): int => { total(); ensures((r) => r === xs.length); let n = 0; for (const x of xs) { invariant(n === index()); n++; } return n; };
export const viaContinue = (xs: int[]): int => { total(); ensures((r) => r === xs.length); let n = 0; for (const x of xs) { invariant(n === index()); n++; if (x > 3) continue; } return n; };
export const nested = (xs: int[], ys: int[]): void => { total(); let i = 0; for (const x of xs) { invariant(i === index()); for (const y of ys) { assert(ys[index()] === y); } assert(xs[index()] === x); i++; } };
export const reassigned = (xs: int[]): int => { total(); ensures((r) => r >= 0); let m = 0; for (let x of xs) { invariant(m >= 0); if (x < 0) x = -x; m = x; } return m; };
export const flags = (xs: boolean[]): boolean => { total(); ensures((r) => r === forall(0, xs.length, (i) => xs[i]!)); for (const x of xs) { invariant(forall(0, index(), (i) => xs[i]!)); if (!x) return false; } return true; };
export const fall = (a: int): int => { total(); ensures((r) => r === (a === 1 ? 3 : a === 2 ? 2 : 0)); let r = 0; switch (a) { case 1: r += 1; case 2: r += 2; break; } return r; };
export const early = (a: int): int => { total(); ensures((r) => r === (a === 1 ? 6 : 5)); switch (a) { default: return 5; case 1: return 6; } };
export const onBool = (a: int): int => { total(); ensures((r) => r >= 0 && r >= a); switch (true) { case a < 0: return 0; case a >= 0: return a; default: throw new Error("unreachable"); } };
export const inLoop = (xs: int[]): int => { total(); ensures((r) => r === 0); for (const x of xs) { switch (x) { case 0: continue; case 1: break; default: return 0; } } return 0; };
`);
  assert.deepEqual(r.errors, []);
  for (const f of r.functions) assert.equal(f.status, "verified", JSON.stringify(f, null, 1));
  assert.equal(r.functions.length, 9);
});

test("contracts that would be skipped are errors", async () => {
  for (const source of [
    `export class A { static { requires(1 > 0); } }`,
    `export function f(a: int): int { const b = a; ensures((r) => r > a); return b; }`,
    `export const o = { f(a: int): int { requires(a > 0); return a; } };`,
    `export const f = (a: int): void => assert(a > 0);`,
  ]) {
    const r = await check(source);
    assert.equal(r.ok, false);
    assert.ok(r.errors.some((e) => e.message.includes("not checked here")), JSON.stringify(r));
  }
});

test("type errors and empty input never pass", async () => {
  assert.equal((await check(`export function f(a: int): int { total(); return "x"; }`)).ok, false);
  assert.equal((await check(`export function f(a: int): int { return a; }`)).ok, false);
});

test("a proof that rests on a failed function is conditional", async () => {
  const r = await check(`function g(a: int): int { ensures((r) => r > a); return a; } export function f(a: int): int { ensures((r) => r > a); return g(a); } export function h(a: int): int { ensures((r) => r > a); return f(a); }`);
  assert.deepEqual(r.functions.map((f) => f.status), ["failed", "conditional", "conditional"]);
});
