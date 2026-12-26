// Every program here is wrong. None may be reported as verified.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { check } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const wrong: Record<string, [source: string, expect: string]> = {
  "false postcondition": [`export function f(a: int): int { ensures((r) => r > a); return a; }`, "ensures"],
  "overflow": [`export function f(a: int): int { ensures((r) => r > a); return a + 1; }`, "overflow"],
  "overflow in a multiplication": [`export function f(a: int): int { total(); return a * a; }`, "overflow"],
  "division by zero": [`export function f(a: int, b: int): int { total(); return Math.floor(a / b); }`, "divisor"],
  "remainder by zero": [`export function f(a: int, b: int): int { total(); return a % b; }`, "divisor"],
  "negative remainder": [`export function f(a: int): int { ensures((r) => r >= 0); return a % 5; }`, "ensures"],
  "0.1 + 0.2": [`export function f(): number { ensures((r) => r === 0.3); return 0.1 + 0.2; }`, "ensures"],
  "NaN is not equal to itself": [`export function f(a: number): number { ensures((r) => r === a); return a; }`, "ensures"],
  "index too large": [`export function f(xs: int[], i: int): int { requires(i >= 0); return xs[i]!; }`, "bounds"],
  "guard on the wrong side": [`export function f(xs: int[], i: int): boolean { total(); return xs[i]! > 0 && i >= 0 && i < xs.length; }`, "bounds"],
  "precondition not met": [`function g(a: int): int { requires(a > 0); return a; } export function f(a: int): int { total(); return g2(a); } function g2(a: int): int { total(); requires(a > 0); return a; }`, "precondition"],
  "callee body is not visible": [`function g(a: int): int { total(); return a; } export function f(a: int): int { ensures((r) => r === a); return g(a); }`, "ensures"],
  "contradictory preconditions": [`export function f(a: int): int { requires(a > 0); requires(a < 0); ensures((r) => r === 42); return a; }`, "vacuous"],
  "invariant false on entry": [`export function f(n: int): int { ensures((r) => r === 5); let i = 0; while (i < n) { invariant(i === 5); i = 5; } return i; }`, "invariant"],
  "invariant not kept": [`export function f(n: int): int { requires(n < 9); let i = 0; while (i < n) { invariant(i === 0); i++; } return i; }`, "invariant"],
  "invariant skipped by continue": [`export function f(n: int): int { requires(n < 9); let k = 0; for (let i = 0; i < n; i++) { invariant(k === 0); if (i === 3) { k = 1; continue; } } return k; }`, "invariant"],
  "loop effect forgotten": [`export function f(n: int): int { ensures((r) => r === 0); requires(n < 9); let k = 0; for (let i = 0; i < n; i++) { invariant(i >= 0); k = 1; } return k; }`, "ensures"],
  "break leaves early": [`export function f(n: int): int { ensures((r) => r >= n); let i = 0; while (i < n) { invariant(i >= 0); if (i === 3) break; i++; } return i; }`, "ensures"],
  "infinite loop claimed total": [`export function f(n: int): int { total(); while (n > 0) { decreases(n); } return n; }`, "decreases"],
  "measure falls without a floor": [`export function f(n: int): int { total(); requires(n < 100); let i = n; while (i !== 5) { invariant(i <= 100 && i > -1000000); decreases(i); if (i > -999999) i--; } return i; }`, "decreases"],
  "endless recursion claimed total": [`export function f(n: int): int { total(); decreases(n); return f(n); }`, "decreases"],
  "mutual recursion claimed total": [`export function f(n: int): int { total(); decreases(n); return g(n); } function g(n: int): int { total(); decreases(n); return f(n); }`, "decreases"],
  "inconsistent spec": [`function s(n: int): int { spec(); decreases(n); return s(n) + 1; } export function f(): int { ensures((r) => s(0) === s(0) + 1); return 0; }`, "decreases"],
  "spec not terminating below zero": [`function s(n: int): int { spec(); decreases(n); return n === 0 ? 0 : s(n - 1); } export function f(): int { ensures((r) => s(3) === 0); return 0; }`, "decreases"],
  "false assert": [`export function f(a: int): void { total(); assert(a > 0); }`, "assert"],
  "reachable throw": [`export function f(a: int): int { total(); if (a > 0) throw new Error("x"); return a; }`, "throw"],
  "branch fact leaking": [`export function f(a: int, b: int): int { ensures((r) => b !== 0); const q = b === 0 ? 0 : a % b; return q; }`, "ensures"],
  "call fact leaking from a branch": [`function no(a: int): int { requires(a > 0); ensures((r) => a > 0); return a; } export function f(a: int): int { ensures((r) => a > 0); const x = a > 0 ? no(a) : 0; return x; }`, "ensures"],
  "shadowed variable": [`export function f(a: int): int { ensures((r) => r === 1); const x = 0; { const x = 1; } return x; }`, "ensures"],
  "reassigned parameter": [`export function f(a: int): int { requires(a < 9); ensures((r) => r === a); a++; return a; }`, "ensures"],
  "switch shares a body across labels": [`export function f(n: int): int { ensures((r) => r === 1); let k = 0; switch (n) { case 0: case 1: k = 2; break; default: k = 1; } return k; }`, "ensures"],
  "switch misses the default": [`export function f(n: int): int { ensures((r) => r === n); let k = 0; switch (n) { case 0: k = 1; break; default: k = 0; } return k; }`, "ensures"],
  "for...of keeps a later element": [`export function f(xs: readonly int[]): int { requires(xs.length > 0); ensures((r) => r === xs[0]!); let s = 0; for (const x of xs) { invariant(true); s = x; } return s; }`, "ensures"],
  "entries skips the empty case": [`export function f(xs: readonly int[]): int { total(); ensures((r) => r === xs.length); let last = -1; for (const [i, x] of xs.entries()) { invariant(i >= 0 && i <= xs.length); decreases(xs.length - i); last = i; } return last; }`, "ensures"],
  "entries position is not the next one": [`export const f = (xs: int[]): int => { total(); let s = 0; for (const [i, x] of xs.entries()) { s = xs[i + 1]!; } return s; };`, "bounds"],
  "entries position off by one": [`export const f = (xs: int[]): int => { total(); requires(xs.length < 99); let n = 0; for (const [i, x] of xs.entries()) { invariant(n === i + 1); n++; } return n; };`, "invariant"],
  "entries position changed in the body": [`export const f = (xs: int[]): int => { total(); requires(xs.length < 99); ensures((r) => r === 0); let n = 0; for (let [i, x] of xs.entries()) { invariant(n === 0 || i > 0); n = i; i = 50; } return n; };`, "ensures"],
  "for...of result ignores later items": [`export const f = (xs: int[]): int => { ensures((r) => forall(0, xs.length, (i) => xs[i]! <= r)); let b = 0; for (const x of xs) { b = x; } return b; };`, "ensures"],
  "for...of over an empty array": [`export const f = (xs: int[]): int => { ensures((r) => r === 1); let b = 0; for (const x of xs) { invariant(b === 0 || b === 1); b = 1; } return b; };`, "ensures"],
  "for...of invariant false on entry": [`export const f = (xs: int[]): int => { total(); let b = 0; for (const x of xs) { invariant(b === 1); b = 1; } return b; };`, "invariant"],
  "for...of index off by one": [`export const f = (xs: int[]): int => { ensures((r) => r === xs.length + 1); requires(xs.length < 99); let n = 0; for (const x of xs) { invariant(n === index() + 1); n++; } return n; };`, "invariant"],
  "for...of break leaves items unseen": [`export const f = (xs: int[]): boolean => { ensures((r) => implies(r, forall(0, xs.length, (i) => xs[i]! > 0))); for (const x of xs) { invariant(forall(0, index(), (i) => xs[i]! > 0)); if (x <= 0) break; } return true; };`, "ensures"],
  "for...of continue skips the update": [`export const f = (xs: int[]): int => { requires(xs.length < 99); let n = 0; for (const x of xs) { invariant(n === index()); if (x === 7) continue; n++; } return n; };`, "invariant"],
  "for...of item is an arbitrary element": [`export const f = (xs: int[]): void => { total(); for (const x of xs) { assert(x >= 0); } };`, "assert"],
  "for...of item may be NaN": [`export const f = (xs: number[]): void => { total(); for (const x of xs) { assert(x === x); } };`, "assert"],
  "for...of next item is out of range": [`export const f = (xs: int[]): int => { total(); let i = 0; let s = 0; for (const x of xs) { invariant(i === index()); s = xs[i + 1]!; i++; } return s; };`, "bounds"],
  "for...of nested index is the inner one": [`export const f = (xs: int[], ys: int[]): void => { total(); for (const x of xs) { for (const y of ys) { assert(index() < xs.length); } } };`, "assert"],
  "switch falls through": [`export const f = (a: int): int => { ensures((r) => implies(a === 1, r === 1)); let r = 0; switch (a) { case 1: r = 1; case 2: r = 2; } return r; };`, "ensures"],
  "switch with no match": [`export const f = (a: int): int => { ensures((r) => r > 0); let r = 0; switch (a) { case 1: r = 1; break; case 2: r = 2; break; } return r; };`, "ensures"],
  "switch default written first": [`export const f = (a: int): int => { ensures((r) => r === 5); switch (a) { default: return 5; case 1: return 6; } };`, "ensures"],
  "switch default falls into a case": [`export const f = (a: int): int => { ensures((r) => implies(a === 9, r === 1)); let r = 0; switch (a) { default: r = 1; case 1: r = 2; } return r; };`, "ensures"],
  "switch break does not leave the loop": [`export const f = (n: int): int => { requires(n === 5); ensures((r) => r === 0); let i = 0; while (i < n) { invariant(0 <= i && i <= n); switch (i) { case 0: break; } i++; } return i; };`, "ensures"],
  "switch case expression overflows": [`export const f = (a: int): int => { total(); switch (a) { case a + 1: return 1; default: return 0; } };`, "overflow"],
  "switch on NaN never matches": [`export const f = (a: number): int => { ensures((r) => r === 1); switch (a) { case a: return 1; default: return 0; } };`, "ensures"],
  "wrong field": [`interface P { x: int; y: int } export function f(p: P): P { ensures((r) => r.x === p.x); return { ...p, x: p.y }; }`, "ensures"],
};
for (const [name, [source, kind]] of Object.entries(wrong)) {
  test(`rejects: ${name}`, async () => {
    const r = await check(source);
    assert.deepEqual(r.errors, []);
    assert.equal(r.ok, false);
    const bad = r.functions.flatMap((f) => f.goals).filter((g) => g.status !== "proved");
    assert.ok(bad.some((g) => g.kind === kind), JSON.stringify(r.functions, null, 1));
  });
}
