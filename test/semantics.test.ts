// Compare the logical model with the real JavaScript engine: each case computes a value by running
// the operator, then asks for a proof that the model gives the same value (and not another one).
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { check } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const lit = (n: number): string => (Number.isNaN(n) ? "NaN" : n === Infinity ? "Infinity" : n === -Infinity ? "-Infinity" : Object.is(n, -0) ? "-0" : String(n));
const same = (e: string, v: number): string => (Number.isNaN(v) ? `Number.isNaN(${e})` : v === 0 ? `1 / (${e}) === ${Object.is(v, -0) ? "-Infinity" : "Infinity"}` : `${e} === ${lit(v)}`);

const allProved = async (cases: string[]): Promise<void> => {
  const body = cases.map((c, i) => `export function f${i}(): void { total(); ${c} }`).join("\n");
  const r = await check(body);
  assert.deepEqual(r.errors, []);
  assert.equal(r.functions.length, cases.length);
  for (const f of r.functions) assert.equal(f.status, "verified", `${cases[Number(f.name.slice(1))]}\n${JSON.stringify(f, null, 1)}`);
};

test("int operators match the engine", async () => {
  const M = Number.MAX_SAFE_INTEGER;
  const xs = [0, 1, -1, 2, -2, 3, 7, -7, 10, -10, M, -M, M - 1];
  const cases: string[] = [];
  for (const a of xs) for (const b of xs) {
    const parts = [`Math.min(a, b) === ${Math.min(a, b) + 0}`, `Math.max(a, b) === ${Math.max(a, b) + 0}`, `(a < b) === ${a < b}`, `(a >= b) === ${a >= b}`];
    if (b !== 0) parts.push(`a % b === ${(a % b) + 0}`, ...(["floor", "ceil", "trunc"] as const).map((f) => `Math.${f}(a / b) === ${Math[f](a / b) + 0}`));
    cases.push(`const a: int = ${a}; const b: int = ${b}; assert(${parts.join(" && ")});`);
  }
  await allProved(cases);
});

test("number operators match the engine", async () => {
  const xs = [0, -0, 0.1, 0.2, -1.5, 3, 1e308, -1e308, 5e-324, Infinity, -Infinity, NaN];
  const cases: string[] = [];
  for (const a of xs) for (const b of xs) {
    const pre = `const a: number = ${lit(a)}; const b: number = ${lit(b)};`;
    const parts = [
      same("a + b", a + b), same("a - b", a - b), same("a * b", a * b), same("a / b", a / b),
      same("Math.min(a, b)", Math.min(a, b)), same("Math.max(a, b)", Math.max(a, b)), same("Math.floor(a)", Math.floor(a)),
      same("Math.ceil(a)", Math.ceil(a)), same("Math.trunc(a)", Math.trunc(a)), same("Math.abs(a)", Math.abs(a)), same("-a", -a),
      `(a < b) === ${a < b}`, `(a <= b) === ${a <= b}`, `(a === b) === ${a === b}`, `(a !== b) === ${a !== b}`,
      `Number.isInteger(a) === ${Number.isInteger(a)}`, `Number.isFinite(a) === ${Number.isFinite(a)}`,
    ];
    cases.push(`${pre} assert(${parts.join(" && ")});`);
  }
  await allProved(cases);
});

test("bitwise operators match the engine", async () => {
  const M = Number.MAX_SAFE_INTEGER, xs = [0, 1, -1, 5, 255, -256, 2 ** 31 - 1, 2 ** 31, -(2 ** 31), 2 ** 32, 2 ** 32 + 7, -(2 ** 33) - 3, M, -M];
  const shifts = [0, 1, 7, 31, 32, 33, -1];
  const cases = xs.flatMap((a) => xs.map((b) => `const a: int = ${a}; const b: int = ${b}; assert((a & b) === ${a & b} && (a | b) === ${a | b} && (a ^ b) === ${a ^ b} && ~a === ${~a});`));
  for (const a of xs) for (const n of shifts) {
    cases.push(`const a: int = ${a}; assert((a << ${n}) === ${a << n} && (a >> ${n}) === ${a >> n} && (a >>> ${n}) === ${a >>> n});`);
    cases.push(`const a: int = ${a}; const n: int = ${n}; let k: int = n; if (a === ${a}) k = n + 0; assert((a << k) === ${a << n} && (a >> k) === ${a >> n} && (a >>> k) === ${a >>> n});`);
    cases.push(`const a: int = ${a}; assert((a & ${n}) === ${a & n} && (a | ${n}) === ${a | n} && (a ^ ${n}) === ${a ^ n});`);
  }
  await allProved(cases);
});
