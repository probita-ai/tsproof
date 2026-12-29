// String methods that the solver has no direct match for.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { check, mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("more string methods match the engine", async () => {
  const texts = ["", "a", "ab", "aba", "x😀y", " \ufeff\t", "\u00a0 a b\n"];
  const j = (x: unknown): string => JSON.stringify(x);
  const cases: string[] = [];
  const add = (a: string, b: string, claims: string[]): void => {
    cases.push(`export const f${cases.length} = (): void => { total(); const a: string = ${j(a)}; const b: string = ${j(b)}; ${claims.map((c) => `assert(${c});`).join(" ")} };`);
  };
  for (const a of texts) for (const b of texts) {
    add(a, b, [`a.lastIndexOf(b) === ${a.lastIndexOf(b)}`, `a.replace(b, "-") === ${j(a.replace(b, "-"))}`]);
    add(a, b, [`(a < b) === ${a < b}`, `(a >= b) === ${a >= b}`, `(a <= b) === ${a <= b}`, `(a > b) === ${a > b}`]);
    add(a, b, [`a.padStart(5, b) === ${j(a.padStart(5, b))}`, `a.padEnd(4, b) === ${j(a.padEnd(4, b))}`]);
  }
  for (const a of texts) {
    add(a, "", [`a.padEnd(4) === ${j(a.padEnd(4))}`, `a.repeat(2) === ${j(a.repeat(2))}`, `a.repeat(0) === ""`, `a.replaceAll("a", "bc") === ${j(a.replaceAll("a", "bc"))}`]);
    add(a, "", [`a.trim() === ${j(a.trim())}`]);
    add(a, "", [`a.trimStart() === ${j(a.trimStart())}`]);
    add(a, "", [`a.trimEnd() === ${j(a.trimEnd())}`]);
    if (a) cases.push(`export const f${cases.length} = (): void => { total(); const a: string = ${j(a)}; const n = a.charCodeAt(${a.length - 1}); assert(n === ${a.charCodeAt(a.length - 1)}); };`);
  }
  for (const a of ["", "aZ", "@[`{", "m9é".slice(0, 2)]) add(a, "", [`a.toUpperCase() === ${j(a.toUpperCase())}`, `a.toLowerCase() === ${j(a.toLowerCase())}`]);
  const r = await check(cases.join("\n"));
  assert.deepEqual(r.errors, []);
  assert.deepEqual(r.functions.filter((f) => f.status !== "verified").map((f) => `${cases[Number(f.name.slice(1))]} ${f.error?.message ?? f.goals.filter((g) => g.status !== "proved").map((g) => `${g.message} ${g.status}`).join("; ")}`), []);
});

test("what more string methods promise", async () => assert.deepEqual(await mismatches(`
export const ok_last = (s: string): int => { total(); ensures((r) => r < s.length || s === ""); return s.lastIndexOf("/"); };
export const ok_lastFound = (s: string, p: string): int => { total(); ensures((r) => r === -1 ? !s.includes(p) : s.slice(r, r + p.length) === p); return s.lastIndexOf(p); };
export const bad_ensures_lastIsFirst = (s: string): boolean => { total(); ensures((r) => r); return s.lastIndexOf("a") === s.indexOf("a"); };
export const ok_replace = (s: string): string => { total(); ensures((r) => implies(!s.includes("a"), r === s)); return s.replace("a", "b"); };
export const bad_ensures_replaceOne = (s: string): string => { total(); ensures((r) => !r.includes("a")); return s.replace("a", "b"); };
export const bad_argument_dollar = (s: string, t: string): string => { total(); return s.replace("a", t); };
export const bad_argument_dollarLiteral = (s: string): string => { total(); return s.replace("a", "$&"); };
export const bad_argument_emptySearch = (s: string, p: string): string => { total(); return s.replaceAll(p, "x"); };
export const bad_argument_repeat = (s: string, n: int): string => { total(); return s.repeat(n); };
export const bad_bounds_code = (s: string): int => { total(); return s.charCodeAt(0); };
export const ok_code = (s: string): int => { total(); requires(s.length > 0); ensures((r) => 0 <= r && r <= 65535); return s.charCodeAt(0); };
export const ok_trim = (s: string): string => { total(); ensures((r) => r.length <= s.length && s.includes(r) && r.charAt(0) !== " "); return s.trim(); };
export const bad_ensures_trimSame = (s: string): string => { total(); ensures((r) => r === s); return s.trim(); };
export const bad_argument_upper = (s: string): string => { total(); return s.toUpperCase(); };
export const ok_sameTwice = (s: string): string => { total(); requires(s.length < 5); ensures((r) => r === s.trim()); return s.trim(); };
export const ok_order = (a: string, b: string): boolean => { total(); ensures((r) => r === !(b <= a)); return a < b; };
export const bad_ensures_order = (a: string, b: string): boolean => { total(); ensures((r) => r); return a <= b; };
export const no_regex = (s: string): string => { total(); return s.replace(/a/, "b"); };
export const no_mixed = (s: string): boolean => { total(); return (s as unknown as int) < 3; };
export const no_quantTrim = (xs: string[]): boolean => { total(); ensures((r) => forall(0, xs.length, (i) => xs[i]!.trim() === "")); return true; };
`), []));

test("parseInt", async () => assert.deepEqual(await mismatches(`
export const ok_literal = (): int => { total(); ensures((r) => r === 42); return parseInt("0042", 10); };
export const ok_checked = (s: string): int => { total(); requires(s.length > 0 && s.length < 9 && forall(0, s.length, (i) => s.charAt(i) >= "0" && s.charAt(i) <= "9")); ensures((r) => r >= 0); return Number.parseInt(s, 10); };
export const bad_argument_any = (s: string): int => { total(); return parseInt(s, 10); };
export const bad_argument_empty = (): int => { total(); return parseInt("", 10); };
export const bad_argument_space = (): int => { total(); return parseInt(" 1", 10); };
export const bad_argument_long = (): int => { total(); return parseInt("12345678901234567", 10); };
export const bad_argument_wide = (): int => { total(); return parseInt("\u0661", 10); };
export const bad_ensures_contract = (s: string): int => { total(); ensures((r) => r === parseInt(s, 10)); return 0; };
export const bad_ensures_contractNaN = (): boolean => { total(); ensures((r) => r === (parseInt("x", 10) === -1)); return true; };
export const ok_contract = (): int => { total(); ensures((r) => r === parseInt("17", 10)); return 17; };
export const no_base = (): int => { total(); return parseInt("1", 16); };
export const no_noBase = (): int => { total(); return parseInt("1"); };
`), []));

test("the case of one character", async () => {
  // The facts given to the solver, for every ASCII character.
  for (let n = 0; n < 128; n++) {
    const s = String.fromCharCode(n);
    for (const [t, a, z, b, y] of [[s.toUpperCase(), "a", "z", "A", "Z"], [s.toLowerCase(), "A", "Z", "a", "z"]] as const) assert.ok(t.length === 1 && (t < a || t > z) && (a <= s && s <= z ? b <= t && t <= y : t === s), s);
  }
  assert.deepEqual(await mismatches(`
export const ok_lower = (c: string): string => { total(); requires(c.length === 1 && c >= "A" && c <= "Z"); ensures((r) => r.length === 1 && r >= "a" && r <= "z"); return c.toLowerCase(); };
export const ok_same = (c: string): string => { total(); requires(c.length === 1 && c >= "0" && c <= "9"); ensures((r) => r === c); return c.toUpperCase(); };
export const bad_ensures_lower = (c: string): string => { total(); requires(c.length === 1 && c >= "A" && c <= "Z"); ensures((r) => r === c); return c.toLowerCase(); };
export const bad_argument_wide = (c: string): string => { total(); requires(c.length === 1); return c.toLowerCase(); };
`), []);
});
