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
