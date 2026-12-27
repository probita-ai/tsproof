// Strings, null, undefined, optional fields and unions.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { check, mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("string operations match the engine", async () => {
  const texts = ["", "a", "ab", "aba", "😀", "x😀y", "\ud83d", "é", "a\"b\\", "\n\u0000\u2028", "ab ab"];
  const cases: string[] = [];
  const j = (x: unknown): string => JSON.stringify(x);
  for (const a of texts) for (const b of texts) {
    const parts = [`a.length === ${a.length}`, `a + b === ${j(a + b)}`, `(a === b) === ${a === b}`, `a.includes(b) === ${a.includes(b)}`, `a.startsWith(b) === ${a.startsWith(b)}`, `a.endsWith(b) === ${a.endsWith(b)}`, `a.indexOf(b) === ${a.indexOf(b)}`, `\`<\${a}>\` === ${j(`<${a}>`)}`];
    for (const i of [-3, -1, 0, 1, 2, 9]) {
      parts.push(`a.slice(${i}) === ${j(a.slice(i))}`, `a.charAt(${i}) === ${j(a.charAt(i))}`);
      for (const k of [-2, 0, 1, 3]) parts.push(`a.slice(${i}, ${k}) === ${j(a.slice(i, k))}`);
    }
    cases.push(`export const f${cases.length} = (): void => { total(); const a: string = ${j(a)}; const b: string = ${j(b)}; assert(${parts.join(" && ")}); };`);
  }
  const r = await check(cases.join("\n"));
  assert.deepEqual(r.errors, []);
  assert.equal(r.functions.length, texts.length ** 2);
  for (const f of r.functions) assert.equal(f.status, "verified", `${cases[Number(f.name.slice(1))]}\n${JSON.stringify(f, null, 1)}`);
});

test("strings", async () => assert.deepEqual(await mismatches(`
const PREFIX = "id-";
export const ok_label = (s: string): string => { total(); ensures((r) => r.startsWith("id-") && r.length === s.length + 3); return PREFIX + s; };
export const bad_ensures_label = (s: string): string => { total(); ensures((r) => r.length > 3); return PREFIX + s; };
export const ok_drop = (s: string): string => { total(); ensures((r) => implies(s.startsWith("id-"), s === "id-" + r)); return s.startsWith("id-") ? s.slice(3) : s; };
export const bad_ensures_emptyIncluded = (s: string): boolean => { total(); ensures((r) => !r); return s.includes(""); };
export const bad_ensures_order = (a: string, b: string): string => { total(); ensures((r) => r === b + a); return a + b; };
export const ok_items = (xs: readonly string[]): string => { total(); requires(xs.length > 0); ensures((r) => r === xs[0]!); return xs[0]!; };
export const ok_find = (xs: readonly string[], s: string): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => xs[i]! === s)); for (const x of xs) { invariant(forall(0, index(), (i) => xs[i]! !== s)); if (x === s) return true; } return false; };
export const no_mixed = (s: string, n: int): string => { total(); return s + n; };
export const ok_compare = (a: string, b: string): boolean => { total(); return a < b; };
export const no_at = (a: string): boolean => { total(); return a[0] === "a"; };
export const bad_argument_case = (a: string): string => { total(); return a.toUpperCase(); };
`), []));

test("null, undefined and unions", async () => assert.deepEqual(await mismatches(`
type Shape = { kind: "circle"; radius: int } | { kind: "box"; width: int; height: int };
type Level = "low" | "high";
interface User { name: string; age?: int }
const find = (xs: readonly int[], x: int): int | null => { total(); ensures((r) => r === null || (0 <= r && r < xs.length && xs[r]! === x)); for (let i = 0; i < xs.length; i++) { invariant(0 <= i); decreases(xs.length - i); if (xs[i]! === x) return i; } return null; };

export const ok_default = (x: int | null): int => { total(); ensures((r) => r === (x === null ? 0 : x)); return x === null ? 0 : x; };
export const ok_nullish = (x: int | null | undefined): int => { total(); ensures((r) => implies(x !== null && x !== undefined, r === x)); return x ?? 5; };
export const bad_ensures_nullish = (x: int | null): int => { total(); ensures((r) => r !== 5); return x ?? 5; };
export const bad_type_bang = (x: int | null): int => { total(); return x!; };
export const ok_bang = (x: int | null): int => { total(); requires(x !== null); ensures((r) => r === x); return x!; };
export const ok_useFind = (xs: readonly int[]): int => { total(); const i = find(xs, 3); if (i === null) return 3; const v = xs[i]!; assert(v === 3); return v; };
export const bad_type_useFind = (xs: readonly int[]): int => { total(); const i = find(xs, 3); return xs[i!]!; };
export const bad_ensures_undefinedIsNotNull = (x: int | null | undefined): boolean => { total(); ensures((r) => r); return x !== null || x === null && x !== undefined ? x !== undefined : true; };
export const ok_variable = (xs: readonly int[]): int | null => { total(); ensures((r) => (r === null) === (xs.length === 0)); let best: int | null = null; for (const x of xs) { invariant((best === null) === (index() === 0)); if (best === null || x > best) best = x; } return best; };

export const ok_area = (s: Shape): int => { total(); requires(implies(s.kind === "box", true)); ensures((r) => s.kind !== "circle" || r === s.radius); switch (s.kind) { case "circle": return s.radius; case "box": return s.width; } };
export const ok_tag = (s: Shape): boolean => { total(); ensures((r) => r === (s.kind === "circle")); return s.kind !== "box"; };
export const bad_type_wrongField = (s: Shape): int => { total(); return (s as { kind: "circle"; radius: int }).radius; };
export const ok_make = (n: int): Shape => { total(); ensures((r) => r.kind === (n > 0 ? "circle" : "box")); if (n > 0) return { kind: "circle", radius: n }; return { kind: "box", width: 0, height: 0 }; };
export const bad_ensures_make = (n: int): Shape => { total(); ensures((r) => r.kind === "box"); return { kind: "circle", radius: n }; };

export const ok_level = (l: Level): int => { total(); ensures((r) => r === 1 || r === 2); if (l === "low") return 1; if (l === "high") return 2; throw new Error("unreachable"); };
export const ok_pick = (c: boolean): Level => { total(); ensures((r) => (r === "low") === c); return c ? "low" : "high"; };
export const ok_optional = (u: User): int => { total(); ensures((r) => implies(u.age === undefined, r === 0)); return u.age ?? 0; };
export const bad_type_optional = (u: User): int => { total(); return u.age!; };
export const ok_missingField = (): User => { total(); ensures((r) => r.age === undefined); return { name: "a" }; };
export const no_hiddenField = (p: { name: string }): User => { total(); ensures((r) => r.age === undefined); return p; };
export const ok_typeof = (x: int | string): int => { total(); ensures((r) => implies(typeof x === "string", r >= 0)); if (typeof x === "string") return x.length; return x; };
export const bad_ensures_typeof = (x: int | string): boolean => { total(); ensures((r) => r); return typeof x === "string"; };
export const no_truthy = (x: int | null): int => { total(); if (x) return 1; return 0; };
export const no_mixedNumbers = (x: int | number): int => { total(); return 0; };
`.replace("(s as { kind: \"circle\"; radius: int }).radius", "s.kind === \"box\" ? 0 : helper(s)").replace("export const bad_type_wrongField", "const helper = (s: Shape): int => { total(); requires(s.kind === \"box\"); if (s.kind === \"box\") return s.width; throw new Error(); };\nexport const bad_precondition_wrongField")), []));
