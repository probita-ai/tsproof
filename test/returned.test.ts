// Functions that return functions, and what those keep between calls.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { audit, diff, emit, verify, writeTests } from "../dist/api.js";
import ts from "typescript";
import { check, mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const NEGATE = `
const negate = <T>(test: (x: T) => boolean): ((x: T) => boolean) => { total(); return (x: T): boolean => { total(); ensures((r: boolean) => r === !test(x)); return !test(x); }; };
const adder = (n: int): ((x: int) => int) => { total(); requires(0 <= n && n <= 100); return (x: int): int => { total(); ensures((r: int) => r === Math.min(x, 1000) + n); return Math.min(x, 1000) + n; }; };
`;
const COUNTER = `
const counter = (start: int): (() => int) => {
  total(); requires(0 <= start && start <= 100); ensures(() => n === start);
  let n = start;
  return (): int => { total(); invariant(0 <= n && n <= 1000); ensures((r: int) => r === old(n) && n === Math.min(old(n) + 1, 1000)); const was = n; if (n < 1000) n++; return was; };
};
`;

test("functions that return functions", async () => {
  assert.deepEqual(await mismatches(`${NEGATE}
export const ok_use = (x: int): boolean => { total(); ensures((r) => r === (x <= 5)); const small = negate((y: int) => y > 5); return small(x); };
export const bad_ensures_use = (x: int): boolean => { total(); ensures((r) => r === (x > 5)); const small = negate((y: int) => y > 5); return small(x); };
export const ok_right_away = (x: int): int => { total(); requires(x < 0 && x > -9); ensures((r) => r === x + 7); return adder(7)(x); };
export const bad_precondition_make = (x: int): int => { total(); return adder(-1)(x); };
const twice = (f: (x: int) => int, x: int): int => { total(); ensures((r) => r === f(f(x))); return f(f(x)); };
export const ok_passedOn = (): int => { total(); ensures((r) => r === 7); return twice(adder(3), 1); };
export const ok_result = (n: int): ((x: int) => int) => { total(); ensures((r: (x: int) => int) => r(4) === n); return (x) => x > 0 ? n : 0; };
export const bad_ensures_result = (n: int): ((x: int) => int) => { total(); ensures((r: (x: int) => int) => r(-4) === n); return (x) => x > 0 ? n : 0; };
const constant = <T>(x: T): (() => T) => { total(); ensures((r: () => T) => r() === x); return () => x; };
export const ok_constant = (n: int): int => { total(); ensures((r) => r === n); const f = constant(n); return f(); };
const atLeast = (limit: int): ((x: int) => boolean) => { total(); return (x: int): boolean => { total(); ensures((r: boolean) => r === (x >= limit)); return x >= limit; }; };
export const ok_every = (a: readonly int[]): boolean => { total(); ensures((r) => r === forall(0, a.length, (i) => a[i]! >= 18)); const f = atLeast(18); return a.every((x) => f(x)); };
export const bad_ensures_every = (a: readonly int[]): boolean => { total(); ensures((r) => r === forall(0, a.length, (i) => a[i]! >= 19)); const f = atLeast(18); return a.every((x) => f(x)); };
export const ok_everyLater = (a: readonly int[]): boolean => { total(); ensures((r) => r === forall(1, a.length, (i) => a[i]! >= 18)); const f = atLeast(18); const b = a.slice(1); return b.every((x) => f(x)); };
`), []);
});

test("returned functions that do not do what they say", async () => {
  assert.deepEqual(await mismatches(`
export const ok_maker = (n: int): ((x: int) => int) => { total(); return (x: int): int => { total(); ensures((r: int) => r === n); return n; }; };
export const ok_wrong = (n: int): ((x: int) => int) => { total(); return (x: int): int => { total(); ensures((r: int) => r === x); return n; }; };
export const ok_over = (n: int): ((x: int) => int) => { total(); return (x: int): int => { total(); return x + n; }; };
export const ok_ends = (n: int): ((x: int) => int) => { total(); return (x: int): int => { total(); let i = 0; while (i < 5) { invariant(i <= 5); decreases(i); i++; } return i; }; };
`).then((out) => out.map((x) => x.split(":")[0])), ["ok_wrong", "ok_wrong()", "ok_over", "ok_over()", "ok_ends", "ok_ends()"]);
});

test("what a returned function keeps", async () => {
  assert.deepEqual(await mismatches(`${COUNTER}
export const ok_counts = (): int => { total(); ensures((r) => r === 7); const next = counter(5); const a = next(); const b = next(); return b + 1; };
export const bad_ensures_counts = (): int => { total(); ensures((r) => r === 5); const next = counter(5); const a = next(); const b = next(); return b; };
export const ok_apart = (): int => { total(); ensures((r) => r === 1); const p = counter(0); const q = counter(1); const a = p(); const b = p(); const c = q(); return c; };
export const ok_alias = (): int => { total(); ensures((r) => r === 1); const p = counter(0); const q = p; const a = p(); const b = q(); return b; };
export const bad_ensures_loop = (n: int): int => { total(); ensures((r) => r === 0); const p = counter(0); for (let i = 0; i < n; i++) { invariant(i >= 0); decreases(n - i); const a = p(); } const b = p(); return b; };
export const ok_loop = (n: int): int => { total(); ensures((r) => 0 <= r && r <= 1000); const p = counter(0); for (let i = 0; i < n; i++) { invariant(i >= 0); decreases(n - i); const a = p(); } const b = p(); return b; };
export const ok_branch = (c: boolean): int => { total(); ensures((r) => r === (c ? 1 : 0)); const p = counter(0); if (c) { const a = p(); } const b = p(); return b; };
export const no_sum = (): int => { total(); const p = counter(0); return p() + p(); };
export const no_passed = (xs: int[]): int => { total(); const p = counter(0); return run(p); };
const run = (f: () => int): int => { total(); return f(); };
export const no_inMap = (xs: int[]): int[] => { total(); const p = counter(0); return xs.map((x) => p()); };
export const no_array = (): int => { total(); const ps = [counter(0)]; return 1; };
export const no_contract = (): int => { total(); const p = counter(0); assert(p() === 0); return 1; };
export const no_returned = (): (() => int) => { total(); return counter(0); };
export const no_caught = (): (() => int) => { total(); const p = counter(0); return (): int => { total(); ensures((r) => r >= 0); const a = p(); return a; }; };
const same = <T>(x: T): T => { total(); ensures((r: T) => r === x); return x; };
export const no_generic = (): int => { total(); const p = same(counter(0)); return 1; };
`).then((out) => out.filter((x) => !x.startsWith("no_caught()"))), []);
});

test("arrays and maps that are kept", async () => {
  assert.deepEqual(await mismatches(`
const memo = (f: (x: int) => int): ((x: int) => int) => {
  total();
  const seen = new Map<int, int>();
  return (x: int): int => { total(); invariant(forall(seen, (k: int) => seen.get(k) === f(k))); ensures((r: int) => r === f(x)); ensures(() => seen.has(x)); const known = seen.get(x); if (known !== undefined) return known; const y = f(x); seen.set(x, y); return y; };
};
export const ok_memo = (x: int): int => { total(); requires(0 < x && x < 9); ensures((r) => r === 2 * x); const f = memo((y) => Math.min(y, 100)); const a = f(x); const b = f(x); return a + b; };
const stack = (): ((x: int) => int) => { total(); ensures(() => xs.length === 0); const xs: int[] = []; return (x: int): int => { total(); invariant(xs.length <= 50); ensures((r: int) => xs.length === Math.min(old(xs).length + 1, 50) && r === xs.length); if (xs.length < 50) xs.push(x); return Math.min(xs.length, 50); }; };
const firsts = (n: int): ((i: int) => int) => { total(); const table = [n, n + 0]; return (i: int): int => { total(); ensures((r: int) => r === n); return i === 0 ? table[0]! : table[1]!; }; };
export const ok_firsts = (n: int): int => { total(); ensures((r) => r === n); const f = firsts(n); return f(3); };
export const ok_stack = (): int => { total(); ensures((r) => r === 2); const push = stack(); const a = push(7); const b = push(7); return b; };
export const bad_ensures_stack = (): int => { total(); ensures((r) => r === 1); const push = stack(); const a = push(7); const b = push(7); return b; };
`), []);
});

test("nothing that a returned function uses can change behind its back", async () => {
  assert.deepEqual(await mismatches(`${NEGATE}
const head = (xs: readonly int[]): (() => int) => { total(); requires(xs.length > 0); return (): int => { total(); ensures((r: int) => r === xs[0]!); return xs[0]!; }; };
export const ok_copy = (): int => { total(); ensures((r) => r === 1); const xs = [1, 2]; const f = head(xs.slice()); xs[0] = 9; return f(); };
export const no_array = (): int => { total(); const xs = [1, 2]; const f = head(xs); xs[0] = 9; return f(); };
export const no_letInArrow = (x: int): boolean => { total(); let k = 1; const f = negate((y: int) => y > k); k = 5; return f(x); };
export const ok_constInArrow = (x: int): boolean => { total(); ensures((r) => r === (x <= 1)); const k = 1; const f = negate((y: int) => y > k); return f(x); };
export const no_arrayInArrow = (x: int): boolean => { total(); const xs = [1]; const f = negate((y: int) => y > xs[0]!); xs[0] = 5; return f(x); };
export const no_changesParameter = (xs: int[]): (() => int) => { total(); modifies(xs); requires(xs.length > 0); return (): int => { total(); ensures((r: int) => r === xs[0]!); return xs[0]!; }; };
export const no_changesParameterShort = (xs: int[]): (() => int) => { total(); modifies(xs); return () => xs.length; };
export const no_parameterChanges = (n: int): (() => int) => { total(); requires(n < 9); n++; return (): int => { total(); ensures((r: int) => r === n); return n; }; };
const keep = (): ((xs: readonly int[]) => int) => { total(); let n = 0; return (xs: readonly int[]): int => { total(); ensures((r: int) => r === old(n)); const was = n; n = xs.length; return was; }; };
export const no_given = (): int => { total(); const xs = [1]; const f = keep(); const a = f(xs); xs[0] = 2; return a; };
`).then((out) => out.filter((x) => !/^no_\w+\(\)/.test(x))), []);
});

test("counting calls", async () => {
  assert.deepEqual(await mismatches(`
const once = <T>(make: () => T): (() => T) => {
  total(); ensures(() => calls(make) === 0);
  let done = false; let value: T | undefined = undefined;
  return (): T => {
    total(); invariant(calls(make) === (done ? 1 : 0)); invariant(implies(done, value !== undefined && value! === make()));
    ensures((r: T) => r === make()); ensures(() => done && calls(make) === 1);
    if (!done) { value = make(); done = true; }
    return value!;
  };
};
export const ok_once = (): int => { total(); ensures((r) => r === 4); const f = once(() => 4); const a = f(); const b = f(); return b; };
export const ok_one = (f: (x: int) => int): int => { total(); ensures(() => calls(f) === 1); return f(3); };
export const bad_ensures_two = (f: (x: int) => int): boolean => { total(); ensures(() => calls(f) === 1); return f(3) === f(4); };
export const ok_maybe = (c: boolean, f: (x: int) => int): int => { total(); ensures(() => calls(f) === (c ? 1 : 0)); return c ? f(3) : 0; };
export const ok_short = (c: boolean, f: (x: int) => boolean): boolean => { total(); ensures(() => calls(f) === (c ? 1 : 0)); return c && f(3); };
export const ok_loop = (xs: int[], f: (x: int) => int): void => { total(); ensures(() => calls(f) === xs.length); for (const x of xs) { invariant(calls(f) === index()); const y = f(x); } };
export const bad_ensures_loop = (xs: int[], f: (x: int) => int): void => { total(); ensures(() => calls(f) === 0); for (const x of xs) { const y = f(x); } };
export const no_inArrow = (xs: int[], f: (x: int) => boolean): boolean => { total(); ensures(() => calls(f) <= xs.length); return xs.every((x) => f(x)); };
const use = (f: (x: int) => int): int => { total(); return f(1); };
export const no_passedOn = (f: (x: int) => int): int => { total(); ensures(() => calls(f) === 0); return use(f); };
export const no_otherName = (f: (x: int) => int): int => { total(); ensures(() => calls(f) === 0); const g = f; return g(1); };
export const no_requires = (f: (x: int) => int): int => { total(); requires(calls(f) === 0); return 1; };
`.replaceAll("calls(", "T.calls(").replaceAll("<T>(make", "<A>(make").replaceAll(/\bT\b(?!\.)/g, "A")), []);
});

test("claims about returned functions that are false", async () => {
  assert.deepEqual(await mismatches(`${COUNTER}${NEGATE}
// The invariant must hold from the start.
export const bad_invariant_start = (): (() => int) => { total(); let n = 5; return (): int => { total(); invariant(n === 0); ensures((r: int) => r === 0); n = 0; return n; }; };
// Two functions made alike do not share what they keep.
export const bad_ensures_shared = (): int => { total(); ensures((r) => r === 1); const p = counter(0); const q = counter(0); const a = p(); const b = q(); return b; };
// Each call moves it on, also through another name.
export const bad_ensures_alias = (): int => { total(); ensures((r) => r === 0); const p = counter(0); const q = p; const a = p(); const b = q(); return b; };
// Nothing contradictory is learned from many calls.
export const bad_assert_contradiction = (): void => { total(); const p = counter(100); const a = p(); const b = p(); const c = p(); const d = counter(3); const e = d(); assert(false); };
export const bad_assert_pure = (x: int): void => { total(); const f = negate((y: int) => y > 0); const g = negate((y: int) => y < 0); const a = f(x); const b = g(x); assert(false); };
export const bad_ensures_start = (s: int): (() => int) => { total(); ensures(() => n === s + 1); let n = s; return (): int => { total(); ensures((r: int) => r === old(n)); const was = n; n = 1; return was; }; };
export const no_thrown = (): (() => int) => { total(); return (): int => { total(); throws(true); throw new Error("x"); }; };
`).then((out) => out.filter((x) => !/^(no_thrown|bad_invariant_start|bad_ensures_start)\(\)|^no_thrown:/.test(x))), []);
});

test("a returned function that lets go of what it keeps, or hides a change, is refused", async () => {
  assert.deepEqual((await mismatches(`
const ok_a = (): (() => int[]) => { total(); const xs = [1]; return (): int[] => { total(); xs[0] = 2; return xs; }; };
const ok_b = (): (() => int[]) => { total(); const xs = [1]; return (): int[] => { total(); fresh(); xs[0] = 2; return xs; }; };
const ok_c = (): (() => int) => { total(); let n = 0; return (): int => { total(); ensures((r: int) => r >= 0); n = Math.floor(Math.random() * 5); return n; }; };
const ok_d = (): (() => int) => { total(); return (): int => { total(); ensures((r: int) => r >= 0); return Math.floor(Math.random() * 5); }; };
export const bad_assert_random = (): void => { total(); const f = ok_d(); const a = f(); const b = f(); assert(a === b); };
const ok_e = (c: boolean): (() => int) => { total(); if (c) return () => 1; return (): int => { total(); return 2; }; };
const ok_f = (): (() => int) => { total(); return (): int => { ensures((r: int) => r === 1); let i = 0; while (true) { i = 0; } }; };
export const no_ends = (): int => { total(); const f = ok_f(); return f(); };
const ok_g = (n: int): ((a: int) => (b: int) => int) => { total(); return (a: int): ((b: int) => int) => { total(); return (b: int): int => { total(); ensures((r: int) => r === (a > b ? n : b)); return a > b ? n : b; }; }; };
export const ok_curried = (): int => { total(); ensures((r) => r === 9); return ok_g(9)(2)(1); };
export const bad_ensures_curried = (): int => { total(); ensures((r) => r === 9); return ok_g(9)(1)(2); };
const ok_h = (): (() => int) => { total(); return (): int => { total(); const f = ok_h(); return f(); }; };
`)).map((x) => x.split(":")[0]!.replace("()", "")).filter((x, i, all) => all.indexOf(x) === i), ["ok_a", "ok_b", "ok_e", "ok_h"]);
});

const root = path.join(import.meta.dirname, "..");
const HEAD = `import { calls, ensures, type int, invariant, old, requires, total } from "tsproof";\n`;
const files = async (run: (dir: string, write: (text: string) => string) => Promise<void>): Promise<void> => {
  const dir = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "tsproof-")));
  try {
    fs.mkdirSync(path.join(dir, "node_modules"));
    fs.symlinkSync(root, path.join(dir, "node_modules/tsproof"), "dir");
    fs.writeFileSync(path.join(dir, "package.json"), `{"type":"module"}`);
    await run(dir, (text) => { fs.writeFileSync(path.join(dir, "a.ts"), HEAD + text); return path.join(dir, "a.ts"); });
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
};

// Each of these runs for real, and the count that it gives has to be the one that is proved, or the code is refused.
test("counted calls are the calls that really happen", async () => {
  const forms: string[] = [
    "const a = f(0);", "const a = f(f(0));", "const a = f(0) + f(1);", "const a = [f(0), f(1)];", "const a = { p: f(0) };",
    "const a = xs[f(0) === 0 ? 0 : 1]!;", "const a = Math.max(f(0), f(1));", "const a = f(0) === 0 ? f(1) : 5;", "const a = f(0) === 0 && f(1) === 1;", "const a = f(0) === 0 || f(1) === 1;",
    "const a = `${f(0)}`;", "const { p } = { p: f(0) };", "const [a] = [f(0)];", "const [a = f(0)] = xs;", "const a = maybe?.p ?? f(0);", "const a = [1, f(0)].slice(0);", "const a = [...xs, f(0)];", "const a = { ...box, p: f(0) };",
    "let a = 0; a = f(0);", "let a = 0; a += f(0);", "xs[0] = f(0);", "xs[0]! += f(0);", "box.p = f(0);", "xs.push(f(0));", "seen.set(f(0), f(1));", "const a = seen.get(f(0)) ?? f(1);", "const a = xs.at(f(0));", "const a = xs.slice(f(0));", "const a = [f(0)].length;", "const a = [f(0)].map((x) => x);", "const a = [f(0)].includes(1);", "const a = [f(0)].every((x) => x > 0);", "const a = [f(0)].join(\",\");", "const a = xs.includes(f(0));", "const a = new Set([f(0)]);",
    "if (f(0) === 0) { const a = f(1); }", "if (f(0) === 1) { const a = f(1); } else { const b = f(2); const c = f(3); }", "switch (f(0)) { case 0: { const a = f(1); break; } default: break; }", "for (const x of [f(0), 2]) { invariant(calls(f) === 1); }", "for (let i = f(0); i < 0; i++) { invariant(calls(f) === 1); decreases(-i); }",
    "try { const a = f(0); } catch { const b = f(1); }", "const a = typeof f(0);", "const a = -f(0);", "const a = { p: f(0) }.p;", "const a = [[f(0)]][0]![0]!;", "assert(f(0) === f(0));",
    "xs[f(0) === 0 ? 0 : 1]! += 1;", "xs[f(0) === 0 ? 0 : 1]!++;", "xs[f(0) === 0 ? 0 : 1] = 4;", "boxes[f(0) === 0 ? 0 : 1]!.p = 4;", "--xs[f(0) === 0 ? 0 : 1]!;", "delete names[`${f(0)}`];", "names[`${f(0)}`] = 1;",
  ];
  const made = "const xs = [1, 2]; const box = { p: 1 }; const boxes = [{ p: 1 }, { p: 2 }]; const seen = new Map<int, int>(); const names: Record<string, int> = {};";
  const js = (s: string): string => s.replace(/(invariant|decreases|assert)\(.*?\);/g, "").replace(/\]!/g, "]");
  const source = forms.map((code, i) => {
    let n = 0;
    new Function("f", "maybe", ts.transpile(`${made} ${js(code)}`, { target: ts.ScriptTarget.ES2022 }))((x: number) => { n++; return x; }, undefined);
    const head = (name: string, k: number): string => `export const ${name}${i} = (f: (x: int) => int, maybe: { p: int } | undefined): void => { total(); requires(maybe === undefined && f(0) === 0 && f(1) === 1); ensures(() => calls(f) === ${k}); ${made} ${code} };`;
    return `${head("same", n)}\n${head("more", n + 1)}\n${head("less", n - 1)}`;
  }).join("\n");
  const r = await check(source), state = (name: string): string => r.functions.find((x) => x.name === name)?.status ?? "missing";
  const wrong = forms.flatMap((code, i) => (["verified", "unsupported"].includes(state(`same${i}`)) && state(`more${i}`) !== "verified" && state(`less${i}`) !== "verified" ? [] : [`${code} ${state(`same${i}`)} ${state(`more${i}`)} ${state(`less${i}`)}`]));
  assert.deepEqual(r.errors, []);
  assert.deepEqual(wrong, []);
  // Enough of them must be understood for this to mean something.
  const known = forms.filter((_, i) => state(`same${i}`) === "verified").length;
  assert.ok(known >= 35, `${known}: ${forms.filter((_, i) => state(`same${i}`) === "unsupported").join(" | ")}`);
});

test("diff compares the contracts of returned functions", () => files(async (dir, write) => {
  const git = (...args: string[]): void => void execFileSync("git", ["-c", "user.name=t", "-c", "user.email=t@example.com", ...args], { cwd: dir });
  const base = `export const f = (s: int): (() => int) => {
  total(); requires(s >= 0 && s < 9); ensures(() => n === s); let n = s;
  return (): int => { total(); invariant(n >= 0 && n < 100); ensures((r: int) => r === old(n)); ensures(() => n === (old(n) < 99 ? old(n) + 1 : 0)); const was = n; n = n < 99 ? n + 1 : 0; return was; };
};
export const g = (k: int): ((x: int) => int) => { total(); return (x: int): int => { total(); ensures((r: int) => r === k); return k; }; };
export const h = (): (() => int) => { total(); ensures(() => q === 5 && m === 0); let q = 5; let m = 0; return (): int => { total(); ensures((r: int) => r === q); m = m < 9 ? m + 1 : 0; return q; }; };`;
  write(base);
  fs.writeFileSync(path.join(dir, ".gitignore"), "node_modules\n");
  git("init", "-q"); git("add", "-A"); git("commit", "-qm", "base");
  for (const [from, to, name, status] of [
    ["", "", "f", "ok"], ["", "", "f()", "ok"], ["", "", "g()", "ok"],
    ["r === old(n))", "old(n) === r)", "f()", "ok"],
    ["r === old(n))", "r >= 0)", "f()", "weaker"],
    ["old(n) + 1 : 0)", "old(n) + 2 : 0)", "f()", "weaker"],
    ["n >= 0 && n < 100", "n >= 0", "f()", "weaker"],
    ["ensures(() => n === s)", "ensures(() => n >= 0)", "f", "weaker"],
    ["(): int => { total(); inv", "(): int => { inv", "f()", "weaker"],
    ["ensures((r: int) => r === k)", "requires(x > 0); ensures((r: int) => r === k)", "g()", "weaker"],
    ["ensures((r: int) => r === k)", "ensures((r: int) => r === k || x > 0)", "g()", "weaker"],
    ["return (x: int): int => { total(); ensures((r: int) => r === k); return k; };", "return (x) => k;", "g()", "weaker"],
    ["return q;", "q = q < 9 ? q + 1 : 0; return q;", "h()", "weaker"],
    ["return q;", "q = q + 0; return q;", "h()", "weaker"],
    ["ensures((r: int) => r === q); m = m < 9 ? m + 1 : 0;", "ensures((r: int) => r === q && q === old(q)); m = m < 9 ? m + 1 : 0; q = q + 0;", "h()", "ok"],
    ["m = m < 9 ? m + 1 : 0; return q;", "return q;", "h", "review"],
  ] as const) {
    assert.ok(base.includes(from), from);
    write(base.replace(from, to));
    const d = await diff([dir], "HEAD", 5000);
    assert.deepEqual(d.errors, []);
    assert.equal(d.functions.find((x) => x.name === name)!.status, status, `${from} to ${to}: ${JSON.stringify(d.functions)}`);
  }
}));

test("builds erase and guard the contracts of returned functions", () => files(async (dir, write) => {
  const file = write(`export const f = (s: int): ((by: int) => int) => {
  total(); requires(s >= 0); ensures(() => n === s); let n = s;
  return (by: int): int => { total(); invariant(n >= 0); requires(by >= 0 && n < 50 && by < 50); ensures(() => n === old(n) + by || n === 50); n = n + by > 50 ? 50 : n + by; return n; };
};
export const once = (make: () => int): (() => int) => { total(); let done = false; let v = 0; return (): int => { total(); invariant(calls(make) === (done ? 1 : 0)); ensures(() => calls(make) === 1); if (!done) { v = make(); done = true; } return v; }; };`);
  const r = await verify([file], { timeout: 20_000 });
  assert.equal(r.ok, true, JSON.stringify(r.functions.filter((x) => x.status !== "verified")));
  for (const guard of [false, true]) {
    const out = path.join(dir, guard ? "guarded" : "plain"), [js] = emit(out, r, guard);
    assert.doesNotMatch(fs.readFileSync(js!, "utf8"), /invariant\(|ensures\(|calls\(/);
    const m = await import(js!) as { f: (s: number) => (by: number) => number; once: (f: () => number) => () => number };
    const add = m.f(1);
    assert.deepEqual([add(2), add(3)], [3, 6]);
    if (guard) { assert.throws(() => add(-1), /requires by >= 0/); assert.throws(() => add(0.5), /by must be int/); } else add(-1);
    let n = 0;
    const one = m.once(() => ++n);
    assert.deepEqual([one(), one(), n], [1, 1, 1]);
  }
}));

test("audit changes returned functions, and no tests are written for them", () => files(async (dir, write) => {
  const good = `export const f = (k: int): ((x: int) => boolean) => { total(); return (x: int): boolean => { total(); ensures((r: boolean) => r === (x > k)); return x > k; }; };
export const loose = (k: int): ((x: int) => boolean) => { total(); return (x: int): boolean => { total(); ensures((r: boolean) => !r || x >= k); return x > k; }; };`;
  const r = await verify([write(good)]);
  assert.equal(r.ok, true);
  const found = new Map((await audit(r, 5000)).map((x) => [x.name, x]));
  assert.deepEqual([found.get("f")!.tried, found.get("f()")!.survivors.length, found.get("f()")!.tried > 0, found.get("loose()")!.survivors.length > 0], [0, 0, true, true]);
  const bad = await verify([write(good.replace("return x > k; }; };\n", "return x >= k; }; };\n"))]);
  assert.equal(bad.ok, false);
  const w = writeTests(bad, path.join(dir, "out"));
  assert.deepEqual([w.written, w.skipped.map((x) => x.name)], [[], ["f()"]]);
}));
