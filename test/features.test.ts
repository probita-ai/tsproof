import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { audit, diff, emit, verify } from "../dist/api.js";
import { check, fn } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const root = path.join(import.meta.dirname, "..");
const HEAD = `import { assume, decreases, ensures, equal, forall, implies, type int, requires, spec, total, trusted } from "tsproof";\n`;

/** A throwaway project that depends on this package the way a user's would. */
const project = async <T>(run: (p: { dir: string; write(source: string): string; git(...a: string[]): void }) => Promise<T>): Promise<T> => {
  const dir = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "tsproof-")));
  try {
    fs.mkdirSync(path.join(dir, "node_modules"));
    fs.symlinkSync(root, path.join(dir, "node_modules/tsproof"), "dir");
    fs.writeFileSync(path.join(dir, "package.json"), `{"type":"module"}`);
    fs.writeFileSync(path.join(dir, ".gitignore"), "node_modules\n");
    return await run({
      dir,
      write(source) { const f = path.join(dir, "a.ts"); fs.writeFileSync(f, HEAD + source); return f; },
      git(...a) { execFileSync("git", ["-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", ...a], { cwd: dir, stdio: "pipe" }); },
    });
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
};

test("audit exposes a contract that says too little", () => project(async ({ write }) => {
  const f = write(`export function weak(a: int, b: int): int { total(); ensures((r) => r === a || r === b); return a > b ? a : b; }
export function strong(a: int, b: int): int { total(); ensures((r) => r >= a && r >= b); ensures((r) => r === a || r === b); return a > b ? a : b; }`);
  const r = await verify([f]);
  assert.equal(r.ok, true);
  const [weak, strong] = await audit(r, 2000);
  assert.ok(weak!.survivors.some((s) => s.certain && s.to === "<" && s.example!.length > 0));
  assert.deepEqual(strong!.survivors, []);
  assert.equal(strong!.equivalent, 1); // > and >= pick equal values
}));

const BASE = `function dbl(n: int): int { spec(); return 2 * n; }
export function f(a: int): int { total(); requires(a >= 0 && a <= 100); ensures((r) => r === dbl(a)); return a + a; }`;
const cases: [name: string, now: string, status: string, message?: RegExp][] = [
  ["unchanged", BASE, "ok"],
  ["reworded but equal", BASE.replace("a >= 0 && a <= 100", "!(a < 0) && a < 101").replace("return a + a", "return 2 * a"), "ok"],
  ["stronger on both sides", BASE.replace("a <= 100", "a <= 200").replace("r === dbl(a)", "r === dbl(a) && r >= a"), "ok"],
  ["renamed parameter", BASE.replace("f(a: int)", "f(z: int)").replace("a >= 0 && a <= 100", "z >= 0 && z <= 100").replace("dbl(a)", "dbl(z)").replace("a + a", "z + z"), "ok"],
  ["narrower precondition", BASE.replace("a <= 100", "a <= 50"), "weaker", /asks more of callers/],
  ["looser postcondition", BASE.replace("r === dbl(a)", "r >= a"), "weaker", /no longer promises/],
  ["total removed", BASE.replace("total(); ", ""), "weaker", /termination/],
  ["trusted added", BASE.replace("total(); ", "total(); trusted(); "), "weaker", /no longer checked/],
  ["assume added", BASE.replace("return a + a", "assume(a < 7); return a + a"), "weaker", /without proof/],
  ["contract deleted", `export function f(a: int): int { return a + a; }`, "weaker", /gone/],
  ["signature changed", BASE.replace("f(a: int): int", "f(a: int, b: int): int"), "review", /signature/],
];
test("diff reports exactly the contract changes that lose something", () => project(async ({ dir, write, git }) => {
  write(BASE);
  git("init", "-q");
  git("add", "-A");
  git("commit", "-qm", "base");
  for (const [name, now, status, message] of cases) {
    write(now);
    const d = await diff([dir], "HEAD", 5000);
    assert.deepEqual(d.errors, [], name);
    const f = d.functions.find((x) => x.name === "f")!;
    assert.equal(f.status, status, `${name}: ${JSON.stringify(d.functions)}`);
    if (message) assert.match(f.findings.map((x) => x.message).join("\n"), message, name);
    assert.equal(d.ok, d.functions.every((x) => x.status === "ok"));
  }
  // A function may become generic, if it still promises its old callers as much.
  const one = `export const f = (xs: int[], n: int): int => { total(); requires(xs.length > 0); ensures((r) => r === xs[0]!); return xs[0]!; };`;
  write(one);
  git("commit", "-qam", "one type");
  const any = one.replace("(xs: int[], n: int): int", "<T>(xs: T[], n: int): T");
  for (const [now, status] of [
    [any, "ok"], [any.replace("n: int", "n: T"), "ok"], [any.replace("r === xs[0]!", "r === xs[0]! || n > 3"), "weaker"], [any.replace("xs.length > 0", "xs.length > 1"), "weaker"],
    [any.replace("n: int", "n: string"), "review"],
  ] as const) {
    write(now);
    const d = await diff([dir], "HEAD", 5000);
    assert.equal(d.functions[0]!.status, status, `${now} ${JSON.stringify(d)}`);
  }
  // Two classes with the same fields may behave differently.
  const two = `export class A { constructor(public n: int) {} }\nexport class B { constructor(public n: int) {} }\nexport const f = (a: A): int => { total(); ensures((r) => r === a.n); return a.n; };`;
  write(two);
  git("commit", "-qam", "classes");
  assert.equal((await diff([dir], "HEAD", 5000)).functions.find((x) => x.name === "f")!.status, "ok");
  write(two.replace("a: A", "a: B"));
  assert.equal((await diff([dir], "HEAD", 5000)).functions.find((x) => x.name === "f")!.status, "review");
  // The contract of a constructor is about `this`.
  const made = "export class P { b: int; constructor(public a: int) { total(); requires(a > 0); ensures(() => this.a === a && this.b === 1); this.b = 1; } }";
  const maker = async (): Promise<string> => (await diff([dir], "HEAD", 5000)).functions.find((x) => x.name === "P.constructor")!.status;
  write(made);
  git("commit", "-qam", "constructor");
  assert.equal(await maker(), "ok");
  write(made.replace("this.b === 1", "this.b > 0"));
  assert.equal(await maker(), "weaker");
  write(made.replace("a > 0", "a > 1"));
  assert.equal(await maker(), "weaker");
  write(BASE);
  git("commit", "-qam", "back");
  // Same text in the contract, but the definition underneath it moved.
  write(BASE.replace("2 * n", "2 * n + 0 * n + 1").replace("return a + a", "return a + a + 1"));
  const moved = await diff([dir], "HEAD", 5000);
  assert.equal(moved.ok, false);
  assert.equal(moved.functions.find((x) => x.name === "dbl")!.status, "review");
  await assert.rejects(diff([dir], "--output=x", 5000));
}));

test("guards stop untyped callers at the boundary", () => project(async ({ dir, write }) => {
  const f = write(`export interface P { x: int; ok: boolean }
export function first(xs: readonly int[]): int { total(); requires(xs.length > 0 && forall(0, xs.length, (i) => xs[i]! >= 0)); return xs[0]!; }
export function px(p: P): int { total(); return p.x; }
function inner(a: int): int { total(); requires(a > 0); return a; }
export function one(): int { total(); return inner(1); }`);
  const r = await verify([f]);
  assert.equal(r.ok, true, JSON.stringify(r));
  emit(path.join(dir, "out"), r, true);
  const m = await import(path.join(dir, "out/a.js"));
  assert.equal(m.first([3, 4]), 3);
  assert.equal(m.one(), 1);
  assert.throws(() => m.first([]), /RangeError: first: requires/);
  assert.throws(() => m.first([1, -1]), RangeError);
  assert.throws(() => m.first([1.5]), TypeError);
  assert.throws(() => m.first([1, , 2]), TypeError);
  assert.throws(() => m.first("12"), TypeError);
  assert.throws(() => m.px({ x: 1 }), TypeError);
  assert.throws(() => m.px(null), TypeError);
}));

test("guards compare lengths, and stop at the first part of implies", () => project(async ({ dir, write }) => {
  const f = write(`export interface P { v: int }
export const g = (a: (int | undefined)[], b: (int | undefined)[]): int => { total(); requires(equal(a, b)); ensures((r) => r === 0); return a.length - b.length; };
export const v = (x: P | null): int => { total(); requires(implies(x !== null, implies(x!.v !== 3, x!.v > 0))); ensures((r) => r >= 0); return x === null ? 0 : x.v; };
export const d = (o: Record<string, int>): int => { total(); return Object.keys(o).length; };`);
  const r = await verify([f]);
  assert.equal(r.ok, true, JSON.stringify(r));
  emit(path.join(dir, "out"), r, true);
  const m = await import(path.join(dir, "out/a.js"));
  assert.deepEqual([m.g([], []), m.v(null), m.v({ v: 3 }), m.d({ a: 1 })], [0, 0, 3, 1]);
  assert.throws(() => m.g([], [undefined]), RangeError);
  assert.throws(() => m.v({ v: -1 }), RangeError);
  for (const x of [[], new Map(), new Set()]) assert.throws(() => m.d(x), TypeError);
}));

test("guards cover the newer types and shared arguments", () => project(async ({ dir, write }) => {
  const f = write(`import { modifies } from "tsproof";
export interface P { kind: "a" | "b"; n?: int }
export const text = (s: string, x: int | null): int => { total(); return x ?? s.length; };
export const pick = (p: P): boolean => { total(); return p.kind === "a"; };
export const put = (xs: int[], o: { ys: readonly int[] }): void => { total(); modifies(xs); requires(xs.length > 0); xs[0] = 1; };
export class C { constructor(readonly n: int) {} add(k: int): int { total(); requires(k > 0 && k < 9 && this.n > 0 && this.n < 9); return this.n + k; } }`);
  const r = await verify([f]);
  assert.equal(r.ok, true, JSON.stringify(r.errors) + JSON.stringify(r.functions.map((x) => x.error)));
  emit(path.join(dir, "out"), r, true);
  const m = await import(path.join(dir, "out/a.js"));
  assert.equal(m.text("abc", null), 3);
  assert.throws(() => m.text(1, null), TypeError);
  assert.throws(() => m.text("a", undefined), TypeError);
  assert.equal(m.pick({ kind: "a" }), true);
  assert.throws(() => m.pick({ kind: "c" }), TypeError);
  assert.throws(() => m.pick({ kind: "a", n: "1" }), TypeError);
  const xs = [5];
  m.put(xs, { ys: [5] });
  assert.deepEqual(xs, [1]);
  assert.throws(() => m.put(xs, { ys: xs }), /no other argument/);
  assert.equal(new m.C(2).add(3), 5);
  assert.throws(() => new m.C(2).add(-1), RangeError);
}));

test("switch follows JavaScript fall-through, break and default", () => project(async ({ write }) => {
  // Same switch in the real engine: each case gets the value JavaScript returns.
  // Kept in a string because this repo forbids fall-through in its own TypeScript.
  const reference = new Function("n", `
    let expected = 0;
    switch (n) {
      case 0:
      case 1: expected += 1;
      case 2: expected += 2; break;
      case 3: expected = 9;
      default: expected += 10;
    }
    return expected;
  `) as (n: number) => number;
  const rule: string[] = [];
  for (let n = -1; n <= 4; n++) rule.push(`n === ${n} ? r === ${reference(n)}`);
  const f = write(`
function pick(n: int): int {
  total();
  ensures((r) => ${rule.join(" : ")} : r === 10);
  let k = 0;
  switch (n) {
    case 0:
    case 1:
      k = k + 1;
      // falls through
    case 2:
      k = k + 2;
      break;
    case 3:
      k = 9;
      // falls through
    default:
      k = k + 10;
  }
  return k;
}
export function flag(b: boolean): int {
  total();
  ensures((r) => (b ? r === 1 : r === 2));
  switch (b) {
    case true:
      return 1;
    case false:
      return 2;
  }
}`);
  const r = await verify([f]);
  assert.deepEqual(r.errors, []);
  assert.equal(fn(r, "pick").status, "verified", JSON.stringify(fn(r, "pick"), null, 1));
  assert.equal(fn(r, "flag").status, "verified", JSON.stringify(fn(r, "flag"), null, 1));
}));

test("for...of walks every element, and xs.entries() names the position", async () => {
  const r = await check(`
export function allNonNegative(xs: readonly int[]): boolean {
  requires(forall(0, xs.length, (i) => xs[i]! >= 0));
  ensures((r) => r);
  let ok = true;
  for (const x of xs) {
    invariant(ok);
    ok = ok && x >= 0;
  }
  return ok;
}
export function hitCount(xs: readonly int[]): int {
  ensures((r) => r === 0 || r === 1);
  let hit = 0;
  for (const x of xs) {
    invariant(hit === 0 || hit === 1);
    hit = 1;
  }
  return hit;
}
export function sumIndexed(xs: readonly int[]): int {
  total();
  requires(xs.length <= 1000);
  requires(forall(0, xs.length, (i) => xs[i]! >= 0 && xs[i]! <= 10));
  ensures((r) => r >= 0 && r <= 10000);
  let s = 0;
  for (const [i, x] of xs.entries()) {
    invariant(i >= 0 && i <= xs.length);
    invariant(s >= 0 && s <= 10 * i);
    decreases(xs.length - i);
    s = s + x;
  }
  return s;
}`);
  assert.deepEqual(r.errors, []);
  for (const name of ["allNonNegative", "hitCount", "sumIndexed"]) {
    assert.equal(fn(r, name).status, "verified", `${name}\n${JSON.stringify(fn(r, name), null, 1)}`);
  }
});
