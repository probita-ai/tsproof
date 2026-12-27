import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { verify, writeTests } from "../dist/api.js";
import { Pool } from "../dist/pool.js";
after(() => setTimeout(() => process.exit(), 50));

const root = path.join(import.meta.dirname, "..");
const cli = (cwd: string, ...args: string[]) => spawnSync(process.execPath, [path.join(root, "dist/cli.js"), ...args], { cwd, encoding: "utf8", env: { ...process.env, GITHUB_WORKSPACE: cwd } });
const project = async <T>(source: string, run: (dir: string, file: string) => Promise<T>): Promise<T> => {
  const dir = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "tsproof-")));
  try {
    fs.mkdirSync(path.join(dir, "node_modules"));
    fs.symlinkSync(root, path.join(dir, "node_modules/tsproof"), "dir");
    fs.writeFileSync(path.join(dir, "package.json"), `{"type":"module"}`);
    const file = path.join(dir, "a.ts");
    fs.writeFileSync(file, source);
    return await run(dir, file);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
};
const HEAD = `import { ensures, forall, fresh, type int, modifies, old, requires, spec, total } from "tsproof";\n`;

test("each counterexample becomes a test that fails, then passes once the bug is fixed", () => project(`${HEAD}
interface P { x: int; tag: "a" | "b"; note?: string }
export const LIMIT = 10;
export const max = (a: int, b: int): int => { total(); ensures((r) => r >= a && r >= b); return a < b ? a : b; };
export const nan = (a: number): boolean => { total(); ensures((r) => r); return a === a; };
export const zero = (a: number): boolean => { total(); ensures((r) => r || a !== 0); return 1 / a === Infinity || a !== 0; };
export const arr = (xs: readonly int[]): boolean => { total(); ensures((r) => r === forall(0, xs.length, (i) => xs[i]! > 0)); return xs.length !== 3; };
export const rec = (p: P): int => { total(); ensures((r) => r < LIMIT); return p.x; };
export const text = (s: string): boolean => { total(); ensures((r) => r); return s !== "it's \\"q\\"\\n"; };
export const change = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 1); ensures(() => xs[0]! === old(xs)[1]!); xs[1] = xs[0]!; };
const hidden = (a: int): int => { total(); ensures((r) => r > a); return a; };
const twice = (n: int): int => { spec(); return 2 * n; };
export const viaSpec = (a: int): int => { total(); ensures((r) => r === twice(a)); return a; };
export const use = (): int => { total(); return hidden(1); };`, async (dir, file) => {
  const r = await verify([file], { cache: false });
  assert.deepEqual(r.errors, []);
  const out = path.join(dir, "found");
  const { written, skipped } = writeTests(r, out);
  assert.deepEqual(written.map((f) => path.basename(f).split(".")[1]).sort(), ["arr", "change", "max", "nan", "rec", "text", "zero"]);
  assert.deepEqual(skipped.map((s) => s.name).sort(), ["hidden", "viaSpec"]);
  assert.match(fs.readFileSync(written.find((f) => f.includes(".max."))!, "utf8"), /^test\("max: r >= a && r >= b, for a = -?\d+, b = -?\d+", /m);
  const run = (): { pass: number; fail: number } => {
    const t = spawnSync(process.execPath, ["--test", "--test-reporter=tap", ...written], { encoding: "utf8", env: { ...process.env, NODE_TEST_CONTEXT: undefined } }).stdout;
    return { pass: Number(/^# pass (\d+)/m.exec(t)?.[1]), fail: Number(/^# fail (\d+)/m.exec(t)?.[1]) };
  };
  assert.deepEqual(run(), { pass: 0, fail: 7 }, fs.readFileSync(written[0]!, "utf8"));
  fs.writeFileSync(file, fs.readFileSync(file, "utf8").replace("a < b ? a : b", "a > b ? a : b").replace("return a === a;", "return true;").replace("return 1 / a === Infinity || a !== 0;", "return true;")
    .replace("return xs.length !== 3;", "return xs.every((x) => x > 0);").replace("return p.x;", "return 0;").replace(/return s !== .*?; \};/, "return true; };").replace("xs[1] = xs[0]!;", "xs[0] = xs[1]!;"));
  assert.deepEqual(run(), { pass: 7, fail: 0 });
  fs.writeFileSync(written[0]!, "// my own test\n");
  assert.ok(writeTests(r, out).skipped.some((s) => s.why.includes("was not written by tsproof")));
}));

test("the cache reuses proofs and nothing else", () => project(`${HEAD}export const f = (a: int): int => { total(); ensures((r) => r >= a); return a; };`, async (dir) => {
  const q = (goal: string, v = "x!7") => ({ smt: `(set-option :timeout 5000)\n(declare-const ${v} Int)\n(assert ${goal.replaceAll("x", v)})\n(check-sat)`, terms: [v], arrays: [] });
  const first = new Pool({ from: dir, jobs: 1 });
  assert.equal((await first.solve(q("(< x x)"))).result, "unsat");
  assert.equal((await first.solve(q("(> x 5)"))).result, "sat");
  assert.equal(first.cached, 0);
  const again = new Pool({ from: dir, jobs: 1 });
  assert.equal((await again.solve(q("(< x x)", "x!31"))).result, "unsat"); // only the numbering differs
  assert.equal(again.cached, 1);
  assert.equal((await again.solve(q("(> x 5)"))).result, "sat");
  assert.equal((await again.solve(q("(<= x x)"))).result, "sat");
  assert.equal(again.cached, 1);
  const files = fs.readdirSync(path.join(dir, "node_modules/.cache/tsproof"), { recursive: true, withFileTypes: true }).filter((f) => f.isFile());
  assert.equal(files.length, 1);
  fs.writeFileSync(path.join(files[0]!.parentPath, files[0]!.name), "proved something else\n");
  const damaged = new Pool({ from: dir, jobs: 1 });
  assert.equal((await damaged.solve(q("(< x x)"))).result, "unsat");
  assert.equal(damaged.cached, 0);
  const off = new Pool({ from: dir, jobs: 1, cache: false });
  await off.solve(q("(< x x)"));
  assert.equal(off.cached, 0);
}));

test("parallel and single runs agree", async () => {
  const from = path.join(root, "examples/verified");
  const [one, many] = await Promise.all([verify([from], { jobs: 1, cache: false }), verify([from], { jobs: 3, cache: false })]);
  assert.equal(one.ok, true);
  assert.deepEqual(one, many);
});

test("annotations, hints and the report version", () => project(`${HEAD}export const f = (xs: int[], i: int): int => { total(); return xs[i]!; };\n`, async (dir) => {
  const r = cli(dir, "check", "a.ts", "--github");
  assert.equal(r.status, 1);
  assert.match(r.stdout, /^::error file=a\.ts,line=2,col=\d+,title=tsproof::f, bounds: index in range: xs\[i\]!?%0ACounterexample: .*%0ACheck the index/m);
  assert.doesNotMatch(cli(dir, "check", "a.ts").stdout, /::error/);
  const json = JSON.parse(cli(dir, "check", "a.ts", "--json").stdout) as { schema: number; solver: string; functions: { goals: { hint?: string }[] }[] };
  assert.equal(json.schema, 1);
  assert.match(json.solver, /^z3-solver \d+\.\d+\.\d+$/);
  assert.ok(cli(dir, "check", "a.ts").stdout.includes(`(${json.solver})`) && cli(dir, "--version").stdout.includes(json.solver));
  assert.ok(json.functions[0]!.goals[0]!.hint);
  for (const bad of [["check", "a.ts", "--jobs", "0"], ["build", "a.ts", "--out", "x", "--tests", "y"]]) assert.equal(cli(dir, ...bad).status, 2);
}));
