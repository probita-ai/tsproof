import assert from "node:assert/strict";
import fs from "node:fs";
import { createRequire } from "node:module";
import path from "node:path";
import { after, test } from "node:test";
import type { Report } from "../dist/api.js";
import { page } from "../scripts/site.ts";
import { check } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

interface Shown { line: number; column: number; severity: string; message: string; code: string; title: string }
const { fromReport } = createRequire(import.meta.url)(path.join(import.meta.dirname, "../editors/vscode/results.js")) as {
  fromReport: (r: Report) => { problems: Map<string, Shown[]>; lenses: Map<string, Shown[]> };
};

test("the editor shows every kind of result where it belongs", async () => {
  const r = await check(`export const good = (a: int): int => { total(); ensures((r) => r === a); return a; };
export const wrong = (a: int): int => { total(); ensures((r) => r > a); return a; };
export const odd = (a: int): int => { total(); const g = () => a; return g(); };
export const leans = (a: int): int => { total(); return wrong(a); };
export const given = (a: int): int => { total(); trusted(); return a; };
export const guess = (a: int): int => { total(); assume(a > 0); return a; };`);
  const { problems, lenses } = fromReport(r);
  const file = r.files[0]!;
  assert.deepEqual([...lenses.keys()], [file]);
  assert.deepEqual(lenses.get(file)!.map((l) => l.title), ["✓ proved", "✗ not proved (0 of 1 goals)", "✗ not supported", "~ proved, but relies on something unproved", "! trusted, not checked", "✓ proved"]);
  const found = problems.get(file)!;
  assert.deepEqual(found.map((p) => [p.code, p.severity]), [["ensures", "error"], ["unsupported", "error"], ["conditional", "warning"], ["assume", "information"]]);
  assert.match(found[0]!.message, /^Not proved: r > a\nFails for a = -?\d+, result = -?\d+\nThese inputs break the promise/);
  const goal = r.functions[1]!.goals[0]!;
  assert.deepEqual([found[0]!.line, found[0]!.column], [goal.line - 1, goal.column - 1]);
});

test("the docs site covers the library and has no broken links inside it", () => {
  const html = page();
  const ids = new Set([...html.matchAll(/ id="([^"]+)"/g)].map((m) => m[1]!));
  assert.equal(ids.size, [...html.matchAll(/ id="/g)].length);
  for (const [, to] of html.matchAll(/href="#([^"]+)"/g)) assert.ok(ids.has(to!), to);
  assert.equal([...html.matchAll(/<li><a href="[^"]+\/issues\/\d+">/g)].length, fs.readFileSync(path.join(import.meta.dirname, "../docs/roadmap.md"), "utf8").match(/^- /gm)!.length);
  for (const name of ["clamp", "sum", "sortedIndex", "countTo"]) assert.ok(ids.has(name));
});
