// Asking another solver to confirm each proof.
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { after, test } from "node:test";
import { verify } from "../dist/api.js";
import { Pool } from "../dist/pool.js";
import { standard } from "../dist/second.js";
after(() => setTimeout(() => process.exit(), 50));

const dir = fs.mkdtempSync(path.join(os.tmpdir(), "tsproof-second-test-")), root = path.join(import.meta.dirname, "..");
after(() => fs.rmSync(dir, { recursive: true, force: true }));
/** A stand-in for a solver that always gives the same answer. */
const says = (name: string, text: string): string => {
  const file = path.join(dir, `${name}.mjs`);
  fs.writeFileSync(file, text);
  return `${process.execPath} ${file}`;
};
const example = path.join(root, "examples/verified/search.ts");

test("a second solver confirms, stays undecided or disagrees", async () => {
  const run = async (command: string, timeout = 10_000) => verify([example], { second: command, timeout });
  const kinds = (r: Awaited<ReturnType<typeof run>>): string[] => [...new Set(r.functions.flatMap((f) => f.goals).map((g) => g.second!))];
  const yes = await run(says("yes", 'console.log("unsat")'));
  assert.deepEqual([yes.ok, kinds(yes)], [true, ["proved"]]);
  const no = await run(says("no", 'console.log("sat")'));
  assert.deepEqual([no.ok, kinds(no)], [false, ["disagrees"]]);
  assert.ok(no.functions.every((f) => f.status === "failed") && no.functions[0]!.goals[0]!.detail!.includes("one of them is wrong"));
  // An answer after an error message means nothing.
  const broken = await run(says("broken", 'console.log(\'(error "no such function")\'); console.log("sat")'));
  assert.deepEqual([broken.ok, kinds(broken)], [true, ["unknown"]]);
  const slow = await run(says("slow", "setInterval(() => {}, 1000)"), 1000);
  assert.deepEqual([slow.ok, kinds(slow)], [true, ["unknown"]]);
  await assert.rejects(run("no-such-solver"), /cannot start the second solver 'no-such-solver'/);
});

test("the standard form of a goal means the same", async () => {
  const smt = path.join(dir, "smt");
  const r = await verify([path.join(root, "std/callback.ts"), path.join(root, "std/object.ts"), path.join(root, "std/sorted.ts")], { dumpSmt: smt });
  assert.ok(r.ok);
  const pool = new Pool({ cache: false, from: root }), files = fs.readdirSync(smt).filter((_, i) => i % 5 === 0);
  let proved = 0;
  try {
    await Promise.all(files.map(async (f) => {
      const text = standard(fs.readFileSync(path.join(smt, f), "utf8"));
      assert.doesNotMatch(text, /:timeout/);
      const { result } = await pool.solve({ smt: `(set-option :timeout 5000)\n${text}`, terms: [], arrays: [] });
      assert.notEqual(result, "sat", f);
      if (result === "unsat") proved++;
    }));
  } finally { pool.close(); }
  assert.ok(proved > files.length * 0.9, `${proved} of ${files.length}`);
  assert.equal(standard('(assert (= (select a 1 2) "a)"" b"))').split("\n")[1]!.replace(/\s+/g, " "), '(assert (= (select (select a 1 )2 )"a)"" b" ))');
  assert.equal(standard("(assert (store a 1 2 v))").split("\n")[1]!.replace(/\s+/g, " ").trim(), "(assert (store a 1 (store (select a 1 )2 v )))");
});
