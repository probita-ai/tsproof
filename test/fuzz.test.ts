import assert from "node:assert/strict";
import path from "node:path";
import { after, test } from "node:test";
import { fuzz } from "../scripts/fuzz.ts";
after(() => setTimeout(() => process.exit(), 50));

// A fixed seed, so a change is judged on the same programs each time. `npm run fuzz` picks a new one.
test("random programs do what was proved about them", async () => {
  const { problems, counts } = await fuzz(7, 68, path.join(import.meta.dirname, ".tmp"));
  assert.deepEqual(problems, []);
  assert.ok(counts.proved! > 60 && counts.disproved! > 60 && counts["real runs"]! > 500, JSON.stringify(counts));
});
