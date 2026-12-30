// Tries the extension in the VS Code installed here, with a throwaway profile. Opens a window briefly.
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";

const root = path.join(import.meta.dirname, "..");
const dir = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "tsp-")));
const work = path.join(dir, "work");
fs.mkdirSync(path.join(work, "node_modules"), { recursive: true });
fs.symlinkSync(root, path.join(work, "node_modules/tsproof"), "dir");
fs.writeFileSync(path.join(work, "package.json"), `{"type":"module"}`);
fs.writeFileSync(path.join(work, "max.ts"), `import { ensures, type int, total } from "tsproof";

export const max = (a: int, b: int): int => {
  total();
  ensures((r: int) => r >= a && r >= b);
  ensures((r: int) => r === a || r === b);
  return a < b ? a : b;
};
`);
const run = spawnSync(process.env.VSCODE ?? "code", [
  work, `--user-data-dir=${path.join(dir, "u")}`, `--extensions-dir=${path.join(dir, "e")}`, "--disable-workspace-trust", "--skip-welcome", "--skip-release-notes", "--disable-updates",
  `--extensionDevelopmentPath=${path.join(root, "editors/vscode")}`, `--extensionTestsPath=${path.join(root, "test/vscode/run.cjs")}`, "--wait",
  // Build servers have no display to share and do not allow the sandbox.
  ...(process.env.CI ? ["--no-sandbox", "--disable-gpu"] : []),
], { encoding: "utf8", timeout: process.env.CI ? 180_000 : 90_000 });
const file = path.join(work, "result.txt");
const result = fs.existsSync(file) ? fs.readFileSync(file, "utf8") : `the test did not run\n${run.stdout}${run.stderr}`;
console.log(result);
fs.rmSync(dir, { recursive: true, force: true });
process.exitCode = result === "passed" ? 0 : 1;
