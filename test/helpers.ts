import fs from "node:fs";
import path from "node:path";
import { type FunctionReport, type Report, verify } from "../dist/api.js";

const TMP = path.join(import.meta.dirname, ".tmp");
let n = 0;
/** Files live inside the package so that `import "tsproof"` resolves to this build. */
export const check = async (source: string, timeout = 20_000): Promise<Report> => {
  const dir = path.join(TMP, `${process.pid}-${n++}`);
  fs.mkdirSync(dir, { recursive: true });
  const file = path.join(dir, "input.ts");
  fs.writeFileSync(file, `import * as T from "tsproof";\nimport { assert, assume, calls, decreases, ensures, fresh, exists, forall, implies, index, type int, invariant, modifies, old, requires, spec, throws, total, trusted } from "tsproof";\n${source}`);
  try {
    return await verify([file], { timeout });
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
};
export const fn = (r: Report, name: string): FunctionReport => {
  const f = r.functions.find((x) => x.name === name);
  if (!f) throw new Error(`no report for ${name}: ${JSON.stringify(r.errors)}`);
  return f;
};

/**
 * Check many small functions in one program. Names say what must happen: `ok_…` is verified,
 * `bad_<kind>_…` has an unproved goal of that kind, and `no_…` is refused as outside the subset.
 * Returns a description of every function that went another way.
 */
export const mismatches = async (source: string, timeout?: number): Promise<string[]> => {
  const r = await check(source, timeout);
  if (r.errors.length) return r.errors.map((e) => `${e.line}: ${e.message}`);
  const out: string[] = [];
  for (const f of r.functions) {
    const name = f.name.split(".").find((x) => /^(ok|bad|no)_/.test(x)) ?? f.name.replace(/.*\./, "");
    const [want, kind] = name.split("_");
    const open = f.goals.filter((g) => g.status !== "proved");
    const right = want === "ok" ? f.status === "verified" : want === "bad" ? open.some((g) => g.kind === kind) : want === "no" ? f.status === "unsupported" : ["verified", "trusted"].includes(f.status);
    if (!right) out.push(`${f.name}: ${f.status} ${f.error?.message ?? ""} ${open.map((g) => `${g.kind}: ${g.message} ${g.detail ?? JSON.stringify(g.counterexample)}`).join("; ")}`);
  }
  if (r.functions.length < 3) out.push("too few functions were found");
  return out;
};
