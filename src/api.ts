import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import { type Fn, type Project, contractName, loadProject } from "./frontend.ts";
import { hintFor } from "./hints.ts";
import { Pool, VERSIONS, defaultJobs } from "./pool.ts";
import { type Confirmer, type Second, confirmer } from "./second.ts";
import { satisfiable, solve } from "./solver.ts";
import { type FnGoals, Generator, type Obligation } from "./vcgen.ts";

export interface Location { file: string; line: number; column: number }
export interface GoalReport extends Location {
  kind: string;
  message: string;
  status: "proved" | "failed" | "unknown";
  /** Values that break the goal. */
  counterexample?: { label: string; value: string }[];
  /** False when the values come from a loop or call summary and may not be a reachable run. */
  concrete?: boolean;
  returnLine?: number;
  /** Each parameter as JavaScript source, for a counterexample that a real call would reach. */
  inputs?: { label: string; source: string }[];
  /** A likely next step. */
  hint?: string;
  detail?: string;
  /** What the second solver said about a goal that Z3 proved. If it disagrees, the goal counts as failed. */
  second?: Second;
}
export interface FunctionReport extends Location {
  name: string;
  /** `conditional`: every goal is proved, but it relies on a function that is not verified. */
  status: "verified" | "conditional" | "failed" | "unsupported" | "trusted";
  kind: "code" | "spec";
  terminates: boolean;
  goals: GoalReport[];
  reliesOn: string[];
  assumptions: (Location & { text: string })[];
  error?: Location & { message: string };
}
export interface Report {
  /** Version of this format. It changes only when a field is removed or changes meaning. */
  schema: 1;
  /** The solver package that ran, with its version, as in "z3-solver 5.5.0". */
  solver: string;
  ok: boolean;
  functions: FunctionReport[];
  /** TypeScript errors, misplaced contracts, or nothing to verify. */
  errors: (Partial<Location> & { message: string })[];
  files: string[];
  /** Top-level functions with no contract. Nothing is claimed about them. */
  unchecked: string[];
}
export interface Options {
  timeout?: number;
  /** Solver processes to run at once. Default: half the cores, at most 8. */
  jobs?: number;
  /** Reuse earlier proofs of identical goals. Default: true. */
  cache?: boolean;
  /** Command of another solver that is asked to confirm each proof, such as "cvc5". */
  second?: string;
  dumpSmt?: string; onFunction?: (r: FunctionReport) => void }

/** The exact sources behind each report, so a build emits what was verified even if files change meanwhile. */
export const verifiedSources = new WeakMap<Report, Project>();

export const locate = (node: ts.Node): Location => {
  const f = node.getSourceFile();
  const p = f.getLineAndCharacterOfPosition(node.getStart());
  return { file: f.fileName, line: p.line + 1, column: p.character + 1 };
};

export const verify = async (paths: string[], opts: Options = {}): Promise<Report> => {
  const timeout = opts.timeout ?? 10_000;
  const project = loadProject(paths);
  const report: Report = { schema: 1, solver: VERSIONS.solver, ok: false, functions: [], errors: [], files: project.files.map((f) => f.fileName), unchecked: project.unchecked };
  verifiedSources.set(report, project);
  for (const d of project.tsErrors) {
    const message = `TS${d.code}: ${ts.flattenDiagnosticMessageText(d.messageText, "\n")}`;
    if (d.file && d.start !== undefined) {
      const p = d.file.getLineAndCharacterOfPosition(d.start);
      report.errors.push({ file: d.file.fileName, line: p.line + 1, column: p.character + 1, message });
    } else report.errors.push({ message });
  }
  for (const c of project.stray) {
    report.errors.push({ ...locate(c), message: `${c.expression.getText()}(...) is not checked here: contracts must open the body of a top-level function, or of one that it returns at its end` });
  }
  for (const p of project.problems) report.errors.push({ ...locate(p.node), message: p.message });
  if (report.errors.length) return report;
  if (![...project.fns.values()].some((fn) => !fn.library)) {
    report.errors.push({ message: "no contracts found, so nothing was verified" });
    return report;
  }

  const gen = new Generator(project);
  const own = [...project.fns.values()].filter((fn) => !fn.library);
  const goals = own.map((fn) => gen.goals(fn));
  gen.follow(goals);
  const byFn = new Map<Fn, FunctionReport>();
  const pool = new Pool({ jobs: opts.jobs, cache: opts.cache, from: path.dirname(project.files[0]!.fileName) });
  let second: Confirmer | undefined;
  try {
    second = opts.second === undefined ? undefined : confirmer(opts.second, timeout, opts.jobs ?? defaultJobs());
    report.functions = await Promise.all(goals.map((g) => checkFunction(pool, g, gen, timeout, opts.dumpSmt, false, second)));
  } finally {
    second?.close();
    pool.close();
  }
  goals.forEach((g, i) => byFn.set(g.fn, report.functions[i]!));

  // A proof is only as good as the contracts it used.
  const good = (f: Fn): boolean => f.library || ["verified", "trusted"].includes(byFn.get(f)!.status);
  for (let changed = true; changed;) {
    changed = false;
    for (const g of goals) {
      const r = byFn.get(g.fn)!;
      const weak = [...g.deps].filter((d) => !good(d));
      if (r.status === "verified" && weak.length) { r.status = "conditional"; changed = true; }
      r.reliesOn = weak.map((d) => d.name);
    }
  }
  for (const r of report.functions) opts.onFunction?.(r);
  report.ok = report.functions.every((f) => f.status === "verified" || f.status === "trusted");
  return report;
};

export const checkFunction = async (pool: Pool, g: FnGoals, gen: Generator, timeout: number, dump?: string, stopEarly = false, second?: Confirmer): Promise<FunctionReport> => {
  const { fn } = g;
  const r: FunctionReport = {
    ...locate(fn.node), name: fn.name, kind: fn.spec ? "spec" : "code", status: "verified", terminates: fn.total || fn.spec,
    goals: [], reliesOn: [], assumptions: g.assumptions.map((a) => ({ ...locate(a), text: ts.isCallExpression(a.parent) && contractName(gen.p.checker, a.parent) === "assume" ? a.getText() : `${a.getText()}, because the code of isEqual is tested and not proved` })),
  };
  if (g.error) {
    r.status = "unsupported";
    r.error = { ...locate(g.error.node), message: g.error.message };
    return r;
  }
  const specs = [...gen.specs.values()];
  if (fn.requires.length + fn.facts.length && (await satisfiable(pool, g, g.pre!, specs, timeout)) === false) {
    r.goals.push({ ...locate(fn.requires[0] ?? fn.facts[0]!), kind: "vacuous", message: "the preconditions contradict each other, so no call is possible", status: "failed" });
    r.status = "failed";
    return r;
  }
  if (fn.trusted) { r.status = "trusted"; return r; }

  // One source-level goal can arise on several paths; report it once, with the first path that breaks it.
  const groups = new Map<string, Obligation[]>();
  for (const o of g.obligations) {
    const key = `${o.kind}|${o.node.getSourceFile().fileName}|${o.node.pos}|${o.message}`;
    groups.set(key, [...(groups.get(key) ?? []), o]);
  }
  let n = 0;
  const checkGroup = async (group: Obligation[]): Promise<GoalReport> => {
    const first = group[0]!;
    const goal: GoalReport = { ...locate(first.node), kind: first.kind, message: first.message, status: "proved" };
    for (const o of group) {
      const a = await solve(pool, g, o, specs, timeout);
      if (dump) {
        fs.mkdirSync(dump, { recursive: true });
        fs.writeFileSync(path.join(dump, `${fn.name.replaceAll("()", ".returned")}-${fn.id}-${String(++n).padStart(3, "0")}-${o.kind}.smt2`), `; ${o.message}\n${a.smt}\n`);
      }
      if (a.status === "proved" && second) {
        const said = await second.ask(a.smt);
        if (goal.second !== "disagrees" && (said !== "proved" || !goal.second)) goal.second = said;
        if (said === "disagrees") {
          Object.assign(goal, { status: "failed", detail: "Z3 proves this, but the second solver says it is false, so one of them is wrong", hint: "Please report this with the file that --dump-smt writes." });
          break;
        }
      }
      if (a.status === "proved" || (a.status === "unknown" && goal.status === "unknown")) continue;
      goal.status = a.status;
      goal.detail = a.detail;
      goal.counterexample = a.model;
      goal.concrete = !o.summarized;
      goal.returnLine = o.via && locate(o.via).line;
      goal.hint = hintFor(o, a.status);
      if (a.inputs && !o.summarized && !a.inputs.some((x) => x.source.includes("?"))) goal.inputs = a.inputs;
      if (a.status === "failed") break;
    }
    return goal;
  };
  if (stopEarly) {
    for (const group of groups.values()) {
      const goal = await checkGroup(group);
      r.goals.push(goal);
      if (goal.status !== "proved") break;
    }
  } else r.goals = await Promise.all([...groups.values()].map(checkGroup));
  if (r.goals.some((x) => x.status !== "proved")) r.status = "failed";
  // Worth asking only once everything else holds. Real contracts are often slow to refute, so this gets less time.
  else if (g.trivial && !stopEarly && (await solve(pool, g, g.trivial, specs, Math.min(timeout, 2000))).status === "proved") {
    r.goals.push({ ...locate(g.trivial.node), kind: "trivial", message: g.trivial.message, status: "failed", hint: hintFor(g.trivial, "failed") });
    r.status = "failed";
  }
  return r;
};

export { audit } from "./audit.ts";
export { emit } from "./build.ts";
export { diff } from "./diff.ts";
export { writeTests } from "./tests.ts";
