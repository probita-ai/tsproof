import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import type { Report } from "./api.ts";
import { type Fn, type Project, type Sources, contractName, loadProject } from "./frontend.ts";
import { Pool } from "./pool.ts";
import { solve } from "./solver.ts";
import { Exec, substitutes } from "./exec.ts";
import { type FnGoals, Generator, type SpecDef } from "./vcgen.ts";
import { type Sort, Unsupported, fill, sameSort, shapeOf } from "./values.ts";

export interface Finding { kind: "weaker" | "review"; message: string; example?: { label: string; value: string }[] }
export interface FunctionDiff { name: string; file: string; line: number; status: "ok" | "weaker" | "review"; findings: Finding[] }
export interface DiffReport { ok: boolean; functions: FunctionDiff[]; errors: Report["errors"] }

/** Read a git revision without touching the working tree. */
const atRevision = (paths: string[], ref: string): Sources => {
  const real = paths.map((p) => fs.realpathSync(p));
  const cwd = fs.statSync(real[0]!).isDirectory() ? real[0]! : path.dirname(real[0]!);
  const git = (...args: string[]): string => execFileSync("git", args, { cwd, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], maxBuffer: 1 << 28 });
  const top = git("rev-parse", "--show-toplevel").trim();
  // Resolve first: a value starting with a dash can then never be read as an option.
  const commit = git("rev-parse", "--verify", "--end-of-options", `${ref}^{commit}`).trim();
  const tracked = new Set(git("ls-tree", "-r", "-z", "--name-only", "--full-tree", commit).split("\0").filter(Boolean));
  const cache = new Map<string, string>();
  const rel = (f: string): string => path.relative(top, f).split(path.sep).join("/");
  const inside = (f: string, dir: string): boolean => f === dir || f.startsWith(dir + path.sep);
  return {
    roots: [...tracked].map((f) => path.join(top, f)).filter((f) => real.some((r) => inside(f, r)) && /\.[mc]?tsx?$/.test(f) && !/\.d\.[mc]?ts$/.test(f) && !f.includes("node_modules")),
    read(file) {
      const r = rel(file);
      if (r.startsWith("..") || path.isAbsolute(r) || r.includes("node_modules/") || !/\.[mc]?tsx?$/.test(r)) return undefined;
      // Generated files such as dist/*.d.ts are not in git, so they come from the disk.
      if (!tracked.has(r)) return /\.d\.[mc]?ts$/.test(r) ? undefined : null;
      let text = cache.get(r);
      if (text === undefined) cache.set(r, (text = git("show", `${commit}:${r}`)));
      return text;
    },
  };
};

const assumptions = (p: Project, fn: Fn): string[] => {
  const out: string[] = [];
  const visit = (n: ts.Node): void => {
    if (contractName(p.checker, n) === "assume") out.push((n as ts.CallExpression).arguments[0]!.getText());
    ts.forEachChild(n, visit);
  };
  visit(fn.node);
  return out;
};

export const diff = async (paths: string[], ref: string, timeout: number): Promise<DiffReport> => {
  const now = loadProject(paths);
  const base = atRevision(paths, ref);
  if (base.roots.length === 0) return { ok: true, functions: [], errors: [] };
  const before = loadProject(paths, base);
  const report: DiffReport = { ok: false, functions: [], errors: [] };
  for (const p of now.problems) report.errors.push({ file: p.node.getSourceFile().fileName, line: p.node.getSourceFile().getLineAndCharacterOfPosition(p.node.getStart()).line + 1, column: 1, message: p.message });
  for (const [p, label] of [[before, `at ${ref}`], [now, "now"]] as const) {
    for (const d of p.tsErrors) report.errors.push({ file: d.file?.fileName, line: d.file && d.file.getLineAndCharacterOfPosition(d.start ?? 0).line + 1, column: 1, message: `${label}: TS${d.code}: ${ts.flattenDiagnosticMessageText(d.messageText, "\n")}` });
    for (const c of p.stray) report.errors.push({ file: c.getSourceFile().fileName, line: c.getSourceFile().getLineAndCharacterOfPosition(c.getStart()).line + 1, column: 1, message: `${label}: ${c.getText()} is not in a checked position` });
  }
  if (report.errors.length) return report;

  const key = (f: Fn): string => `${f.file.fileName}|${f.name}`;
  const current = new Map([...now.fns.values()].map((f) => [key(f), f]));
  const pool = new Pool({ from: path.dirname(now.files[0]!.fileName) });
  const g0 = new Generator(before), g1 = new Generator(now);
  const changedSpecs = shareSpecs(before, g0, now, g1, current, key);

  const compare = async (old: Fn, fresh0: Fn, add: (k: Finding["kind"], m: string, e?: Finding["example"]) => void): Promise<void> => {
    const fresh = old.error || fresh0.error ? fresh0 : specialized(old, fresh0);
    if (old.total && !fresh.total) add("weaker", "total() was removed: termination is no longer proved");
    if (old.fresh && !fresh.fresh) add("weaker", "fresh() was removed: the result may now be shared");
    fresh.params.forEach((p, i) => {
      if (fresh.modifies.includes(p.symbol) && old.params[i] && !old.modifies.includes(old.params[i].symbol)) add("weaker", `it may now change '${p.name}'`);
    });
    if (!old.trusted && fresh.trusted) add("weaker", "trusted() was added: the body is no longer checked");
    const had = assumptions(before, old);
    for (const a of assumptions(now, fresh)) if (!had.includes(a)) add("weaker", `assume(${a}) was added: this is taken without proof`);
    if (old.error || fresh.error) return add("review", `cannot compare: ${(old.error ?? fresh.error)!.message}`);
    if (!!old.async !== !!fresh.async || old.params.length !== fresh.params.length || old.params.some((p, i) => shapeOf(p.sort) !== shapeOf(fresh.params[i]!.sort)) || shapeOf(old.ret) !== shapeOf(fresh.ret)) {
      return add("review", "the signature changed, so the contracts cannot be compared");
    }
    const goals: FnGoals = { fn: fresh, obligations: [], decls: new Map(), assumptions: [], deps: new Set() };
    try {
      substitutes(new Exec(g0, old, goals), old, new Exec(g1, fresh, goals), fresh);
    } catch (e) {
      if (!(e instanceof Unsupported)) throw e;
      return add("review", `cannot compare: ${e.message}`);
    }
    const specs = new Set<SpecDef>([...g0.specs.values(), ...g1.specs.values()]);
    for (const o of goals.obligations) {
      const r = await solve(pool, goals, o, specs, timeout);
      if (r.status === "failed") add("weaker", o.message, r.model);
      if (r.status === "unknown") add("review", `could not decide (${r.detail}): ${o.message}`);
    }
  };

  for (const old of before.fns.values()) {
    if (old.library) continue;
    const d: FunctionDiff = { name: old.name, file: old.file.fileName, line: 1, status: "ok", findings: [] };
    report.functions.push(d);
    const fresh = current.get(key(old));
    if (fresh) d.line = fresh.file.getLineAndCharacterOfPosition(fresh.node.getStart()).line + 1;
    const add = (kind: Finding["kind"], message: string, example?: Finding["example"]): void => void d.findings.push({ kind, message, example });
    if (!fresh) add("weaker", old.spec ? "the spec function is gone" : "the function or its contract is gone");
    else if (old.spec !== fresh.spec) add("weaker", old.spec ? "no longer a spec function" : "now a spec function, so it is no longer code");
    else if (old.spec) { if (changedSpecs.has(old)) add("review", "the definition changed, so contracts that use it may mean something else"); }
    else await compare(old, fresh, add);
    d.status = d.findings.some((f) => f.kind === "weaker") ? "weaker" : d.findings.length ? "review" : "ok";
  }
  pool.close();
  report.ok = report.functions.every((f) => f.status === "ok");
  return report;
};

/**
 * A function that has become generic, at the types it had before. Callers of the old version use it that way.
 * Not for `number`: there, `===` on a T and on a number differ for NaN, so those are left for a person to review.
 */
const specialized = (old: Fn, fresh: Fn): Fn => {
  if (!fresh.node.typeParameters || old.node.typeParameters || old.params.length !== fresh.params.length) return fresh;
  const types = new Map<number, Sort>();
  const match = (g: Sort, s: Sort): boolean => {
    if (g.k === "opaque") { const known = types.get(g.id); if (!known) types.set(g.id, s); return !known || sameSort(known, s); }
    if (g.k === "array" && s.k === "array") return match(g.elem, s.elem);
    if (g.k === "map" && s.k === "map") return sameSort(g.key, s.key) && (g.val && s.val ? match(g.val, s.val) : g.val === s.val);
    if (g.k === "record" && s.k === "record") return Object.entries(g.fields).every(([f, x]) => Object.hasOwn(s.fields, f) && match(x, s.fields[f]!));
    if (g.k === "union" && s.k === "union") return g.alts.length === s.alts.length && g.alts.every((x, i) => match(x, s.alts[i]!));
    if (g.k === "fn" && s.k === "fn") return g.params.length === s.params.length && g.params.every((x, i) => match(x, s.params[i]!)) && match(g.ret, s.ret);
    return g.k === s.k;
  };
  if (!fresh.params.every((p, i) => match(p.sort, old.params[i]!.sort)) || !match(fresh.ret, old.ret)) return fresh;
  const plain = (s: Sort): boolean => s.k === "int" || s.k === "bool" || s.k === "string";
  if (![...types.values()].every(plain)) return fresh;
  return { ...fresh, params: fresh.params.map((p) => ({ ...p, sort: fill(p.sort, types) })), ret: fill(fresh.ret, types) };
};

/** Spec functions with the same meaning in both versions get one definition, so goals can equate them. */
const shareSpecs = (before: Project, g0: Generator, now: Project, g1: Generator, current: Map<string, Fn>, key: (f: Fn) => string): Set<Fn> => {
  const changed = new Set<Fn>();
  const attempt = (f: () => void): void => {
    try { f(); } catch (e) { if (!(e instanceof Unsupported)) throw e; }
  };

  for (const fn of before.fns.values()) if (fn.spec && !fn.error) attempt(() => g0.specFor(fn, fn.node));
  // Built separately first; those that match are then replaced before any goal uses them.
  const trial = new Generator(now);
  for (const fn of now.fns.values()) if (fn.spec && !fn.error) attempt(() => trial.specFor(fn, fn.node));
  const names = new Map<string, string>();
  const canon = (d: SpecDef, self: string): string => {
    const seen = new Map<string, number>();
    return d.define.replace(/[A-Za-z0-9_]+![0-9]+/g, (n) => {
      if (n === self) return "SELF";
      if (n.startsWith("spec_")) return names.get(n) ?? n;
      if (!seen.has(n)) seen.set(n, seen.size);
      return `v${seen.get(n)}`;
    });
  };
  for (const old of g0.specs.values()) {
    const fresh = current.get(key(old.fn));
    const next = fresh && trial.specs.get(fresh);
    if (next && canon(old, old.name) === canon(next, next.name)) {
      names.set(next.name, old.name);
      g1.specs.set(fresh, old);
    } else changed.add(old.fn);
  }
  for (const fn of before.fns.values()) if (fn.spec && !g0.specs.has(fn)) changed.add(fn);
  return changed;
};
