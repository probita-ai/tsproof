import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import { type GoalReport, type Report, verifiedSources } from "./api.ts";
import { type Fn, type Project, contractName, resolveSymbol } from "./frontend.ts";

const MARK = "// Written by tsproof from a counterexample. Keep it as a regression test, or run tsproof again to replace it.";
const HELPERS: Record<string, string> = {
  forall: "const forall = (lo: any, hi: any, p?: (i: number) => boolean): boolean => { if (!p) return (lo instanceof Map || lo instanceof Set ? [...lo.keys()] : Object.keys(lo)).every((k) => hi(k)); for (let i = lo; i < hi; i++) if (!p(i)) return false; return true; };",
  exists: "const exists = (lo: any, hi: any, p?: (i: number) => boolean): boolean => { if (!p) return (lo instanceof Map || lo instanceof Set ? [...lo.keys()] : Object.keys(lo)).some((k) => hi(k)); for (let i = lo; i < hi; i++) if (p(i)) return true; return false; };",
  equal: 'const equal = (a: any, b: any): boolean => a === b || (a !== a && b !== b) || (!!a && !!b && typeof a === "object" && typeof b === "object" && (Array.isArray(a) !== Array.isArray(b) || (Array.isArray(a) && a.length !== b.length) ? false : a instanceof Set || a instanceof Map ? b.size === a.size && [...a.keys()].every((k: any) => b.has(k) && (a instanceof Set || equal(a.get(k), b.get(k)))) : [...new Set([...Object.keys(a), ...Object.keys(b)])].every((k) => equal(a[k], b[k]))));',
  sameItems: 'const equal = (a: any, b: any): boolean => a === b || (a !== a && b !== b) || (!!a && !!b && typeof a === "object" && typeof b === "object" && (Array.isArray(a) !== Array.isArray(b) || (Array.isArray(a) && a.length !== b.length) ? false : a instanceof Set || a instanceof Map ? b.size === a.size && [...a.keys()].every((k: any) => b.has(k) && (a instanceof Set || equal(a.get(k), b.get(k)))) : [...new Set([...Object.keys(a), ...Object.keys(b)])].every((k) => equal(a[k], b[k])))); const sameItems = (a: any, b: any): boolean => { const left = [...b]; return a.length === b.length && a.every((x: any) => { const i = left.findIndex((y: any) => equal(x, y)); if (i >= 0) left.splice(i, 1); return i >= 0; }); };',
};

export interface Written { written: string[]; skipped: { name: string; why: string }[] }

/** One test file per function, for each postcondition with inputs that a real call would reach. */
export const writeTests = (report: Report, dir: string): Written => {
  const project = verifiedSources.get(report);
  if (!project) throw new Error("this report did not come from verify()");
  const out: Written = { written: [], skipped: [] };
  const byPlace = new Map([...project.fns.values()].map((f) => [`${f.file.fileName}|${f.name}`, f]));
  for (const r of report.functions) {
    const failed = r.goals.filter((g) => g.kind === "ensures" && g.status === "failed");
    if (failed.length === 0) continue;
    const fn = byPlace.get(`${r.file}|${r.name}`)!;
    const why = fn.maker ? "it is returned by another function" : fn.gives ? "its contract is about what the returned function keeps" : fn.name.includes(".") ? "tests for class members are not written" : fn.async ? "it is async" : fn.node.typeParameters ? "it is generic, so the solver has no real values for it" : !exported(project, fn) ? "it is not exported" : undefined;
    if (why) { out.skipped.push({ name: r.name, why }); continue; }
    const tests = failed.map((g) => testFor(project, fn, g));
    for (const t of tests) if (typeof t === "string") out.skipped.push({ name: r.name, why: t });
    const good = tests.filter((t): t is Test => typeof t !== "string");
    if (good.length === 0) continue;
    const file = path.join(dir, `${path.basename(r.file).replace(/\.[mc]?tsx?$/, "")}.${r.name}.test.ts`);
    if (fs.existsSync(file) && !fs.readFileSync(file, "utf8").startsWith(MARK)) { out.skipped.push({ name: r.name, why: `${file} exists and was not written by tsproof` }); continue; }
    fs.mkdirSync(dir, { recursive: true });
    let from = path.relative(fs.realpathSync(dir), r.file).split(path.sep).join("/");
    if (!from.startsWith(".")) from = `./${from}`;
    const helpers = [...new Set(good.flatMap((t) => t.helpers))].sort();
    const needed = [...new Set([r.name, ...good.flatMap((t) => t.imports)])].sort();
    fs.writeFileSync(file, [
      MARK, `import assert from "node:assert/strict";`, `import { test } from "node:test";`, `import { ${needed.join(", ")} } from ${JSON.stringify(from)};`, "",
      ...helpers.filter((h) => h !== "equal" || !helpers.includes("sameItems")).map((h) => HELPERS[h]!), ...(helpers.length ? [""] : []), good.map((t) => t.code).join("\n\n"), "",
    ].join("\n"));
    out.written.push(file);
  }
  return out;
};

const exports = (p: Project, file: ts.SourceFile): Set<ts.Symbol> => {
  const s = p.checker.getSymbolAtLocation(file);
  return new Set((s ? p.checker.getExportsOfModule(s) : []).map((x) => (x.flags & ts.SymbolFlags.Alias ? p.checker.getAliasedSymbol(x) : x)));
};
const exported = (p: Project, fn: Fn): boolean => {
  const all = exports(p, fn.file);
  return all.has(fn.symbol) || all.has(p.checker.getExportSymbolOfSymbol(fn.symbol));
};

interface Test { code: string; helpers: string[]; imports: string[] }

const testFor = (p: Project, fn: Fn, g: GoalReport): Test | string => {
  if (!g.concrete) return "the values pass through a loop or call, so a real call may not reach them";
  if (!g.inputs) return "the counterexample is too large to write out";
  const clause = fn.ensures.find((e) => {
    const at = e.body.getSourceFile().getLineAndCharacterOfPosition(e.body.getStart());
    return at.line + 1 === g.line && at.character + 1 === g.column;
  });
  if (!clause) return "its postcondition was not found";
  const body = clause.body as ts.Expression;
  const all = exports(p, fn.file);
  const helpers: string[] = [], imports: string[] = [], before: string[] = [];
  const edits: { from: number; to: number; text: string }[] = [];
  let problem: string | undefined;
  const inside = (d: ts.Node, n: ts.Node): boolean => d.getSourceFile() === n.getSourceFile() && d.pos >= n.pos && d.end <= n.end;
  const visit = (n: ts.Node): void => {
    const contract = contractName(p.checker, n);
    if (contract === "old") {
      const arg = (n as ts.CallExpression).arguments[0]!;
      const target = resolveSymbol(p.checker, arg);
      if (!fn.params.some((x) => x.symbol === target)) { problem = "it uses old(...) on more than a parameter"; return; }
      const name = `${arg.getText()}Before`;
      if (!before.includes(name)) before.push(name);
      edits.push({ from: n.getStart(), to: n.end, text: name });
      return;
    }
    if (contract === "implies") {
      // Written out, so that the second part only runs when the first holds.
      const [p, q] = (n as ts.CallExpression).arguments as unknown as [ts.Expression, ts.Expression];
      edits.push({ from: n.getStart(), to: p.getStart(), text: "(!(" }, { from: p.end, to: q.getStart(), text: ") || (" }, { from: q.end, to: n.end, text: "))" });
      visit(p);
      visit(q);
      return;
    }
    if (contract && Object.hasOwn(HELPERS, contract)) helpers.push(contract);
    if (ts.isIdentifier(n) && !(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)) {
      const s = resolveSymbol(p.checker, n);
      const d = s?.declarations?.[0];
      const local = d && (inside(d, clause) || fn.params.some((x) => x.symbol === s) || p.program.isSourceFileDefaultLibrary(d.getSourceFile()));
      const helper = ts.isCallExpression(n.parent) && n.parent.expression === n && contractName(p.checker, n.parent);
      if (s && d && !local && !helper) {
        const target = p.fns.get(s);
        if (target?.spec) problem = `its contract uses the proof-only function ${n.text}`;
        else if (all.has(s) || all.has(p.checker.getExportSymbolOfSymbol(s))) imports.push(n.text);
        else problem = `its contract uses ${n.text}, which is not exported`;
      }
    }
    ts.forEachChild(n, visit);
  };
  visit(body);
  if (problem) return problem;
  let text = body.getText();
  for (const e of edits.sort((a, b) => b.from - a.from)) text = text.slice(0, e.from - body.getStart()) + e.text + text.slice(e.to - body.getStart());
  const type = (name: string): string => fn.node.parameters.find((x) => x.name.getText() === name)!.type!.getText();
  // Types such as int or a local interface may not be importable, so the inputs are left to inference where possible.
  const inputs = g.inputs.map((x) => `  const ${x.label}: Parameters<typeof ${fn.name}>[${fn.params.findIndex((q) => q.name === x.label)}] = ${x.source}; // ${type(x.label).replace(/\s+/g, " ")}`);
  const result = clause.parameters[0]?.name.getText();
  const values = g.inputs.map((x) => `${x.label} = ${g.counterexample?.find((c) => c.label === x.label)?.value ?? x.source}`).join(", ");
  const title = `${fn.name}: ${g.message.replace(/\s+/g, " ")}${values && `, for ${values.length > 120 ? `${values.slice(0, 119)}…` : values}`}`;
  const code = [
    `test(${JSON.stringify(title)}, () => {`, ...inputs,
    ...before.map((b) => `  const ${b} = structuredClone(${b.replace(/Before$/, "")});`),
    `  ${result ? `const ${result} = ` : ""}${fn.name}(${fn.params.map((x) => x.name).join(", ")});`,
    `  assert.ok(${text});`, "});",
  ].join("\n");
  return { code, helpers, imports };
};
