import { spawn } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";

type Expr = string | Expr[];

const read = (text: string): Expr[] => {
  const stack: Expr[][] = [[]];
  // Strings in SMT-LIB write a quote as "".
  for (const [t] of text.matchAll(/;[^\n]*|"(?:[^"]|"")*"|[()]|[^\s()";]+/g)) {
    if (t[0] === ";") continue;
    if (t === "(") stack.push([]);
    else if (t === ")") {
      const done = stack.pop()!;
      if (!stack.length) throw new Error("the goal has an unmatched parenthesis");
      stack.at(-1)!.push(done);
    } else stack.at(-1)!.push(t);
  }
  if (stack.length !== 1) throw new Error("the goal has an unmatched parenthesis");
  return stack[0]!;
};
const write = (e: Expr): string => {
  // By hand, because goals can be nested deeper than the call stack allows.
  const out: string[] = [], todo: (Expr | null)[] = [e];
  while (todo.length) {
    const x = todo.pop()!;
    if (x === null) out.push(")");
    else if (typeof x === "string") out.push(x, " ");
    else { out.push("("); todo.push(null, ...[...x].reverse()); }
  }
  return out.join("");
};

/** An array with several indexes becomes an array of arrays, which means the same and is what the standard has. */
const single = (e: Expr): Expr => {
  if (typeof e === "string") return e;
  const x = e.map(single), nest = (parts: Expr[]): Expr => (parts.length <= 2 ? ["Array", ...parts] : ["Array", parts[0]!, nest(parts.slice(1))]);
  if (x[0] === "Array" && x.length > 3) return nest(x.slice(1));
  if (x[0] === "select" && x.length > 3) return x.slice(2).reduce((a, i) => ["select", a, i], x[1]!);
  if (x[0] === "store" && x.length > 4) {
    const put = (a: Expr, at: Expr[], v: Expr): Expr => (at.length === 0 ? v : ["store", a, at[0]!, put(["select", a, at[0]!], at.slice(1), v)]);
    return put(x[1]!, x.slice(2, -1), x.at(-1)!);
  }
  // ((as const (Array A (Array B C))) v): every inner array is constant too.
  const head = x[0];
  if (x.length === 2 && Array.isArray(head) && head[0] === "as" && head[1] === "const") {
    const was = ((e[0] as Expr[])[2] as Expr[]).length - 2, fill = (sort: Expr, depth: number): Expr => [["as", "const", sort], depth > 1 ? fill((sort as Expr[])[2]!, depth - 1) : x[1]!];
    return fill(head[2]!, was);
  }
  return x;
};

/** The same goal in standard SMT-LIB, without what only Z3 understands. */
export const standard = (smt: string): string =>
  ["(set-logic ALL)", ...read(smt).filter((c) => !(Array.isArray(c) && c[0] === "set-option")).map((c) => write(single(c)))].join("\n");

export type Second = "proved" | "disagrees" | "unknown";
export interface Confirmer { ask(smt: string): Promise<Second>; close(): void }

/** Asks another solver, started as `command file.smt2`, whether it proves the same goals. */
export const confirmer = (command: string, timeout: number, jobs: number): Confirmer => {
  const [program, ...args] = command.trim().split(/\s+/);
  if (!program) throw new Error("--second needs the command of a solver, such as cvc5");
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "tsproof-second-"));
  const waiting: (() => void)[] = [];
  let running = 0, n = 0;
  const run = (smt: string): Promise<Second> => new Promise((done, fail) => {
    const file = path.join(dir, `${++n}.smt2`);
    fs.writeFileSync(file, `${standard(smt)}\n`);
    const p = spawn(program, [...args, file], { stdio: ["ignore", "pipe", "ignore"] });
    let out = "";
    const limit = setTimeout(() => p.kill("SIGKILL"), timeout);
    p.stdout.setEncoding("utf8").on("data", (d: string) => { out += d; });
    p.on("error", (e) => { clearTimeout(limit); fail(new Error(`cannot start the second solver '${program}': ${e.message}`)); });
    p.on("close", () => {
      clearTimeout(limit);
      fs.rmSync(file, { force: true });
      // Only a plain answer counts. An error message may be followed by one that means nothing.
      const lines = out.split("\n").map((l) => l.trim()).filter(Boolean);
      done(lines.length !== 1 ? "unknown" : lines[0] === "unsat" ? "proved" : lines[0] === "sat" ? "disagrees" : "unknown");
    });
  });
  return {
    async ask(smt) {
      if (running >= jobs) await new Promise<void>((go) => waiting.push(go));
      else running++;
      try { return await run(smt); } finally {
        const next = waiting.shift();
        if (next) next();
        else running--;
      }
    },
    close: () => fs.rmSync(dir, { recursive: true, force: true }),
  };
};
