import { type ChildProcess, fork } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import { createRequire } from "node:module";
import os from "node:os";
import path from "node:path";
import { type Query, type Raw, ask } from "./query.ts";

export interface PoolOptions { jobs?: number; cache?: boolean; from: string }

/** Half the cores by default: goals have time limits, and an overloaded machine would miss them. */
export const defaultJobs = (): number => Math.max(1, Math.min(8, Math.floor(os.availableParallelism() / 2)));
/** Below this many waiting goals, starting another process costs more than it saves. */
const PER_WORKER = 6;

/** Names carry a running number; renumbering them lets an unchanged goal keep its cache entry. */
const canonical = (q: Query): Query => {
  const seen = new Map<string, string>();
  const rename = (s: string): string => s.replace(/([A-Za-z0-9_]+)!([0-9]+)(_len)?/g, (_, base: string, n: string, len: string = "") => {
    const key = `${base}!${n}`;
    if (!seen.has(key)) seen.set(key, `${base}!${seen.size}`);
    return `${seen.get(key)}${len}`;
  });
  return { smt: rename(q.smt), terms: q.terms.map(rename), arrays: q.arrays.map((a) => ({ t: rename(a.t), len: rename(a.len) })) };
};

const version = (name: string): string => (createRequire(import.meta.url)(name) as { version: string }).version;
/** What is really installed, which a lockfile or an override may have changed. */
export const VERSIONS = { tsproof: version("../package.json"), solver: `z3-solver ${version("z3-solver/package.json")}` };

export class Pool {
  private jobs: number;
  private dir?: string;
  private salt = "";
  private queue: { query: Query; done: (r: Raw) => void; fail: (e: Error) => void }[] = [];
  private workers: { process: ChildProcess; job?: Pool["queue"][number] }[] = [];
  private local = false;
  cached = 0;

  constructor({ jobs, cache = true, from }: PoolOptions) {
    this.jobs = jobs ?? defaultJobs();
    if (!cache) return;
    // Only inside the project's own node_modules, which already has to be trusted.
    for (let d = path.resolve(from); d !== path.dirname(d); d = path.dirname(d)) {
      if (fs.existsSync(path.join(d, "node_modules"))) { this.dir = path.join(d, "node_modules/.cache/tsproof"); break; }
    }
    this.salt = `1|${VERSIONS.tsproof}|${VERSIONS.solver.split(" ")[1]}`;
  }

  private entry(query: Query): { key: string; file?: string; proved: boolean } {
    // The time limit decides whether an answer arrives, not whether it is right.
    const key = createHash("sha256").update(`${this.salt}\n${query.smt.replace(/^\(set-option :timeout \d+\)\n/, "")}`).digest("hex");
    const file = this.dir && path.join(this.dir, key.slice(0, 2), key);
    return { key, file, proved: !!file && fs.existsSync(file) && fs.readFileSync(file, "utf8") === `proved ${key}\n` };
  }
  /** Whether an earlier run proved this. */
  knows(q: Query): boolean { return this.entry(canonical(q)).proved; }

  async solve(q: Query): Promise<Raw> {
    const query = canonical(q), { key, file, proved } = this.entry(query);
    if (proved) {
      this.cached++;
      return { result: "unsat", values: [], arrays: [] };
    }
    const raw = await new Promise<Raw>((done, fail) => { this.queue.push({ query, done, fail }); queueMicrotask(() => this.next()); });
    if (file && raw.result === "unsat") {
      try {
        fs.mkdirSync(path.dirname(file), { recursive: true });
        const temp = `${file}.${process.pid}`;
        fs.writeFileSync(temp, `proved ${key}\n`);
        fs.renameSync(temp, file);
      } catch { /* A read-only project just goes without a cache. */ }
    }
    return raw;
  }

  private next(): void {
    // This process takes work too, so a small run starts no others.
    if (!this.local && this.queue.length) {
      const job = this.queue.shift()!;
      this.local = true;
      ask(job.query).then(job.done, job.fail).finally(() => { this.local = false; this.next(); });
    }
    for (const w of this.workers) if (!w.job && this.queue.length) this.give(w);
    while (this.workers.length < this.jobs - 1 && this.queue.length > this.workers.length * PER_WORKER + PER_WORKER) this.start();
  }

  private give(w: Pool["workers"][number]): void {
    w.job = this.queue.shift()!;
    w.process.send({ id: 0, query: w.job.query });
  }

  private start(): void {
    const w: Pool["workers"][number] = { process: fork(path.join(import.meta.dirname, "worker.js"), { stdio: ["ignore", "ignore", "inherit", "ipc"], execArgv: [] }) };
    this.workers.push(w);
    w.process.on("message", (m: { raw?: Raw; error?: string }) => {
      const { job } = w;
      w.job = undefined;
      if (m.raw) job!.done(m.raw);
      else job!.fail(new Error(m.error));
      this.next();
    });
    w.process.on("exit", () => {
      this.workers = this.workers.filter((x) => x !== w);
      w.job?.fail(new Error("a solver process stopped unexpectedly"));
      this.next();
    });
    this.give(w);
  }

  close(): void {
    for (const w of this.workers) { w.process.removeAllListeners("exit"); w.process.kill(); }
    this.workers = [];
  }
}
