import path from "node:path";
import { type Location, type Report, checkFunction, locate, verifiedSources } from "./api.ts";
import type { Fn } from "./frontend.ts";
import { Pool } from "./pool.ts";
import { solve } from "./solver.ts";
import { type FnGoals, Generator, type Mutation, mutations } from "./vcgen.ts";
import { Unsupported } from "./values.ts";

export interface Survivor extends Location {
  source: string;
  from: string;
  to: string;
  /** True when the solver found an input where the changed body returns something else. */
  certain: boolean;
  example?: { label: string; value: string }[];
}
export interface AuditReport extends Location { name: string; tried: number; caught: number; equivalent: number; survivors: Survivor[] }

/**
 * Mutation testing for contracts. A proof says the body meets the contract; it does not say the
 * contract is worth meeting. If a changed body still verifies and returns something different,
 * the contract does not pin the behaviour down.
 */
export const audit = async (report: Report, timeout: number, options: { jobs?: number; cache?: boolean } = {}): Promise<AuditReport[]> => {
  const project = verifiedSources.get(report);
  if (!project || !report.ok) throw new Error("audit needs a passing report from verify()");
  const gen = new Generator(project);
  const pool = new Pool({ ...options, from: path.dirname(project.files[0]!.fileName) });
  const own = [...project.fns.values()].filter((fn) => !fn.spec && !fn.trusted && !fn.library);
  const tryChange = async (fn: Fn, m: Mutation): Promise<"caught" | "same" | Survivor> => {
    // Goals are built before the first await, so the mutation is never seen by another change.
    gen.mutation = m;
    let goals: FnGoals;
    try { goals = gen.goals(fn); } finally { gen.mutation = undefined; }
    const verdict = await checkFunction(pool, goals, gen, timeout, undefined, true);
    if (verdict.status !== "verified") return "caught";
    const survivor: Survivor = { ...locate(m.node), source: m.node.getText().replace(/\s+/g, " "), from: m.from, to: m.to, certain: false };
    try {
      const same = gen.sameResult(fn, m);
      if (!same) return survivor;
      let harmless = true;
      for (const o of same.obligations) {
        const a = await solve(pool, same, o, gen.specs.values(), timeout);
        if (a.status === "proved") continue;
        harmless = false;
        if (a.status === "failed") return { ...survivor, certain: true, example: a.model };
      }
      return harmless ? "same" : survivor;
    } catch (e) {
      if (!(e instanceof Unsupported)) throw e;
      return survivor;
    }
  };

  try {
    return await Promise.all(own.map(async (fn) => {
      const r: AuditReport = { ...locate(fn.node), name: fn.name, tried: 0, caught: 0, equivalent: 0, survivors: [] };
      const found = await Promise.all(mutations(project, fn).map((m) => tryChange(fn, m)));
      for (const f of found) {
        r.tried++;
        if (f === "caught") r.caught++;
        else if (f === "same") r.equivalent++;
        else r.survivors.push(f);
      }
      return r;
    }));
  } finally {
    pool.close();
  }
};
