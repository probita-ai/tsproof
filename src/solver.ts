import type { Pool } from "./pool.ts";
import type { Query } from "./query.ts";
import type { FnGoals, Obligation, SpecDef } from "./vcgen.ts";
import { ANY, PRELUDE, SHARED, STRINGS, type Val, and, assemble, isScalar, itemAt } from "./values.ts";

export interface Answer {
  status: "proved" | "failed" | "unknown";
  detail?: string;
  model?: { label: string; value: string }[];
  /** Each parameter as JavaScript source, when the whole value is known. */
  inputs?: { label: string; source: string }[];
}
const PREVIEW = 8;
/** How many items are shown of an array that holds arrays or objects. */
const SHOWN = 4;

const mentions = (text: string): Set<string> => new Set(text.match(/[A-Za-z0-9_]+![0-9]+(?:_len)?/g) ?? []);

/** Self-contained SMT-LIB script. Only definitions the goal can reach are included. */
export const script = (goals: FnGoals, asserts: string[], specs: Iterable<SpecDef>, timeout: number, plain = false): string => {
  // Two versions of a program can each bring the same definition.
  const all = [...new Map([...specs].map((s) => [s.name, s])).values()];
  const need = mentions(asserts.join(" "));
  for (const s of [...all].reverse()) {
    if (need.has(s.name) && s.fn !== goals.fn) for (const n of mentions(s.define)) need.add(n);
  }
  const defs = all.filter((s) => need.has(s.name))
    // While proving that a spec function terminates, nothing about its value may be assumed.
    .map((s) => (s.fn === goals.fn ? s.declare : plain && s.plain ? s.plain : s.define));
  const decls = [...new Map([...SHARED, ...goals.decls])].filter(([n]) => need.has(n)).map(([n, s]) => `(declare-const ${n} ${s})`);
  const text = [...defs, ...asserts].join("\n");
  const strings = Object.entries(STRINGS).flatMap(([name, def]) => (text.includes(`(${name} `) ? [def] : []));
  return [`(set-option :timeout ${timeout})`, PRELUDE.trim(), ...([text, ...decls].some((x) => /\bTsAny\b|\bts_any\b/.test(x)) ? [ANY] : []), ...strings, ...decls, ...defs, ...asserts.map((a) => `(assert ${a})`), "(check-sat)"].join("\n");
};

/** Collects the terms of a value, and later writes it as JavaScript using what the solver found for them. */
class Reader {
  terms: string[] = [];
  arrays: { t: string; len: string }[] = [];
  /** A map is finite, so all but a few keys are missing. Saying so keeps the solver from answering with one that holds everything. */
  finite: string[] = [];
  values: string[] = [];
  found: { length: number; items: string[] }[] = [];

  read(v: Val): (short: boolean) => string {
    if (isScalar(v)) { const i = this.terms.push(v.t) - 1; return () => this.values[i] ?? "?"; }
    if (v.k === "array" && !isScalar(v.elem)) {
      const len = this.terms.push(v.len) - 1, first = Array.from({ length: SHOWN }, (_, i) => this.read(itemAt(v, String(i))));
      return (short) => {
        const n = Number(this.values[len]);
        if (!(n >= 0) || (n > SHOWN && !short)) return "?";
        return `[${first.slice(0, n).map((x) => x(short)).join(", ")}${n > SHOWN ? `, … ${n} items` : ""}]`;
      };
    }
    if (v.k === "array") {
      const i = this.arrays.push({ t: v.cols[0]!, len: v.len }) - 1;
      return (short) => {
        const a = this.found[i];
        if (!a || (a.items.length < a.length && !short)) return "?";
        const cut = short && a.length > PREVIEW;
        return `[${(cut ? a.items.slice(0, PREVIEW) : a.items).join(", ")}${cut ? `, … ${a.length} items` : ""}]`;
      };
    }
    if (v.k === "map") {
      if (v.key.k !== "bool") this.finite.push(`(not (default ${v.has}))`);
      const has = this.terms.push(v.has) - 1, size = this.terms.push(v.size) - 1, one = v.val && isScalar(v.val as Val) ? this.terms.push(v.cols[0]!) - 1 : -1;
      return (short) => {
        const table = (i: number): { at: Record<string, string>; rest: string } | undefined => { try { return JSON.parse(this.values[i]!) as { at: Record<string, string>; rest: string }; } catch { return undefined; } };
        const own = table(has), vals = one < 0 ? undefined : table(one), n = Number(this.values[size]), name = v.dict ? "" : v.val ? "Map" : "Set";
        const keys = own?.rest === "false" ? Object.keys(own.at).filter((k) => own.at[k] === "true") : undefined;
        if (v.dict) {
          const inside = keys?.slice(0, short ? PREVIEW : undefined).map((k) => `${k === '"__proto__"' ? `[${k}]` : k}: ${vals ? vals.at[k] ?? vals.rest : "…"}`).join(", ");
          return keys && (short || (keys.length === n && vals)) ? `{${inside && ` ${inside} `}}` : short ? "{ … }" : "?";
        }
        if (!short) return keys?.length === n && (!v.val || vals) ? `new ${name}([${keys.map((k) => (v.val ? `[${k}, ${vals!.at[k] ?? vals!.rest}]` : k)).join(", ")}])` : "?";
        if (!keys) return `${name}(${this.values[size]})`;
        // The solver knows less about sizes than about keys, so the two may not agree.
        const shown = keys.slice(0, PREVIEW).map((k) => (v.val ? `${k} => ${vals ? vals.at[k] ?? vals.rest : "…"}` : k)).join(", ");
        return `${name}(${n}) {${shown && ` ${shown} `}}${keys.length > PREVIEW ? " …" : ""}`;
      };
    }
    if (v.k === "record") {
      const fields = Object.entries(v.fields).map(([f, x]) => [f, this.read(x)] as const);
      return (short) => `{ ${fields.map(([f, x]) => `${f}: ${x(short)}`).join(", ")} }`;
    }
    if (v.k === "union") {
      const tag = this.terms.push(v.tag) - 1;
      const alts = v.alts.map((a) => this.read(a));
      return (short) => alts[Number(this.values[tag])]?.(short) ?? "?";
    }
    if (v.k === "opaque") {
      if (v.as) return this.read(assemble(v.as, v.parts));
      // The solver calls these TsAny!val!0, TsAny!val!1 and so on. There is no JavaScript for them.
      const i = this.terms.push(v.parts[0]!) - 1;
      return (short) => (short ? `${v.name}#${/(\d+)\W*$/.exec(this.values[i] ?? "")?.[1] ?? "?"}` : "?");
    }
    if (v.k === "fn") return (short) => (short ? "a function" : "?");
    return () => (v.k === "null" ? "null" : v.k === "absent" || v.k === "ref" ? "?" : "undefined");
  }
}

/** How long the first try may take, in milliseconds, when a goal can be written in two ways. */
const FIRST_TRY = 2000;

export const solve = async (pool: Pool, goals: FnGoals, o: Obligation, specs: Iterable<SpecDef>, timeout: number): Promise<Answer & { smt: string }> => {
  const r = new Reader();
  const shown = o.show.map(({ label, val }) => ({ label, write: r.read(val) }));
  const inputs = o.inputs.map(({ label, val }) => ({ label, write: r.read(val) }));
  // Pin shown terms to names so that every symbol they use is declared.
  const pins = [...r.terms, ...r.arrays.flatMap((a) => [a.len, `(select ${a.t} 0)`])].map((t) => `(= ${t} ${t})`).concat(r.finite);
  const asserts = [...o.facts, `(not ${o.goal})`, ...pins], all = [...specs], ask = (smt: string): Query => ({ smt, terms: r.terms, arrays: r.arrays });
  let smt = script(goals, asserts, all, timeout);
  // A spec function that never calls itself can be an abbreviation. That makes some goals easy and others hard, and it
  // means the same, so both are tried.
  const short = script(goals, asserts, all, Math.min(timeout, FIRST_TRY), true);
  const two = short.includes("(define-fun spec_") && !pool.knows(ask(smt));
  let raw = two ? await pool.solve(ask(short)) : undefined;
  if (raw && (raw.result === "sat" || raw.result === "unsat")) smt = short;
  else raw = await pool.solve(ask(smt));
  if (raw.result === "unsat") return { status: "proved", smt };
  if (raw.result !== "sat") return { status: "unknown", detail: raw.result, smt };
  r.values = raw.values;
  r.found = raw.arrays;
  return {
    status: "failed", smt,
    model: shown.map(({ label, write }) => ({ label, value: write(true) })),
    inputs: inputs.map(({ label, write }) => ({ label, source: write(false) })),
  };
};

export const satisfiable = async (pool: Pool, goals: FnGoals, facts: string[], specs: Iterable<SpecDef>, timeout: number): Promise<boolean | undefined> => {
  // Asked as "can this be refuted?", so a cached answer means the facts contradict each other.
  const { result } = await pool.solve({ smt: script(goals, [and(facts)], specs, timeout), terms: [], arrays: [] });
  return result === "sat" ? true : result === "unsat" ? false : undefined;
};
