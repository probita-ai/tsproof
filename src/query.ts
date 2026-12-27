import { evaluate, loadZ3 } from "./z3.ts";

export interface Query {
  smt: string;
  /** Scalar terms to report when the goal fails. */
  terms: string[];
  arrays: { t: string; len: string }[];
}
/** Values are JavaScript source text. */
export interface Raw { result: string; values: string[]; arrays: { length: number; items: string[] }[] }

/** Longer arrays are reported by length only. */
const MAX_ITEMS = 1000;

/** Z3 runs one question at a time in a process, so callers here take turns. */
let turn: Promise<unknown> = Promise.resolve();
export const ask = (q: Query): Promise<Raw> => {
  const mine = turn.then(() => answer(q));
  turn = mine.catch(() => undefined);
  return mine;
};

const answer = async ({ smt, terms, arrays }: Query): Promise<Raw> => {
  const z3 = (await loadZ3()).Z3;
  const cfg = z3.mk_config();
  const ctx = z3.mk_context(cfg);
  z3.del_config(cfg);
  const get = async (xs: string[]): Promise<string[]> => {
    if (xs.length === 0) return [];
    const raw = await evaluate(ctx, `(get-value (${xs.join(" ")}))`);
    if (raw.includes("(error")) return xs.map(() => "?");
    return (parse(raw) as Sexp[]).map((p) => show((p as Sexp[])[1]!));
  };
  try {
    const verdict = (await evaluate(ctx, smt)).trim();
    // Anything but a clean verdict is an internal fault and must never read as a proof.
    if (verdict.includes("(error")) throw new Error(`Z3 rejected a generated goal: ${verdict}\n${smt}`);
    if (verdict === "unknown") {
      const why = (await evaluate(ctx, "(get-info :reason-unknown)")).match(/"(.*)"/)?.[1] ?? "";
      return { result: /timeout|canceled/.test(why) ? "solver timed out" : `solver gave up${why ? `: ${why}` : ""}`, values: [], arrays: [] };
    }
    if (verdict !== "sat" && verdict !== "unsat") throw new Error(`unexpected Z3 answer: ${verdict}`);
    if (verdict === "unsat") return { result: verdict, values: [], arrays: [] };
    const values = await get([...terms, ...arrays.map((a) => a.len)]);
    const found: Raw["arrays"] = [];
    for (const [i, a] of arrays.entries()) {
      const length = Number(values[terms.length + i]);
      const items = length <= MAX_ITEMS ? await get(Array.from({ length }, (_, k) => `(select ${a.t} ${k})`)) : [];
      found.push({ length, items });
    }
    return { result: verdict, values: values.slice(0, terms.length), arrays: found };
  } finally {
    z3.del_context(ctx);
  }
};

type Sexp = string | Sexp[];
const parse = (text: string): Sexp => {
  const stack: Sexp[][] = [[]];
  for (const tok of text.match(/"(?:[^"]|"")*"|[()]|[^\s()"]+/g) ?? []) {
    if (tok === "(") stack.push([]);
    else if (tok === ")") { const x = stack.pop()!; stack.at(-1)!.push(x); }
    else stack.at(-1)!.push(tok);
  }
  return stack[0]![0]!;
};

const show = (s: Sexp): string => {
  if (typeof s === "string") {
    if (s[0] !== '"') return s;
    const text = s.slice(1, -1).replace(/""/g, '"').replace(/\\u\{([0-9a-fA-F]+)\}|\\u([0-9a-fA-F]{4})/g, (_, a: string, b: string) => String.fromCodePoint(parseInt(a ?? b, 16)));
    return JSON.stringify(text);
  }
  if (s[0] === "store" || (Array.isArray(s[0]) && s[0][0] === "as")) {
    // An array with a few known places: written as JSON, and the outermost store counts.
    const at: Record<string, string> = {};
    let rest = s;
    for (; rest[0] === "store"; rest = rest[1] as Sexp[]) at[show(rest[2]!)] ??= show(rest[3]!);
    return Array.isArray(rest[0]) && rest[0][0] === "as" ? JSON.stringify({ at, rest: show(rest[1]!) }) : "?";
  }
  if (s[0] === "-") return `-${show(s[1]!)}`;
  if (s[0] === "_") return ({ NaN: "NaN", "+oo": "Infinity", "-oo": "-Infinity", "+zero": "0", "-zero": "-0" } as Record<string, string>)[s[1] as string] ?? "?";
  if (s[0] === "fp") {
    const bits = s.slice(1).map((b) => {
      const x = b as string;
      return x[1] === "b" ? x.slice(2) : [...x.slice(2)].map((h) => parseInt(h, 16).toString(2).padStart(4, "0")).join("");
    }).join("");
    const view = new DataView(new ArrayBuffer(8));
    view.setBigUint64(0, BigInt(`0b${bits}`));
    const n = view.getFloat64(0);
    return Object.is(n, -0) ? "-0" : String(n);
  }
  return "?";
};
