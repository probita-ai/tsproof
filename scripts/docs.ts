// Writes std/README.md from the source, so the docs state exactly what is proved.
import fs from "node:fs";
import path from "node:path";
import ts from "typescript";
import * as std from "tsproof/std";
import { type Fn, loadProject } from "../dist/frontend.js";

const root = path.join(import.meta.dirname, "..");
const TITLES: Record<string, string> = { int: "Integers", number: "Numbers with a fraction", array: "Arrays", sorted: "Sorted arrays", callback: "Functions that take a function", returned: "Functions that return a function", nested: "Arrays of arrays", string: "Strings", object: "Objects used as dictionaries", unknown: "Values of unknown type" };

export interface Entry {
  name: string; signature: string; about: string; line: number;
  requires: string[]; ensures: string[];
  /** What each call of the function that it returns promises, and the names of that function's parameters. */
  returned?: { params: string; ensures: string[] };
  /** The code is tested and not proved. */
  trusted: boolean;
  /** The call, and what running it gives. */
  example?: { call: string; result: string };
  /** For proof-only functions, what they mean. */
  definition?: string;
}
export interface Group { id: string; title: string; entries: Entry[] }

/** Runs an example. It may have statements first, and gives the value of the last expression. */
const run = (code: string): unknown => {
  // The last one that is not part of a text.
  const cut = code.replace(/"(?:[^"\\]|\\.)*"/g, (s) => "_".repeat(s.length)).lastIndexOf(";") + 1;
  return new Function(...Object.keys(std), `${code.slice(0, cut)} return ${code.slice(cut)}`)(...Object.values(std));
};

const clause = (e: ts.Node): string => e.getText().replace(/!(?=[\s)\].,;]|$)/g, "").replace(/\s+/g, " ");

const entry = (fn: Fn): Entry => {
  let inner = fn.gives;
  while (inner?.gives) inner = inner.gives;
  const statement = fn.node.parent.parent.parent;
  const call = ts.getJSDocTags(statement).filter((t) => t.tagName.text === "example").map((t) => ts.getTextOfJSDocComment(t.comment))[0];
  return {
    name: fn.name,
    signature: `${fn.name}(${fn.node.parameters.map((p) => p.getText()).join(", ")}): ${fn.node.type!.getText()}`,
    about: ts.getJSDocCommentsAndTags(statement).filter(ts.isJSDoc).map((d) => ts.getTextOfJSDocComment(d.comment)).join(" "),
    line: fn.file.getLineAndCharacterOfPosition(fn.node.getStart()).line + 1,
    requires: fn.requires.map(clause),
    ensures: inner ? [] : fn.ensures.map((e) => clause(e.body)),
    // What it starts with is about variables that only the code shows.
    returned: inner && { params: inner.params.map((p) => p.name).join(", "), ensures: inner.ensures.filter((e) => e.parameters.length).map((e) => clause(e.body)) },
    trusted: fn.trusted,
    example: call ? { call, result: JSON.stringify(run(call)) } : undefined,
    definition: fn.spec ? clause((fn.body[0] as ts.ReturnStatement).expression!) : undefined,
  };
};

export const groups = (): Group[] => {
  // Helpers that are not exported exist only to make a proof easier.
  const fns = [...loadProject([path.join(root, "std")]).fns.values()].filter((f) => ts.getCombinedModifierFlags(f.node.parent as ts.VariableDeclaration) & ts.ModifierFlags.Export);
  return Object.entries(TITLES).map(([id, title]) => ({ id, title, entries: fns.filter((f) => path.basename(f.file.fileName, ".ts") === id).map(entry) }));
};

const describe = (e: Entry): string => {
  const lines = [`### \`${e.signature}\``, "", e.about];
  if (e.example) lines.push("", "```ts", `${e.example.call}; // ${e.example.result}`, "```");
  if (e.requires.length) lines.push("", "Requires:", ...e.requires.map((r) => `- \`${r}\``));
  if (e.ensures.length) lines.push("", e.trusted ? "Tested, not proved, about the result `r`:" : e.signature.endsWith(": void") ? "Proved about the array afterwards:" : "Proved about the result `r`:", ...e.ensures.map((r) => `- \`${r}\``));
  if (e.returned?.ensures.length) lines.push("", `Proved about the result \`r\` of calling what it returns${e.returned.params && ` with \`${e.returned.params}\``}:`, ...e.returned.ensures.map((r) => `- \`${r}\``));
  if (e.definition) lines.push("", `Defined as \`${e.definition}\`.`);
  return lines.join("\n");
};

export const render = (): string => {
  const all = groups();
  const out = [
    "# tsproof/std",
    "",
    "Utilities whose contracts are proved for every allowed input, except `isEqual`, which is tested. This page is generated from the source by `npm run docs`.",
    "",
    "Every function also always terminates, never throws, and never overflows a safe integer, as long as its `Requires` conditions hold. Those conditions are not checked at run time.",
    "",
    "`forall(lo, hi, (i) => p)` means `p` holds for every `i` from `lo` up to but not including `hi`. `exists` means it holds for at least one, and `implies(p, q)` means `q` holds whenever `p` does.",
  ];
  for (const g of all) {
    out.push("", `## ${g.title}`, "", `\`import { … } from "tsproof/std/${g.id}"\``);
    for (const e of g.entries) if (!e.definition) out.push("", describe(e));
  }
  out.push("", "## For contracts only", "", "These define what totals and counts mean. Calling them in running code throws an error.");
  for (const e of all.flatMap((g) => g.entries)) if (e.definition) out.push("", describe(e));
  return `${out.join("\n")}\n`;
};

if (import.meta.main) fs.writeFileSync(path.join(root, "std/README.md"), render());
