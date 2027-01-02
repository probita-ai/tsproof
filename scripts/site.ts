// Writes the docs site to site/. Everything about the library comes from its source.
import fs from "node:fs";
import path from "node:path";
import { type Entry, groups } from "./docs.ts";

const root = path.join(import.meta.dirname, "..");
const { version } = JSON.parse(fs.readFileSync(path.join(root, "package.json"), "utf8")) as { version: string };
const REPO = "https://github.com/probita-ai/tsproof";
const esc = (s: string): string => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
const code = (s: string): string => `<code>${esc(s)}</code>`;
const prose = (s: string): string => esc(s).replace(/`([^`]+)`/g, "<code>$1</code>");
const list = (title: string, items: string[]): string => (items.length ? `<h4>${title}</h4><ul>${items.map((i) => `<li>${code(i)}</li>`).join("")}</ul>` : "");

const item = (group: string) => (e: Entry): string => `
<article id="${e.name}" data-find="${esc(`${e.name} ${e.about}`.toLowerCase())}">
<h3><a href="#${e.name}">${code(e.signature)}</a></h3>
<p>${prose(e.about)} <a class="src" href="${REPO}/blob/main/std/${group}.ts#L${e.line}">Source</a></p>
${e.example ? `<pre>${esc(e.example.call)}; <i>// ${esc(e.example.result)}</i></pre>` : ""}
${list("Requires", e.requires)}${list(e.trusted ? "Tested, not proved, about the result <code>r</code>" : e.signature.endsWith(": void") ? "Proved about the array afterwards" : "Proved about the result <code>r</code>", e.ensures)}${e.definition ? `<p>Defined as ${code(e.definition)}. For contracts only: calling it in running code throws an error.</p>` : ""}
</article>`;

const CONTRACTS: [string, string][] = [
  ["requires(p)", "Callers must prove `p`. The body may rely on it."],
  ["ensures((r: T) => p)", "`p` holds for the returned value `r`. `T` is the return type of the function."],
  ["throws(p)", "The function throws exactly when `p` holds of its arguments."],
  ["total()", "The function always terminates."],
  ["invariant(p)", "In a loop, holds every time the condition is evaluated. In a constructor, holds for every object of the class, before and after each method."],
  ["decreases(n)", "An integer that falls on each pass or recursive call and never goes below 0."],
  ["modifies(x)", "The function may change this array, object, `Map` or `Set`."],
  ["old(x)", "The value of `x` when the function was called."],
  ["fresh()", "The returned array or object is new, so callers may change it."],
  ["assert(p)", "Prove `p` here, then use it."],
  ["spec()", "A proof-only function that contracts can call."],
  ["forall(lo, hi, (i) => p)", "`p` holds for every `i` from `lo` up to but not including `hi`."],
  ["exists(lo, hi, (i) => p)", "`p` holds for at least one such `i`."],
  ["forall(map, (key) => p)", "The same for every key of a `Map` or item of a `Set`. `exists` works this way too."],
  ["equal(a, b)", "`a` and `b` have the same contents, however deep. In code, use `isEqual(a, b)` from `tsproof/std`."],
  ["sameItems(a, b)", "Two arrays hold the same items, each as often, in any order."],
  ["calls(f)", "How often `f`, a function given as a parameter, has been called."],
  ["implies(p, q)", "`q` holds whenever `p` does."],
  ["index()", "Position of the current item in a `for...of` loop."],
  ["assume(p), trusted()", "Accept a fact, or a whole function, without proof. Always listed in the report."],
];

/** docs/roadmap.md as HTML. It holds only headings, a paragraph and one-line items, so nothing more is handled. */
const roadmap = (): string => {
  const inline = (t: string): string => prose(t).replace(/\[([^\]]+)\]\((https:[^)\s]+)\)/g, '<a href="$2">$1</a>');
  return fs.readFileSync(path.join(root, "docs/roadmap.md"), "utf8").trim().split("\n\n").slice(1).map((block) => {
    if (block.startsWith("## ")) return `<h3>${inline(block.slice(3))}</h3>`;
    if (block.startsWith("- ")) return `<ul>${block.split("\n").map((l) => `<li>${inline(l.slice(2))}</li>`).join("")}</ul>`;
    return `<p>${inline(block)}</p>`;
  }).join("\n");
};

export const page = (): string => {
  const all = groups();
  const count = all.flatMap((g) => g.entries).filter((e) => !e.definition).length;
  return `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>tsproof documentation</title>
<meta name="description" content="Prove your TypeScript functions correct. Contracts, commands and a library of proved utilities.">
<style>
:root{color-scheme:light dark;--bg:light-dark(#fff,#000);--ink:light-dark(#000,#fff);--soft:light-dark(#555,#aaa);--line:light-dark(#ddd,#333);--field:#b8f5d0;--code:light-dark(#f3f3f3,#161616)}
*{box-sizing:border-box;min-width:0}
html{scroll-padding-top:20px}
body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.55 Inter,system-ui,sans-serif;overflow-x:clip}
a{color:inherit;text-underline-offset:3px}
a:focus-visible,input:focus-visible{outline:3px solid light-dark(#000,#b8f5d0);outline-offset:2px}
header{background:var(--field);color:#000;padding:clamp(32px,6vw,80px) max(5vw,16px);display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:32px 5vw;align-items:center}
h1,h2{font-family:"Space Grotesk",Inter,system-ui,sans-serif;line-height:1.05;margin:0}
h1{font-size:clamp(34px,5vw,52px)}
h2{font-size:32px;margin:64px 0 16px}
header p{font-size:18px;max-width:46ch}
header a{display:inline-block;padding:10px 0;margin-right:20px;font-weight:600}
code,pre{font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;font-size:14px}
code{overflow-wrap:anywhere}
pre{overflow-x:auto;background:var(--code);padding:14px 16px;margin:12px 0;line-height:1.6}
pre i{font-style:normal;color:var(--soft)}
header pre{background:#000;color:#fff;margin:0;padding:20px}
header pre b{color:#b8f5d0;font-weight:400}
.wrap{display:grid;grid-template-columns:240px minmax(0,1fr);gap:0 5vw;padding:0 max(5vw,16px);max-width:1400px}
nav{position:sticky;top:0;align-self:start;height:100vh;overflow-y:auto;padding:24px 4px}
nav input{width:100%;height:44px;font:inherit;padding:0 12px;border:1px solid var(--ink);border-radius:0;background:var(--bg);color:var(--ink)}
nav b{display:block;margin:20px 0 4px}
nav a{display:block;padding:4px 0;text-decoration:none;overflow-wrap:anywhere}
nav a:hover{text-decoration:underline}
main{padding-bottom:80px;max-width:820px}
main>section:first-child h2{margin-top:40px}
article{border-top:1px solid var(--line);padding:20px 0}
h3{margin:0;font-size:16px}
h3 a{text-decoration:none}
h3 code{font-size:16px}
#library h3{margin:24px 0 8px;font-size:18px}
#roadmap h3{margin:24px 0 8px;font-size:18px}
#roadmap ul{margin:0;padding-left:20px}
#roadmap li{margin:6px 0}
h4{margin:14px 0 4px;font-size:15px}
article ul{margin:0;padding-left:20px}
.src{color:var(--soft);font-size:14px}
article:target{box-shadow:-12px 0 0 var(--bg),-16px 0 0 var(--field)}
dl{display:grid;grid-template-columns:minmax(0,2fr) minmax(0,3fr);gap:10px 24px}
dd{margin:0}
[hidden]{display:none!important}
@media(max-width:760px){header,.wrap{grid-template-columns:minmax(0,1fr)}nav{position:static;height:auto;padding-bottom:0}nav div{columns:2;max-height:45vh;overflow-y:auto}nav b{break-after:avoid}dl{grid-template-columns:minmax(0,1fr);gap:2px}dd{margin-bottom:12px}}
</style>
</head>
<body>
<header>
<div>
<h1>Prove your TypeScript functions correct</h1>
<p>Say what a function needs and what it promises. tsproof proves the promise for every allowed input, or shows you an input that breaks it.</p>
<p><a href="${REPO}">GitHub</a><a href="https://www.npmjs.com/package/tsproof">npm</a><a href="${REPO}/blob/main/docs/agents.md">Guide for AI agents</a></p>
</div>
<pre>export const max = (a: int, b: int): int =&gt; {
  total();
  ensures((r: int) =&gt; r &gt;= a &amp;&amp; r &gt;= b);
  ensures((r: int) =&gt; r === a || r === b);
  return a &lt; b ? a : b;
};

<b>✗ ensures: r &gt;= a &amp;&amp; r &gt;= b
  counterexample: a = -1, b = 0, result = -1</b></pre>
</header>
<div class="wrap">
<nav aria-label="Contents">
<input id="find" type="search" placeholder="Search functions" aria-label="Search functions" autocomplete="off">
<p id="none" role="status" hidden>No function matches.</p>
<div>
<b>Guide</b><a href="#start">Get started</a><a href="#contracts">Contracts</a><a href="#library">Use the library</a><a href="#roadmap">Roadmap</a>
${all.map((g) => `<section><b>${g.title}</b>${g.entries.map((e) => `<a href="#${e.name}" data-for="${e.name}">${e.name}</a>`).join("")}</section>`).join("\n")}
</div>
</nav>
<main>
<section id="start">
<h2>Get started</h2>
<p>Version ${esc(version)}. Needs Node 22.18 or later.</p>
<pre>npm install --save-dev tsproof
npx tsproof check src</pre>
<p>The code tsproof accepts is a subset of TypeScript, and anything outside it is reported as an error. The <a href="${REPO}#readme">README</a> lists what is supported and what a passing proof relies on.</p>
</section>
<section id="contracts">
<h2>Contracts</h2>
<p>Contracts are ordinary function calls at the top of a function. Import them from <code>tsproof</code>.</p>
<dl>${CONTRACTS.map(([c, t]) => `<dt>${code(c)}</dt><dd>${prose(t)}</dd>`).join("\n")}</dl>
</section>
<section id="library">
<h2>Use the library</h2>
<p><code>tsproof/std</code> has ${count} functions for integers, numbers, arrays, strings, objects used as dictionaries and values of unknown type. Each one is proved to do what its contract says (<code>isEqual</code> is tested instead), to always finish, and never to overflow a safe integer, as long as its “Requires” conditions hold. Those conditions are not checked at run time.</p>
<p>Use it for working with arrays, sorting and searching, grouping and counting, rounding, and changing text or dictionaries. You don’t need to write contracts to use it. If you do, the checker can rely on everything these functions promise.</p>
<h3>Install</h3>
<pre>npm install tsproof</pre>
<h3>Import</h3>
<pre><i>// Load everything.</i>
import * as std from "tsproof/std";
std.sum([3, 4, 5]); <i>// 12</i>

<i>// Load only the functions you name.</i>
import { clamp, groupBy } from "tsproof/std";
clamp(15, 0, 10); <i>// 10</i>

<i>// Load one group.</i>
import * as array from "tsproof/std/array";
import { mapValues } from "tsproof/std/object";
import { meanBy } from "tsproof/std/number";

<i>// In a CommonJS file.</i>
const { chunk } = require("tsproof/std");</pre>
<p>The groups are ${all.map((g) => `<a href="#group-${g.id}"><code>${g.id}</code></a>`).join(", ")}. The library runs in Node and in browsers, and loads no other package. Bundlers can leave out the functions you don’t use.</p>
<h3>Try it here</h3>
<p>Open your browser’s console and call, for example, <code>std.sum([3, 4, 5])</code>.</p>
</section>
${all.map((g) => `<section class="group"><h2 id="group-${g.id}">${g.title}</h2><p><code>import { … } from "tsproof/std/${g.id}"</code></p>${g.entries.map(item(g.id)).join("")}</section>`).join("\n")}
<section id="roadmap">
<h2>Roadmap</h2>
${roadmap()}
</section>
</main>
</div>
<script>
{
  const find = document.getElementById("find"), none = document.getElementById("none");
  const items = [...document.querySelectorAll("article")];
  const filter = () => {
    const words = find.value.toLowerCase().split(/\\s+/).filter(Boolean);
    let shown = 0;
    for (const a of items) {
      a.hidden = !words.every((w) => a.dataset.find.includes(w));
      document.querySelector('[data-for="' + a.id + '"]').hidden = a.hidden;
      if (!a.hidden) shown++;
    }
    for (const s of document.querySelectorAll(".group, nav section")) s.hidden = !s.querySelector("article:not([hidden]), a:not([hidden])[data-for]");
    for (const id of ["start", "contracts", "library", "roadmap"]) document.getElementById(id).hidden = words.length > 0;
    none.hidden = shown > 0;
  };
  find.addEventListener("input", filter);
  // A link to something the search has hidden clears the search first.
  document.querySelector("nav").addEventListener("click", (e) => {
    const target = e.target.closest("a") && document.querySelector(e.target.closest("a").getAttribute("href"));
    if (target && target.hidden) { find.value = ""; filter(); }
  });
  addEventListener("keydown", (e) => { if (e.key === "/" && document.activeElement !== find) { e.preventDefault(); find.focus(); } });
}
</script>
<script type="module">
import * as std from "./std/index.js";
window.std = std;
</script>
</body>
</html>
`;
};

if (import.meta.main) {
  const out = path.join(root, "site");
  fs.rmSync(out, { recursive: true, force: true });
  fs.mkdirSync(path.join(out, "std"), { recursive: true });
  fs.writeFileSync(path.join(out, "index.html"), page());
  fs.writeFileSync(path.join(out, ".nojekyll"), "");
  for (const f of ["index", "int", "number", "object", "unknown", "array", "sorted", "string", "callback", "returned", "nested"]) fs.copyFileSync(path.join(root, `dist/std/${f}.js`), path.join(out, `std/${f}.js`));
}
