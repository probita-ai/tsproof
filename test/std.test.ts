import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { after, test } from "node:test";
import * as std from "tsproof/std";
import { audit, verify } from "../dist/api.js";
import { render } from "../scripts/docs.ts";
import { check, fn } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const root = path.join(import.meta.dirname, "..");
const random = (lo: number, hi: number): number => lo + Math.floor(Math.random() * (hi - lo + 1));

test("shipped code agrees with plain JavaScript on random input", () => {
  for (let k = 0; k < 3000; k++) {
    const xs = Array.from({ length: random(1, 12) }, () => random(-6, 6));
    const up = [...xs].sort((a, b) => a - b);
    const t = random(-7, 7), size = random(1, 9), lo = random(-9, 0), hi = random(0, 9), i = random(-xs.length, xs.length - 1);
    const eq = (a: unknown, b: unknown, what: string): void => assert.deepEqual(a, b, `${what} ${JSON.stringify({ xs, t, size, lo, hi, i })}`);
    eq(std.sum(xs), xs.reduce((a, b) => a + b, 0), "sum");
    eq(std.min(xs), Math.min(...xs), "min");
    eq(std.max(xs), Math.max(...xs), "max");
    eq(std.indexOfMin(xs), xs.indexOf(Math.min(...xs)), "indexOfMin");
    eq(std.indexOfMax(xs), xs.indexOf(Math.max(...xs)), "indexOfMax");
    eq(std.indexOf(xs, t), xs.indexOf(t), "indexOf");
    eq(std.lastIndexOf(xs, t), xs.lastIndexOf(t), "lastIndexOf");
    eq(std.includes(xs, t), xs.includes(t), "includes");
    eq(std.count(xs, t), xs.filter((x) => x === t).length, "count");
    eq(std.first(xs), xs.at(0), "first");
    eq(std.last(xs), xs.at(-1), "last");
    eq(std.nth(xs, i), xs.at(i), "nth");
    eq(std.isUnique(xs), new Set(xs).size === xs.length, "isUnique");
    eq(std.equals(xs, up), xs.join() === up.join(), "equals");
    eq(std.startsWith(xs, xs.slice(0, size)), true, "startsWith");
    eq(std.startsWith(up, xs), up.join() === xs.join(), "startsWith");
    eq(std.isSorted(xs), xs.join() === up.join(), "isSorted");
    eq(std.sortedIndex(up, t), up.filter((x) => x < t).length, "sortedIndex");
    eq(std.sortedLastIndex(up, t), up.filter((x) => x <= t).length, "sortedLastIndex");
    eq(std.sortedIndexOf(up, t), up.indexOf(t), "sortedIndexOf");
    eq(std.take(xs, size), xs.slice(0, size), "take");
    eq(std.drop(xs, size), xs.slice(size), "drop");
    eq(std.concat(xs, up), [...xs, ...up], "concat");
    const ys = Array.from({ length: random(0, 5) }, () => random(-6, 6)), once = (a: number[]): number[] => [...new Set(a)];
    /** Runs a function that changes its array, and gives the array. */
    const changed = (f: (a: number[]) => unknown): number[] => { const a = [...xs]; f(a); return a; };
    eq(std.tail(xs), xs.slice(1), "tail");
    eq(std.initial(xs), xs.slice(0, -1), "initial");
    eq(std.takeRight(xs, size), xs.slice(-size), "takeRight");
    eq(std.dropRight(xs, size), xs.slice(0, -size), "dropRight");
    eq(std.compact(xs), xs.filter(Boolean), "compact");
    eq(std.without(xs, t), xs.filter((x) => x !== t), "without");
    eq(std.difference(xs, ys), xs.filter((x) => !ys.includes(x)), "difference");
    eq(std.intersection(xs, ys), once(xs).filter((x) => ys.includes(x)), "intersection");
    eq(std.union(xs, ys), once([...xs, ...ys]), "union");
    eq(std.xor(xs, ys), once([...xs.filter((x) => !ys.includes(x)), ...ys.filter((y) => !xs.includes(y))]), "xor");
    eq(std.range(lo, hi), Array.from({ length: hi - lo }, (_, k) => lo + k), "range");
    eq(std.rangeRight(lo, hi), Array.from({ length: hi - lo }, (_, k) => hi - 1 - k), "rangeRight");
    eq(std.at(xs, [xs.length - 1, 0]), [xs.at(-1), xs[0]], "at");
    eq(changed(std.reverse), [...xs].reverse(), "reverse");
    eq(changed((a) => std.replaceAll(a, ys)), ys, "replaceAll");
    eq(changed((a) => std.pull(a, t)), xs.filter((x) => x !== t), "pull");
    eq(changed((a) => std.pullAll(a, ys)), xs.filter((x) => !ys.includes(x)), "pullAll");
    const place = random(0, xs.length - 1);
    eq(changed((a) => assert.equal(std.removeAt(a, place), xs[place])), xs.filter((_, k) => k !== place), "removeAt");
    eq(std.sortedLastIndexOf(up, t), up.lastIndexOf(t), "sortedLastIndexOf");
    eq(std.sortedUnique(up), once(up), "sortedUnique");
    eq(std.unique(xs), [...new Set(xs)], "unique");
    const filled = [...xs], swapped = [...xs], from = random(0, xs.length - 1), to = random(0, xs.length - 1);
    std.fill(filled, t);
    eq(filled, xs.map(() => t), "fill");
    std.swap(swapped, from, to);
    eq(swapped, xs.map((x, k) => (k === from ? xs[to] : k === to ? xs[from] : x)), "swap");
    const s = Array.from({ length: random(0, 8) }, () => "ab="[random(0, 2)]).join(""), part = s.slice(random(0, 3), random(3, 5)) || ["", "a", "=b"][random(0, 2)]!;
    const [head, ...rest] = part ? s.split(part) : ["", s];
    const same = (a: string, b: string, what: string): void => assert.equal(a, b, `${what} ${JSON.stringify({ s, part, size })}`);
    same(std.before(s, part), head!, "before");
    same(std.after(s, part), rest.join(part), "after");
    same(std.removePrefix(s, part), s.startsWith(part) ? s.substring(part.length) : s, "removePrefix");
    same(std.removeSuffix(s, part), s.endsWith(part) ? s.substring(0, s.length - part.length) : s, "removeSuffix");
    same(std.repeat(s, size), s.repeat(size), "repeat");
    same(std.padStart(s, size, "="), s.padStart(size, "="), "padStart");
    same(std.padEnd(s, size, "="), s.padEnd(size, "="), "padEnd");
    const odd = (x: number): boolean => Math.abs(x) % 2 === 1, low = (x: number): boolean => x < t, abs = Math.abs, alike = (x: number, y: number): boolean => abs(x) === abs(y);
    eq(std.findLastIndex(xs, odd), xs.findLastIndex(odd), "findLastIndex");
    eq(std.findLast(xs, odd), xs.findLast(odd), "findLast");
    eq(std.countIf(xs, low), xs.filter(low).length, "countIf");
    eq(std.sumBy(xs, abs), xs.reduce((a, x) => a + abs(x), 0), "sumBy");
    const byAbs = [...xs].sort((a, b) => abs(a) - abs(b));
    eq(std.minBy(xs, abs), byAbs[0], "minBy");
    eq(std.maxBy(xs, abs), xs.find((x) => abs(x) === abs(byAbs.at(-1)!)), "maxBy");
    const until = (a: number[], f: (x: number) => boolean): number => { const k = a.findIndex((x) => !f(x)); return k < 0 ? a.length : k; };
    const back = [...xs].reverse();
    eq(std.takeWhile(xs, low), xs.slice(0, until(xs, low)), "takeWhile");
    eq(std.dropWhile(xs, low), xs.slice(until(xs, low)), "dropWhile");
    eq(std.takeRightWhile(xs, low), back.slice(0, until(back, low)).reverse(), "takeRightWhile");
    eq(std.dropRightWhile(xs, low), back.slice(until(back, low)).reverse(), "dropRightWhile");
    eq(std.reject(xs, low), xs.filter((x) => !low(x)), "reject");
    eq(changed((a) => std.remove(a, low)), xs.filter((x) => !low(x)), "remove");
    eq(std.times(size, (k) => k * 2), Array.from({ length: size }, (_, k) => k * 2), "times");
    eq(std.includesWith(xs, t, alike), xs.some((x) => alike(x, t)), "includesWith");
    const apart = xs.filter((x) => !ys.some((y) => alike(x, y))), kept = xs.filter((x, k) => xs.findIndex((y) => alike(x, y)) === k);
    eq(std.differenceBy(xs, ys, abs), apart, "differenceBy");
    eq(std.differenceWith(xs, ys, alike), apart, "differenceWith");
    eq(std.uniqueBy(xs, abs), kept, "uniqueBy");
    eq(std.uniqueWith(xs, alike), kept, "uniqueWith");
    eq(std.sortedIndexBy(byAbs, t, abs), byAbs.filter((x) => abs(x) < abs(t)).length, "sortedIndexBy");
    const rows = Array.from({ length: random(0, 4) }, () => Array.from({ length: random(0, 3) }, () => random(-6, 6)));
    eq(std.chunk(xs, size), Array.from({ length: Math.ceil(xs.length / size) }, (_, k) => xs.slice(k * size, (k + 1) * size)), "chunk");
    const pairs = xs.slice(0, ys.length).map((x, k) => [x, ys[k]]);
    eq(std.zip(xs, ys), pairs, "zip");
    eq(std.zipWith(xs, ys, (x, y) => Math.max(x, y)), pairs.map((p) => Math.max(...(p as number[]))), "zipWith");
    eq(std.unzip(std.zip(xs, ys), 2), [xs.slice(0, pairs.length), ys.slice(0, pairs.length)], "unzip");
    eq(std.column(std.zip(xs, ys), 1), ys.slice(0, pairs.length), "column");
    eq(std.flatten(rows), rows.flat(), "flatten");
    eq(std.flatMap(xs, (x) => [x, 0]), xs.flatMap((x) => [x, 0]), "flatMap");
    const firsts = (a: number[]): number[] => a.filter((x, k) => a.findIndex((y) => alike(x, y)) === k), only = (a: number[], b: number[]): number[] => a.filter((x) => !b.some((y) => alike(x, y)));
    for (const [name, by, other] of [["intersection", std.intersectionBy, std.intersectionWith], ["union", std.unionBy, std.unionWith], ["xor", std.xorBy, std.xorWith]] as const) {
      const want = firsts(name === "intersection" ? xs.filter((x) => ys.some((y) => alike(x, y))) : name === "union" ? [...xs, ...ys] : [...only(xs, ys), ...only(ys, xs)]);
      eq(by(xs, ys, abs), want, `${name}By`);
      eq(other(xs, ys, alike), want, `${name}With`);
    }
    eq(changed((a) => std.pullAllBy(a, ys, abs)), only(xs, ys), "pullAllBy");
    eq(changed((a) => std.pullAllWith(a, ys, alike)), only(xs, ys), "pullAllWith");
    eq(std.sortedLastIndexBy(byAbs, t, abs), byAbs.filter((x) => abs(x) <= abs(t)).length, "sortedLastIndexBy");
    eq(std.sortedUniqueBy(byAbs, abs), firsts(byAbs), "sortedUniqueBy");
    eq(std.partition(xs, low), { pass: xs.filter(low), fail: xs.filter((x) => !low(x)) }, "partition");
    const missing = Math.max(size - s.length, 0);
    same(std.pad(s, size, "="), "=".repeat(Math.floor(missing / 2)) + s + "=".repeat(Math.ceil(missing / 2)), "pad");
    same(std.trimStart(s, "a"), s.replace(/^a+/, ""), "trimStart");
    same(std.trimEnd(s, "a"), s.replace(/a+$/, ""), "trimEnd");
    same(std.truncate(s, size), s.substring(0, size), "truncate");
    eq(std.clamp(t, lo, hi), Math.max(lo, Math.min(t, hi)), "clamp");
    eq(std.inRange(t, lo, hi), t >= lo && t < hi, "inRange");
    eq(std.sign(t) + 0, Math.sign(t) + 0, "sign");
    eq(std.isEven(t), Math.abs(t) % 2 === 0, "isEven");
    eq(std.isOdd(t), Math.abs(t) % 2 === 1, "isOdd");
    eq(std.wrap(t, size) + 0, (((t % size) + size) % size) + 0, "wrap");
    eq(std.midpoint(size, size + hi), Math.floor((2 * size + hi) / 2), "midpoint");
  }
  assert.equal(std.sum([]), 0);
  assert.equal(std.midpoint(Number.MAX_SAFE_INTEGER - 2, Number.MAX_SAFE_INTEGER), Number.MAX_SAFE_INTEGER - 1);
  assert.throws(() => std.sumTo([1], 1), /proof-only/);
});

test("no contract in the library misses a changed result", async () => {
  const r = await verify([path.join(root, "std")]);
  assert.equal(r.ok, true);
  assert.deepEqual(r.functions.flatMap((f) => f.assumptions), []);
  assert.deepEqual(r.functions.filter((f) => f.status !== "verified" || !f.terminates).map((f) => f.name), ["isEqual"], "the only one that is tested and not proved");
  const loose = (await audit(r, 2000)).flatMap((f) => f.survivors.filter((s) => s.certain).map((s) => `${f.name}: ${s.source} ${s.from} to ${s.to}`));
  assert.deepEqual(loose, []);
});

test("verified code can rely on library contracts, and must meet them", async () => {
  const r = await check(`import { clamp, sortedIndexOf, sum, sumTo } from "tsproof/std";
import { max } from "tsproof/std/array";
export const good = (x: int): int => { total(); ensures((r) => r >= 0 && r <= 10); return clamp(x, 0, 10); };
export const top = (xs: int[]): int => { total(); requires(xs.length > 0); ensures((r) => r >= xs[0]!); return max(xs); };
export const viaSpec = (xs: int[]): int => { total(); requires(xs.length <= 10 && forall(0, xs.length, (i) => xs[i]! >= 0 && xs[i]! < 100)); ensures((r) => r === sumTo(xs, xs.length)); return sum(xs); };
export const unmet = (x: int, lo: int): int => { total(); return clamp(x, lo, 0); };
export const unsorted = (xs: int[]): int => { total(); return sortedIndexOf(xs, 1); };`);
  assert.deepEqual(r.errors, []);
  assert.deepEqual(r.functions.map((f) => f.name), ["good", "top", "viaSpec", "unmet", "unsorted"]);
  for (const n of ["good", "top", "viaSpec"]) assert.equal(fn(r, n).status, "verified", JSON.stringify(fn(r, n)));
  for (const n of ["unmet", "unsorted"]) assert.ok(fn(r, n).goals.some((g) => g.kind === "precondition" && g.status !== "proved"));
});

test("sorting, dictionaries and numbers agree with plain JavaScript", () => {
  for (let k = 0; k < 2000; k++) {
    const xs = Array.from({ length: random(1, 9) }, () => random(-6, 6)), ps = xs.map((x, id) => ({ x, id })), name = (p: { x: number }): string => `k${Math.abs(p.x)}`;
    const groups: Record<string, typeof ps> = {};
    for (const p of ps) (groups[name(p)] ??= []).push(p);
    const eq = (a: unknown, b: unknown, what: string): void => assert.deepEqual(a, b, `${what} ${JSON.stringify(xs)}`);
    eq(std.sort(xs), xs.toSorted((a, b) => a - b), "sort");
    eq(std.sortText(xs.map(String)), xs.map(String).toSorted(), "sortText");
    eq(std.sortBy(ps, (p) => p.x), ps.toSorted((a, b) => a.x - b.x), "sortBy");
    eq(std.sortByDescending(ps, (p) => p.x), ps.toSorted((a, b) => b.x - a.x), "sortByDescending");
    eq(std.shuffle(xs).sort(), [...xs].sort(), "shuffle");
    eq(std.sampleSize(ps, 4).every((p, i, all) => ps.includes(p) && all.indexOf(p) === i), true, "sampleSize");
    const o = Object.fromEntries(ps.map((p) => [`${p.id}`, p.x])), other = Object.fromEntries(ps.map((p) => [`${p.x}`, p.id])), names = ["0", "2", "x"], entries = Object.entries(o), big = (v: number): boolean => v > 0;
    eq({ ...std.groupBy(ps, name) }, groups, "groupBy");
    eq(std.countBy(ps, name), Object.fromEntries(Object.entries(groups).map(([n, g]) => [n, g.length])), "countBy");
    eq(std.keyBy(ps, name), Object.fromEntries(ps.map((p) => [name(p), p])), "keyBy");
    eq(std.pick(o, names), Object.fromEntries(entries.filter(([n]) => names.includes(n))), "pick");
    eq(std.omit(o, names), Object.fromEntries(entries.filter(([n]) => !names.includes(n))), "omit");
    eq(std.pickBy(o, big), Object.fromEntries(entries.filter(([, v]) => big(v))), "pickBy");
    eq(std.omitBy(o, big), Object.fromEntries(entries.filter(([, v]) => !big(v))), "omitBy");
    eq(std.mapValues(o, big), Object.fromEntries(entries.map(([n, v]) => [n, big(v)])), "mapValues");
    eq(std.assign(o, other), { ...o, ...other }, "assign");
    eq(std.defaults(o, other), { ...other, ...o }, "defaults");
    eq(std.invert(std.mapValues(o, String)), Object.fromEntries(entries.map(([n, v]) => [String(v), n])), "invert");
    eq(std.zipObject(xs.map(String), ps), Object.fromEntries(ps.map((p) => [String(p.x), p])), "zipObject");
    const found = std.findKey(o, big);
    eq(found === undefined ? entries.some(([, v]) => big(v)) : !big(o[found]!), false, "findKey");
    eq([std.keys(o), std.values(o), std.isEmpty(o), std.isEmpty({}), std.has(o, "toString"), std.get(o, "toString", 7)], [Object.keys(o), Object.values(o), false, true, false, 7], "keys");
    for (const x of [1, NaN, Infinity, "", "a", true, null, undefined, {}, [], () => 1]) {
      eq([std.isString(x), std.isNumber(x), std.isBoolean(x), std.isNullish(x), std.isObject(x), std.stringOr(x, "z"), std.finiteOr(x, 7)],
        [typeof x === "string", typeof x === "number", x === true, x == null, x !== null && typeof x === "object", typeof x === "string" ? x : "z", x === 1 ? 1 : 7], "unknown");
    }
    const fractions = xs.map((x) => x / 7);
    eq(std.mean(fractions), fractions.reduce((a, b) => a + b, 0) / xs.length, "mean");
    eq(std.meanBy(ps, (p) => p.x / 7), std.mean(fractions), "meanBy");
    eq([std.roundTo(fractions[0]!, 100), std.floorTo(fractions[0]!, 100), std.ceilTo(fractions[0]!, 100)], [Math.round, Math.floor, Math.ceil].map((f) => f(fractions[0]! * 100) / 100), "roundTo");
  }
});

test("every group can be imported on its own, with its contracts", async () => {
  const groups = Object.keys(JSON.parse(fs.readFileSync(path.join(root, "package.json"), "utf8")).exports).flatMap((k) => /^\.\/std\/(\w+)$/.exec(k)?.[1] ?? []);
  assert.deepEqual(groups.sort(), fs.readdirSync(path.join(root, "std")).filter((f) => f.endsWith(".ts") && f !== "index.ts").map((f) => path.basename(f, ".ts")).sort());
  const calls: Record<string, string> = { nested: "chunk([n], 1).length", callback: "countIf([n], (x) => x > 0)", array: "count([n], 0)", int: "clamp(n, 0, 5)", sorted: "sortedIndex([1], n)", string: 'truncate("contract", 5).length', number: "mean([0.5]) > 9 ? 1 : 0", unknown: 'stringOr(null, "abc").length', object: 'has<int>({}, "a") ? 1 : 0', returned: "constant(3)()" };
  for (const g of groups) {
    const r = await check(`import { ${/^\w+/.exec(calls[g]!)![0]} } from "tsproof/std/${g}";
export const f = (n: int): int => { total(); ensures((r) => r >= 0 && r <= 5); return ${calls[g]}; };`);
    assert.equal(fn(r, "f").status, "verified", `${g} ${JSON.stringify(r)}`);
  }
});

test("the library docs match the source", () => {
  assert.equal(fs.readFileSync(path.join(root, "std/README.md"), "utf8"), render(), "run npm run docs");
});

test("random picks reach every value and stay in range", () => {
  const seen = new Set(Array.from({ length: 500 }, () => std.random(-1, 2)));
  assert.deepEqual([...seen].sort((a, b) => a - b), [-1, 0, 1, 2]);
  assert.deepEqual([...new Set(Array.from({ length: 300 }, () => std.sample(["a", "b"])))].sort(), ["a", "b"]);
});

test("conversions of unknown values agree with plain JavaScript", () => {
  const values: unknown[] = [0, -0, 1, -1, 1.5, -3.7, 0.5, -0.5, 2 ** 31, 2 ** 32, 2 ** 53 - 1, 2 ** 53, -(2 ** 53), 1e300, 1.7976931348623157e308, NaN, Infinity, -Infinity, "", " ", " 12.5 ", "-7", "0x1f", "0b11", "1e999", "-1e999", "12px", "-0", "9007199254740993", "\n3", true, false, null, undefined, {}, [], [5], ["a", 1], { length: 2 }, { length: -1 }, { length: 1.5 }, { length: "2" }, { valueOf: () => 3 }, new Date(0), new Uint8Array(3), () => 1, Symbol("a"), 5n, new String("ab")];
  const max = Number.MAX_VALUE, safe = Number.MAX_SAFE_INTEGER, clamp = (n: number, lo: number, hi: number): number => Math.min(Math.max(n, lo), hi);
  for (const x of values) {
    const what = typeof x === "symbol" ? "symbol" : `${typeof x} ${String(x)}`, number = ["object", "function", "symbol", "bigint"].includes(typeof x) && x !== null ? NaN : Number(x), finite = Number.isNaN(number) ? 0 : clamp(number, -max, max);
    assert.ok(Object.is(std.toNumber(x), number), `toNumber ${what}`);
    assert.ok(Object.is(std.toFinite(x), finite), `toFinite ${what}`);
    assert.ok(Object.is(std.toInteger(x), Math.trunc(finite)), `toInteger ${what}`);
    assert.equal(std.toSafeInteger(x), clamp(Math.trunc(finite), -safe, safe) + 0, `toSafeInteger ${what}`);
    assert.equal(std.toLength(x), clamp(Math.trunc(finite), 0, 2 ** 32 - 1) + 0, `toLength ${what}`);
    assert.equal(std.isLength(x), Number.isSafeInteger(x) && (x as number) >= 0, `isLength ${what}`);
    const like = x !== null && x !== undefined && typeof x !== "function" && Number.isSafeInteger((x as { length?: unknown }).length) && (x as { length: number }).length >= 0;
    assert.equal(std.isArrayLike(x), like, `isArrayLike ${what}`);
    assert.equal(std.isArrayLikeObject(x), like && typeof x === "object", `isArrayLikeObject ${what}`);
    const list = std.castArray(x);
    assert.ok(Array.isArray(x) ? list === x : list.length === 1 && Object.is(list[0], x), `castArray ${what}`);
  }
});

test("deburr, escapeRegExp, unescape and startCase agree with plain JavaScript", () => {
  const two: Record<string, string> = { Æ: "Ae", æ: "ae", Þ: "Th", þ: "th", ß: "ss", Ĳ: "IJ", ĳ: "ij", ŉ: "'n", Œ: "Oe", œ: "oe" };
  const one: Record<string, string> = { Ø: "O", ø: "o", Ð: "D", ð: "d", Đ: "D", đ: "d", Ħ: "H", ħ: "h", ı: "i", ĸ: "k", Ŀ: "L", ŀ: "l", Ł: "L", ł: "l", Ŋ: "N", ŋ: "n", Ŧ: "T", ŧ: "t", ſ: "s" };
  // Every character there is up to U+FFFF, against Unicode's own decomposition where the letter is a Latin one.
  for (let i = 0; i < 0x10000; i++) {
    const c = String.fromCharCode(i), latin = i >= 0xc0 && i <= 0x17f && c !== "×" && c !== "÷";
    const accent = (i >= 0x300 && i <= 0x36f) || (i >= 0x20d0 && i <= 0x20ff) || (i >= 0xfe20 && i <= 0xfe2f);
    assert.equal(std.deburr(c), accent ? "" : latin ? two[c] ?? one[c] ?? c.normalize("NFD")[0] : c, `deburr U+${i.toString(16)}`);
  }
  assert.equal(std.deburr("Crème brûlée, Straße, Ångström, e\u0301"), "Creme brulee, Strasse, Angstrom, e");
  const parts = ["a", "B", "7", " ", "-", "&", "<", "&amp;", "&lt;", "&gt;", "&quot;", "&#39;", "&nbsp;", "amp;", "lt;", "\\", "^", "$", ".", "*", "+", "?", "(", ")", "[", "]", "{", "}", "|", "/", "é", "\n", "😀"];
  const plain: Record<string, string> = { "&amp;": "&", "&lt;": "<", "&gt;": ">", "&quot;": '"', "&#39;": "'" };
  for (let n = 0; n < 3000; n++) {
    const s = Array.from({ length: Math.floor(Math.random() * 8) }, () => parts[Math.floor(Math.random() * parts.length)]!).join("");
    assert.equal(std.escapeRegExp(s), s.replace(/[\\^$.*+?()[\]{}|]/g, "\\$&"), s);
    assert.ok(new RegExp(`^${std.escapeRegExp(s)}$`).test(s) && new RegExp(`^${std.escapeRegExp(s)}$`, "u").test(s), s);
    assert.equal(std.unescape(s), s.replace(/&(?:amp|lt|gt|quot|#39);/g, (x) => plain[x]!), s);
    assert.equal(std.unescape(std.escape(s)), s);
    assert.equal(std.startCase(s).toLowerCase(), std.joinWords(s, " "), s);
  }
  for (const [text, want] of [["", ""], ["--", ""], ["backgroundColor-v2", "Background Color V2"], ["--FOO-BAR--", "FOO BAR"], ["fooBar", "Foo Bar"], ["HTMLPage", "HTML Page"], ["a", "A"], ["1st place", "1st Place"]]) assert.equal(std.startCase(text!), want);
});

test("checks of unknown values agree with plain JavaScript", () => {
  const hole: unknown[] = [];
  hole[1] = "a";
  for (const x of [1, -0, 1.5, 2 ** 53, NaN, Infinity, "5", null, undefined, {}, [], ["a"], ["a", 1], [1, NaN], hole, { length: 0 }, () => 1]) {
    assert.deepEqual([std.intOr(x, 7), std.isStrings(x), std.isNumbers(x)], [Number.isSafeInteger(x) ? x : 7, Array.isArray(x) && Array.from(x).every((y) => typeof y === "string"), Array.isArray(x) && Array.from(x).every((y) => typeof y === "number")]);
  }
});

test("text helpers agree with plain JavaScript", () => {
  const parts = ["a", "b", "Z", "Q", "7", "0", " ", "-", "_", "<", "&", '"', "'", ">", "\u00e9", "\u0661"], entities: Record<string, string> = { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" };
  for (let k = 0; k < 20000; k++) {
    const some = k % 3 ? parts : parts.slice(4, 6), s = Array.from({ length: random(0, k % 5 ? 7 : 17) }, () => some[random(0, some.length - 1)]).join("");
    const words = (s.match(/[A-Z]+(?![a-z])[0-9]*|[A-Z]?[a-z0-9]+|[0-9]+/g) ?? []).map((w) => w.toLowerCase()), same = (a: unknown, b: unknown, what: string): void => assert.equal(a, b, `${what} ${JSON.stringify(s)}`);
    same(std.isDigits(s), /^[0-9]+$/.test(s), "isDigits");
    same(std.parseIntOr(s, -1), /^[0-9]{1,15}$/.test(s) ? Number(s) : -1, "parseIntOr");
    same(std.escape(s), s.replace(/[&<>"']/g, (c) => entities[c]!), "escape");
    same(std.joinWords(s, " ").replaceAll(" ", ""), s.replace(/[^A-Za-z0-9]/g, "").toLowerCase(), "joinWords letters");
    same(std.kebabCase(s), std.joinWords(s, "-"), "kebabCase");
    same(std.camelCase(s).toLowerCase(), words.join(""), "camelCase letters");
  }
  const cases: [string, string, string][] = [["backgroundColor", "background-color", "backgroundColor"], ["Hello big-World", "hello-big-world", "helloBigWorld"], ["HTMLPage", "html-page", "htmlPage"], ["__a1B2__", "a1-b2", "a1B2"], ["", "", ""], ["--", "", ""], ["ABC", "abc", "abc"], ["aB", "a-b", "aB"]];
  for (const [text, kebab, camel] of cases) assert.deepEqual([std.kebabCase(text), std.snakeCase(text), std.camelCase(text)], [kebab, kebab.replaceAll("-", "_"), camel], text);
});

test("functions that return functions behave as they say", () => {
  for (let k = 0; k < 500; k++) {
    const xs = Array.from({ length: random(0, 9) }, () => random(-6, 6)), big = (x: number): boolean => x > 0, even = (x: number): boolean => x % 2 === 0, minus = (a: number, b: number): number => a - b, a = random(-9, 9), b = random(-9, 9), n = random(-1, 5);
    const eq = (x: unknown, y: unknown, what: string): void => assert.deepEqual(x, y, `${what} ${JSON.stringify({ xs, a, b, n })}`);
    eq(xs.filter(std.negate(big)), xs.filter((x) => !big(x)), "negate");
    eq(xs.filter(std.both(big, even)), xs.filter((x) => big(x) && even(x)), "both");
    eq(xs.filter(std.either(big, even)), xs.filter((x) => big(x) || even(x)), "either");
    eq(xs.map(std.branch(big, String, (x) => `-${x}`)), xs.map((x) => (big(x) ? String(x) : `-${x}`)), "branch");
    eq([std.flow(String, (s) => s.length)(a), std.flowRight((s: string) => s.length, String)(a)], [String(a).length, String(a).length], "flow");
    eq([std.flip(minus)(a, b), std.partial(minus, a)(b), std.partialRight(minus, a)(b), std.curry(minus)(a)(b), std.curryRight(minus)(a)(b)], [b - a, a - b, b - a, a - b, b - a], "arguments");
    eq(std.overArgs(minus, Math.abs)(a, b), Math.abs(a) - Math.abs(b), "overArgs");
    eq(["10", "10", "10"].map(std.unary(parseInt)), [10, 10, 10], "unary");
    eq(std.reduceRight(xs, (total, x) => x - total, a), xs.reduceRight((total, x) => x - total, a), "reduceRight");
    const seen: unknown[] = [], note = <T>(x: T): T => { seen.push(x); return x; };
    const one = std.once(() => note({})), first = one();
    eq([one() === first, seen.length], [true, 1], "once");
    seen.length = 0;
    const text = std.memoize(note<string>), whole = std.memoizeInt(note<number>);
    eq([...xs.map((x) => text(String(x))), ...xs.map(whole)], [...xs.map(String), ...xs], "memoize");
    eq(seen.length, 2 * new Set(xs).size, "memoize calls");
    const late = std.afterCalls(n, (x: number) => x), early = std.beforeCalls(n, (x: number) => x);
    eq(xs.map(late), xs.map((x, i) => (i + 1 >= n ? x : undefined)), "afterCalls");
    eq(xs.map(early), xs.map((x, i) => (i + 1 < n ? x : n > 1 ? xs[n - 2] : undefined)), "beforeCalls");
    const next = std.counter(a);
    eq([next(), next(), next()], [a, a + 1, a + 2], "counter");
  }
  const edge = std.counter(Number.MAX_SAFE_INTEGER - 1);
  assert.deepEqual([edge(), edge(), edge()], [Number.MAX_SAFE_INTEGER - 1, Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER - 1]);
});
