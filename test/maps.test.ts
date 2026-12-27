// Map and Set. Many of these try to prove something false about sizes, aliases or missing keys.
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { after, test } from "node:test";
import { verify } from "../dist/api.js";
import { emit } from "../dist/build.js";
import { writeTests } from "../dist/tests.js";
import { check, fn, mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("reading and changing", async () => assert.deepEqual(await mismatches(`
export const ok_get = (m: ReadonlyMap<string, int>, k: string): int => { total(); ensures((r) => implies(m.has(k), r === m.get(k)) && implies(!m.has(k), r === 0)); return m.get(k) ?? 0; };
export const bad_type_missing = (m: ReadonlyMap<string, int>, k: string): int => { total(); return m.get(k)!; };
export const ok_checked = (m: ReadonlyMap<string, int>, k: string): int => { total(); requires(m.has(k)); return m.get(k)!; };
export const ok_missing = (m: ReadonlyMap<int, string>): boolean => { total(); ensures((r) => implies(!m.has(1), r)); return m.get(1) === undefined; };
export const ok_put = (m: Map<string, int>, k: string, v: int): void => { total(); modifies(m); ensures(() => m.get(k) === v && m.size === old(m).size + (old(m).has(k) ? 0 : 1)); ensures(() => forall(old(m), (x) => x === k || m.get(x) === old(m).get(x))); ensures(() => forall(m, (x) => x === k || old(m).has(x))); m.set(k, v); };
export const bad_ensures_others = (m: Map<string, int>, k: string, v: int): void => { total(); modifies(m); ensures(() => forall(m, (x) => old(m).has(x))); m.set(k, v); };
export const bad_ensures_grows = (m: Map<string, int>, k: string): void => { total(); modifies(m); ensures(() => m.size === old(m).size + 1); m.set(k, 1); };
export const ok_remove = (s: Set<int>, x: int): boolean => { total(); modifies(s); ensures((r) => !s.has(x) && r === old(s).has(x) && forall(s, (y) => old(s).has(y) && y !== x) && forall(old(s), (y) => y === x || s.has(y))); ensures((r) => s.size === (r ? old(s).size - 1 : old(s).size)); return s.delete(x); };
export const bad_ensures_shrinks = (s: Set<int>, x: int): void => { total(); modifies(s); ensures(() => s.size < old(s).size); s.delete(x); };
export const ok_clear = (s: Set<int>): void => { total(); modifies(s); ensures(() => s.size === 0 && forall(s, () => false)); s.clear(); };
export const ok_literal = (): int => { total(); ensures((r) => r === 2); const s = new Set<string>(); s.add("a"); s.add("b"); s.add("a"); return s.size; };
export const bad_ensures_literal = (): int => { total(); ensures((r) => r === 3); const s = new Set<string>(); s.add("a"); s.add("b"); s.add("a"); return s.size; };
export const ok_entries = (): int => { total(); ensures((r) => r === 5); const m = new Map<string, int>([["a", 1], ["b", 2], ["a", 3]]); return m.get("a")! + m.size; };
export const ok_empty = (s: ReadonlySet<int>, x: int): boolean => { total(); ensures((r) => implies(r, !s.has(x)) && implies(!r, exists(s, () => true))); return s.size === 0; };
export const ok_bool = (): boolean => { total(); ensures((r) => r); const s = new Set<boolean>(); s.add(true); return s.has(true) && !s.has(false); };
export const ok_last = (s: Set<int>, x: int, y: int): void => { total(); modifies(s); requires(s.has(x) && s.has(y) && x !== y); ensures(() => s.size > 0); s.delete(x); };
export const ok_tagged = (m: ReadonlyMap<"a" | "b", int>, k: "a" | "b"): boolean => { total(); return m.has(k); };
export const ok_safe = (m: ReadonlyMap<string, int>, k: string): boolean => { total(); ensures((r) => r); const v = m.get(k); return v === undefined || v <= 9007199254740991; };
export const bad_ensures_false = (m: ReadonlyMap<string, int>, s: ReadonlySet<int>): void => { total(); requires(m.size > 1 && s.size > 1); ensures(() => 1 > 2); };
export const bad_ensures_falseAfter = (s: Set<int>): void => { total(); modifies(s); requires(s.size > 3); ensures(() => 1 > 2); s.delete(1); s.add(2); s.delete(3); };
`), []));

test("aliases", async () => assert.deepEqual(await mismatches(`
const put = (m: Map<string, int>, k: string, v: int): void => { total(); modifies(m); ensures(() => m.get(k) === v); m.set(k, v); };
const both = (a: Map<string, int>, b: ReadonlyMap<string, int>): void => { total(); modifies(a); ensures(() => a.get("x") === 1 && b.get("x") === old(b).get("x")); a.set("x", 1); };
const same = (m: Map<string, int>): Map<string, int> => { total(); ensures((r) => r.size === m.size); return m; };
const copy = (m: ReadonlyMap<string, int>): Map<string, int> => { total(); fresh(); ensures((r) => r.size === m.size && forall(m, (k) => r.get(k) === m.get(k)) && forall(r, (k) => m.has(k))); return new Map(m); };
export const ok_alias = (): int => { total(); ensures((r) => r === 1); const a = new Set<int>(); const b = a; b.add(1); return a.size; };
export const bad_ensures_alias = (): int => { total(); ensures((r) => r === 0); const a = new Set<int>(); const b = a; b.add(1); return a.size; };
export const ok_copyApart = (): int => { total(); ensures((r) => r === 0); const a = new Set<int>(); const b = new Set(a); b.add(1); return a.size; };
export const bad_ensures_inObject = (): int => { total(); ensures((r) => r === 0); const a = new Set<int>(); const o = { a }; a.add(1); return o.a.size; };
export const no_param = (m: Map<string, int>): void => { total(); m.set("a", 1); };
export const no_paramAlias = (m: Map<string, int>): void => { total(); const x = m; x.set("a", 1); };
export const ok_call = (): int => { total(); ensures((r) => r === 7); const m = new Map<string, int>(); put(m, "a", 7); return m.get("a")!; };
export const bad_ensures_forgotten = (): int => { total(); ensures((r) => r === 1); const m = new Map<string, int>([["b", 1]]); put(m, "a", 7); return m.get("b") ?? 0; };
export const bad_alias_twice = (): void => { total(); const m = new Map<string, int>(); both(m, m); };
export const no_kept = (m: Map<string, int>): void => { total(); modifies(m); const n = same(m); };
export const ok_fresh = (m: ReadonlyMap<string, int>): boolean => { total(); ensures((r) => r === m.has("a")); const c = copy(m); c.set("b", 1); return c.has("a"); };
export const no_freshParam = (m: Map<string, int>): Map<string, int> => { total(); fresh(); return m; };
export const no_arrayIn = (): int => { total(); const xs: int[] = [1]; const m = new Map<string, int[]>(); m.set("a", xs); xs[0] = 2; return m.get("a")![0]!; };
export const ok_arrayIn = (): int => { total(); ensures((r) => r === 1); const xs: int[] = [1]; const m = new Map<string, int[]>(); m.set("a", xs.slice()); xs[0] = 2; return m.get("a")![0]!; };
export const no_inside = (): void => { total(); const m = new Map<string, int[]>(); m.set("a", [1]); m.get("a")!.push(2); };
export const no_mapInArray = (): int => { total(); const s = new Set<int>(); const xs = [s]; s.add(1); return xs[0]!.size; };
export const no_chain = (): int => { total(); const s = new Set<int>(); s.add(1).add(2); return s.size; };
export const no_inCondition = (): int => { total(); const s = new Set<int>(); if (s.delete(1)) return 1; return 2; };
export const no_choose = (c: boolean): int => { total(); const a = new Set<int>(), b = new Set<int>(); const x = c ? a : b; x.add(1); return a.size; };
export const no_identity = (a: ReadonlySet<int>, b: ReadonlySet<int>): boolean => { total(); return a === b; };
`), []));

test("listing the keys", async () => assert.deepEqual(await mismatches(`
export const ok_unique = (xs: readonly int[]): int[] => { total(); fresh(); ensures((r) => forall(0, xs.length, (i) => exists(0, r.length, (j) => r[j]! === xs[i]!)) && forall(0, r.length, (j) => exists(0, xs.length, (i) => r[j]! === xs[i]!))); ensures((r) => forall(0, r.length, (i) => forall(0, i, (j) => r[i]! !== r[j]!)) && r.length <= xs.length); return [...new Set(xs)]; };
export const ok_repeats = (xs: readonly string[]): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => exists(0, i, (j) => xs[i]! === xs[j]!))); return new Set(xs).size !== xs.length; };
export const ok_total = (m: ReadonlyMap<string, int>): boolean => { total(); requires(forall(m, (k) => m.get(k)! > 0)); ensures((r) => r); let ok = true; for (const [k, v] of m) { invariant(ok); ok = v > 0 && m.has(k); } return ok; };
export const ok_all = (s: ReadonlySet<int>): boolean => { total(); ensures((r) => r === forall(s, (x) => x > 0)); const xs = [...s]; for (const x of xs) { invariant(forall(0, index(), (i) => xs[i]! > 0)); if (x <= 0) return false; } return true; };
export const ok_values = (m: ReadonlyMap<int, int>): int[] => { total(); fresh(); ensures((r) => r.length === m.size && forall(0, r.length, (i) => exists(m, (k) => m.get(k) === r[i]!))); return [...m.values()]; };
export const ok_keys = (m: ReadonlyMap<int, string>): boolean => { total(); ensures((r) => r); const ks = [...m.keys()]; return ks.length === 0 || m.has(ks[0]!); };
export const bad_ensures_order = (): int => { total(); ensures((r) => r === 1); const s = new Set<int>(); s.add(1); s.add(2); return [...s][0]!; };
export const bad_ensures_empty = (m: ReadonlyMap<int, string>): int => { total(); ensures((r) => r > 0); return [...m.keys()].length; };
export const bad_ensures_false = (s: ReadonlySet<int>, xs: readonly int[]): int => { total(); requires(s.size > 2 && xs.length > 3); ensures(() => 1 > 2); const a = [...s], b = new Set(xs); return a.length + b.size; };
export const no_changed = (): void => { total(); const s = new Set<int>(); for (const x of s) { s.add(1); } };
export const no_loose = (s: ReadonlySet<int>): int => { total(); const k = s.keys(); return 1; };
export const no_forEach = (s: ReadonlySet<int>): void => { total(); s.forEach(() => {}); };
export const no_pairs = (m: ReadonlyMap<int, int>): void => { total(); const x = [...m]; };
`), []));

test("loops, objects, classes and generics", async () => assert.deepEqual(await mismatches(`
interface Team { names: Set<string>; size: int }
const first = <V>(m: ReadonlyMap<string, V>, k: string, d: V): V => { total(); ensures((r) => implies(m.has(k), r === m.get(k)) && implies(!m.has(k), r === d)); return m.get(k) ?? d; };
export const ok_generic = (): int => { total(); ensures((r) => r === 4); const m = new Map<string, int>([["a", 1]]); return first(m, "a", 9) + first(m, "b", 3); };
export const ok_count = (xs: readonly string[]): Map<string, int> => { total(); fresh(); ensures((r) => forall(0, xs.length, (i) => r.has(xs[i]!)) && forall(r, (k) => r.get(k)! >= 1)); const m = new Map<string, int>(); for (const x of xs) { invariant(forall(0, index(), (i) => m.has(xs[i]!)) && forall(m, (k) => m.get(k)! >= 1 && m.get(k)! <= index())); m.set(x, (m.get(x) ?? 0) + 1); } return m; };
export const ok_groups = (xs: readonly int[]): Map<int, int[]> => { total(); fresh(); ensures((r) => forall(r, (k) => r.get(k)!.length > 0)); const m = new Map<int, int[]>(); for (const x of xs) { invariant(forall(m, (k) => m.get(k)!.length > 0 && m.get(k)!.length <= index())); m.set(x % 10, [...(m.get(x % 10) ?? []), x]); } return m; };
export const bad_overflow_sum = (m: ReadonlyMap<string, int>): int => { total(); let t = 0; for (const v of m.values()) { t = t + v; } return t; };
export const ok_team = (t: Team): boolean => { total(); requires(t.names.has("a")); ensures((r) => r); return t.names.size > 0; };
export const ok_make = (): Team => { total(); fresh(); ensures((r) => r.names.has("x")); return { names: new Set(["x"]), size: 1 }; };
export const no_number = (s: ReadonlySet<number>): boolean => { total(); return s.has(NaN); };
export const no_object = (s: ReadonlySet<Team>): int => { total(); return s.size; };
export const no_fraction = (s: ReadonlySet<int>): boolean => { total(); return s.has(1.5); };
export const no_untyped = (): int => { total(); const s = new Set(); return s.size; };
export class Seen {
  names: Set<string> = new Set();
  constructor(n: string) { total(); ensures(() => this.names.has(n) && this.names.size === 1); const s = new Set<string>(); s.add(n); this.names = s; }
  ok_has(n: string): boolean { total(); ensures((r) => r === this.names.has(n)); return this.names.has(n); }
  ok_add(n: string): void { total(); modifies(this); ensures(() => this.names.has(n) && forall(old(this.names), (x) => this.names.has(x))); const s = new Set(this.names); s.add(n); this.names = s; }
  no_inPlace(n: string): void { total(); modifies(this); this.names.add(n); }
}
`), []));

test("putting a local in a field gives it away", async () => assert.deepEqual(await mismatches(`
interface Box { xs: int[]; n: int }
const keep = (b: Box): void => { total(); modifies(b); ensures(() => b.n === 1); b.n = 1; };
export const ok_move = (b: Box): void => { total(); modifies(b); ensures(() => b.xs.length === 1 && b.xs[0]! === 5); const xs = [1]; b.xs = xs; b.xs[0] = 5; };
export const no_after = (b: Box): void => { total(); modifies(b); const xs = [1]; b.xs = xs; xs[0] = 5; };
export const no_read = (b: Box): int => { total(); modifies(b); const xs = [1]; b.xs = xs; b.xs[0] = 2; return xs[0]!; };
export const no_alias = (b: Box): void => { total(); modifies(b); const xs = [1]; const ys = xs; b.xs = xs; ys[0] = 5; };
export const no_inObject = (b: Box): void => { total(); modifies(b); const xs = [1]; const o = { xs }; b.xs = xs; o.xs[0] = 5; };
export const no_param = (b: Box, xs: int[]): void => { total(); modifies(b, xs); b.xs = xs; };
export const no_loop = (a: Box, b: Box): void => { total(); modifies(a, b); const xs = [1]; for (const i of [1, 2]) { if (i === 1) a.xs = xs; else b.xs = xs; } };
export const no_twice = (a: Box, b: Box): void => { total(); modifies(a, b); const xs = [1]; a.xs = xs; b.xs = xs; };
export const no_branch = (b: Box, c: boolean): int => { total(); modifies(b); const xs = [1]; if (c) b.xs = xs; return xs[0]!; };
export const ok_branch = (b: Box, c: boolean): int => { total(); modifies(b); ensures((r) => r === (c ? 0 : 1)); const xs = [1]; if (c) { b.xs = xs; return 0; } return xs[0]!; };
export const ok_loopBefore = (b: Box): void => { total(); modifies(b); ensures(() => b.xs.length === 3); const xs: int[] = []; for (const i of [1, 2, 3]) { invariant(xs.length === index()); xs.push(i); } b.xs = xs; };
`), []));

test("a user's own Map class is not taken for the real one", async () => {
  const r = await check(`class Map2 { get(k: string): int { return 1; } }
export const f = (m: Map2): int => { total(); return m.get("a"); };
namespace N { export class Set { has(x: int): boolean { return true; } } export const no_own = (): boolean => { const s = new Set(); return s.has(1); }; }
export const g = (s: N.Set): boolean => { total(); return s.has(1); };
export const h = (): boolean => { total(); return true; };`);
  assert.equal(fn(r, "f").status, "unsupported");
  assert.equal(fn(r, "g").status, "unsupported");
});

test("a counterexample shows the entries", async () => {
  const r = await check(`export const f = (m: ReadonlyMap<string, int>): int => { total(); requires(m.has("a")); ensures((r) => r < 5); return m.get("a")!; };`);
  const m = fn(r, "f").goals.find((g) => g.kind === "ensures")!;
  assert.match(m.counterexample!.find((c) => c.label === "m")!.value, /^Map\(\d+\) \{.*"a" => \d+/);
});

test("values picked by a condition", async () => assert.deepEqual(await mismatches(`
export const ok_nested = (a: readonly int[], b: readonly int[], c: boolean): int => { total(); requires(a.length > 0 && b.length > 0); ensures((r) => r === (c ? a[0]! : b[0]!)); const m = new Map<string, readonly int[]>(); m.set("x", c ? a : b); return m.get("x")![0]!; };
export const ok_rows = (a: readonly int[], b: readonly int[], c: boolean): int => { total(); requires(a.length > 0 && b.length > 0); ensures((r) => r === (c ? a[0]! : b[0]!)); const m: (readonly int[])[] = [a]; m[0] = c ? a : b; return m[0]![0]!; };
export const ok_remainder = (rows: readonly (readonly int[])[], n: int): int => { total(); requires(n >= 0 && rows.length === 3 && forall(0, 3, (i) => rows[i]!.length > 0)); const copy: (readonly int[])[] = [...rows, [1]]; copy[n % 3] = [5]; return copy[n % 3]![0]!; };
export const ok_sets = (a: ReadonlySet<int>, b: ReadonlySet<int>, c: boolean): int => { total(); ensures((r) => r <= a.size + b.size); return (c ? a : b).size; };
export const ok_setOf = (a: readonly int[], b: readonly int[], c: boolean): boolean => { total(); requires(a.length > 0 && b.length > 0); ensures((r) => r); return new Set(c ? a : b).has(c ? a[0]! : b[0]!); };
`), []));

test("guards and written tests work with maps and equal(…)", async () => {
  const dir = fs.mkdtempSync(path.join(import.meta.dirname, ".tmp", "maps-"));
  try {
    const file = path.join(dir, "m.ts");
    fs.writeFileSync(file, `import { ensures, equal, exists, forall, type int, requires, total } from "tsproof";
export const f = (m: ReadonlyMap<string, int[]>, s: ReadonlySet<int>, o: { a?: int }): int => { total(); requires(forall(m, (k) => m.get(k)!.length > 0) && exists(s, (x) => x > 1) && equal(o, { a: 1 })); return 1; };
`);
    const good = await verify([file]);
    assert.ok(good.ok, JSON.stringify(good.functions));
    const [js] = emit(path.join(dir, "out"), good, true);
    const { f } = await import(js!) as { f: (...a: unknown[]) => number };
    assert.equal(f(new Map([["a", [1]]]), new Set([2]), { a: 1 }), 1);
    assert.throws(() => f(new Map([["a", []]]), new Set([2]), { a: 1 }), RangeError);
    assert.throws(() => f(new Map([["a", [1]]]), new Set([1]), { a: 1 }), RangeError);
    assert.throws(() => f(new Map([["a", [1]]]), new Set([2]), { a: 2 }), RangeError);
    assert.throws(() => f(new Map([["a", [1.5]]]), new Set([2]), { a: 1 }), TypeError);
    assert.throws(() => f(new Map(), new Set(["x"]), { a: 1 }), TypeError);

    fs.writeFileSync(file, `import { ensures, type int, requires, total } from "tsproof";
export const g = (m: ReadonlyMap<string, int>): int => { total(); requires(m.has("a")); ensures((r) => r < 5); return m.get("a")!; };`);
    const out = writeTests(await verify([file]), path.join(dir, "t"));
    assert.equal(out.written.length, 1, JSON.stringify(out));
    assert.match(fs.readFileSync(out.written[0]!, "utf8"), /= new Map\(\[\["a", \d+\]\]\);/);
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
});
