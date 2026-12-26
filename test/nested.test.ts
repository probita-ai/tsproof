// Arrays that hold objects, unions and other arrays.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { check, fn, mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

const TYPES = `
interface Item { price: int; name: string }
interface Tagged { tag?: int; tags: int[] }
type Shape = { kind: "dot" } | { kind: "box"; size: int };
class Money { constructor(readonly cents: int) {} isZero(): boolean { total(); ensures((r) => r === (this.cents === 0)); return this.cents === 0; } }
`;

test("reading arrays of objects", async () => assert.deepEqual(await mismatches(`${TYPES}
export const ok_read = (xs: Item[]): int => { total(); requires(xs.length > 0); ensures((r) => r === xs[0]!.price); return xs[0]!.price; };
export const bad_bounds_read = (xs: Item[]): int => { total(); return xs[0]!.price; };
export const bad_ensures_read = (xs: Item[]): int => { total(); requires(xs.length > 1); ensures((r) => r === xs[1]!.price); return xs[0]!.price; };
export const bad_overflow_price = (xs: Item[]): int => { total(); requires(xs.length > 0); return xs[0]!.price + 1; };
export const ok_loop = (xs: Item[]): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => xs[i]!.name === "a")); for (const x of xs) { invariant(forall(0, index(), (i) => xs[i]!.name !== "a")); if (x.name === "a") return true; } return false; };
export const ok_some = (xs: Item[]): boolean => { total(); ensures((r) => r === exists(0, xs.length, (i) => xs[i]!.price > 5)); return xs.some((x) => x.price > 5); };
export const ok_find = (xs: Item[], name: string): int => { total(); ensures((r) => r === -1 || exists(0, xs.length, (i) => xs[i]!.name === name && xs[i]!.price === r)); const x = xs.find((y) => y.name === name); return x === undefined ? -1 : x.price; };
export const ok_optional = (xs: Tagged[]): int => { total(); requires(xs.length > 0); ensures((r) => implies(xs[0]!.tag === undefined, r === 7)); return xs[0]!.tag ?? 7; };
export const ok_union = (xs: Shape[]): boolean => { total(); requires(xs.length > 0 && xs[0]!.kind === "box"); const x = xs[0]!; ensuresNothing(); return x.kind === "dot"; };
export const ok_size = (xs: Shape[]): int => { total(); requires(xs.length > 0); const x = xs[0]!; if (x.kind === "dot") return 0; return x.size; };
export const ok_method = (xs: Money[]): boolean => { total(); requires(xs.length > 0 && xs[0]!.cents === 0); ensures((r) => r); return xs[0]!.isZero(); };
export const ok_slice = (xs: Item[]): Item[] => { total(); ensures((r) => implies(xs.length > 2, r.length === xs.length - 1 && r[0]!.price === xs[1]!.price && r[0]!.name === xs[1]!.name)); return xs.slice(1); };
const ensuresNothing = (): void => { total(); };
`), []));

test("making arrays of objects", async () => assert.deepEqual(await mismatches(`${TYPES}
export const ok_literal = (): Item[] => { total(); fresh(); ensures((r) => r.length === 2 && r[1]!.price === 2 && r[1]!.name === "b"); return [{ price: 1, name: "a" }, { name: "b", price: 2 }]; };
export const ok_push = (n: int): Item[] => { total(); fresh(); ensures((r) => r.length === 1 && r[0]!.price === n); const out: Item[] = []; out.push({ price: n, name: "" }); return out; };
export const bad_ensures_push = (n: int): Item[] => { total(); fresh(); ensures((r) => r[0]!.name === "x"); const out: Item[] = []; out.push({ price: n, name: "" }); return out; };
export const ok_optional = (): Tagged[] => { total(); ensures((r) => r[0]!.tag === undefined && r[0]!.tags.length === 1 && r[0]!.tags[0]! === 4); return [{ tags: [4] }]; };
export const ok_unions = (): Shape[] => { total(); ensures((r) => r[0]!.kind === "dot" && r[1]!.kind === "box"); return [{ kind: "dot" }, { kind: "box", size: 1 }]; };
export const ok_replace = (xs: Item[]): void => { total(); modifies(xs); requires(xs.length > 1 && xs[0]!.price < 9); ensures(() => xs[0]!.price === old(xs)[0]!.price + 1 && xs[0]!.name === old(xs)[0]!.name && xs[1]!.price === old(xs)[1]!.price); xs[0] = { ...xs[0]!, price: xs[0]!.price + 1 }; };
export const bad_ensures_replace = (xs: Item[]): void => { total(); modifies(xs); requires(xs.length > 1); ensures(() => xs[0]!.name === old(xs)[0]!.name); xs[0] = { price: 1, name: "z" }; };
export const ok_pop = (xs: Item[]): int => { total(); modifies(xs); ensures((r) => implies(old(xs).length > 0, r === old(xs)[old(xs).length - 1]!.price)); const x = xs.pop(); return x?.price ?? 0; };
export const ok_map = (xs: Item[]): int[] => { total(); ensures((r) => r.length === xs.length && forall(0, xs.length, (i) => r[i]! === xs[i]!.price)); return xs.map((x) => x.price); };
export const ok_mapTo = (xs: int[]): Item[] => { total(); ensures((r) => r.length === xs.length && forall(0, xs.length, (i) => r[i]!.price === xs[i]! && r[i]!.name === "n")); return xs.map((x) => ({ price: x, name: "n" })); };
export const ok_mapOptional = (xs: int[]): Tagged[] => { total(); ensures((r) => forall(0, xs.length, (i) => r[i]!.tag === undefined)); return xs.map((x) => ({ tags: [x] })); };
export const bad_ensures_mapTo = (xs: int[]): Item[] => { total(); requires(xs.length > 0); ensures((r) => r[0]!.price === 0); return xs.map((x) => ({ price: x, name: "n" })); };
export const ok_filter = (xs: Item[]): Item[] => { total(); ensures((r) => forall(0, r.length, (i) => r[i]!.price > 0) && forall(0, xs.length, (k) => implies(xs[k]!.price > 0, exists(0, r.length, (i) => r[i]!.name === xs[k]!.name)))); return xs.filter((x) => x.price > 0); };
export const ok_filled = (n: int): Item[] => { total(); requires(n > 2 && n < 9); ensures((r) => r.length === n && r[2]!.price === 5); return new Array<Item>(n).fill({ price: 5, name: "" }); };
`), []));

test("arrays of arrays", async () => assert.deepEqual(await mismatches(`
export const ok_read = (g: int[][]): int => { total(); requires(g.length > 0 && g[0]!.length > 1); ensures((r) => r === g[0]![1]!); return g[0]![1]!; };
export const bad_bounds_inner = (g: int[][]): int => { total(); requires(g.length > 0); return g[0]![0]!; };
export const ok_literal = (): int[][] => { total(); ensures((r) => r.length === 2 && r[1]!.length === 1 && r[1]![0]! === 3); return [[1, 2], [3]]; };
export const ok_push = (xs: int[]): int[][] => { total(); fresh(); ensures((r) => r.length === 1 && r[0]!.length === xs.length); const out: int[][] = []; out.push(xs.slice()); return out; };
export const ok_every = (g: int[][]): boolean => { total(); ensures((r) => r === forall(0, g.length, (i) => forall(0, g[i]!.length, (j) => g[i]![j]! > 0))); return g.every((row) => row.every((x) => x > 0)); };
export const ok_lengths = (g: int[][]): int[] => { total(); ensures((r) => forall(0, g.length, (i) => r[i]! === g[i]!.length && r[i]! >= 0)); return g.map((row) => row.length); };
export const ok_three = (g: string[][][]): string => { total(); requires(g.length > 0 && g[0]!.length > 0 && g[0]![0]!.length > 0); ensures((r) => r === g[0]![0]![0]!); return g[0]![0]![0]!; };
const size = (g: readonly int[][], n: int): int => { spec(); decreases(n); return n <= 0 ? 0 : size(g, n - 1) + g[n - 1]!.length; };
export const ok_spec = (a: int[], b: int[]): int[][] => { total(); ensures((r) => size(r, 2) === a.length + b.length); return [a, b]; };
`), []));

test("objects in arrays cannot change unseen", async () => assert.deepEqual(await mismatches(`${TYPES}
export const no_storeThenChange = (): int => { total(); ensures((r) => r === 1); const p: Item = { price: 1, name: "" }; const xs: Item[] = []; xs.push(p); p.price = 2; return xs[0]!.price; };
export const no_literalThenChange = (): int => { total(); const p: Item = { price: 1, name: "" }; const xs = [p]; p.price = 2; return xs[0]!.price; };
export const no_assignThenChange = (xs: Item[]): void => { total(); modifies(xs); requires(xs.length > 0); const p: Item = { price: 1, name: "" }; xs[0] = p; p.price = 2; };
export const no_inside = (): int => { total(); const tags = [1]; const xs: Tagged[] = [{ tags }]; tags[0] = 2; return xs[0]!.tags[0]!; };
export const no_mapCaptures = (xs: int[]): int => { total(); requires(xs.length > 0); const p: Item = { price: 1, name: "" }; const ys: Item[] = xs.map((x) => p); p.price = 2; return ys[0]!.price; };
export const no_changeItem = (xs: Item[]): void => { total(); modifies(xs); requires(xs.length > 0); xs[0]!.price = 1; };
export const no_changeNamed = (xs: Item[]): void => { total(); modifies(xs); requires(xs.length > 0); const x = xs[0]!; x.price = 1; };
export const no_changeInner = (g: int[][]): void => { total(); modifies(g); requires(g.length > 0 && g[0]!.length > 0); g[0]![0] = 1; };
const keep = (xs: Item[], p: Item): void => { total(); modifies(xs); requires(xs.length < 9); ensures(() => xs.length === old(xs).length + 1); xs.push(p); };
const wrap = (p: Item): Item[] => { total(); fresh(); ensures((r) => r.length === 1 && r[0]!.price === p.price); return [p]; };
export const no_keptByCall = (): int => { total(); const p: Item = { price: 1, name: "" }; const xs: Item[] = []; keep(xs, p); p.price = 2; return p.price; };
export const no_wrapped = (): int => { total(); ensures((r) => r === 1); const p: Item = { price: 1, name: "" }; const xs = wrap(p); p.price = 2; return xs.length; };
export const ok_copied = (): int => { total(); ensures((r) => r === 1); const p: Item = { price: 1, name: "" }; const xs = wrap({ ...p }); p.price = 2; return xs[0]!.price; };
export const ok_passLiteral = (): int => { total(); ensures((r) => r === 1); const xs: Item[] = []; keep(xs, { price: 1, name: "" }); return xs.length; };
export const no_untyped = (): int => { total(); const xs = [{ a: 1 }, { b: 2 }]; return xs.length; };
export const no_empty = (xs: undefined[]): int => { total(); return xs.length; };
`), []));

test("counterexamples show what is inside", async () => {
  const r = await check(`interface P { x: int; ys: int[] }
export const f = (ps: P[]): boolean => { total(); requires(ps.length === 1 && ps[0]!.ys.length === 2); ensures((r) => r); return ps[0]!.x !== 3; };`);
  const g = fn(r, "f").goals.find((x) => x.status !== "proved")!;
  assert.match(g.counterexample!.find((v) => v.label === "ps")!.value, /^\[\{ x: 3, ys: \[-?\d+, -?\d+\] \}\]$/);
});

test("replacing an array or object held in a field", async () => assert.deepEqual(await mismatches(`
interface Bag { items: int[]; inner: { n: int }; size: int }
export const ok_replace = (b: Bag): void => { total(); modifies(b); ensures(() => b.items.length === 1 && b.items[0]! === 7 && b.size === old(b).size); b.items = [7]; };
export const bad_ensures_replace = (b: Bag): void => { total(); modifies(b); ensures(() => b.items.length === old(b).items.length); b.items = []; };
export const ok_object = (b: Bag): void => { total(); modifies(b); requires(b.inner.n < 5); ensures(() => b.inner.n === old(b).inner.n + 1); b.inner = { n: b.inner.n + 1 }; };
export const ok_param = (b: Bag, xs: int[]): void => { total(); modifies(b); ensures(() => b.items.length === xs.length); b.items = xs; };
export const no_shared = (b: Bag): void => { total(); modifies(b); const xs = [1]; b.items = xs; xs[0] = 2; };
export const ok_pushAfter = (b: Bag): void => { total(); modifies(b); ensures(() => b.items.length === 2 && b.items[1]! === 4); b.items = [3]; b.items.push(4); };
const reset = (b: Bag): void => { total(); modifies(b); ensures(() => b.size === 0); b.items = []; b.size = 0; };
const viaReset = (b: Bag): void => { total(); modifies(b); ensures(() => b.size === 0); reset(b); };
const onlySize = (b: Bag): void => { total(); modifies(b); ensures(() => b.size === 0); b.size = 0; };
const put = (b: Bag, xs: int[]): void => { total(); modifies(b); ensures(() => b.items.length === xs.length); b.items = xs; };
export const bad_ensures_callerForgets = (b: Bag): void => { total(); modifies(b); requires(b.items.length === 3); ensures(() => b.items.length === 3); reset(b); };
export const bad_ensures_indirect = (b: Bag): void => { total(); modifies(b); requires(b.items.length === 3); ensures(() => b.items.length === 3); viaReset(b); };
export const ok_callerKeeps = (b: Bag): void => { total(); modifies(b); requires(b.items.length === 3); ensures(() => b.items.length === 3 && b.size === 0); onlySize(b); };
export const no_oldStillHeld = (): int => { total(); const xs = [1]; const b: Bag = { items: xs, inner: { n: 0 }, size: 1 }; reset(b); xs[0] = 2; return b.size; };
export const ok_ownArray = (): int => { total(); ensures((r) => r === 0); const b: Bag = { items: [1], inner: { n: 0 }, size: 1 }; reset(b); return b.size; };
export const no_putShared = (): int => { total(); const xs = [1]; const b: Bag = { items: [], inner: { n: 0 }, size: 1 }; put(b, xs); xs[0] = 2; return b.items.length; };
export const ok_putCopy = (): int => { total(); ensures((r) => r === 1); const xs = [1]; const b: Bag = { items: [], inner: { n: 0 }, size: 1 }; put(b, xs.slice()); xs[0] = 2; return b.items.length; };
export const ok_loop = (b: Bag, n: int): void => { total(); modifies(b); requires(n > 0); ensures(() => b.items.length === 1); for (let i = 0; i < n; i++) { invariant(i >= 0 && (i === 0 || b.items.length === 1)); decreases(n - i); b.items = [i]; } };
export const bad_ensures_loop = (b: Bag, n: int): void => { total(); modifies(b); requires(b.items.length === 2); ensures(() => b.items.length === 2); for (let i = 0; i < n; i++) { decreases(n - i); b.items = [i]; } };
export const no_loopShared = (n: int): int => { total(); const xs = [0]; const b: Bag = { items: xs, inner: { n: 0 }, size: 1 }; for (let i = 0; i < n; i++) { decreases(n - i); xs[0] = 1; b.items = [i]; } return b.size; };
class Base { constructor(public xs: int[], public n: int) {} touch(): void { total(); modifies(this); ensures(() => this.n === 0); this.n = 0; } }
class Child extends Base { touch(): void { total(); modifies(this); ensures(() => this.n === 0); this.n = 0; this.xs = []; } }
export const bad_ensures_override = (b: Base): void => { total(); modifies(b); requires(b.xs.length === 3); ensures(() => b.xs.length === 3); b.touch(); };
const outside = (b: Bag): void => { trusted(); total(); modifies(b); ensures(() => b.size === 0); b.size = 0; };
export const bad_ensures_trusted = (b: Bag): void => { total(); modifies(b); requires(b.items.length === 3); ensures(() => b.items.length === 3); outside(b); };
// A plain parameter can be stored, but must stay as it was: the object no longer owns what it holds.
export const no_storedParam = (xs: int[]): int => { total(); requires(xs.length > 0 && xs[0]! === 1); ensures((r) => r === 1); const b: Bag = { items: [0], inner: { n: 0 }, size: 1 }; b.items = xs; b.items[0] = 5; return xs[0]!; };
export const no_storedByCall = (xs: int[]): int => { total(); requires(xs.length > 0 && xs[0]! === 1); ensures((r) => r === 1); const b: Bag = { items: [0], inner: { n: 0 }, size: 1 }; put(b, xs); b.items[0] = 5; return xs[0]!; };
export const no_storedInLoop = (xs: int[], n: int): int => { total(); requires(xs.length > 0 && xs[0]! === 1); ensures((r) => r === 1); const b: Bag = { items: [0], inner: { n: 0 }, size: 1 }; for (let i = 0; i < n; i++) { invariant(b.items.length > 0); decreases(n - i); b.items[0] = 5; b.items = xs; } return xs[0]!; };
export const no_storedSometimes = (xs: int[], c: boolean): int => { total(); requires(xs.length > 0 && xs[0]! === 1); ensures((r) => r === 1); const b: Bag = { items: [0], inner: { n: 0 }, size: 1 }; if (c) { b.items = xs; } b.items[0] = 5; return xs[0]!; };
`), []));
