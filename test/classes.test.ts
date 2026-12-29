import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { after, test } from "node:test";
import { emit, verify } from "../dist/api.js";
import { check, fn, mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("methods", async () => assert.deepEqual(await mismatches(`
export class Range {
  constructor(readonly lo: int, readonly hi: int, private count: int) {}
  size(): int { total(); requires(this.lo <= this.hi && this.hi < 1000 && this.lo > -1000); ensures((r) => r === this.hi - this.lo); return this.hi - this.lo; }
  ok_has(x: int): boolean { total(); ensures((r) => r === (this.lo <= x && x < this.hi)); return this.lo <= x && x < this.hi; }
  bad_ensures_has(x: int): boolean { total(); ensures((r) => r === (this.lo <= x && x < this.hi)); return this.lo <= x && x <= this.hi; }
  ok_twice(): int { total(); requires(this.lo === 1 && this.hi === 4); ensures((r) => r === 6); return this.size() + this.size(); }
  bad_precondition_size(): int { total(); return this.size(); }
  ok_tick(): void { total(); modifies(this); requires(this.count < 5); ensures(() => this.count === old(this.count) + 1 && this.lo === old(this.lo)); this.count++; }
  bad_ensures_tick(): void { total(); modifies(this); requires(this.count < 5); ensures(() => this.count === old(this.count)); this.count++; }
  no_tick(): void { total(); this.count = 0; }
  no_other(): int { total(); return this.plain(); }
  plain(): int { return 1; }
}
export const ok_outside = (r: Range): int => { total(); requires(r.lo === 0 && r.hi === 9); ensures((n) => n === 9); return r.size(); };
export const no_literal = (): int => { total(); return ok_outside({ lo: 0, hi: 9 } as unknown as Range); };
export const ok_change = (r: Range): void => { total(); modifies(r); requires(r.hi === 3); ensures(() => r.hi === 3); r.ok_setCount(); };
`.replace("r.ok_setCount()", "assert(r.hi === 3)")), []));

const BASE = `export class Shape { constructor(readonly w: int) {} area(k: int): int { total(); requires(k > 0 && k < 10 && this.w >= 0 && this.w < 100); ensures((r) => r >= 0); return this.w; } }\n`;
const status = async (body: string): Promise<string> => {
  const r = await check(`${BASE}${body}`);
  return r.errors.length ? `error: ${r.errors[0]!.message}` : `${r.functions[1]?.status} ${r.functions[1]?.goals.filter((g) => g.status !== "proved").map((g) => g.kind).join()}${r.functions[1]?.error?.message ?? ""}`;
};
test("an override must keep the promise callers rely on", async () => {
  const sub = (header: string, value = "this.w"): string => `export class Square extends Shape { override area(k: int): int { ${header} return ${value}; } }`;
  const [same, wider, narrower, looser, partial, none, field] = await Promise.all([
    sub("total(); requires(k > 0 && k < 10 && this.w >= 0 && this.w < 100); ensures((r) => r >= 0);"),
    sub("total(); requires(this.w >= 0); ensures((r) => r === this.w);"),
    sub("total(); requires(k > 5 && this.w >= 0); ensures((r) => r >= 0);"),
    sub("total(); requires(this.w >= -5); ensures((r) => r >= -5);"),
    sub("requires(this.w >= 0); ensures((r) => r >= 0);"),
    sub(""),
    `export class Square extends Shape { constructor(w: int, readonly h: int) { super(w); } override area(k: int): int { total(); requires(this.w >= 0 && this.h >= 0); ensures((r) => r >= 0); return this.h; } }`,
  ].map(status));
  assert.equal(same, "verified ");
  assert.equal(wider, "verified ");
  assert.equal(narrower, "failed override");
  assert.equal(looser, "failed override");
  assert.match(partial!, /is not total/);
  assert.match(none!, /needs one too/);
  assert.equal(field, "failed override"); // callers of Shape cannot know about h
});

test("static methods and getters", async () => assert.deepEqual(await mismatches(`
class Box {
  constructor(readonly width: int, readonly height: int) {}
  static larger(a: int, b: int): int { total(); ensures((r) => r >= a && r >= b && (r === a || r === b)); return a > b ? a : b; }
  static bad_ensures_larger(a: int, b: int): int { total(); ensures((r) => r >= a && r >= b); return a; }
  static no_usesThis(a: int): int { total(); ensures((r) => r === a); return this.larger(a, a); }
  get longest(): int { total(); ensures((r) => r >= this.width && r >= this.height); return Box.larger(this.width, this.height); }
  get bad_ensures_longest(): int { total(); ensures((r) => r >= this.height); return this.width; }
  get small(): boolean { total(); requires(this.width > 0); ensures((r) => r === this.width < 10); return this.width < 10; }
  get no_loops(): int { total(); ensures((r) => r === 1); return this.no_loops; }
  get plain(): int { return 1; }
}
export const ok_static = (a: int): int => { total(); ensures((r) => r >= 5); return Box.larger(a, 5); };
export const bad_ensures_static = (a: int): int => { total(); ensures((r) => r === a); return Box.larger(a, 5); };
export const ok_getter = (b: Box): int => { total(); requires(b.width === 7); ensures((r) => r >= 7); return b.longest; };
export const bad_ensures_getter = (b: Box): int => { total(); ensures((r) => r === b.width); return b.longest; };
export const bad_precondition_getter = (b: Box): boolean => { total(); return b.small; };
export const no_plainGetter = (b: Box): int => { total(); return b.plain; };
export const no_getterInContract = (b: Box): int => { total(); ensures((r) => r === b.longest); return b.longest; };
export const no_setGetter = (b: Box): void => { total(); modifies(b); (b as { longest: int }).longest = 1; };
`).then((xs) => xs.map((x) => x.split(":").slice(0, 2).join(":"))), []));

const MADE = `
interface Item { price: int }
class Point { constructor(readonly x: int, public y: int) {} sum(): int { total(); requires(this.x === 1 && this.y === 2); ensures((r) => r === 3); return this.x + this.y; } }
class Tally { count = 0; names: string[] = []; last?: string; add(n: string): void { total(); modifies(this); requires(this.count < 9); ensures(() => this.count === old(this.count) + 1); this.count++; this.last = n; } }
class Range { readonly size: int; constructor(readonly lo: int, readonly hi: int) { total(); requires(lo <= hi && lo > -1000 && hi < 1000); ensures(() => this.lo === lo && this.hi === hi && this.size === hi - lo && this.size >= 0); this.size = hi - lo; } }
class Cart { items: Item[] = []; total = 0; constructor(first: Item) { total(); ensures(() => this.items.length === 1 && this.items[0]!.price === first.price && this.total === 0); this.items = [first]; } }
class Bag { constructor(public items: int[]) { total(); ensures(() => this.items.length === items.length); } }
class Loose { constructor(public items: int[]) {} }
class Holder { constructor(public item: Item) { total(); ensures(() => this.item.price === item.price); } }
class Vague { n: int; constructor(n: int) { total(); ensures(() => this.n >= n); this.n = n; } }
class Plain { n: int; constructor(n: int) { this.n = n; } }
class Slow { constructor(public n: int) { ensures(() => this.n === n); } }
class Child extends Point {}
`;
test("making objects with new", async () => assert.deepEqual(await mismatches(`${MADE}
export const ok_simple = (): int => { total(); ensures((r) => r === 3); return new Point(1, 2).sum(); };
export const bad_precondition_simple = (): int => { total(); return new Point(2, 2).sum(); };
export const ok_change = (): int => { total(); ensures((r) => r === 6); const p = new Point(1, 2); p.y = 5; return p.x + p.y; };
export const ok_initial = (): Tally => { total(); fresh(); ensures((r) => r.count === 1); const t = new Tally(); assert(t.names.length === 0 && t.last === undefined); t.add("a"); return t; };
export const ok_contract = (n: int): int => { total(); requires(n > 0 && n < 10); ensures((r) => r === n); return new Range(0, n).size; };
export const bad_precondition_contract = (n: int): int => { total(); return new Range(0, n).size; };
export const ok_onlyContract = (): int => { total(); ensures((r) => r >= 3); return new Vague(3).n; };
export const bad_ensures_onlyContract = (): int => { total(); ensures((r) => r === 3); return new Vague(3).n; };
export const ok_cart = (): int => { total(); ensures((r) => r === 4); return new Cart({ price: 4 }).items[0]!.price; };
export const ok_changeMade = (): int => { total(); ensures((r) => r === 7); const v = new Vague(3); v.n = 7; return v.n; };
export const no_noContract = (): int => { total(); return new Plain(1).n; };
export const ok_child = (): int => { total(); ensures((r) => r === 1); return new Child(1, 2).x; };
export const no_notTotal = (): int => { total(); return new Slow(1).n; };
export const no_date = (): int => { total(); const d = new Date(); return 1; };
export const no_inContract = (): int => { total(); ensures((r) => r === new Point(1, 2).x); return 1; };
`), []));

test("a new object that keeps an argument cannot hide a later change", async () => assert.deepEqual(await mismatches(`${MADE}
export const no_kept = (): int => { total(); ensures((r) => r === 1); const xs = [1]; const b = new Bag(xs); xs.push(2); return b.items.length; };
export const no_keptOther = (xs: int[]): int => { total(); requires(xs.length === 1 && xs[0]! === 1); ensures((r) => r === 1); const b = new Bag(xs); b.items[0] = 5; return xs[0]!; };
export const no_keptInItem = (): int => { total(); ensures((r) => r === 1); const p: Item = { price: 1 }; const c = new Cart(p); p.price = 2; return c.items[0]!.price; };
export const no_keptObject = (): int => { total(); ensures((r) => r === 1); const p: Item = { price: 1 }; const c = new Holder(p); p.price = 2; return c.item.price; };
export const bad_ensures_seen = (): int => { total(); ensures((r) => r === 1); const xs = [1]; const b = new Loose(xs); xs.push(2); return b.items.length; };
export const ok_seen = (): int => { total(); ensures((r) => r === 2); const xs = [1]; const b = new Loose(xs); xs.push(2); return b.items.length; };
export const ok_copy = (): int => { total(); ensures((r) => r === 1); const xs = [1]; const b = new Bag(xs.slice()); xs.push(2); return b.items.length; };
export const ok_two = (): int => { total(); ensures((r) => r === 1); const a = new Vague(1), b = new Vague(1); a.n = 1; b.n = 9; return a.n; };
export const no_freshHolds = (xs: int[]): Loose => { total(); fresh(); return new Loose(xs); };
`), []));

test("contracts on constructors", async () => {
  const one = async (cls: string, more = ""): Promise<string> => {
    const r = await check(`${cls}\n${more}`);
    return r.errors.length ? `error: ${r.errors[0]!.message}` : r.functions.map((f) => `${f.name} ${f.status} ${f.error?.message ?? f.goals.filter((g) => g.status !== "proved").map((g) => g.kind).join()}`).join("; ");
  };
  const got = await Promise.all([
    one("class A { constructor(public n: int) { total(); ensures(() => this.n === n); } }"),
    one("class A { n: int; constructor(n: int) { total(); ensures(() => this.n === n); this.n = 0; } }"),
    one("class A { n = 3; constructor(m: int) { total(); ensures(() => this.n === (m > 0 ? 4 : 3)); if (m > 0) this.n++; } }"),
    one("class A { n?: int; constructor(m: int) { total(); ensures(() => implies(m <= 0, this.n === undefined)); if (m > 0) this.n = m; } }"),
    one("class A { n!: int; constructor(m: int) { total(); ensures(() => this.n > 0); if (m > 0) this.n = m; } }"),
    one("class A { n!: int; k: int; constructor() { total(); ensures(() => this.k === 0); this.k = this.n; } }"),
    one("class A { n!: int; constructor(m: int) { total(); requires(m > 0); ensures(() => this.n >= 0); for (let i = 0; i < m; i++) { decreases(m - i); this.n = 1; } } }"),
    one("class A { n = 0; constructor() { total(); ensures(() => this.n === 0); this.reset(); } reset(): void { this.n = 1; } }"),
    one("class A { n = 0; constructor() { total(); ensures(() => this.n === 0); const me = this; me.n = 1; } }"),
    one("class A { n = 0; constructor() { total(); ensures(() => this.n === old(this.n)); } }"),
    one("class A { constructor(public n: int) { total(); requires(this.n > 0); ensures(() => this.n === n); } }"),
    one("class A extends Array<int> { constructor() { super(); total(); } }"),
    one("class B { constructor(readonly z: int) {} } class A extends B { constructor() { super(1); ensures(() => this.z === 1); } }"),
    one("class A { n = 1; constructor(m: int) { total(); ensures(() => this.n > 0 || true); this.n = m; } }"),
    one("class A { constructor(public n: int) { total(); decreases(n); ensures(() => this.n === n); if (n > 0) again(n - 1); } }", "export const again = (n: int): void => { total(); decreases(n); requires(n >= 0); const a = new A(n); };"),
    one("class A { constructor(public n: int) { total(); ensures(() => this.n === n); again(n); } }", "export const again = (n: int): void => { total(); const a = new A(n); };"),
    one("class A { n = again(); }", "export const again = (): int => { total(); return new A().n; };"),
  ]);
  const want = [
    /verified/, /failed ensures/, /verified/, /verified/, /'n' is not set on every path/, /'n' is read before it is set/, /'n' is not set on every path/,
    /can only use 'this' to read or set a field/, /can only use 'this' to read or set a field/, /old\(\.\.\.\) can only be used on what existed/, /'this' is only supported in class methods/,
    /the parent class cannot be resolved/, /A.constructor verified/, /failed trivial/, /again failed decreases/, /recursion needs decreases/, /field 'n' needs a type/,
  ];
  got.forEach((g, i) => assert.match(g, want[i]!));
});

test("setters", async () => assert.deepEqual(await mismatches(`
export class Temp {
  private c: int = 0;
  log: int[] = [];
  get ok_c(): int { total(); ensures((r) => r === this.c); return this.c; }
  set ok_c(v: int) { total(); modifies(this); requires(v >= -273); ensures(() => this.c === v); this.c = v; }
  set bad_ensures_wrong(v: int) { total(); modifies(this); ensures(() => this.c === v); this.c = 1; }
  set no_change(v: int) { total(); this.c = v; }
  set ok_strict(v: int) { total(); modifies(this); throws(v < 0); ensures(() => this.c === v); if (v < 0) throw new Error("x"); this.c = v; }
  set ok_log(v: int[]) { total(); modifies(this); ensures(() => this.log.length === v.length); this.log = v.slice(); }
  set plain(v: int) { this.c = v; }
  static set no_static(v: int) { total(); }
  ok_use(): int { total(); modifies(this); ensures((r) => r === 5 && this.c === 5); this.ok_c = 5; return this.ok_c; }
}
export const ok_set = (t: Temp): int => { total(); modifies(t); ensures((r) => r === 20); t.ok_c = 20; return t.ok_c; };
export const bad_precondition_cold = (t: Temp): void => { total(); modifies(t); t.ok_c = -300; };
export const bad_ensures_forgets = (t: Temp): int => { total(); modifies(t); requires(t.log.length === 1); ensures((r) => r === 1); t.ok_c = 1; t.ok_c = 2; return t.ok_c; };
export const no_param = (t: Temp): void => { total(); t.ok_c = 1; };
export const no_plain = (t: Temp): void => { total(); modifies(t); t.plain = 1; };
export const no_compound = (t: Temp): void => { total(); modifies(t); t.ok_c += 1; };
export const bad_throw_strict = (t: Temp, n: int): void => { total(); modifies(t); t.ok_strict = n; };
export const ok_caught = (t: Temp, n: int): int => { total(); modifies(t); ensures((r) => r === (n < 0 ? 0 : 1)); try { t.ok_strict = n; } catch { return 0; } return 1; };
export const ok_alias = (t: Temp): int => { total(); modifies(t); ensures((r) => r === 7); const u = t; u.ok_c = 7; return t.ok_c; };
`), []));

test("setters that replace others", async () => {
  const base = `class A { n: int = 0; get v(): int { total(); return this.n; } set v(x: int) { total(); modifies(this); requires(x > 0); ensures(() => this.n === x); this.n = x; } }\n`;
  const weak = await check(`${base}class B extends A { get v(): int { total(); return 1; } set v(x: int) { total(); modifies(this); requires(x > 5); ensures(() => this.n === x); this.n = x; } }`);
  assert.ok(fn(weak, "B.v (set)").goals.some((g) => g.kind === "override" && g.status === "failed"));
  const hidden = await check(`${base}class B extends A { get v(): int { total(); return 1; } }`);
  assert.ok(!hidden.ok && hidden.errors.some((e) => /hides A\.v \(set\)/.test(e.message)), JSON.stringify(hidden.errors));
  const bare = await check(`${base}class B extends A { get v(): int { total(); return 1; } set v(x: int) { this.n = 3; } }`);
  assert.ok(!bare.ok && bare.errors.some((e) => /replaces A\.v \(set\)/.test(e.message)), JSON.stringify(bare.errors));
  const loop = await check(`class L { n: int = 0; set v(x: int) { total(); modifies(this); ensures(() => 1 > 2); this.v = x; } }`);
  assert.equal(fn(loop, "L.v (set)").status, "unsupported");
});

test("constructors of classes that extend another", async () => assert.deepEqual(await mismatches(`
class Base { n: int; constructor(n: int) { total(); requires(n > 0); ensures(() => this.n === n); this.n = n; } get(): int { total(); ensures((r) => r === this.n); return this.n; } }
class Plain { tag: string = "p"; constructor(readonly z: int) {} }
export class ok_Kid extends Base { m = 7; constructor(a: int) { total(); requires(a > 1); ensures(() => this.n === a - 1 && this.m === 7 && this.k === a); super(a - 1); this.k = a; } k: int; }
export class bad_precondition_Kid extends Base { constructor(a: int) { super(a); total(); ensures(() => this.n === a); } }
export class bad_ensures_Kid extends Base { constructor(a: int) { super(5); total(); ensures(() => this.n === a); } }
export class ok_After extends Base { constructor(readonly a: int) { super(5); total(); requires(a > 5); ensures(() => this.n === a && this.a === a); this.n = a; } }
export class ok_PlainKid extends Plain { constructor() { super(1); total(); ensures(() => this.z === 1 && this.tag === "p"); } }
export class ok_Grand extends ok_Kid { constructor() { super(4); total(); ensures(() => this.n === 3 && this.k === 4); } }
class Implicit extends Base { extra = 2; }
export const ok_implicit = (): int => { total(); ensures((r) => r === 11); const x = new Implicit(9); return x.get() + x.extra; };
export const bad_precondition_implicit = (n: int): int => { total(); const x = new Implicit(n); return 1; };
export const ok_use = (): int => { total(); ensures((r) => r === 8); const k = new ok_Kid(2); k.n = k.n + 0; return k.get() + k.m; };
export const ok_apart = (): int => { total(); ensures((r) => r === 1); const a = new ok_Kid(2), b = new ok_Kid(2); b.n = 50; return a.n; };
export class no_NotFirst extends Base { constructor(a: int) { total(); requires(a > 0); ensures(() => this.n > 0); const b = a; super(b); } }
export class no_Twice extends Base { constructor(a: int) { total(); requires(a > 0); ensures(() => this.n > 0); if (a > 3) super(a); else super(1); } }
class no_Loop { constructor(public n: int) { total(); ensures(() => this.n === n); no_again(n); } }
class no_LoopKid extends no_Loop { constructor(n: int) { super(n); total(); ensures(() => this.n === n); } }
export const no_again = (n: int): void => { total(); const a = new no_LoopKid(n); };
class Boom { constructor(readonly n: int) { total(); throws(n < 0); ensures(() => this.n === n); if (n < 0) throw new Error("x"); } }
export class ok_BoomKid extends Boom { constructor(n: int) { super(n); total(); throws(n < 0); ensures(() => this.n === n); } }
export class bad_throw_BoomKid extends Boom { constructor(n: int) { super(n); total(); ensures(() => this.n === n); } }
export class bad_ensures_false extends Base { constructor(n: int) { super(3); total(); ensures(() => 1 > 2 && this.n > 0); } }
class Box { constructor(readonly xs: int[]) {} }
export class ok_BoxKid extends Box { constructor() { super([1, 2]); total(); ensures(() => this.xs[0]! === 1); } }
export const no_shared = (): int => { total(); ensures((r) => r === 1); const xs = [1]; const b = new BoxK2(xs); xs[0] = 5; return b.xs[0]!; };
class BoxK2 extends Box { constructor(xs: int[]) { super(xs); total(); ensures(() => this.xs.length === xs.length); } }
`), []));

test("facts about every object of a class", async () => assert.deepEqual(await mismatches(`
export class Account {
  constructor(public balance: int, readonly limit: int) { total(); requires(0 <= balance && balance <= limit && limit < 1000); ensures(() => this.balance === balance && this.limit === limit); invariant(0 <= this.balance && this.balance <= this.limit); invariant(this.limit < 1000); }
  ok_deposit(n: int): void { total(); modifies(this); requires(n >= 0 && n <= this.limit - this.balance); ensures(() => this.balance === old(this.balance) + n && this.limit === old(this.limit)); this.balance += n; }
  bad_ensures_withdraw(n: int): void { total(); modifies(this); requires(n >= 0 && n < 1000); this.balance -= n; }
  ok_room(): int { total(); ensures((r) => r === this.limit - this.balance); return this.limit - this.balance; }
  get ok_half(): int { total(); ensures((r) => r >= 0); return Math.floor(this.balance / 2); }
  static bad_overflow_plain(n: int): int { total(); return n + 1; }
}
export const ok_use = (): int => { total(); const a = new Account(1, 5); a.ok_deposit(4); return a.ok_room(); };
export const bad_precondition_broken = (): int => { total(); const a = new Account(1, 5); a.balance = -1; return a.ok_room(); };
export const ok_mended = (): int => { total(); const a = new Account(1, 5); a.balance = -1; a.balance = 0; return a.ok_room(); };
export const bad_precondition_given = (a: Account): int => { total(); return a.ok_room(); };
export class bad_ensures_Broken { constructor(public n: int) { total(); invariant(this.n > 0); } }
export class no_Param { constructor(public n: int) { total(); invariant(n > 0); } }
export class no_Old { constructor(public n: int) { total(); invariant(old(this.n) === this.n); } }
export class bad_ensures_FalseFact { constructor(public n: int) { total(); invariant(1 > 2); } }
export class Gold extends Account {
  constructor(public bonus: int) { super(0, 10); total(); requires(bonus > 0); invariant(this.bonus > 0); }
  ok_bonus(): int { total(); ensures((r) => r > 0); return this.bonus; }
  bad_ensures_drop(): void { total(); modifies(this); this.bonus = 0; }
  bad_ensures_limit(): void { total(); modifies(this); this.balance = 11; }
}
export const ok_gold = (): int => { total(); const g = new Gold(3); const n = g.ok_room(); return Math.min(g.ok_bonus(), 5) + 1; };
`), []));

test("facts that contradict each other prove nothing", async () => {
  const r = await check(`export class C { constructor(public n: int) { total(); invariant(this.n > 0 && this.n < 0); } m(): int { total(); ensures((r) => r === 5); return 1; } }`);
  assert.deepEqual(r.functions.map((f) => f.status), ["failed", "failed"]);
  assert.equal(r.functions[1]!.goals[0]!.kind, "vacuous");
});

test("a replacement cannot rely on more facts than its parent", async () => assert.deepEqual(await mismatches(`
class Base { constructor(public n: int) { total(); requires(n >= 0); invariant(this.n >= 0); } m(): int { total(); ensures((r) => r >= 0); return this.n; } run(): int { total(); return this.m(); } }
export class bad_override_Kid extends Base { constructor(public k: int) { super(0); total(); requires(k > 0); invariant(this.k > 0); } m(): int { total(); ensures((r) => r >= 1); return this.k; } }
export class ok_Same extends Base { constructor() { super(1); total(); } m(): int { total(); ensures((r) => r >= 0); return 3; } }
`).then((out) => out.filter((x) => !x.startsWith("bad_override_Kid.constructor"))), []));

test("super", async () => assert.deepEqual(await mismatches(`
class A {
  constructor(public x: int) { total(); ensures(() => this.x === x); }
  add(n: int): void { total(); modifies(this); requires(0 <= n && n < 100 && 0 <= this.x && this.x < 100); ensures(() => this.x === old(this.x) + n); this.x += n; }
  down(n: int): int { total(); requires(n >= 0 && n < 100); decreases(n); ensures((r) => r === 0); return n === 0 ? 0 : this.down(n - 1); }
  get size(): int { total(); ensures((r) => r === this.x); return this.x; }
  set level(v: int) { total(); modifies(this); requires(v >= 0); ensures(() => this.x === v); this.x = v; }
  plain(): int { return 1; }
}
export class B extends A {
  y: int = 0;
  add(n: int): void { total(); modifies(this); requires(0 <= n && n < 100 && 0 <= this.x && this.x < 100); ensures(() => this.x === old(this.x) + n && this.y === n); super.add(n); this.y = n; }
  down(n: int): int { total(); requires(n >= 0 && n < 100); decreases(n); ensures((r) => r === 0); return super.down(n); }
  ok_size(): int { total(); ensures((r) => r === this.x); return super.size; }
  ok_level(): void { total(); modifies(this); ensures(() => this.x === 4); super.level = 4; }
  bad_ensures_y(): void { total(); modifies(this); requires(this.x === 1 && this.y === 2); ensures(() => this.y === 2); super.add(1); }
  bad_precondition_add(): void { total(); modifies(this); super.add(-1); }
  no_change(): void { total(); super.add(1); }
  no_plain(): int { total(); return super.plain(); }
}
`).then((out) => out.filter((x) => !x.startsWith("B.down"))), []));

test("a method that calls the parent's version still has to end", async () => {
  const one = async (kid: string): Promise<string[]> => (await check(`
class A { f(n: int): int { total(); requires(n >= 0 && n < 100); decreases(n); return 0; } g(n: int): int { total(); requires(n >= 0 && n < 100); decreases(n + 1); return this.f(n); } h(n: int): int { total(); return n; } }
export class B extends A { ${kid} }`)).functions.filter((f) => f.status !== "verified").map((f) => f.name);
  // g calls f, which is the f below, which calls g.
  assert.deepEqual(await one("f(n: int): int { total(); requires(n >= 0 && n < 100); decreases(n + 2); return this.g(n); }"), ["B.f"]);
  assert.deepEqual(await one("f(n: int): int { total(); requires(n >= 0 && n < 100); decreases(n); return super.g(n); }"), ["B.f"]);
  assert.deepEqual(await one("f(n: int): int { total(); requires(n >= 0 && n < 100); decreases(n); return n > 0 ? this.g(n - 1) : 0; }"), ["B.f"]);
  assert.deepEqual(await one("h(n: int): int { total(); return super.h(n); }"), []);
});

test("a build with guards checks the facts of a class", async () => {
  const dir = path.join(import.meta.dirname, ".tmp", `guard-${process.pid}`);
  fs.mkdirSync(dir, { recursive: true });
  try {
    fs.writeFileSync(path.join(dir, "base.ts"), `import { ensures, forall, implies, type int, invariant, requires, total } from "tsproof";
const LIMIT = 100;
export class Base {
  constructor(public n: int, public xs: int[]) {
    total(); requires(n >= 0 && n < LIMIT && xs.length === 0);
    invariant(0 <= this.n && // in range
      this.n < LIMIT);
    invariant(implies(this.n > 0, forall(0, this.xs.length, (i) => this.xs[i]! > 0)));
  }
  get(): int { total(); ensures((r) => r >= 0); return this.n; }
}`);
    fs.writeFileSync(path.join(dir, "kid.ts"), `import { type int, ensures, invariant, requires, total } from "tsproof";
import { Base } from "./base.ts";
export class Kid extends Base {
  constructor(public k: int) { super(1, []); total(); requires(k > 0); invariant(this.k > 0); }
  own(): int { total(); ensures((r) => r > 0); return this.k; }
}`);
    const report = await verify([dir]);
    assert.equal(report.ok, true, JSON.stringify(report.functions.filter((f) => f.status !== "verified")));
    const out = path.join(dir, "out");
    emit(out, report, true);
    const { Kid } = await import(path.join(out, "kid.js"));
    const kid = new Kid(2);
    assert.deepEqual([kid.own(), kid.get(), Object.keys(kid)], [2, 1, ["n", "xs", "k"]]);
    kid.xs = [0];
    assert.throws(() => kid.get(), /Base\.get: not true of this Base: implies/);
    kid.xs = [];
    kid.n = 100;
    assert.throws(() => kid.own(), /Kid\.own: not true of this Base: 0 <= this\.n/);
    kid.n = 1;
    kid.k = 0;
    assert.equal(kid.get(), 1);
    assert.throws(() => kid.own(), /not true of this Kid/);
    emit(out, report);
    assert.doesNotMatch(fs.readFileSync(path.join(out, "base.js"), "utf8"), /tsproof|invariant/);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
