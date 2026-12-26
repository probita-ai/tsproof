// Changing arrays and objects. Most of these try to make aliasing prove something false.
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { mismatches } from "./helpers.ts";
after(() => setTimeout(() => process.exit(), 50));

test("arrays", async () => assert.deepEqual(await mismatches(`
const set = (xs: int[], i: int, v: int): void => { total(); modifies(xs); requires(0 <= i && i < xs.length); ensures(() => xs.length === old(xs).length && xs[i]! === v); ensures(() => forall(0, xs.length, (k) => k === i || xs[k]! === old(xs)[k]!)); xs[i] = v; };
const same = (xs: int[]): int[] => { total(); ensures((r) => r.length === xs.length); return xs; };
const copy = (xs: readonly int[]): int[] => { total(); fresh(); ensures((r) => r.length === xs.length && forall(0, xs.length, (i) => r[i]! === xs[i]!)); return xs.slice(); };
const read = (xs: readonly int[]): int => { total(); requires(xs.length > 0); ensures((r) => r === xs[0]!); return xs[0]!; };
const both = (xs: int[], ys: readonly int[]): void => { total(); modifies(xs); requires(xs.length > 0 && ys.length > 0); ensures(() => xs[0]! === 1 && ys[0]! === old(ys)[0]!); xs[0] = 1; };

export const ok_literal = (): int => { total(); ensures((r) => r === 5); const xs = [1, 2]; xs[0] = 3; return xs[0]! + xs[1]!; };
export const ok_push = (): int => { total(); ensures((r) => r === 3); const xs: int[] = []; xs.push(1); xs.push(2); return xs[0]! + xs[1]!; };
export const ok_pop = (): int => { total(); ensures((r) => r === 2); const xs = [1, 2]; const x = xs.pop()!; return x; };
export const ok_alias = (): int => { total(); ensures((r) => r === 9); const xs = [1]; const ys = xs; ys[0] = 9; return xs[0]!; };
export const bad_ensures_alias = (): int => { total(); ensures((r) => r === 1); const xs = [1]; const ys = xs; ys[0] = 9; return xs[0]!; };
export const bad_ensures_aliasInObject = (): int => { total(); ensures((r) => r === 1); const xs = [1]; const o = { a: xs }; xs[0] = 9; return o.a[0]!; };
export const ok_swap = (xs: int[]): void => { total(); modifies(xs); requires(xs.length >= 2); ensures(() => xs[0]! === old(xs)[1]! && xs[1]! === old(xs)[0]!); const t = xs[0]!; xs[0] = xs[1]!; xs[1] = t; };
export const bad_ensures_swap = (xs: int[]): void => { total(); modifies(xs); requires(xs.length >= 2); ensures(() => xs[0]! === old(xs)[1]! && xs[1]! === old(xs)[0]!); xs[0] = xs[1]!; xs[1] = xs[0]!; };
export const bad_ensures_oldIsNotNow = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 0); ensures(() => xs[0]! === old(xs)[0]!); xs[0] = 4; };
export const bad_bounds_write = (xs: int[], i: int): void => { total(); modifies(xs); xs[i] = 1; };
export const bad_bounds_afterPop = (): int => { total(); const xs = [1]; const x = xs.pop(); return xs[0]!; };
export const bad_type_popEmpty = (xs: int[]): int => { total(); modifies(xs); const x = xs.pop()!; return x; };
export const bad_overflow_compound = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 0); xs[0]! += 1; };
export const bad_length_push = (xs: int[]): void => { total(); modifies(xs); xs.push(1); };
export const no_undeclared = (xs: int[]): void => { total(); requires(xs.length > 0); xs[0] = 1; };
export const no_undeclaredPush = (xs: int[]): void => { total(); xs.push(1); };
export const no_undeclaredAlias = (xs: int[]): void => { total(); requires(xs.length > 0); const ys = xs; ys[0] = 1; };

export const ok_call = (): int => { total(); ensures((r) => r === 7); const xs = [1, 2]; set(xs, 0, 5); return xs[0]! + xs[1]!; };
export const bad_ensures_callForgets = (): int => { total(); ensures((r) => r === 1); const xs = [1, 2]; set(xs, 0, 5); return xs[0]!; };
export const ok_callSeparate = (): int => { total(); ensures((r) => r === 8); const xs = [1], ys = [8]; both(xs, ys); return ys[0]!; };
export const bad_alias_callShared = (): void => { total(); const xs = [8]; both(xs, xs); };
export const bad_alias_callSharedName = (): void => { total(); const xs = [8]; const ys = xs; both(xs, ys); };
export const no_callUndeclared = (xs: int[]): void => { total(); requires(xs.length > 0); set(xs, 0, 1); };
export const no_resultMayAlias = (): int => { total(); const xs = [1]; const ys = same(xs); xs[0] = 2; return ys[0]!; };
export const ok_freshResult = (): int => { total(); ensures((r) => r === 1); const xs = [1]; const ys = copy(xs); xs[0] = 2; return ys[0]!; };
export const ok_changeFresh = (): int => { total(); ensures((r) => r === 1); const xs = [1]; const ys = copy(xs); ys[0] = 2; return xs[0]!; };
export const no_freshIsParameter = (xs: int[]): int[] => { total(); fresh(); return xs; };
export const no_freshIsModified = (xs: int[]): int[] => { total(); fresh(); modifies(xs); return xs; };
export const no_freshShared = (): { a: int[]; b: int[] } => { total(); fresh(); const xs = [1]; return { a: xs, b: xs }; };
export const no_freshHoldsParameter = (xs: int[]): { a: int[] } => { total(); fresh(); return { a: xs }; };
export const no_choose = (c: boolean): int => { total(); const xs = [1], ys = [2]; const zs = c ? xs : ys; xs[0] = 3; return zs[0]!; };
export const no_nested = (): int => { total(); const xs = [1, 2]; return xs.pop()! + xs.length; };
export const ok_store = (o: { a: int[] }, xs: int[]): void => { total(); modifies(o); o.a = xs; };

export const ok_fill = (n: int): int[] => { total(); fresh(); requires(n >= 0 && n < 100); ensures((r) => r.length === n && forall(0, n, (i) => r[i]! === 7)); return new Array<int>(n).fill(7); };
export const bad_length_negative = (n: int): int[] => { total(); fresh(); requires(n < 100); return new Array<int>(n).fill(7); };
export const ok_slice = (xs: readonly int[]): int[] => { total(); fresh(); requires(xs.length >= 3); ensures((r) => r.length === 2 && r[0]! === xs[1]!); return xs.slice(1, 3); };
export const ok_sliceNegative = (xs: readonly int[]): int[] => { total(); ensures((r) => implies(xs.length > 0, r.length === 1 && r[0]! === xs[xs.length - 1]!)); return xs.slice(-1); };
export const bad_ensures_slice = (xs: readonly int[]): int[] => { total(); ensures((r) => r.length === 2); return xs.slice(1, 3); };
export const ok_spread = (xs: readonly int[]): int[] => { total(); requires(xs.length < 9); ensures((r) => r.length === xs.length + 1 && r[xs.length]! === 4); return [...xs, 4]; };
export const ok_copyIsSeparate = (xs: int[]): int => { total(); modifies(xs); requires(xs.length > 0); ensures((r) => r === old(xs)[0]!); const ys = xs.slice(); xs[0] = 0; return ys[0]!; };
export const ok_assertOld = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 0); xs[0] = 3; assert(xs[0]! === 3 && old(xs).length === xs.length); };
export const bad_assert_old = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 0); xs[0] = 3; assert(old(xs)[0]! === 3); };
export const ok_reading = (): int => { total(); ensures((r) => r === 4); const xs = [1]; xs[0] = 4; return read(xs); };
`), []));

test("arrays in loops", async () => assert.deepEqual(await mismatches(`
export const ok_build = (n: int): int[] => { total(); fresh(); requires(n >= 0 && n < 1000); ensures((r) => r.length === n && forall(0, n, (i) => r[i]! === i)); const out: int[] = []; for (let i = 0; i < n; i++) { invariant(0 <= i && i <= n && out.length === i); invariant(forall(0, i, (k) => out[k]! === k)); decreases(n - i); out.push(i); } return out; };
export const ok_double = (xs: int[]): void => { total(); modifies(xs); requires(forall(0, xs.length, (i) => xs[i]! > -9 && xs[i]! < 9)); ensures(() => xs.length === old(xs).length && forall(0, xs.length, (i) => xs[i]! === 2 * old(xs)[i]!)); for (let i = 0; i < xs.length; i++) { invariant(0 <= i && i <= xs.length); invariant(forall(0, i, (k) => xs[k]! === 2 * old(xs)[k]!)); invariant(forall(i, xs.length, (k) => xs[k]! === old(xs)[k]!)); decreases(xs.length - i); xs[i] = 2 * xs[i]!; } };
export const ok_reverse = (xs: readonly int[]): int[] => { total(); fresh(); ensures((r) => r.length === xs.length && forall(0, xs.length, (i) => r[i]! === xs[xs.length - 1 - i]!)); const out: int[] = []; for (let i = xs.length; i > 0; i--) { invariant(0 <= i && i <= xs.length && out.length === xs.length - i); invariant(forall(0, out.length, (k) => out[k]! === xs[xs.length - 1 - k]!)); decreases(i); out.push(xs[i - 1]!); } return out; };
export const bad_ensures_loopForgets = (xs: int[]): void => { total(); modifies(xs); requires(xs.length > 2); ensures(() => xs[0]! === old(xs)[0]!); for (let i = 0; i < xs.length; i++) { invariant(0 <= i && i <= xs.length); decreases(xs.length - i); xs[i] = 5; } };
export const bad_ensures_loopForgetsAlias = (): int => { total(); ensures((r) => r === 1); const xs = [1, 1]; const ys = xs; for (let i = 0; i < 2; i++) { invariant(0 <= i && i <= 2); decreases(2 - i); ys[i] = 5; } return xs[0]!; };
export const bad_ensures_innerLoop = (): int => { total(); ensures((r) => r === 1); const xs = [1]; for (let i = 0; i < 2; i++) { invariant(0 <= i && i <= 2); decreases(2 - i); for (let j = 0; j < 1; j++) { invariant(0 <= j && j <= 1); decreases(1 - j); xs[0] = 5; } } return xs[0]!; };
export const ok_otherUntouched = (): int => { total(); ensures((r) => r === 7); const xs = [1, 2], ys = [7]; for (let i = 0; i < 2; i++) { invariant(0 <= i && i <= 2); decreases(2 - i); xs[i] = 5; } return ys[0]!; };
export const ok_lengthKept = (xs: int[]): void => { total(); modifies(xs); ensures(() => xs.length === old(xs).length); for (let i = 0; i < xs.length; i++) { invariant(0 <= i); decreases(xs.length - i); xs[i] = 5; } };
export const bad_ensures_lengthChanges = (n: int): int => { total(); requires(n >= 0 && n < 9); ensures((r) => r === 0); const xs: int[] = []; for (let i = 0; i < n; i++) { invariant(0 <= i && i <= n && xs.length <= i); decreases(n - i); xs.push(1); } return xs.length; };
export const no_growWhileLooping = (xs: int[]): void => { total(); modifies(xs); for (const x of xs) { xs.push(x); } };
export const no_repoint = (n: int): int => { total(); requires(n < 9); const keep = [0]; let cur = [1]; for (let i = 0; i < n; i++) { invariant(i >= 0); decreases(n - i); keep[0] = 5; cur = keep; } return cur[0]!; };
export const no_repointFromParameter = (xs: int[], n: int): int => { total(); requires(n < 9); const keep = [0]; let cur = xs; for (let i = 0; i < n; i++) { invariant(i >= 0); decreases(n - i); cur = keep; keep[0]! = i; } return 0; };
export const bad_decreases_grows = (): void => { total(); const xs = [1]; while (xs.length > 0) { decreases(xs.length); xs[0] = 2; } };
export const ok_drain = (xs: int[]): void => { total(); modifies(xs); ensures(() => xs.length === 0); while (xs.length > 0) { decreases(xs.length); xs.pop(); } };
`), []));

test("objects", async () => assert.deepEqual(await mismatches(`
interface Account { balance: int; readonly id: int }
interface Box { items: int[]; size: int }
const zero = (a: Account): void => { total(); modifies(a); ensures(() => a.balance === 0 && a.id === old(a.id)); a.balance = 0; };
const move = (from: Account, to: Account, n: int): void => { total(); modifies(from, to); requires(0 < n && n <= from.balance && to.balance >= 0 && to.balance < 1000 && n < 1000); ensures(() => from.balance === old(from.balance) - n && to.balance === old(to.balance) + n); from.balance -= n; to.balance += n; };

export const ok_update = (a: Account, b: Account): int => { total(); modifies(a); ensures((r) => r === old(b.balance)); a.balance = 0; return b.balance; };
export const bad_alias_update = (): void => { total(); const a: Account = { balance: 5, id: 1 }; move(a, a, 1); };
export const ok_move = (): int => { total(); ensures((r) => r === 7); const a: Account = { balance: 5, id: 1 }, b: Account = { balance: 5, id: 2 }; move(a, b, 2); return b.balance; };
export const ok_alias = (): int => { total(); ensures((r) => r === 0); const a: Account = { balance: 5, id: 1 }; const b = a; zero(a); return b.balance; };
export const bad_ensures_alias = (): int => { total(); ensures((r) => r === 5); const a: Account = { balance: 5, id: 1 }; const b = a; zero(a); return b.balance; };
export const no_undeclared = (a: Account): void => { total(); a.balance = 1; };
export const no_inner = (o: { a: Account }): void => { total(); modifies(o); o.a.balance = 1; };
export const no_freshlyShared = (a: Account): { a: Account } => { total(); fresh(); return { a }; };
export const ok_spreadIsCopy = (a: Account): int => { total(); ensures((r) => r === a.balance); const b = { ...a }; b.balance = 1; return a.balance; };
export const bad_ensures_spreadIsShallow = (xs: int[]): int => { total(); ensures((r) => r === 1); const a = { items: [1], size: 1 }; const b = { ...a }; b.items[0] = 2; return a.items[0]!; };
export const bad_ensures_loop = (a: Account): void => { modifies(a); ensures(() => a.balance === old(a.balance)); let i = 0; while (i < 3) { invariant(i >= 0); a.balance = i; i++; } };
export const ok_loopOtherField = (a: Account): void => { modifies(a); ensures(() => a.id === old(a.id)); let i = 0; while (i < 3) { invariant(i >= 0); a.balance = i; i++; } };
export const ok_box = (b: Box): void => { total(); modifies(b); ensures(() => b.size === 0 && b.items.length === old(b.items).length); b.size = 0; };
export const no_boxItems = (b: Box): void => { total(); modifies(b); b.items.push(1); };
export const bad_overflow_field = (a: Account): void => { total(); modifies(a); a.balance++; };
`), []));
