# tsproof

Contracts for TypeScript, checked by proof: a verifier built on the TypeScript compiler API and Z3.

You say what a function needs and what it promises. `tsproof` proves the promise for every allowed input, or shows you an input that breaks it.

[Documentation](https://probita-ai.github.io/tsproof/) · [Guide for AI agents](docs/agents.md) · [JSON format](docs/json.md) · [Roadmap](docs/roadmap.md)

> **Status: early (0.3).** It covers a subset of TypeScript and has not been independently reviewed. Anything outside the subset is refused, not guessed at.

## Try it

Needs Node 22.18 or later.

```sh
npm install --save-dev tsproof
```

```ts
// max.ts
import { ensures, type int, total } from "tsproof";

export const max = (a: int, b: int): int => {
  total();
  ensures((r: int) => r >= a && r >= b);
  ensures((r: int) => r === a || r === b);
  return a < b ? a : b; // wrong way round
};
```

```console
$ npx tsproof check max.ts
✗ not proved  max  1/2 goals, total  max.ts:4:20
    ✗ ensures: r >= a && r >= b
      max.ts:6:23, for the return on line 8
      counterexample: a = -1, b = 0, result = -1
```

Fix the comparison and it reports `✓ verified`. More in [examples/verified](examples/verified), including binary search and an in-place sort, and [examples/broken](examples/broken).

## Commands

| Command | What it does |
| --- | --- |
| `tsproof check src` | Proves every contract. Exit code 0 only if all of them hold. |
| `tsproof check src --tests found` | Also writes a failing test for each input that breaks a contract. |
| `tsproof build src --out dist` | Checks, then writes JavaScript with the contracts erased. Writes nothing if a proof fails. |
| `tsproof build src --out dist --guard` | Also makes exported functions check argument types and `requires` at run time. |
| `tsproof audit src` | Finds contracts that are too weak to notice a changed body. |
| `tsproof diff src --base main` | Fails if any contract is weaker than at a git ref. |

Options: `--json`, `--github` (annotations for GitHub), `--verbose`, `--jobs N`, `--no-cache`, `--timeout MS`, `--second CMD`, `--dump-smt DIR`, `--version`. Exit codes: 0 passed, 1 not passed, 2 could not run.

Goals are solved in parallel, and proofs are remembered in `node_modules/.cache/tsproof`, so only what changed is proved again. For a release, use `--no-cache` to prove everything from scratch.

## Writing contracts

Contracts are ordinary function calls at the top of a function or class method, so your editor and compiler already understand them.

| Contract | Meaning |
| --- | --- |
| `requires(p)` | Callers must prove `p`. The body may rely on it. |
| `ensures((r: T) => p)` | `p` holds for the returned value `r`. `T` is the return type of the function, or the `T` in `Promise<T>`. See [the result](#the-type-of-the-result). |
| `throws(p)` | The function throws exactly when `p` holds of its arguments. See [below](#functions-that-throw). |
| `total()` | The function always terminates. |
| `decreases(n)` | An integer that never goes below 0 and falls on each loop pass or recursive call. Not needed for `for...of`. |
| `invariant(p)` | Holds every time a loop condition is evaluated. Goes first in the loop body. In a constructor or a returned function, holds between calls. |
| `modifies(x)` | The function may change `x`, an array, object, `Map` or `Set` parameter, or `this`. |
| `old(x)` | The value of `x` when the function was called. |
| `fresh()` | The returned array, object, `Map` or `Set` is new, so callers may change it. |
| `assert(p)` | Prove `p` here, then use it. |
| `spec()` | A proof-only function that contracts can call. |
| `index()` | Position of the current item in a `for...of` loop. In an `invariant`, the number of items already handled. In `for (const [i, x] of xs.entries())`, `i` means the same. |
| `forall(lo, hi, (i) => p)`, `exists(…)`, `implies(p, q)` | For use inside contracts. |
| `forall(map, (key) => p)`, `exists(map, …)` | The same over the keys of a `Map` or dictionary, or the items of a `Set`. |
| `calls(f)` | How often `f`, a function given as a parameter, has been called so far. See [functions that return functions](#functions-that-return-functions). |
| `equal(a, b)` | `a` and `b` have the same contents, however deep. `NaN` equals `NaN`. In code, use `isEqual(a, b)` from `tsproof/std`. |
| `sameItems(a, b)` | Two arrays hold the same items, each as often, in any order. For `number`, 0 and -0 are different items. Works for simple items, and objects without optional fields. |
| `assume(p)`, `trusted()` | Accept a fact, or a whole function, without proof. Always listed in the report. |

Without `total()`, a postcondition means "if this returns, then…".

### `int` and `number`

- `number` is a real IEEE double, so `NaN`, infinities and rounding all count. `r >= a` is false when `a` is `NaN`, and the proof will say so.
- `int` is an integer that doubles hold exactly. Every `+`, `-` and `*` must be proved to stay within ±(2^53 - 1), and divisors must be proved non-zero. Divide with `Math.floor(a / b)`, `Math.trunc` or `Math.ceil`. Bitwise operators work on `int` and cut it to 32 bits first, as JavaScript does, so `a | 0` changes large values.

The two don't mix, apart from literals. Inside contracts, `int` arithmetic is exact and unbounded.

### Changing arrays and objects

A function may change what it made itself, and the parameters it lists in `modifies`. Callers then know only what `ensures` says about them.

```ts
export const pay = (from: Wallet, to: Wallet, amount: int): void => {
  total();
  modifies(from, to);
  requires(amount > 0 && amount <= from.coins);
  requires(to.coins >= 0 && to.coins + amount <= Number.MAX_SAFE_INTEGER);
  ensures(() => from.coins === old(from.coins) - amount && to.coins === old(to.coins) + amount);
  from.coins -= amount;
  to.coins += amount;
};
```

If `from` and `to` were the same wallet, the promise would be false. So every caller has to show that a changed argument is not also passed as another one.

### Copying, comparing and merging objects

`{ ...a }` copies one level and `structuredClone(a)` copies everything. `isEqual(a, b)` from `tsproof/std` compares the contents in code, and `equal(a, b)` says the same in a contract.

```ts
import { ensures, equal, fresh, type int, old, total } from "tsproof";
import { isEqual } from "tsproof/std";

interface Settings { font: { size: int; bold: boolean }; tags: string[] }

export const enlarge = (s: Settings, size: int): Settings => {
  total();
  fresh();
  ensures((r: Settings) => r.font.size === size && equal(r.tags, s.tags));
  ensures(() => equal(s, old(s)));
  const copy = structuredClone(s);
  copy.font.size = size;
  return copy;
};

export const unchanged = (a: Settings, b: Settings): boolean => {
  total();
  ensures((r: boolean) => r === equal(a, b));
  return isEqual(a, b);
};
```

A field that is missing counts as equal to one that is `undefined`, and 0 as equal to -0. `isEqual` does not work on class instances, on values of unknown type, or on a type parameter `T`.

To merge, write `{ ...a, ...b }`. If a field of `b` may be missing, write out what happens then, as in `{ ...a, size: b.size ?? a.size }`. For dictionaries, the library has `assign`, `assignWith`, `defaults`, `merge` and `defaultsDeep`. The last two go two levels deep.

### Class methods

Methods can have contracts that mention `this`. A method that overrides one with a contract needs its own, and it must accept every call the original accepts and promise at least as much. Static methods, getters, setters and constructors can have contracts too. Write `x.level = x.level + 1` instead of `x.level += 1` when `level` has a setter. Contracts can't use a getter.

```ts
export class Wallet {
  readonly limit: int;

  constructor(public coins: int) {
    total();
    requires(0 <= coins && coins <= 1000);
    ensures(() => this.coins === coins && this.limit === 1000);
    this.limit = 1000;
  }
}
```

After `new Wallet(10)`, callers know what the constructor promises. A constructor that does nothing but store its parameters needs no contract. In a class that extends another, `super(…)` comes first, right before or after the contract, and what the parent's constructor promises is then known. A class without a constructor uses its parent's. `super.method()` runs the parent's version, and what that promises is known.

To say something about every object of a class, write `invariant` in its constructor. The constructor must make it true, every method with a contract can rely on it, and every method that changes the object must keep it, so none of them has to repeat it:

```ts
export class Account {
  constructor(public balance: int) {
    total();
    requires(0 <= balance && balance <= 1000);
    invariant(0 <= this.balance && this.balance <= 1000);
  }

  withdraw(n: int): void {
    total();
    modifies(this);
    requires(0 <= n && n <= this.balance);
    ensures(() => this.balance === old(this.balance) - n);
    this.balance -= n;
  }
}
```

Fields can also be changed from outside, so callers prove the facts before each call. A function that is given an `Account` therefore needs them in its own `requires`. A child class has the facts of its parent and can add more, but then it can't replace a method of the parent that has a contract, because callers of the parent don't know the new facts. After catching an error from a method that changes its object, the facts are no longer known. An async method has to make them true again by the time it ends, but other code may see the object while they are not, during an `await`.

### Functions that throw

Without `throws`, every `throw` must be proved unreachable. With it, the function must throw when the condition holds, and only then:

```ts
export const withdraw = (balance: int, amount: int): int => {
  total();
  requires(balance >= 0);
  throws(amount <= 0 || amount > balance);
  ensures((r: int) => r === balance - amount && r >= 0);
  if (amount <= 0 || amount > balance) throw new RangeError("cannot withdraw this much");
  return balance - amount;
};

export const tryWithdraw = (balance: int, amount: int): int => {
  total();
  requires(balance >= 0);
  ensures((r: int) => r === (0 < amount && amount <= balance ? balance - amount : balance));
  try { return withdraw(balance, amount); } catch { return balance; }
};
```

A caller has to rule the condition out, catch the error, or have a `throws` of its own. After a `catch`, tsproof knows what was changed before the error, but not what the error was.

### The type of the result

Write the return type of the function in `ensures((r: int) => …)`. TypeScript can't work it out there, so without it `r` is `any`: your editor can't complete its fields, and doesn't notice that `r === "a"` can never hold for an `int`. tsproof refuses a type that isn't the return type. For a type guard, the type is `boolean`.

Contracts without the type still work, and are proved for the real return type either way.

### Data from outside

Take data that could be anything as `unknown`, and write a type guard for it. Using the value as a `User` is then proved from what the guard promises, field by field, so a forgotten check is found:

```ts
interface User {
  name: string;
  age: int;
}

export const isUser = (x: unknown): x is User => {
  total();
  ensures((r: boolean) => implies(r, typeof x === "object" && x !== null && "name" in x && typeof x.name === "string"));
  ensures((r: boolean) => implies(r, typeof x === "object" && x !== null && "age" in x && typeof x.age === "number" && Number.isSafeInteger(x.age)));
  return typeof x === "object" && x !== null && "name" in x && typeof x.name === "string"
    && "age" in x && typeof x.age === "number" && Number.isSafeInteger(x.age);
};

const label = (user: User): string => {
  total();
  return `${user.name} (${user.age})`;
};

export const labelOf = (data: unknown): string => {
  total();
  return isUser(data) ? label(data) : "unknown";
};
```

A value checked this way can be read but not changed, because other code may still have it. It may also have more fields than the guard looked at, so it can't be compared with `isEqual`, or copied with `{ ...user }` or `structuredClone(user)`. That is refused in the same function, and in every function that such a value can reach. Write out the fields instead, as in `{ name: user.name, age: user.age }`, which also gives you an object that you can change, copy and pass on. The best place is a function of its own that takes the unknown value and returns the new object, marked `fresh()`. An array works the same way. After a guard for `User[]`, you can pass the array to a function that takes `readonly User[]`:

```ts
const isUsers = (x: unknown): x is User[] => {
  total();
  ensures((r: boolean) => implies(r, Array.isArray(x) && x.every((u: unknown) =>
    typeof u === "object" && u !== null && "name" in u && typeof u.name === "string"
      && "age" in u && typeof u.age === "number" && Number.isSafeInteger(u.age))));
  return Array.isArray(x) && x.every((u: unknown) =>
    typeof u === "object" && u !== null && "name" in u && typeof u.name === "string"
      && "age" in u && typeof u.age === "number" && Number.isSafeInteger(u.age));
};

const oldest = (users: readonly User[]): int => {
  total();
  ensures((r: int) => forall(0, users.length, (i) => users[i]!.age <= r));
  let most = 0;
  for (const user of users) {
    invariant(forall(0, index(), (i) => users[i]!.age <= most));
    if (user.age > most) most = user.age;
  }
  return most;
};

export const oldestOf = (data: unknown): int => {
  total();
  return isUsers(data) ? oldest(data) : 0;
};
```

Items can be objects with known fields, `string`, `number`, `boolean`, `int`, or arrays of `string`, `number` or `boolean`. For deeper nesting, go through the items yourself.

### Generic functions

A generic function is proved once, for every type. Each caller gets the contract with its own type filled in.

```ts
export const last = <T>(xs: readonly T[], otherwise: T): T => {
  total();
  ensures((r: T) => r === (xs.length === 0 ? otherwise : xs[xs.length - 1]!));
  return xs.length === 0 ? otherwise : xs[xs.length - 1]!;
};
```

In a contract, `===` on a `T` means "the same value", with the same contents. Code can't use `===` or `typeof` on a `T`, because the answer depends on the type. Take a function that compares instead, such as `same: (a: T, b: T) => boolean`. The type filled in can't include `null` or `undefined`. It also can't be a union like `A | B` where an `A` and a `B` can have the same contents, such as two classes with the same fields. A contract also refuses to pass a value like `{ kind }` as such a `T` when it can't tell which alternative it is; use `equal(...)` directly there. For `number`, the same value means what `Object.is` says: 0 and -0 differ, and `NaN` is the same as itself.

### Functions that return functions

Give the returned function a contract of its own, and its callers can rely on that:

```ts
export const atLeast = (limit: int): ((x: int) => boolean) => {
  total();
  return (x: int): boolean => {
    total();
    ensures((r: boolean) => r === (x >= limit));
    return x >= limit;
  };
};

export const allAdults = (ages: readonly int[]): boolean => {
  total();
  ensures((r: boolean) => r === forall(0, ages.length, (i) => ages[i]! >= 18));
  const adult = atLeast(18);
  return ages.every((age) => adult(age));
};
```

It can also keep something between calls. `old(…)` is then the value before this call, `invariant` says what is always true between calls, and `ensures` in the outer function says how it starts:

```ts
export const ticketsFrom = (first: int): (() => int) => {
  total();
  requires(0 <= first && first < 1000);
  ensures(() => next === first);
  let next = first;
  return (): int => {
    total();
    invariant(0 <= next && next <= 1000);
    ensures((r: int) => r === old(next) && next === Math.min(old(next) + 1, 1000));
    const ticket = next;
    if (next < 1000) next++;
    return ticket;
  };
};

export const second = (): int => {
  total();
  ensures((r: int) => r === 8);
  const take = ticketsFrom(7);
  const a = take();
  const b = take();
  return b;
};
```

`calls(f)` counts the calls of a function parameter. With it, `once` in the library is proved to call its function at most one time. It only counts calls written in this function and the one it returns, so there `f` can't be passed on. A call inside what is assigned to, as in `xs[f(0)] = 1`, is refused: put its result in a `const` first.

- The returned function is written at the single `return`, at the end. Without a contract, it must be one expression.
- A function that keeps nothing and accepts every input is like any other: you can pass it on. One that keeps something, or has a `requires`, can only be called, and if it keeps something that changes, each call is a statement of its own, such as `const a = take();`.
- It can keep simple values, functions, arrays, `Map`s, `Set`s and objects with simple fields. An array or object that it returns must then be `fresh()`.
- What you give to a function that returns one must not change later: pass `xs.slice()` and not `xs`.
- It can't be async or a method, and can't use `throws`, `modifies` or `this`.

## Proved utilities

`tsproof/std` has 204 small functions for integers, numbers, arrays, strings, objects used as dictionaries, values of unknown type and other functions. Those that only move items around, or that take a function to compare them, work on arrays of any type. Most others work on `int[]`. Each one is proved to do what its contract says, for every allowed input, except `isEqual`, whose code is tested instead.

```ts
// Load everything.
import * as std from "tsproof/std";
std.sum([3, 4, 5]); // 12

// Load only the functions you name.
import { clamp, groupBy } from "tsproof/std";
clamp(15, 0, 10); // 10

// Load one group.
import * as array from "tsproof/std/array";
import { mapValues } from "tsproof/std/object";
import { meanBy } from "tsproof/std/number";

// In a CommonJS file.
const { chunk } = require("tsproof/std");
```

They run as plain JavaScript and load nothing else, and you can use them with or without contracts of your own. In a verified function, you can rely on everything they promise. The groups are `int`, `number`, `array`, `object`, `unknown`, `sorted`, `string`, `callback`, `returned` and `nested`.

[See every function and its contract](https://probita-ai.github.io/tsproof/), or read the [same list as Markdown](std/README.md). What a function `requires` is proved for verified callers but not checked at run time.

## Beyond proving

Three things a passing proof does not tell you:

**Is the contract worth anything?** `check` fails if every possible result would satisfy the contract, or if no input meets its `requires`. `audit` goes further. It makes small changes to each body, such as `>` to `<`, and proves it again. If the changed body still passes but returns something different, the contract has a hole:

```console
✗ pick  0/2 changes caught, 1 harmless
    a > b: '>' to '<' still satisfies the contract
      yet results differ for a = 0, b = -1
```

**Did someone weaken it to get a pass?** This matters when an AI agent writes both the code and the contract. `diff` asks the solver, not a text comparison, so rewording a contract is fine and loosening it is not. Making a function generic is fine too, if its old callers are still promised as much. It also flags a removed `total()` and an added `assume` or `trusted`. Run it in CI against your main branch.

**What if the caller isn't checked?** Proofs cover verified callers only. `--guard` protects exported functions from everyone else. A guard runs its `requires` in full on each call, so one with nested `forall` can cost more than the function itself. Guards use ordinary JavaScript arithmetic.

## In CI and your editor

This workflow checks every push, and on pull requests also fails if a contract got weaker. Problems appear on the lines they concern.

```yaml
name: Proofs
on: [push, pull_request]
permissions:
  contents: read
jobs:
  tsproof:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
      - uses: actions/setup-node@v7
        with: { node-version: 24 }
      - run: npm ci
      - uses: probita-ai/tsproof@v0.2.0
        with:
          paths: src
```

The [VS Code extension](editors/vscode) shows which functions are proved, and what breaks the others, each time you save. It isn't on the Marketplace yet, so you build it from this repository.

## What is supported

- **Values:** `int`, `number`, `boolean`, `string`, plain records, arrays of any of these (also nested), optional fields, `null` and `undefined`, `Map` and `Set` with `int`, `string` or `boolean` keys, literal types, unions, and class instances.
- **Operators:** arithmetic, comparison, `&&`, `||`, `!`, `??`, `?.`, `? :`, `typeof`, and `&`, `|`, `^`, `~`, `<<`, `>>` and `>>>` on `int`.
- **Statements:** `let` and `const`, `if`, `switch`, `while`, `for`, `for...of` over arrays, `array.entries()`, a `Map` or a `Set`, `break`, `continue`, `throw` with a built-in error, `try` with `catch` but not `finally`, destructuring with defaults, and assignment to variables, array items and fields.
- **Objects:** `new` for your own classes (see [class methods](#class-methods)), copying and merging with `{ ...a, ...b }`, deep copies with `structuredClone(x)`, and comparing with `isEqual` from the library. A deep copy is refused for class instances and functions, which it does not keep, and where two parts could be the same object, because they would be in the copy too.
- **`Map` and `Set`:** `get`, `has`, `set`, `add`, `delete`, `clear` and `size`. `new Map(other)`, `new Set(items)`, `[...set]`, `[...map.keys()]` and `[...map.values()]` make copies and lists. Nothing is known about the order of the keys. The size of `new Set(items)` is known to be `items.length` if nothing is repeated, and otherwise only to be less. See [maps.ts](examples/verified/maps.ts).
- **Objects as dictionaries:** `Record<string, T>` and `{ [key: string]: T }`, with `o[key]`, `o.name`, `delete`, `in`, `Object.hasOwn`, `Object.keys`, `Object.values`, and `for...of` over `Object.entries(o)`. Every object already has names such as `toString`, so check `Object.hasOwn(o, key)` before reading a key that could be one of them. `for...in` is not supported.
- **Random values:** `Math.random()`, known only to be at least 0 and below 1, and `Math.floor(Math.random() * n)` as an `int`. What is proved holds for every outcome.
- **Calls:** recursion, functions and methods with contracts, some `Math` and `Number` functions, `slice`, `push` and `pop` on arrays, `sort` (below), `join` on `string[]`, `every`, `some`, `find`, `findIndex`, `map`, `filter` and `reduce` with an arrow function written in place, and most string methods (below).
- **Strings:** `<`, `<=`, `>`, `>=`, `includes`, `startsWith`, `endsWith`, `indexOf`, `lastIndexOf`, `charAt`, `charCodeAt`, `slice`, `replace` and `replaceAll` with two strings, `repeat`, `padStart`, `padEnd`, `split` by text that is not empty, `trim`, `trimStart`, `trimEnd`, and `toUpperCase` and `toLowerCase` on text that is proved to be ASCII. New text given to `replace` must be proved to have no `$`, which JavaScript treats specially. `String(x)`, `x.toString()` and `${x}` work for `int` and `boolean`. `parseInt(text, 10)` works on text that is proved to be 1 to 15 digits; `parseIntOr` from the library checks that for you.
- **Sorting:** `xs.sort((a, b) => a.key - b.key)`, or `b.key - a.key` to go down, where the key is an `int`, and `texts.sort()` for strings. Items that may be `undefined` are refused, because JavaScript puts those last without asking the function.
- **Whole numbers and fractions:** `int` and `number` are not mixed, except that a length can be used among numbers, as in `total / xs.length`. `Math.round`, `Math.floor`, `Math.ceil` and `Math.trunc` work on both, and `Object.is` compares two values of type `number`.
- **Values of unknown type:** a parameter can be `unknown`. `typeof`, `Array.isArray` and `===` against a simple value tell what it is, and a function can be a type guard (`x is string`). A guard is never trusted: using the value as a string is proved from the guard's contract. Callers can pass simple values, but not objects or an `int` that isn't written out. After `Array.isArray(x)` you can read its items, and after a test that it is an object, `"name" in x` lets you read `x.name`; each is again of unknown type. A `number` that passed `Number.isSafeInteger` can be used as an `int`. See [data from outside](#data-from-outside). `x instanceof C` works for built-in classes such as `Date`, `Map` and `Error`, and for your own. It says nothing about the fields, so `x.message` still needs its own test. `Number(x)` works on anything but an object; what it makes of a text is not known, only that it is always the same. `Object.hasOwn` and `Object.keys` don't work on unknown objects, and `instanceof` doesn't work on values of a known type.
- **Async functions:** with a contract about the value they resolve to, and `await` on a direct call of another async function that has one. `const [a, b] = await Promise.all([load(1), load(2)])` works for calls that only take simple values. `throws` covers rejection. Other code runs during an `await` and could change any array or object that was passed in, or `this`, so after it nothing is known about their contents: check again before relying on them. In such a function, give each awaited value a name of its own, and loop with an index instead of `for...of`. A result that is an array or object must be `fresh()`. Calls without `await` are refused.
- **Generic functions:** proved once for every type (see [above](#generic-functions)). Generic interfaces and type aliases work too, but not generic classes.
- **Functions as parameters:** a parameter can be a function that returns any of these values, and takes any number of them. Contracts can call it. Callers pass an arrow function, or the name of a `total()` function that has a contract.
- **Functions as results:** with a contract of their own, and with variables that they keep between calls (see [above](#functions-that-return-functions)).

Not supported, and reported as an error if used in a verified function: changing an array, `Map` or object that is inside another one that was passed in, or inside an array or `Map` (replace it instead, as in `xs[i] = { ...xs[i]!, price: 1 }` or put a changed copy in its place), `Map` keys that are `number` or objects, other closures, such as a function kept in a variable, an array or an object, a call to one of your functions inside an arrow given to an array method (`reduce` allows it), `map`, `filter`, `find` and `reduce` in contracts, generators, generic classes, `...rest` when destructuring, calls in optional chains, `finally`, using the value that was caught, bitwise operators on `number`, and calls to functions with no contract. The [roadmap](docs/roadmap.md) lists what is planned.

## What a pass relies on

- tsproof's model of JavaScript. The tests compare its operators with the real engine, and random programs with what it proves about them, but the translation itself is not proved.
- Z3, the TypeScript compiler and your JavaScript engine.
- Your contracts. A proof shows that code meets its contract, not that the contract says what you meant. Inside a contract, an item outside the array, `x!` where `x` is `undefined` or `null`, a value used as a type that it doesn't have, and a division by zero stand for some value of the expected type, and nothing says which, not for `undefined` or `NaN`. Check first, as in `xs.length > 0 && xs[0] === 5` or `r !== undefined && r > 0`.
- Everything listed as `assume` or `trusted`. A trusted function must list everything it changes in `modifies`.
- `isEqual` from `tsproof/std`, if you use it. It works on every type, which no contract can describe, so its code is tested and not proved. The report lists each use of it with what is assumed.
- Different arrays and objects for different parameters, if the function changes one of them. For `(xs: int[], ys: int[])` with `modifies(xs)`, a call `f(a, a)` also changes `ys`, and the proof doesn't cover that. tsproof refuses such calls in verified code, but can't see other callers. Pass a copy.
- Functions passed to verified code. tsproof checks the ones that verified code passes. Any other caller must pass a function that has no side effects, does not throw, and gives the same result for the same input. A function that you get from verified code may keep what you gave it, so don't change that afterwards.
- Ordinary conditions at run time: enough stack and memory, no replaced built-ins such as `Math.max`, no code that changes the prototype of a class or what `instanceof` means for it, no getters or proxies posing as plain data, no arrays with holes (`every` skips them), and arguments of the declared types (or `--guard`). An object that is copied with `{ ...x }` or `structuredClone(x)`, or compared with `isEqual`, must have its declared fields itself, as ordinary fields and not from its class, and no others. An array copied with `structuredClone` must have nothing but its items. tsproof follows values that passed a type guard through your verified code and refuses to copy them. It can't see what other callers and `trusted` functions pass on, and `--guard` does not check it.

If Z3 can't decide a goal in time, the result is "not proved" with exit code 1, never a pass. Each release uses one exact version of Z3. A stronger `invariant`, or an `assert` as a stepping stone, usually helps.

tsproof depends on one exact version of Z3, and each run shows the version it used, in case an override in your project changed it.

To rely less on Z3, `tsproof check src --second "cvc5 --arrays-exp"` asks another solver to confirm each proof. You install that solver yourself, and any program that reads an SMT-LIB file and prints `sat`, `unsat` or `unknown` works. The run fails if the two disagree. Goals that the second one can't decide still count as proved, and the summary says how many there were. With cvc5 1.5.0 and a limit of 5 seconds, 583 of the 1,019 goals that `tsproof/std` had in 0.3.0 were confirmed and none were disputed.

## Development

```sh
npm install
npm test
```

`src/frontend.ts` reads contracts, `src/exec.ts` runs functions symbolically, `src/vcgen.ts` collects the goals, and `src/solver.ts` asks Z3. `npm run docs` and `npm run site` write the documentation from the source. `npm run test:vscode` tries the extension in your own VS Code. `test/soundness.test.ts` holds wrong programs that must never pass; add one whenever you extend the subset. `npm run fuzz` writes random functions, runs them, and reports any proof or counterexample that the real run contradicts. It prints a seed, and `node scripts/fuzz.ts --seed N` repeats a run. When you add syntax, teach it to `scripts/fuzz.ts` too.

To release, run `npm version minor` (or `patch`) on a branch without tagging (`--no-git-tag-version`), merge it, then push a tag such as `v0.3.0` from `main`. A workflow runs the tests and publishes that version to npm.

## License

Apache-2.0
