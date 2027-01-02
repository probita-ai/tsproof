# Guide for AI coding agents

How to write code that `tsproof` can prove, and what to do when a proof fails. People can use it too.

## The rule that matters most

**Do not weaken a contract to make a proof pass.** Unless the user asks for it, never:

- remove or loosen an `ensures`
- add or tighten a `requires`
- add `assume` or `trusted`
- remove `total`, `invariant` checks that found a problem, or the contract itself

A failed proof usually means the code is wrong. If you believe the contract is wrong, stop and tell the user why, with the counterexample.

Before you finish, run both commands. The second compares your contracts with the starting point and fails if any got weaker.

```sh
npx tsproof check src
npx tsproof diff src --base HEAD
```

## Steps for a new function

1. Write the contract first. Say what callers must supply (`requires`) and what they get (`ensures`). Give the result its type, the return type of the function: `ensures((r: int) => r >= 0)`. Without it `r` is `any`, and the compiler can't find mistakes in the contract.
2. Add `total()` unless the function may run forever.
3. Write the body using only the supported subset listed in the README.
4. Run `npx tsproof check <file> --json` and fix what it reports.
5. Run `npx tsproof audit <file>`. If a changed body still passes, the contract says too little, so strengthen it.

A good postcondition says what the result **is**, not just something true about it. For `max`, `r >= a && r >= b` also allows returning infinity. Adding `r === a || r === b` settles it.

## Choosing invariants

An invariant is what is true each time the loop condition is checked. After the loop, tsproof knows only the invariants and that the condition is false. So ask: *what do I need at the end, and what is the version of that for a loop that is part way through?*

| At the end you need | Part way through |
| --- | --- |
| `forall(0, xs.length, …)` | `forall(0, i, …)` |
| `out.length === xs.length` | `out.length === i` |
| `total === sumTo(xs, xs.length)` | `total === sumTo(xs, i)` |

Nearly every index loop also needs the range of the index: `invariant(0 <= i && i <= xs.length)`. In a `for...of` loop, use `index()` as `i`.

Everything a loop changes is forgotten unless an invariant mentions it, including the contents of arrays and objects.

## Array methods that take a function

`every`, `some`, `find`, `findIndex`, `map` and `filter` need no invariant. Write the function in place, as one expression:

```ts
export const positive = (xs: readonly int[]): int[] => {
  total();
  fresh();
  ensures((r: int[]) => forall(0, r.length, (i) => r[i]! > 0));
  ensures((r: int[]) => forall(0, xs.length, (i) => implies(xs[i]! > 0, exists(0, r.length, (j) => r[j]! === xs[i]!))));
  return xs.filter((x) => x > 0);
};
```

`every` and `some` also work in contracts, for example `requires(xs.every((x) => x < 100))`. After `filter`, tsproof knows which values are kept, but not how many times each appears.

`reduce` is a loop, so what you need about the total goes in an `invariant` at the start of its function. There, `index()` is the number of items done:

```ts
export const highest = (xs: readonly int[]): int => {
  total();
  ensures((r: int) => forall(0, xs.length, (i) => xs[i]! <= r));
  return xs.reduce((m, x) => {
    invariant(forall(0, index(), (i) => xs[i]! <= m));
    return Math.max(m, x);
  }, 0);
};
```

## Functions as parameters

Call the parameter in the contract as you do in the code:

```ts
export const any = (xs: readonly int[], test: (x: int) => boolean): boolean => {
  total();
  ensures((r: boolean) => r === exists(0, xs.length, (i) => test(xs[i]!)));
  for (const x of xs) {
    invariant(forall(0, index(), (i) => !test(xs[i]!)));
    if (test(x)) return true;
  }
  return false;
};

export const anyAbove = (xs: readonly int[], limit: int): boolean => {
  total();
  ensures((r: boolean) => r === exists(0, xs.length, (i) => xs[i]! > limit));
  return any(xs, (x) => x > limit);
};
```

A function you pass must be safe for **every** input, because the receiver may call it with anything. So `(x) => x + 1` is not proved: it overflows for the largest integer. Limit the value first, as in `(x) => Math.min(x, 1000) + 1`. To call your own functions, pass one by name instead of calling it inside an arrow.

## Functions that return functions

Write the returned function at the end, with its own contract. Say what it keeps between calls in an `invariant`, and how that starts in an `ensures` of the outer function:

```ts
export const limited = (most: int): (() => boolean) => {
  total();
  requires(most >= 0);
  ensures(() => left === most);
  let left = most;
  return (): boolean => {
    total();
    invariant(left >= 0);
    ensures((r: boolean) => r === (old(left) > 0));
    ensures(() => left === (old(left) > 0 ? old(left) - 1 : 0));
    if (left === 0) return false;
    left--;
    return true;
  };
};
```

In the report, the returned function is called `limited()`. An `invariant` that fails with "holds when the function is made" is wrong for the starting values. Callers don't see the variables, only what the contracts say about them, so say in `ensures` how each one changes. Write each call as a statement of its own: `const a = next();`, not `next() + next()`. To prove how often a function parameter is called, use `calls(f)`.

## Generic functions

Inside a generic function, a `T` can only be moved around: stored, returned, or passed on. Don't use `===`, `typeof` or a field on it. In contracts, `===` on a `T` means "the same value".

```ts
export const count = <T>(xs: readonly T[], test: (x: T) => boolean): int => {
  total();
  ensures((r: int) => 0 <= r && r <= xs.length);
  let n = 0;
  for (const x of xs) {
    invariant(0 <= n && n <= index());
    if (test(x)) n++;
  }
  return n;
};
```

If the message says the type for `T` is not clear, write it out: `none<int>()`. If `T` stands for an object that the caller can still change, pass a copy such as `{ ...item }`.

## Map and Set

`get` gives `undefined` for a missing key, so prove `map.has(key)` before `map.get(key)!`, or use `??`. State what happens to every other key with `forall(map, …)`:

```ts
export const setPrice = (prices: Map<string, int>, item: string, price: int): void => {
  total();
  modifies(prices);
  ensures(() => prices.get(item) === price);
  ensures(() => forall(old(prices), (k) => k === item || prices.get(k) === old(prices).get(k)));
  prices.set(item, price);
};
```

An object used as a dictionary, such as `Record<string, int>`, works the same way, with one trap: every object already has `toString` and similar names. Read an unknown key like this:

```ts
counts[word] = Object.hasOwn(counts, word) ? counts[word]! + 1 : 1;
```

Writing the key `"__proto__"` is refused too, so add `requires(word !== "__proto__")` or use a `Map`.

`Map` keys must be `int`, `string` or `boolean`. Use `set`, `add`, `delete` and `clear` as statements of their own. Nothing is known about the order of `[...set]`. To name the keys in an invariant, list them first: `const keys = [...map.keys()]`.

To say that contents did not change, or that a result is a copy, write `equal(result, xs)`. `===` on arrays and objects is refused, in contracts and in code. To compare contents in code, use `isEqual(a, b)` from `tsproof/std`, not a loop of your own.

To say that a function only changes the order, write `sameItems(result, xs)`. Use it for sorting and shuffling, and repeat it in the loop invariant. For a sort, `xs.slice().sort((a, b) => a - b)` is already understood, and so is `split`: joining the parts with the same separator gives the text back.

In an `async` function, other code can change an array or object that was passed in, or `this`, during every `await`. Nothing is known about it afterwards, so check it again after the last `await` and before you use or change it. Copy what must stay the same into a `const` of a simple type first. Write `const x = await load(id)` as a statement of its own, and give each async function its own contract, or mark one that calls the outside world as `trusted()`.

## When a proof fails

Each failed goal has a `kind`, often a `counterexample`, and a `hint`.

| `kind` | What it means | Usual fix |
| --- | --- | --- |
| `ensures` | The promise does not hold | Fix the code, or add the missing invariant if a loop is involved |
| `invariant` | False on entry to a loop or when a function is made, or not kept by a pass | Correct it, or add another invariant it depends on |
| `precondition` | A call does not meet `requires` | Check the condition before the call |
| `overflow` | A result may leave the safe integer range | Bound the inputs or the running value |
| `bounds` | An index may be outside the array | Check it, or bound it with an invariant |
| `divisor` | May divide by zero | Handle zero first |
| `type` | The value may be null, undefined or another type | Test for it first |
| `decreases` | The loop or recursion may not end | Choose a measure that falls every time and never goes below 0 |
| `alias` | A changed argument is also passed as another argument | Pass a copy |
| `argument` | A built-in method would throw, or do something special, with this argument | Rule the value out with a check or `requires` |
| `length` | An array could get an invalid length | Bound the number of items |
| `throw` | A `throw`, or a call to a function that has `throws(…)`, can be reached | Rule the case out, catch it, or add `throws(…)` |
| `key` | A key could be a name that every object has, such as `toString` | Check `Object.hasOwn(object, key)` first, or use a `Map` |
| `throws` | The function throws in other cases than its `throws(…)` says | Make the check and the condition agree |
| `override` | A method breaks the contract of the one it replaces | Accept as much and promise as much. If the message is about `decreases`, start no higher than the original does |
| `trivial` | The postconditions hold whatever is returned | Say what the result is |
| `vacuous` | No input meets `requires` | Fix the contradiction |

Read `concrete` before trusting a counterexample:

- `true`: a real call with these values breaks the goal. The code is wrong.
- `false`: the values passed through a loop or a call that is known only by its contract. The code may be right and an invariant missing.

If `status` is `unknown`, the solver ran out of time. Add `assert(…)` steps that lead to the fact, one small step each.

If a function is `unsupported`, `error.message` says which construct to replace.

## Changing arrays and objects

List what a function changes in `modifies(…)`, and use `old(…)` for values from before the call.

```ts
export const clear = (xs: int[]): void => {
  total();
  modifies(xs);
  ensures(() => xs.length === old(xs).length);
  ensures(() => forall(0, xs.length, (i) => xs[i]! === 0));
  for (let i = 0; i < xs.length; i++) {
    invariant(0 <= i && i <= xs.length);
    invariant(forall(0, i, (k) => xs[k]! === 0));
    decreases(xs.length - i);
    xs[i] = 0;
  }
};
```

In a contract, test that a value is there before using it: `r !== undefined && r > 0`, not `r! > 0`, which cannot be proved when `r` may be `undefined`. Say what stays the same as well as what changes: callers know nothing about a changed array beyond the `ensures`. Mark a function `fresh()` when it returns a new array or object, so that callers may change the result.

## Facts about every object of a class

If several methods need the same `requires(this.…)` and `ensures(() => this.…)`, write it once as `invariant(…)` in the constructor. It may only speak of `this`, not of the parameters. If a method then fails with `ensures` at that line, the method breaks the fact: fix the method. If a call fails with `precondition`, the object was changed from outside, or was passed in without the fact in `requires`.

## Values of unknown type

Test before each step: `typeof x === "object" && x !== null && "name" in x && typeof x.name === "string"`. Put the same tests in the `ensures` of a type guard. If using the guarded value fails with `type`, the guard does not promise that field: add the test to the guard and to its contract. Do not write `as`. To use a guarded number as an `int`, test `Number.isSafeInteger(x)` too. To copy the guarded object, write out its fields; `{ ...x }` and `structuredClone(x)` are refused in that function. For an array of text or numbers, use `isStrings` or `isNumbers` from `tsproof/std`. For an array of objects, write the same `x.every((u: unknown) => …)` in the guard and in its `ensures`, without `u is User`. To convert instead of refuse, use `toNumber`, `toInteger`, `toSafeInteger` or `castArray`. After `x instanceof Error`, still test `typeof x.message === "string"`.

To pass a checked object on, make a new one right after the check: `if (isUser(x)) return { name: x.name, age: x.age };` in a `fresh()` function that takes the unknown value. The checked object itself may have extra fields, so any function that it can reach is refused if it uses `{ ...user }`, `structuredClone(user)` or `isEqual(user, other)`. The message names the function where the value came in. Fix it there, not where it is copied.

## Arrays of objects and arrays

Items that are objects or arrays can be read, added and replaced, but not changed in place:

```ts
export const discount = (items: { price: int; name: string }[], i: int): void => {
  total();
  modifies(items);
  requires(0 <= i && i < items.length && items[i]!.price > 0);
  ensures(() => items.length === old(items).length);
  ensures(() => items[i]!.price === old(items)[i]!.price - 1);
  items[i] = { ...items[i]!, price: items[i]!.price - 1 };
};
```

What you put in an array must be new or unchangeable. `items.push(item)` is refused if `item` was made in this function and could change later; `items.push({ ...item })` works. A `fresh()` array is new, but objects in it may be shared.

The same goes for replacing an array or object in a field: `this.items = []` and `this.items = items.slice()` work, and `this.items = items` is refused if `items` could change later. After calling a function that may replace a field, you know only what its `ensures` says about that field.

The JSON format is described in [json.md](json.md).
