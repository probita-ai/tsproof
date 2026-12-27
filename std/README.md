# tsproof/std

Utilities whose contracts are proved for every allowed input. This page is generated from the source by `npm run docs`.

Every function also always terminates, never throws, and never overflows a safe integer, as long as its `Requires` conditions hold. Those conditions are not checked at run time.

`forall(lo, hi, (i) => p)` means `p` holds for every `i` from `lo` up to but not including `hi`. `exists` means it holds for at least one, and `implies(p, q)` means `q` holds whenever `p` does.

## Integers

`import { … } from "tsproof/std/int"`

### `clamp(x: int, lo: int, hi: int): int`

Limits `x` to the range from `lo` to `hi`.

```ts
clamp(12, 0, 10); // 10
```

Requires:
- `lo <= hi`

Proved about the result `r`:
- `lo <= r && r <= hi`
- `r === (x < lo ? lo : x > hi ? hi : x)`

### `inRange(x: int, lo: int, hi: int): boolean`

Whether `x` is at least `lo` and below `hi`.

```ts
inRange(10, 0, 10); // false
```

Proved about the result `r`:
- `r === (lo <= x && x < hi)`

### `sign(x: int): int`

-1, 0 or 1, by the sign of `x`.

```ts
sign(-7); // -1
```

Proved about the result `r`:
- `r === (x < 0 ? -1 : x === 0 ? 0 : 1)`

### `isEven(x: int): boolean`

Whether `x` is even, including for negative numbers.

```ts
isEven(-4); // true
```

Proved about the result `r`:
- `r === (2 * Math.floor(x / 2) === x)`

### `isOdd(x: int): boolean`

Whether `x` is odd, including for negative numbers, where `x % 2 === 1` is wrong.

```ts
isOdd(-3); // true
```

Proved about the result `r`:
- `r === (2 * Math.floor(x / 2) !== x)`

### `wrap(x: int, size: int): int`

Remainder that is never negative, unlike `%`. Wraps an index around a length.

```ts
wrap(-1, 5); // 4
```

Requires:
- `size > 0`

Proved about the result `r`:
- `0 <= r && r < size`
- `r === x - size * Math.floor(x / size)`

### `midpoint(lo: int, hi: int): int`

Halfway between `lo` and `hi`, rounded down, without overflowing on the way.

```ts
midpoint(3, 8); // 5
```

Requires:
- `0 <= lo && lo <= hi`

Proved about the result `r`:
- `lo <= r && r <= hi`
- `r === Math.floor((lo + hi) / 2)`

### `random(lo: int, hi: int): int`

A random integer from `lo` to `hi`, both included. For games and sampling, not for secrets.

```ts
random(5, 5); // 5
```

Requires:
- `lo <= hi`
- `hi - lo < Number.MAX_SAFE_INTEGER`

Proved about the result `r`:
- `lo <= r && r <= hi`

## Arrays

`import { … } from "tsproof/std/array"`

### `first(xs: readonly T[]): T`

First item.

```ts
first([4, 7, 9]); // 4
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `r === xs[0]`

### `last(xs: readonly T[]): T`

Last item.

```ts
last([4, 7, 9]); // 9
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `r === xs[xs.length - 1]`

### `nth(xs: readonly T[], i: int): T`

Item at `i`, counting back from the end when `i` is negative.

```ts
nth([4, 7, 9], -2); // 7
```

Requires:
- `-xs.length <= i && i < xs.length`

Proved about the result `r`:
- `r === (i >= 0 ? xs[i] : xs[xs.length + i])`

### `sum(xs: readonly int[]): int`

Adds up all items. The limits keep the total exact.

```ts
sum([3, 4, 5]); // 12
```

Requires:
- `xs.length <= 1_000_000`
- `forall(0, xs.length, (i) => -1_000_000_000 <= xs[i] && xs[i] <= 1_000_000_000)`

Proved about the result `r`:
- `r === sumTo(xs, xs.length)`

### `min(xs: readonly int[]): int`

Smallest item.

```ts
min([4, -2, 9]); // -2
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `forall(0, xs.length, (i) => r <= xs[i])`
- `exists(0, xs.length, (i) => r === xs[i])`

### `max(xs: readonly int[]): int`

Largest item.

```ts
max([4, -2, 9]); // 9
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `forall(0, xs.length, (i) => r >= xs[i])`
- `exists(0, xs.length, (i) => r === xs[i])`

### `indexOfMin(xs: readonly int[]): int`

Position of the smallest item, the first one if several are equal.

```ts
indexOfMin([4, -2, 9, -2]); // 1
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `0 <= r && r < xs.length`
- `forall(0, xs.length, (i) => xs[r] <= xs[i])`
- `forall(0, r, (i) => xs[r] < xs[i])`

### `indexOfMax(xs: readonly int[]): int`

Position of the largest item, the first one if several are equal.

```ts
indexOfMax([4, 9, 1, 9]); // 1
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `0 <= r && r < xs.length`
- `forall(0, xs.length, (i) => xs[r] >= xs[i])`
- `forall(0, r, (i) => xs[r] > xs[i])`

### `indexOf(xs: readonly int[], target: int): int`

Position of the first item equal to `target`, or -1.

```ts
indexOf([5, 8, 5], 5); // 0
```

Proved about the result `r`:
- `-1 <= r && r < xs.length`
- `implies(r >= 0, xs[r] === target && forall(0, r, (i) => xs[i] !== target))`
- `implies(r === -1, forall(0, xs.length, (i) => xs[i] !== target))`

### `lastIndexOf(xs: readonly int[], target: int): int`

Position of the last item equal to `target`, or -1.

```ts
lastIndexOf([5, 8, 5], 5); // 2
```

Proved about the result `r`:
- `-1 <= r && r < xs.length`
- `implies(r >= 0, xs[r] === target && forall(r + 1, xs.length, (i) => xs[i] !== target))`
- `implies(r === -1, forall(0, xs.length, (i) => xs[i] !== target))`

### `includes(xs: readonly int[], target: int): boolean`

Whether any item equals `target`.

```ts
includes([5, 8], 8); // true
```

Proved about the result `r`:
- `r === exists(0, xs.length, (i) => xs[i] === target)`

### `count(xs: readonly int[], target: int): int`

How many items equal `target`.

```ts
count([5, 8, 5], 5); // 2
```

Proved about the result `r`:
- `r === countTo(xs, target, xs.length)`
- `0 <= r && r <= xs.length`

### `equals(xs: readonly int[], ys: readonly int[]): boolean`

Whether both arrays hold the same items in the same order.

```ts
equals([1, 2], [1, 2]); // true
```

Proved about the result `r`:
- `r === (xs.length === ys.length && forall(0, xs.length, (i) => xs[i] === ys[i]))`

### `startsWith(xs: readonly int[], prefix: readonly int[]): boolean`

Whether `xs` begins with all the items of `prefix`.

```ts
startsWith([1, 2, 3], [1, 2]); // true
```

Proved about the result `r`:
- `r === (prefix.length <= xs.length && forall(0, prefix.length, (i) => xs[i] === prefix[i]))`

### `isUnique(xs: readonly int[]): boolean`

Whether no two items are equal. Compares every pair, so it suits short arrays.

```ts
isUnique([1, 2, 1]); // false
```

Proved about the result `r`:
- `r === forall(0, xs.length, (j) => forall(0, j, (i) => xs[i] !== xs[j]))`

### `take(xs: readonly T[], n: int): T[]`

A new array with the first `n` items, or all of them if there are fewer.

```ts
take([4, 7, 9], 2); // [4,7]
```

Requires:
- `n >= 0`

Proved about the result `r`:
- `r.length === Math.min(n, xs.length)`
- `forall(0, r.length, (i) => r[i] === xs[i])`

### `drop(xs: readonly T[], n: int): T[]`

A new array without the first `n` items.

```ts
drop([4, 7, 9], 2); // [9]
```

Requires:
- `n >= 0`

Proved about the result `r`:
- `r.length === Math.max(xs.length - n, 0)`
- `forall(0, r.length, (i) => r[i] === xs[n + i])`

### `concat(xs: readonly T[], ys: readonly T[]): T[]`

A new array with the items of `xs` and then those of `ys`.

```ts
concat([1, 2], [3]); // [1,2,3]
```

Requires:
- `xs.length + ys.length <= 4_294_967_295`

Proved about the result `r`:
- `r.length === xs.length + ys.length`
- `forall(0, xs.length, (i) => r[i] === xs[i])`
- `forall(0, ys.length, (i) => r[xs.length + i] === ys[i])`

### `unique(xs: readonly int[]): int[]`

A new array with each value once, in the order they first appear. Compares every pair, so it suits short arrays.

```ts
unique([5, 8, 5, 2]); // [5,8,2]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (j) => forall(0, j, (i) => r[i] !== r[j]))`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]))`
- `forall(0, xs.length, (k) => exists(0, r.length, (i) => r[i] === xs[k]))`

### `fill(xs: T[], value: T): void`

Sets every item to `value`, changing the array itself.

```ts
const xs = [4, 7, 9]; fill(xs, 0); xs; // [0,0,0]
```

Proved about the array afterwards:
- `xs.length === old(xs).length`
- `forall(0, xs.length, (i) => xs[i] === value)`

### `swap(xs: T[], i: int, j: int): void`

Exchanges the items at `i` and `j`, changing the array itself.

```ts
const xs = [4, 7, 9]; swap(xs, 0, 2); xs; // [9,7,4]
```

Requires:
- `0 <= i && i < xs.length && 0 <= j && j < xs.length`

Proved about the array afterwards:
- `xs.length === old(xs).length`
- `xs[i] === old(xs)[j] && xs[j] === old(xs)[i]`
- `forall(0, xs.length, (k) => k === i || k === j || xs[k] === old(xs)[k])`

### `tail(xs: readonly T[]): T[]`

A new array with everything but the first item. Empty if there is nothing left.

```ts
tail([4, 7, 9]); // [7,9]
```

Proved about the result `r`:
- `r.length === Math.max(xs.length - 1, 0)`
- `forall(0, r.length, (i) => r[i] === xs[i + 1])`

### `initial(xs: readonly T[]): T[]`

A new array with everything but the last item. Empty if there is nothing left.

```ts
initial([4, 7, 9]); // [4,7]
```

Proved about the result `r`:
- `r.length === Math.max(xs.length - 1, 0)`
- `forall(0, r.length, (i) => r[i] === xs[i])`

### `takeRight(xs: readonly T[], n: int): T[]`

A new array with the last `n` items, or all of them if there are fewer.

```ts
takeRight([4, 7, 9], 2); // [7,9]
```

Requires:
- `n >= 0`

Proved about the result `r`:
- `r.length === Math.min(n, xs.length)`
- `forall(0, r.length, (i) => r[i] === xs[xs.length - r.length + i])`

### `dropRight(xs: readonly T[], n: int): T[]`

A new array without the last `n` items.

```ts
dropRight([4, 7, 9], 2); // [4]
```

Requires:
- `n >= 0`

Proved about the result `r`:
- `r.length === Math.max(xs.length - n, 0)`
- `forall(0, r.length, (i) => r[i] === xs[i])`

### `without(xs: readonly int[], value: int): int[]`

A new array without the items equal to `value`.

```ts
without([5, 8, 5, 2], 5); // [8,2]
```

Proved about the result `r`:
- `r.length === xs.length - countTo(xs, value, xs.length)`
- `forall(0, r.length, (i) => r[i] !== value && exists(0, xs.length, (k) => xs[k] === r[i]))`
- `forall(0, xs.length, (k) => xs[k] === value || exists(0, r.length, (i) => r[i] === xs[k]))`

### `compact(xs: readonly int[]): int[]`

A new array without the zeros.

```ts
compact([0, 4, 0, 7]); // [4,7]
```

Proved about the result `r`:
- `r.length === xs.length - countTo(xs, 0, xs.length)`
- `forall(0, r.length, (i) => r[i] !== 0 && exists(0, xs.length, (k) => xs[k] === r[i]))`
- `forall(0, xs.length, (k) => xs[k] === 0 || exists(0, r.length, (i) => r[i] === xs[k]))`

### `difference(xs: readonly int[], ys: readonly int[]): int[]`

A new array with the items of `xs` that are not in `ys`.

```ts
difference([1, 2, 3, 2], [2]); // [1,3]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]))`
- `forall(0, r.length, (i) => forall(0, ys.length, (k) => ys[k] !== r[i]))`
- `forall(0, xs.length, (k) => exists(0, ys.length, (j) => ys[j] === xs[k]) || exists(0, r.length, (i) => r[i] === xs[k]))`

### `intersection(xs: readonly int[], ys: readonly int[]): int[]`

A new array with each value that is in both `xs` and `ys`, once.

```ts
intersection([2, 1, 2], [2, 3]); // [2]
```

Proved about the result `r`:
- `forall(0, r.length, (j) => forall(0, j, (i) => r[i] !== r[j]))`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]))`
- `forall(0, r.length, (i) => exists(0, ys.length, (k) => ys[k] === r[i]))`
- `forall(0, xs.length, (k) => forall(0, ys.length, (j) => implies(xs[k] === ys[j], exists(0, r.length, (i) => r[i] === xs[k]))))`

### `union(xs: readonly int[], ys: readonly int[]): int[]`

A new array with each value that is in `xs`, in `ys` or in both, once.

```ts
union([2, 1], [2, 3]); // [2,1,3]
```

Requires:
- `xs.length + ys.length <= 4_294_967_295`

Proved about the result `r`:
- `forall(0, r.length, (j) => forall(0, j, (i) => r[i] !== r[j]))`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]) || exists(0, ys.length, (k) => ys[k] === r[i]))`
- `forall(0, xs.length, (k) => exists(0, r.length, (i) => r[i] === xs[k]))`
- `forall(0, ys.length, (k) => exists(0, r.length, (i) => r[i] === ys[k]))`

### `xor(xs: readonly int[], ys: readonly int[]): int[]`

A new array with each value that is in only one of `xs` and `ys`, once.

```ts
xor([2, 1], [2, 3]); // [1,3]
```

Requires:
- `xs.length + ys.length <= 4_294_967_295`

Proved about the result `r`:
- `forall(0, r.length, (j) => forall(0, j, (i) => r[i] !== r[j]))`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]) !== exists(0, ys.length, (k) => ys[k] === r[i]))`
- `forall(0, xs.length, (k) => exists(0, ys.length, (j) => ys[j] === xs[k]) || exists(0, r.length, (i) => r[i] === xs[k]))`
- `forall(0, ys.length, (k) => exists(0, xs.length, (j) => xs[j] === ys[k]) || exists(0, r.length, (i) => r[i] === ys[k]))`

### `range(start: int, end: int): int[]`

Integers from `start` up to but not including `end`.

```ts
range(2, 6); // [2,3,4,5]
```

Requires:
- `end - start <= 4_294_967_295`

Proved about the result `r`:
- `r.length === Math.max(end - start, 0)`
- `forall(0, r.length, (i) => r[i] === start + i)`

### `reverse(xs: T[]): void`

Puts the items in the opposite order, changing the array itself.

```ts
const xs = [4, 7, 9]; reverse(xs); xs; // [9,7,4]
```

Proved about the array afterwards:
- `xs.length === old(xs).length`
- `forall(0, xs.length, (i) => xs[i] === old(xs)[xs.length - 1 - i])`

### `rangeRight(start: int, end: int): int[]`

Integers from `end - 1` down to `start`.

```ts
rangeRight(2, 6); // [5,4,3,2]
```

Requires:
- `end - start <= 4_294_967_295`

Proved about the result `r`:
- `r.length === Math.max(end - start, 0)`
- `forall(0, r.length, (i) => r[i] === end - 1 - i)`

### `at(xs: readonly T[], positions: readonly int[]): T[]`

A new array with the items at the given positions, in that order.

```ts
at([4, 7, 9], [2, 0]); // [9,4]
```

Requires:
- `forall(0, positions.length, (i) => 0 <= positions[i] && positions[i] < xs.length)`

Proved about the result `r`:
- `r.length === positions.length`
- `forall(0, r.length, (i) => r[i] === xs[positions[i]])`

### `replaceAll(xs: T[], next: readonly T[]): void`

Replaces everything in `xs` with the items of `next`, changing the array itself.

```ts
const xs = [4, 7, 9]; replaceAll(xs, [1, 2]); xs; // [1,2]
```

Proved about the array afterwards:
- `xs.length === next.length`
- `forall(0, xs.length, (i) => xs[i] === next[i])`

### `pull(xs: int[], value: int): void`

Removes the items equal to `value`, changing the array itself.

```ts
const xs = [5, 8, 5, 2]; pull(xs, 5); xs; // [8,2]
```

Proved about the array afterwards:
- `xs.length === old(xs).length - countTo(old(xs), value, old(xs).length)`
- `forall(0, xs.length, (i) => xs[i] !== value && exists(0, old(xs).length, (k) => old(xs)[k] === xs[i]))`
- `forall(0, old(xs).length, (k) => old(xs)[k] === value || exists(0, xs.length, (i) => xs[i] === old(xs)[k]))`

### `pullAll(xs: int[], values: readonly int[]): void`

Removes the items that are in `values`, changing the array itself.

```ts
const xs = [5, 8, 5, 2]; pullAll(xs, [5, 2]); xs; // [8]
```

Proved about the array afterwards:
- `xs.length <= old(xs).length`
- `forall(0, xs.length, (i) => exists(0, old(xs).length, (k) => old(xs)[k] === xs[i]))`
- `forall(0, xs.length, (i) => forall(0, values.length, (k) => values[k] !== xs[i]))`
- `forall(0, old(xs).length, (k) => exists(0, values.length, (j) => values[j] === old(xs)[k]) || exists(0, xs.length, (i) => xs[i] === old(xs)[k]))`

### `removeAt(xs: T[], position: int): T`

Removes the item at `position` and returns it, changing the array itself.

```ts
removeAt([4, 7, 9], 1); // 7
```

Requires:
- `0 <= position && position < xs.length`

Proved about the result `r`:
- `r === old(xs)[position]`
- `xs.length === old(xs).length - 1`
- `forall(0, position, (i) => xs[i] === old(xs)[i])`
- `forall(position, xs.length, (i) => xs[i] === old(xs)[i + 1])`

### `sample(xs: readonly T[]): T`

One item of `xs`, picked at random.

```ts
sample(["only"]); // "only"
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `exists(0, xs.length, (i) => r === xs[i])`

## Sorted arrays

`import { … } from "tsproof/std/sorted"`

### `isSorted(xs: readonly int[]): boolean`

Whether items never go down from one to the next.

```ts
isSorted([1, 2, 2, 5]); // true
```

Proved about the result `r`:
- `r === forall(1, xs.length, (i) => xs[i - 1] <= xs[i])`

### `sortedIndex(xs: readonly int[], value: int): int`

Lowest position where `value` can be inserted and keep the array sorted.

```ts
sortedIndex([10, 20, 20, 30], 20); // 1
```

Requires:
- `forall(0, xs.length, (j) => forall(0, j, (i) => xs[i] <= xs[j]))`

Proved about the result `r`:
- `0 <= r && r <= xs.length`
- `forall(0, r, (i) => xs[i] < value)`
- `forall(r, xs.length, (i) => xs[i] >= value)`

### `sortedLastIndex(xs: readonly int[], value: int): int`

Highest position where `value` can be inserted and keep the array sorted.

```ts
sortedLastIndex([10, 20, 20, 30], 20); // 3
```

Requires:
- `forall(0, xs.length, (j) => forall(0, j, (i) => xs[i] <= xs[j]))`

Proved about the result `r`:
- `0 <= r && r <= xs.length`
- `forall(0, r, (i) => xs[i] <= value)`
- `forall(r, xs.length, (i) => xs[i] > value)`

### `sortedIndexOf(xs: readonly int[], target: int): int`

Position of the first item equal to `target` in a sorted array, or -1. Uses binary search.

```ts
sortedIndexOf([10, 20, 30], 30); // 2
```

Requires:
- `forall(0, xs.length, (j) => forall(0, j, (i) => xs[i] <= xs[j]))`

Proved about the result `r`:
- `-1 <= r && r < xs.length`
- `implies(r >= 0, xs[r] === target && forall(0, r, (i) => xs[i] !== target))`
- `implies(r === -1, forall(0, xs.length, (i) => xs[i] !== target))`

### `sortedLastIndexOf(xs: readonly int[], target: int): int`

Position of the last item equal to `target` in a sorted array, or -1. Uses binary search.

```ts
sortedLastIndexOf([10, 20, 20, 30], 20); // 2
```

Requires:
- `forall(0, xs.length, (j) => forall(0, j, (i) => xs[i] <= xs[j]))`

Proved about the result `r`:
- `-1 <= r && r < xs.length`
- `implies(r >= 0, xs[r] === target && forall(r + 1, xs.length, (i) => xs[i] !== target))`
- `implies(r === -1, forall(0, xs.length, (i) => xs[i] !== target))`

### `sortedUnique(xs: readonly int[]): int[]`

A new array with each value of a sorted array once. Looks at each item only once, unlike `unique`.

```ts
sortedUnique([1, 1, 2, 5, 5]); // [1,2,5]
```

Requires:
- `forall(0, xs.length, (j) => forall(0, j, (i) => xs[i] <= xs[j]))`

Proved about the result `r`:
- `forall(0, r.length, (j) => forall(0, j, (i) => r[i] < r[j]))`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]))`
- `forall(0, xs.length, (k) => exists(0, r.length, (i) => r[i] === xs[k]))`

## Functions that take a function

`import { … } from "tsproof/std/callback"`

### `findLastIndex(xs: readonly T[], test: (x: T) => boolean): int`

Position of the last item that passes `test`, or -1.

```ts
findLastIndex([5, 8, 5, 2], (x) => x > 4); // 2
```

Proved about the result `r`:
- `-1 <= r && r < xs.length`
- `implies(r >= 0, test(xs[r]))`
- `forall(r + 1, xs.length, (i) => !test(xs[i]))`

### `findLast(xs: readonly T[], test: (x: T) => boolean): T | undefined`

The last item that passes `test`, or undefined.

```ts
findLast([5, 8, 5, 2], (x) => x > 5); // 8
```

Proved about the result `r`:
- `(r === undefined ? forall(0, xs.length, (i) => !test(xs[i])) : exists(0, xs.length, (k) => xs[k] === r && test(xs[k]) && forall(k + 1, xs.length, (i) => !test(xs[i]))))`

### `countIf(xs: readonly T[], test: (x: T) => boolean): int`

How many items pass `test`.

```ts
countIf([5, 8, 5, 2], (x) => x > 4); // 3
```

Proved about the result `r`:
- `r === countIfTo(xs, test, xs.length)`
- `0 <= r && r <= xs.length`

### `sumBy(xs: readonly T[], value: (x: T) => int): int`

Adds up what `value` gives for each item. The limits keep the total exact.

```ts
sumBy([1, -2, 3], (x) => Math.max(Math.min(x, 1000), 0)); // 4
```

Requires:
- `xs.length <= 1_000_000`
- `forall(0, xs.length, (i) => -1_000_000_000 <= value(xs[i]) && value(xs[i]) <= 1_000_000_000)`

Proved about the result `r`:
- `r === sumByTo(xs, value, xs.length)`

### `minBy(xs: readonly T[], value: (x: T) => int): T`

The item for which `value` is lowest, the first one if several are.

```ts
minBy([3, -7, 5], (x) => Math.abs(x)); // 3
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `forall(0, xs.length, (i) => value(r) <= value(xs[i]))`
- `exists(0, xs.length, (k) => xs[k] === r && forall(0, k, (i) => value(xs[i]) !== value(r)))`

### `maxBy(xs: readonly T[], value: (x: T) => int): T`

The item for which `value` is highest, the first one if several are.

```ts
maxBy([3, -7, 5], (x) => Math.abs(x)); // -7
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `forall(0, xs.length, (i) => value(r) >= value(xs[i]))`
- `exists(0, xs.length, (k) => xs[k] === r && forall(0, k, (i) => value(xs[i]) !== value(r)))`

### `takeWhile(xs: readonly T[], test: (x: T) => boolean): T[]`

A new array with the items from the start, up to the first that fails `test`.

```ts
takeWhile([1, 2, 9, 1], (x) => x < 5); // [1,2]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (i) => r[i] === xs[i] && test(xs[i]))`
- `implies(r.length < xs.length, !test(xs[r.length]))`

### `dropWhile(xs: readonly T[], test: (x: T) => boolean): T[]`

A new array without the items at the start that pass `test`.

```ts
dropWhile([1, 2, 9, 1], (x) => x < 5); // [9,1]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (i) => r[i] === xs[xs.length - r.length + i])`
- `forall(0, xs.length - r.length, (i) => test(xs[i]))`
- `implies(r.length > 0, !test(r[0]))`

### `takeRightWhile(xs: readonly T[], test: (x: T) => boolean): T[]`

A new array with the items at the end, back to the last that fails `test`.

```ts
takeRightWhile([9, 1, 2], (x) => x < 5); // [1,2]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (i) => r[i] === xs[xs.length - r.length + i] && test(r[i]))`
- `implies(r.length < xs.length, !test(xs[xs.length - r.length - 1]))`

### `dropRightWhile(xs: readonly T[], test: (x: T) => boolean): T[]`

A new array without the items at the end that pass `test`.

```ts
dropRightWhile([9, 1, 2], (x) => x < 5); // [9]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (i) => r[i] === xs[i])`
- `forall(r.length, xs.length, (i) => test(xs[i]))`
- `implies(r.length > 0, !test(r[r.length - 1]))`

### `reject(xs: readonly T[], test: (x: T) => boolean): T[]`

A new array with the items that fail `test`, the opposite of `filter`.

```ts
reject([1, 2, 9, 1], (x) => x < 5); // [9]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (i) => !test(r[i]) && exists(0, xs.length, (k) => xs[k] === r[i]))`
- `forall(0, xs.length, (k) => test(xs[k]) || exists(0, r.length, (i) => r[i] === xs[k]))`

### `remove(xs: T[], test: (x: T) => boolean): void`

Removes the items that pass `test`, changing the array itself.

```ts
const xs = [1, 2, 9, 1]; remove(xs, (x) => x < 5); xs; // [9]
```

Proved about the array afterwards:
- `xs.length <= old(xs).length`
- `forall(0, xs.length, (i) => !test(xs[i]) && exists(0, old(xs).length, (k) => old(xs)[k] === xs[i]))`
- `forall(0, old(xs).length, (k) => test(old(xs)[k]) || exists(0, xs.length, (i) => xs[i] === old(xs)[k]))`

### `times(n: int, value: (i: int) => T): T[]`

A new array with what `value` gives for 0, 1, 2 and so on, `n` items long.

```ts
times(4, (i) => Math.min(i, 2)); // [0,1,2,2]
```

Requires:
- `0 <= n && n <= 4_294_967_295`

Proved about the result `r`:
- `r.length === n`
- `forall(0, n, (i) => r[i] === value(i))`

### `includesWith(xs: readonly T[], value: T, same: (x: T, value: T) => boolean): boolean`

Whether `same` is true for `value` and any item.

```ts
includesWith([1, 2, 9], 8, (x, y) => Math.abs(Math.floor(x / 2) - Math.floor(y / 2)) <= 1); // true
```

Proved about the result `r`:
- `r === exists(0, xs.length, (i) => same(xs[i], value))`

### `differenceBy(xs: readonly T[], ys: readonly T[], key: (x: T) => int): T[]`

A new array with the items of `xs` for which `ys` has none with an equal `key`.

```ts
differenceBy([1, -2, 3], [2], (x) => Math.abs(x)); // [1,3]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]))`
- `forall(0, r.length, (i) => forall(0, ys.length, (k) => !(key(ys[k]) === key(r[i]))))`
- `forall(0, xs.length, (k) => exists(0, ys.length, (j) => key(ys[j]) === key(xs[k])) || exists(0, r.length, (i) => r[i] === xs[k]))`

### `uniqueBy(xs: readonly T[], key: (x: T) => int): T[]`

A new array with the items of `xs`, leaving out each one with an equal `key` as one already kept.

```ts
uniqueBy([1, -1, 2], (x) => Math.abs(x)); // [1,2]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (j) => forall(0, j, (i) => !(key(r[i]) === key(r[j]))))`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]))`
- `forall(0, xs.length, (k) => exists(0, r.length, (i) => key(r[i]) === key(xs[k])))`

### `differenceWith(xs: readonly T[], ys: readonly T[], same: (x: T, y: T) => boolean): T[]`

A new array with the items of `xs` for which `ys` has none that is the `same`.

```ts
differenceWith([1, -2, 3], [2], (x, y) => Math.abs(x) === Math.abs(y)); // [1,3]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]))`
- `forall(0, r.length, (i) => forall(0, ys.length, (k) => !(same(ys[k], r[i]))))`
- `forall(0, xs.length, (k) => exists(0, ys.length, (j) => same(ys[j], xs[k])) || exists(0, r.length, (i) => r[i] === xs[k]))`

### `uniqueWith(xs: readonly T[], same: (x: T, y: T) => boolean): T[]`

A new array with the items of `xs`, leaving out each one that is the `same` as one already kept.

```ts
uniqueWith([1, -1, 2], (x, y) => Math.abs(x) === Math.abs(y)); // [1,2]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (j) => forall(0, j, (i) => !(same(r[i], r[j]))))`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]))`
- `forall(0, xs.length, (k) => exists(0, r.length, (i) => r[i] === xs[k] || same(r[i], xs[k])))`

### `sortedIndexBy(xs: readonly T[], item: T, key: (x: T) => int): int`

Lowest position where `item` can be inserted and keep the array sorted by `key`.

```ts
sortedIndexBy([-1, 2, -5], 3, (x) => Math.abs(x)); // 2
```

Requires:
- `forall(0, xs.length, (j) => forall(0, j, (i) => key(xs[i]) <= key(xs[j])))`

Proved about the result `r`:
- `0 <= r && r <= xs.length`
- `forall(0, r, (i) => key(xs[i]) < key(item))`
- `forall(r, xs.length, (i) => key(xs[i]) >= key(item))`

### `intersectionBy(xs: readonly T[], ys: readonly T[], key: (x: T) => int): T[]`

A new array with the items of `xs` for which `ys` has one with an equal `key`, leaving out repeats.

```ts
intersectionBy([1, -2, 2, 3], [2, 3], (x) => Math.abs(x)); // [-2,3]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (j) => forall(0, j, (i) => !(key(r[i]) === key(r[j]))))`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]) && exists(0, ys.length, (k) => key(ys[k]) === key(r[i])))`
- `forall(0, xs.length, (k) => forall(0, ys.length, (j) => implies(key(ys[j]) === key(xs[k]), exists(0, r.length, (i) => key(r[i]) === key(xs[k])))))`

### `unionBy(xs: readonly T[], ys: readonly T[], key: (x: T) => int): T[]`

A new array with the items of `xs` and then those of `ys`, leaving out each one with an equal `key` as one already kept.

```ts
unionBy([1, -2], [2, 3], (x) => Math.abs(x)); // [1,-2,3]
```

Requires:
- `xs.length + ys.length <= 4_294_967_295`

Proved about the result `r`:
- `forall(0, r.length, (j) => forall(0, j, (i) => !(key(r[i]) === key(r[j]))))`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]) || exists(0, ys.length, (k) => ys[k] === r[i]))`
- `forall(0, xs.length, (k) => exists(0, r.length, (i) => key(r[i]) === key(xs[k])))`
- `forall(0, ys.length, (k) => exists(0, r.length, (i) => key(r[i]) === key(ys[k])))`

### `xorBy(xs: readonly T[], ys: readonly T[], key: (x: T) => int): T[]`

A new array with the items that only one of `xs` and `ys` has, going by `key`, leaving out repeats.

```ts
xorBy([1, -2], [2, 3], (x) => Math.abs(x)); // [1,3]
```

Requires:
- `xs.length + ys.length <= 4_294_967_295`

Proved about the result `r`:
- `forall(0, r.length, (j) => forall(0, j, (i) => !(key(r[i]) === key(r[j]))))`
- `forall(0, r.length, (i) => (exists(0, xs.length, (k) => xs[k] === r[i]) && forall(0, ys.length, (k) => !(key(ys[k]) === key(r[i])))) || (exists(0, ys.length, (k) => ys[k] === r[i]) && forall(0, xs.length, (k) => !(key(xs[k]) === key(r[i])))))`
- `forall(0, xs.length, (k) => exists(0, ys.length, (j) => key(ys[j]) === key(xs[k])) || exists(0, r.length, (i) => key(r[i]) === key(xs[k])))`
- `forall(0, ys.length, (k) => exists(0, xs.length, (j) => key(xs[j]) === key(ys[k])) || exists(0, r.length, (i) => key(r[i]) === key(ys[k])))`

### `pullAllBy(xs: T[], values: readonly T[], key: (x: T) => int): void`

Removes the items for which `values` has one with an equal `key`, changing the array itself.

```ts
const xs = [1, -2, 3]; pullAllBy(xs, [2], (x) => Math.abs(x)); xs; // [1,3]
```

Proved about the array afterwards:
- `xs.length <= old(xs).length`
- `forall(0, xs.length, (i) => exists(0, old(xs).length, (k) => old(xs)[k] === xs[i]))`
- `forall(0, xs.length, (i) => forall(0, values.length, (k) => !(key(values[k]) === key(xs[i]))))`
- `forall(0, old(xs).length, (k) => exists(0, values.length, (j) => key(values[j]) === key(old(xs)[k])) || exists(0, xs.length, (i) => xs[i] === old(xs)[k]))`

### `intersectionWith(xs: readonly T[], ys: readonly T[], same: (x: T, y: T) => boolean): T[]`

A new array with the items of `xs` for which `ys` has one that is the `same`, leaving out repeats.

```ts
intersectionWith([1, -2, 2, 3], [2, 3], (x, y) => Math.abs(x) === Math.abs(y)); // [-2,3]
```

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (j) => forall(0, j, (i) => !(same(r[i], r[j]))))`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]) && exists(0, ys.length, (k) => same(ys[k], r[i])))`
- `forall(0, xs.length, (k) => forall(0, ys.length, (j) => implies(same(ys[j], xs[k]), exists(0, r.length, (i) => r[i] === xs[k] || same(r[i], xs[k])))))`

### `unionWith(xs: readonly T[], ys: readonly T[], same: (x: T, y: T) => boolean): T[]`

A new array with the items of `xs` and then those of `ys`, leaving out each one that is the `same` as one already kept.

```ts
unionWith([1, -2], [2, 3], (x, y) => Math.abs(x) === Math.abs(y)); // [1,-2,3]
```

Requires:
- `xs.length + ys.length <= 4_294_967_295`

Proved about the result `r`:
- `forall(0, r.length, (j) => forall(0, j, (i) => !(same(r[i], r[j]))))`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]) || exists(0, ys.length, (k) => ys[k] === r[i]))`
- `forall(0, xs.length, (k) => exists(0, r.length, (i) => r[i] === xs[k] || same(r[i], xs[k])))`
- `forall(0, ys.length, (k) => exists(0, r.length, (i) => r[i] === ys[k] || same(r[i], ys[k])))`

### `xorWith(xs: readonly T[], ys: readonly T[], same: (x: T, y: T) => boolean): T[]`

A new array with the items that only one of `xs` and `ys` has, going by `same`, leaving out repeats.

```ts
xorWith([1, -2], [2, 3], (x, y) => Math.abs(x) === Math.abs(y)); // [1,3]
```

Requires:
- `xs.length + ys.length <= 4_294_967_295`

Proved about the result `r`:
- `forall(0, r.length, (j) => forall(0, j, (i) => !(same(r[i], r[j]))))`
- `forall(0, r.length, (i) => (exists(0, xs.length, (k) => xs[k] === r[i]) && forall(0, ys.length, (k) => !(same(ys[k], r[i])))) || (exists(0, ys.length, (k) => ys[k] === r[i]) && forall(0, xs.length, (k) => !(same(xs[k], r[i])))))`
- `forall(0, xs.length, (k) => exists(0, ys.length, (j) => same(ys[j], xs[k])) || exists(0, r.length, (i) => r[i] === xs[k] || same(r[i], xs[k])))`
- `forall(0, ys.length, (k) => exists(0, xs.length, (j) => same(xs[j], ys[k])) || exists(0, r.length, (i) => r[i] === ys[k] || same(r[i], ys[k])))`

### `pullAllWith(xs: T[], values: readonly T[], same: (x: T, y: T) => boolean): void`

Removes the items for which `values` has one that is the `same`, changing the array itself.

```ts
const xs = [1, -2, 3]; pullAllWith(xs, [2], (x, y) => Math.abs(x) === Math.abs(y)); xs; // [1,3]
```

Proved about the array afterwards:
- `xs.length <= old(xs).length`
- `forall(0, xs.length, (i) => exists(0, old(xs).length, (k) => old(xs)[k] === xs[i]))`
- `forall(0, xs.length, (i) => forall(0, values.length, (k) => !(same(values[k], xs[i]))))`
- `forall(0, old(xs).length, (k) => exists(0, values.length, (j) => same(values[j], old(xs)[k])) || exists(0, xs.length, (i) => xs[i] === old(xs)[k]))`

### `sortedLastIndexBy(xs: readonly T[], item: T, key: (x: T) => int): int`

Highest position where `item` can be inserted and keep the array sorted by `key`.

```ts
sortedLastIndexBy([-1, 3, -5], 3, (x) => Math.abs(x)); // 2
```

Requires:
- `forall(0, xs.length, (j) => forall(0, j, (i) => key(xs[i]) <= key(xs[j])))`

Proved about the result `r`:
- `0 <= r && r <= xs.length`
- `forall(0, r, (i) => key(xs[i]) <= key(item))`
- `forall(r, xs.length, (i) => key(xs[i]) > key(item))`

### `sortedUniqueBy(xs: readonly T[], key: (x: T) => int): T[]`

A new array with the first item for each `key` of an array sorted by it. Looks at each item only once, unlike `uniqueBy`.

```ts
sortedUniqueBy([1, -1, 2, -5, 5], (x) => Math.abs(x)); // [1,2,-5]
```

Requires:
- `forall(0, xs.length, (j) => forall(0, j, (i) => key(xs[i]) <= key(xs[j])))`

Proved about the result `r`:
- `r.length <= xs.length`
- `forall(0, r.length, (j) => forall(0, j, (i) => key(r[i]) < key(r[j])))`
- `forall(0, r.length, (i) => exists(0, xs.length, (k) => xs[k] === r[i]))`
- `forall(0, xs.length, (k) => exists(0, r.length, (i) => key(r[i]) === key(xs[k])))`

### `partition(xs: readonly T[], test: (x: T) => boolean): { pass: T[]; fail: T[] }`

Splits an array in two: the items that pass `test`, and the rest.

```ts
partition([1, 9, 2, 8], (x) => x < 5); // {"pass":[1,2],"fail":[9,8]}
```

Proved about the result `r`:
- `r.pass.length === countIfTo(xs, test, xs.length) && r.pass.length + r.fail.length === xs.length`
- `forall(0, r.pass.length, (i) => test(r.pass[i]) && exists(0, xs.length, (k) => xs[k] === r.pass[i]))`
- `forall(0, r.fail.length, (i) => !test(r.fail[i]) && exists(0, xs.length, (k) => xs[k] === r.fail[i]))`
- `forall(0, xs.length, (k) => implies(test(xs[k]), exists(0, r.pass.length, (i) => r.pass[i] === xs[k])))`
- `forall(0, xs.length, (k) => implies(!test(xs[k]), exists(0, r.fail.length, (i) => r.fail[i] === xs[k])))`

## Arrays of arrays

`import { … } from "tsproof/std/nested"`

### `chunk(xs: readonly T[], size: int): T[][]`

Splits an array into parts of `size` items. The last part has what is left.

```ts
chunk([1, 2, 3, 4, 5], 2); // [[1,2],[3,4],[5]]
```

Requires:
- `size > 0`

Proved about the result `r`:
- `xs.length <= r.length * size && (r.length === 0 || (r.length - 1) * size < xs.length)`
- `forall(0, r.length, (i) => r[i].length === Math.min(size, xs.length - i * size))`
- `forall(0, r.length, (i) => forall(0, r[i].length, (j) => r[i]![j] === xs[i * size + j]))`

### `zip(xs: readonly T[], ys: readonly T[]): T[][]`

Pairs up items at the same position. Stops at the end of the shorter array.

```ts
zip([1, 2, 3], [4, 5]); // [[1,4],[2,5]]
```

Proved about the result `r`:
- `r.length === Math.min(xs.length, ys.length)`
- `forall(0, r.length, (i) => r[i].length === 2 && r[i]![0] === xs[i] && r[i]![1] === ys[i])`

### `zipWith(xs: readonly A[], ys: readonly B[], join: (x: A, y: B) => C): C[]`

Like `zip`, but gives what `join` makes of each pair.

```ts
zipWith([1, 2, 3], [4, 5, 0], (x, y) => Math.max(x, y)); // [4,5,3]
```

Proved about the result `r`:
- `r.length === Math.min(xs.length, ys.length)`
- `forall(0, r.length, (i) => r[i] === join(xs[i], ys[i]))`

### `column(rows: readonly (readonly T[])[], position: int): T[]`

One column of a table: the item at `position` in each row.

```ts
column([[1, 4], [2, 5]], 1); // [4,5]
```

Requires:
- `position >= 0 && forall(0, rows.length, (i) => position < rows[i].length)`

Proved about the result `r`:
- `r.length === rows.length`
- `forall(0, r.length, (i) => r[i] === rows[i]![position])`

### `unzip(rows: readonly (readonly T[])[], width: int): T[][]`

Turns rows of `width` items into `width` columns. Undoes `zip` when `width` is 2.

```ts
unzip([[1, 4], [2, 5], [3, 6]], 2); // [[1,2,3],[4,5,6]]
```

Requires:
- `0 <= width && width <= 4_294_967_295 && forall(0, rows.length, (i) => rows[i].length === width)`

Proved about the result `r`:
- `r.length === width`
- `forall(0, r.length, (j) => r[j].length === rows.length && forall(0, rows.length, (i) => r[j]![i] === rows[i]![j]))`

### `flatten(xss: readonly (readonly T[])[]): T[]`

Joins arrays into one, in order.

```ts
flatten([[1, 2], [], [3]]); // [1,2,3]
```

Requires:
- `forall(0, xss.length + 1, (n) => sizeTo(xss, n) <= 4_294_967_295)`

Proved about the result `r`:
- `r.length === sizeTo(xss, xss.length)`
- `forall(0, xss.length, (i) => forall(0, xss[i].length, (j) => r[sizeTo(xss, i) + j] === xss[i]![j]))`

### `flatMap(xs: readonly T[], make: (x: T) => U[]): U[]`

Joins the arrays that `make` gives for each item, in order.

```ts
flatMap([1, 2, 3], (x) => [x, Math.max(x, 2)]); // [1,2,2,2,3,3]
```

Requires:
- `forall(0, xs.length + 1, (n) => sizeByTo(xs, make, n) <= 4_294_967_295)`

Proved about the result `r`:
- `r.length === sizeByTo(xs, make, xs.length)`
- `forall(0, xs.length, (i) => forall(0, make(xs[i]).length, (j) => r[sizeByTo(xs, make, i) + j] === make(xs[i])[j]))`

## Strings

`import { … } from "tsproof/std/string"`

### `repeat(s: string, n: int): string`

`s` written `n` times in a row.

```ts
repeat("ab", 3); // "ababab"
```

Requires:
- `n >= 0`

Proved about the result `r`:
- `r === repeatTo(s, n)`

### `removePrefix(s: string, prefix: string): string`

`s` without `prefix` at the start, or `s` itself if it doesn't start that way.

```ts
removePrefix("user-42", "user-"); // "42"
```

Proved about the result `r`:
- `implies(s.startsWith(prefix), prefix + r === s)`
- `implies(!s.startsWith(prefix), r === s)`

### `removeSuffix(s: string, suffix: string): string`

`s` without `suffix` at the end, or `s` itself if it doesn't end that way.

```ts
removeSuffix("photo.png", ".png"); // "photo"
```

Proved about the result `r`:
- `implies(s.endsWith(suffix), r + suffix === s)`
- `implies(!s.endsWith(suffix), r === s)`

### `before(s: string, separator: string): string`

Text before the first `separator`, or all of `s` if there is none.

```ts
before("key=a=b", "="); // "key"
```

Proved about the result `r`:
- `implies(s.includes(separator), s.startsWith(r) && r.length === s.indexOf(separator))`
- `implies(!s.includes(separator), r === s)`

### `after(s: string, separator: string): string`

Text after the first `separator`, or an empty string if there is none.

```ts
after("key=a=b", "="); // "a=b"
```

Proved about the result `r`:
- `implies(s.includes(separator), s.endsWith(r))`
- `implies(s.includes(separator), r.length === s.length - s.indexOf(separator) - separator.length)`
- `implies(!s.includes(separator), r === "")`

### `truncate(s: string, max: int): string`

The start of `s`, at most `max` UTF-16 units long. An emoji takes two, so it can be cut in half.

```ts
truncate("contract", 4); // "cont"
```

Requires:
- `max >= 0`

Proved about the result `r`:
- `s.startsWith(r)`
- `r.length === Math.min(s.length, max)`

### `padStart(s: string, length: int, fill: string): string`

`s` with `fill` added at the start until it is `length` long. `fill` must be one UTF-16 unit.

```ts
padStart("42", 5, "0"); // "00042"
```

Requires:
- `fill.length === 1`

Proved about the result `r`:
- `r.length === Math.max(s.length, length)`
- `r === repeatTo(fill, length - s.length) + s`

### `padEnd(s: string, length: int, fill: string): string`

`s` with `fill` added at the end until it is `length` long. `fill` must be one UTF-16 unit.

```ts
padEnd("42", 5, "."); // "42..."
```

Requires:
- `fill.length === 1`

Proved about the result `r`:
- `r.length === Math.max(s.length, length)`
- `r === s + repeatTo(fill, length - s.length)`

### `trimStart(s: string, unit: string): string`

`s` without any `unit` at the start. `unit` must be one UTF-16 unit.

```ts
trimStart("007", "0"); // "7"
```

Requires:
- `unit.length === 1`

Proved about the result `r`:
- `s.endsWith(r)`
- `r.charAt(0) !== unit`
- `forall(0, s.length - r.length, (i) => s.charAt(i) === unit)`

### `trimEnd(s: string, unit: string): string`

`s` without any `unit` at the end. `unit` must be one UTF-16 unit.

```ts
trimEnd("1.500", "0"); // "1.5"
```

Requires:
- `unit.length === 1`

Proved about the result `r`:
- `s.startsWith(r)`
- `r.charAt(r.length - 1) !== unit`
- `forall(r.length, s.length, (i) => s.charAt(i) === unit)`

### `pad(s: string, length: int, fill: string): string`

`s` with `fill` added on both sides until it is `length` long. If the sides differ, the end gets one more.

```ts
pad("42", 5, "*"); // "*42**"
```

Requires:
- `fill.length === 1`

Proved about the result `r`:
- `r.length === Math.max(s.length, length)`
- `r === (length <= s.length ? s : repeatTo(fill, Math.floor((length - s.length) / 2)) + s + repeatTo(fill, length - s.length - Math.floor((length - s.length) / 2)))`

## For contracts only

These define what totals and counts mean. Calling them in running code throws an error.

### `sumTo(xs: readonly int[], n: int): int`

Sum of the first `n` items.

Defined as `n <= 0 ? 0 : sumTo(xs, n - 1) + xs[n - 1]`.

### `countTo(xs: readonly int[], target: int, n: int): int`

How many of the first `n` items equal `target`.

Defined as `n <= 0 ? 0 : countTo(xs, target, n - 1) + (xs[n - 1] === target ? 1 : 0)`.

### `countIfTo(xs: readonly T[], test: (x: T) => boolean, n: int): int`

How many of the first `n` items pass `test`.

Defined as `n <= 0 ? 0 : countIfTo(xs, test, n - 1) + (test(xs[n - 1]) ? 1 : 0)`.

### `sumByTo(xs: readonly T[], value: (x: T) => int, n: int): int`

Sum of what `value` gives for the first `n` items.

Defined as `n <= 0 ? 0 : sumByTo(xs, value, n - 1) + value(xs[n - 1])`.

### `sizeTo(xss: readonly (readonly T[])[], n: int): int`

How many items the first `n` arrays hold together.

Defined as `n <= 0 ? 0 : sizeTo(xss, n - 1) + xss[n - 1].length`.

### `sizeByTo(xs: readonly T[], make: (x: T) => U[], n: int): int`

How many items `make` gives for the first `n` items together.

Defined as `n <= 0 ? 0 : sizeByTo(xs, make, n - 1) + make(xs[n - 1]).length`.

### `repeatTo(s: string, n: int): string`

`s` written `n` times in a row.

Defined as `n <= 0 ? "" : repeatTo(s, n - 1) + s`.
