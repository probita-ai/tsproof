# tsproof/std

Utilities whose contracts are proved for every allowed input, except `isEqual`, which is tested. This page is generated from the source by `npm run docs`.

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

## Numbers with a fraction

`import { … } from "tsproof/std/number"`

### `mean(xs: readonly number[]): number`

The average of `xs`. Each addition and the division are rounded, and one NaN makes it NaN.

```ts
mean([4, 2, 8, 6]); // 5
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `Object.is(r, addTo(xs, xs.length) / xs.length)`

### `meanBy(xs: readonly T[], value: (x: T) => number): number`

The average of what `value` gives for each item.

```ts
meanBy(["a", "bbb"], (x) => x.length); // 2
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `Object.is(r, addByTo(xs, value, xs.length) / xs.length)`

### `roundTo(x: number, parts: number): number`

`x` rounded to the nearest multiple of `1 / parts`, so 100 gives two decimals. Halves go up.
It works on the number that is stored: 1.005 is stored as slightly less, so it gives 1 and not 1.01.

```ts
roundTo(3.14159, 100); // 3.14
```

Requires:
- `parts >= 1`

Proved about the result `r`:
- `Object.is(r, Math.round(x * parts) / parts)`

### `floorTo(x: number, parts: number): number`

`x` rounded down to a multiple of `1 / parts`, so 100 gives two decimals.

```ts
floorTo(3.14159, 100); // 3.14
```

Requires:
- `parts >= 1`

Proved about the result `r`:
- `Object.is(r, Math.floor(x * parts) / parts)`

### `ceilTo(x: number, parts: number): number`

`x` rounded up to a multiple of `1 / parts`, so 100 gives two decimals.

```ts
ceilTo(3.14159, 100); // 3.15
```

Requires:
- `parts >= 1`

Proved about the result `r`:
- `Object.is(r, Math.ceil(x * parts) / parts)`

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

### `shuffle(xs: readonly T[]): T[]`

A new array with the items of `xs` in random order.

```ts
shuffle([7, 7, 7]); // [7,7,7]
```

Proved about the result `r`:
- `sameItems(r, xs)`

### `sampleSize(xs: readonly T[], n: int): T[]`

`n` items of `xs` picked at random, no position twice, or all of them if there are fewer.

```ts
sampleSize([7, 7, 7], 2); // [7,7]
```

Requires:
- `n >= 0`

Proved about the result `r`:
- `r.length === (n < xs.length ? n : xs.length)`
- `forall(0, r.length, (i) => exists(0, xs.length, (j) => r[i] === xs[j]))`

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

### `sort(xs: readonly int[]): int[]`

A new array with the items of `xs` from low to high.

```ts
sort([10, 9, 1]); // [1,9,10]
```

Proved about the result `r`:
- `sameItems(r, xs)`
- `forall(0, r.length, (j) => forall(0, j, (i) => r[i] <= r[j]))`

### `sortText(xs: readonly string[]): string[]`

A new array with the texts in `xs` in the order of their UTF-16 codes, so capital letters come first.

```ts
sortText(["b", "a", "B"]); // ["B","a","b"]
```

Proved about the result `r`:
- `sameItems(r, xs) && forall(0, r.length, (j) => forall(0, j, (i) => r[i] <= r[j]))`

### `sortBy(xs: readonly T[], value: (x: T) => int): T[]`

A new array with the items of `xs` from the lowest `value` to the highest. Items with equal values keep their order.

```ts
sortBy(["ccc", "a", "bb"], (x) => x.length); // ["a","bb","ccc"]
```

Proved about the result `r`:
- `sameItems(r, xs)`
- `forall(0, r.length, (j) => forall(0, j, (i) => value(r[i]) <= value(r[j])))`

### `sortByDescending(xs: readonly T[], value: (x: T) => int): T[]`

Like `sortBy`, from the highest `value` to the lowest.

```ts
sortByDescending(["ccc", "a", "bb"], (x) => x.length); // ["ccc","bb","a"]
```

Proved about the result `r`:
- `sameItems(r, xs)`
- `forall(0, r.length, (j) => forall(0, j, (i) => value(r[i]) >= value(r[j])))`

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

### `reduceRight(xs: readonly T[], f: (total: int, x: T) => int, start: int): int`

Like `reduce` for an integer, beginning with the last item.

```ts
reduceRight([1, 2, 10], (total, x) => x - total, 0); // 9
```

Proved about the result `r`:
- `r === foldFrom(xs, f, start, 0)`

## Functions that return a function

`import { … } from "tsproof/std/returned"`

### `constant(x: T): (() => T)`

A function that always gives `x`.

```ts
constant(5)(); // 5
```

Proved about the result `r` of calling what it returns:
- `r === x`

### `negate(test: (x: T) => boolean): ((x: T) => boolean)`

A function that passes what `test` does not.

```ts
[5, 8, 2].filter(negate((x) => x > 4)); // [2]
```

Proved about the result `r` of calling what it returns with `x`:
- `r === !test(x)`

### `both(first: (x: T) => boolean, second: (x: T) => boolean): ((x: T) => boolean)`

A function that passes what both tests do. The second is only asked when the first passes.

```ts
[5, 8, 2].filter(both((x) => x > 4, (x) => x < 8)); // [5]
```

Proved about the result `r` of calling what it returns with `x`:
- `r === (first(x) && second(x))`

### `either(first: (x: T) => boolean, second: (x: T) => boolean): ((x: T) => boolean)`

A function that passes what at least one of two tests does. The second is only asked when the first does not pass.

```ts
[5, 8, 2].filter(either((x) => x > 7, (x) => x < 5)); // [8,2]
```

Proved about the result `r` of calling what it returns with `x`:
- `r === (first(x) || second(x))`

### `branch(test: (x: A) => boolean, then: (x: A) => R, otherwise: (x: A) => R): ((x: A) => R)`

A function that gives `then(x)` when `x` passes `test`, and `otherwise(x)` when it does not.

```ts
[5, -8].map(branch((x) => x < 0, (x) => -x, (x) => x)); // [5,8]
```

Proved about the result `r` of calling what it returns with `x`:
- `r === (test(x) ? then(x) : otherwise(x))`

### `flow(first: (x: A) => B, second: (x: B) => C): ((x: A) => C)`

A function that does `first`, and then `second` with what that gave.

```ts
flow((x) => x + 1, (x) => x * 2)(5); // 12
```

Proved about the result `r` of calling what it returns with `x`:
- `r === second(first(x))`

### `flowRight(second: (x: B) => C, first: (x: A) => B): ((x: A) => C)`

Like `flow`, with the function that runs last written first.

```ts
flowRight((x) => x * 2, (x) => x + 1)(5); // 12
```

Proved about the result `r` of calling what it returns with `x`:
- `r === second(first(x))`

### `overArgs(f: (a: B, b: B) => R, change: (x: A) => B): ((a: A, b: A) => R)`

A function that changes both arguments with `change` before it gives them to `f`.

```ts
overArgs((a, b) => a + b, (x) => x * x)(3, 4); // 25
```

Proved about the result `r` of calling what it returns with `a, b`:
- `r === f(change(a), change(b))`

### `flip(f: (a: A, b: B) => R): ((b: B, a: A) => R)`

The same function with its two parameters the other way round.

```ts
flip((a, b) => a - b)(1, 10); // 9
```

Proved about the result `r` of calling what it returns with `b, a`:
- `r === f(a, b)`

### `unary(f: (x: A) => R): ((x: A) => R)`

A function that gives `f` its first argument only, for when `f` would do something with more.

```ts
["10", "10"].map(unary(parseInt)); // [10,10]
```

Proved about the result `r` of calling what it returns with `x`:
- `r === f(x)`

### `partial(f: (a: A, b: B) => R, a: A): ((b: B) => R)`

`f` with its first argument filled in.

```ts
partial((a, b) => a - b, 10)(1); // 9
```

Proved about the result `r` of calling what it returns with `b`:
- `r === f(a, b)`

### `partialRight(f: (a: A, b: B) => R, b: B): ((a: A) => R)`

`f` with its second argument filled in.

```ts
partialRight((a, b) => a - b, 10)(1); // -9
```

Proved about the result `r` of calling what it returns with `a`:
- `r === f(a, b)`

### `curry(f: (a: A, b: B) => R): ((a: A) => (b: B) => R)`

`f` with its two arguments given one at a time.

```ts
curry((a, b) => a - b)(10)(1); // 9
```

Proved about the result `r` of calling what it returns with `b`:
- `r === f(a, b)`

### `curryRight(f: (a: A, b: B) => R): ((b: B) => (a: A) => R)`

Like `curry`, with the second argument given first.

```ts
curryRight((a, b) => a - b)(10)(1); // -9
```

Proved about the result `r` of calling what it returns with `a`:
- `r === f(a, b)`

### `once(make: () => T): (() => T)`

A function that calls `make` the first time, and gives that same result every time.

```ts
const id = once(() => "a" + "b"); [id(), id()]; // ["ab","ab"]
```

Proved about the result `r` of calling what it returns:
- `r === make()`

### `memoize(f: (key: string) => V): ((key: string) => V)`

`f` for text, remembering what it gave, so that it is called at most once for each `key`.

```ts
const size = memoize((text) => text.length); [size("abc"), size("abc")]; // [3,3]
```

Proved about the result `r` of calling what it returns with `key`:
- `r === f(key)`

### `memoizeInt(f: (key: int) => V): ((key: int) => V)`

The same as `memoize`, for whole numbers.

```ts
const square = memoizeInt((n) => n * n); [square(4), square(4)]; // [16,16]
```

Proved about the result `r` of calling what it returns with `key`:
- `r === f(key)`

### `afterCalls(n: int, f: (x: A) => R): ((x: A) => R | undefined)`

A function that calls `f` from its call number `n` on, and gives undefined before that.

```ts
const third = afterCalls(3, (x) => x); [third(1), third(2), third(3), third(4)]; // [null,null,3,4]
```

Proved about the result `r` of calling what it returns with `x`:
- `(old(left) === 0 ? r !== undefined && r === f(x) : r === undefined)`

### `beforeCalls(n: int, f: (x: A) => R): ((x: A) => R | undefined)`

A function that calls `f` fewer than `n` times, and then goes on giving the last result.

```ts
const twice = beforeCalls(3, (x) => x); [twice(1), twice(2), twice(3), twice(4)]; // [1,2,2,2]
```

Proved about the result `r` of calling what it returns with `x`:
- `(old(left) > 0 ? r !== undefined && r === f(x) : r === old(latest))`
- `r === latest`

### `counter(start: int): (() => int)`

A function that gives the next number each time, counting up from `start`. After the largest safe integer it begins again.

```ts
const id = counter(7); [id(), id(), id()]; // [7,8,9]
```

Proved about the result `r` of calling what it returns:
- `r === old(next)`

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

### `capitalize(text: string): string`

`text` with its first letter in upper case. The first character must be ASCII, because others can become more than one.

```ts
capitalize("hello world"); // "Hello world"
```

Requires:
- `text.charAt(0) <= "\u007f"`

Proved about the result `r`:
- `r === text.charAt(0).toUpperCase() + text.slice(1)`

### `lowerFirst(text: string): string`

`text` with its first letter in lower case. The first character must be ASCII.

```ts
lowerFirst("Hello World"); // "hello World"
```

Requires:
- `text.charAt(0) <= "\u007f"`

Proved about the result `r`:
- `r === text.charAt(0).toLowerCase() + text.slice(1)`

### `isDigits(text: string): boolean`

Whether `text` is one or more of the digits 0 to 9, and nothing else.

```ts
isDigits("042"); // true
```

Proved about the result `r`:
- `r === (text !== "" && forall(0, text.length, (i) => text.charAt(i) >= "0" && text.charAt(i) <= "9"))`

### `parseIntOr(text: string, other: int): int`

The whole number written in `text`, or `other` if it is anything else than 1 to 15 digits.
Unlike `parseInt`, it does not accept text that only begins with a number, such as "12px".

```ts
parseIntOr("12px", 0); // 0
```

Proved about the result `r`:
- `r === (text !== "" && text.length <= 15 && forall(0, text.length, (i) => text.charAt(i) >= "0" && text.charAt(i) <= "9") ? parseInt(text, 10) : other)`

### `escape(text: string): string`

`text` with `&`, `<`, `>` and both kinds of quotes written as HTML entities, so that it is shown as it is.

```ts
escape("<b>"); // "&lt;b&gt;"
```

Proved about the result `r`:
- `!r.includes("<") && !r.includes(">") && !r.includes('"') && !r.includes("'")`
- `implies(forall(0, text.length, (i) => text.charAt(i) !== "&" && text.charAt(i) !== "<" && text.charAt(i) !== ">" && text.charAt(i) !== '"' && text.charAt(i) !== "'"), r === text)`

### `joinWords(text: string, separator: string): string`

The words of `text` in small letters with `separator` in between. Only ASCII letters and digits count as parts of words.

```ts
joinWords("Hello big-World", " "); // "hello big world"
```

Requires:
- `separator.length === 1`

Proved about the result `r`:
- `forall(0, r.length, (i) => (r.charAt(i) >= "a" && r.charAt(i) <= "z") || (r.charAt(i) >= "0" && r.charAt(i) <= "9") || r.charAt(i) === separator)`

### `kebabCase(text: string): string`

The words of `text` in small letters, joined by "-".

```ts
kebabCase("backgroundColor"); // "background-color"
```

Proved about the result `r`:
- `forall(0, r.length, (i) => (r.charAt(i) >= "a" && r.charAt(i) <= "z") || (r.charAt(i) >= "0" && r.charAt(i) <= "9") || r.charAt(i) === "-")`

### `snakeCase(text: string): string`

The words of `text` in small letters, joined by "_".

```ts
snakeCase("backgroundColor"); // "background_color"
```

Proved about the result `r`:
- `forall(0, r.length, (i) => (r.charAt(i) >= "a" && r.charAt(i) <= "z") || (r.charAt(i) >= "0" && r.charAt(i) <= "9") || r.charAt(i) === "_")`

### `camelCase(text: string): string`

The words of `text` written together, each but the first with a capital.

```ts
camelCase("background-color"); // "backgroundColor"
```

Proved about the result `r`:
- `forall(0, r.length, (i) => (r.charAt(i) >= "a" && r.charAt(i) <= "z") || (r.charAt(i) >= "A" && r.charAt(i) <= "Z") || (r.charAt(i) >= "0" && r.charAt(i) <= "9"))`
- `implies(r !== "", r.charAt(0) < "A" || r.charAt(0) > "Z")`

### `escapeRegExp(text: string): string`

`text` with a backslash before each of `\ ^ $ . * + ? ( ) [ ] { } |`, so that a regular expression made from it looks
for the text itself. To use it inside `[…]`, escape `-` as well.

```ts
escapeRegExp("1.5 (new)"); // "1\\.5 \\(new\\)"
```

Proved about the result `r`:
- `r === escapeRegExpTo(text, text.length)`

### `unescape(text: string): string`

`text` with the entities that `escape` writes turned back into characters. Others, such as `&nbsp;`, stay as they are.

```ts
unescape("&lt;b&gt; &amp;amp;"); // "<b> &amp;"
```

Proved about the result `r`:
- `r === text.replaceAll("&lt;", "<").replaceAll("&gt;", ">").replaceAll("&quot;", '"').replaceAll("&#39;", "'").replaceAll("&amp;", "&")`

### `deburr(text: string): string`

`text` with plain letters in place of accented Latin ones, and without separate accents. Other scripts stay as they are.

```ts
deburr("Crème brûlée, Straße"); // "Creme brulee, Strasse"
```

Proved about the result `r`:
- `r === deburrTo(text, text.length)`

### `startCase(text: string): string`

The words of `text`, each with a capital first letter, with spaces in between. The other letters keep their case.
Only ASCII letters and digits count as parts of words, so use `deburr` first if there may be accents.

```ts
startCase("backgroundColor-v2"); // "Background Color V2"
```

Proved about the result `r`:
- `forall(0, r.length, (i) => (r.charAt(i) >= "a" && r.charAt(i) <= "z") || (r.charAt(i) >= "A" && r.charAt(i) <= "Z") || (r.charAt(i) >= "0" && r.charAt(i) <= "9") || r.charAt(i) === " ")`
- `implies(r !== "", (r.charAt(0) >= "A" && r.charAt(0) <= "Z") || (r.charAt(0) >= "0" && r.charAt(0) <= "9"))`

## Objects used as dictionaries

`import { … } from "tsproof/std/object"`

### `has(object: Readonly<Record<string, V>>, key: string): boolean`

Whether `key` was put in `object`. Names such as "toString", which every object has, do not count.

```ts
has({ a: 1 }, "toString"); // false
```

Proved about the result `r`:
- `r === (key in object)`

### `get(object: Readonly<Record<string, V>>, key: string, other: V): V`

The value under `key`, or `other` if it is not there.

```ts
get({ a: 1 }, "b", 0); // 0
```

Proved about the result `r`:
- `r === (key in object ? object[key] : other)`

### `keys(object: Readonly<Record<string, V>>): string[]`

The keys of `object`, each once.

```ts
keys({ a: 1, b: 2 }); // ["a","b"]
```

Proved about the result `r`:
- `forall(0, r.length, (i) => r[i] in object)`
- `forall(object, (k) => exists(0, r.length, (i) => r[i] === k))`
- `forall(0, r.length, (j) => forall(0, j, (i) => r[i] !== r[j]))`

### `values(object: Readonly<Record<string, V>>): V[]`

The values of `object`.

```ts
values({ a: 1, b: 2 }); // [1,2]
```

Proved about the result `r`:
- `forall(0, r.length, (i) => exists(object, (k) => object[k] === r[i]))`
- `forall(object, (k) => exists(0, r.length, (i) => r[i] === object[k]))`

### `isEmpty(object: Readonly<Record<string, V>>): boolean`

Whether `object` has no keys.

```ts
isEmpty({}); // true
```

Proved about the result `r`:
- `r === forall(object, (_k) => false)`

### `assign(a: Readonly<Record<string, V>>, b: Readonly<Record<string, V>>): Record<string, V>`

Everything in `a` and `b`. Where both have a key, `b` wins.

```ts
assign({ a: 1, b: 1 }, { b: 2 }); // {"a":1,"b":2}
```

Requires:
- `!("__proto__" in b)`

Proved about the result `r`:
- `forall(r, (k) => k in a || k in b)`
- `forall(b, (k) => k in r && r[k] === b[k])`
- `forall(a, (k) => k in r && (k in b || r[k] === a[k]))`

### `defaults(object: Readonly<Record<string, V>>, other: Readonly<Record<string, V>>): Record<string, V>`

`object` with what is missing filled in from `other`.

```ts
defaults({ a: 1 }, { a: 5, b: 5 }); // {"a":1,"b":5}
```

Requires:
- `!("__proto__" in object)`

Proved about the result `r`:
- `forall(r, (k) => k in object || k in other)`
- `forall(object, (k) => k in r && r[k] === object[k])`
- `forall(other, (k) => k in r && (k in object || r[k] === other[k]))`

### `pick(object: Readonly<Record<string, V>>, names: readonly string[]): Record<string, V>`

The entries of `object` whose key is in `names`.

```ts
pick({ a: 1, b: 2, c: 3 }, ["a", "c"]); // {"a":1,"c":3}
```

Requires:
- `forall(0, names.length, (i) => names[i] !== "__proto__")`

Proved about the result `r`:
- `forall(r, (k) => k in object && r[k] === object[k] && exists(0, names.length, (i) => names[i] === k))`
- `forall(0, names.length, (i) => implies(names[i] in object, names[i] in r))`

### `omit(object: Readonly<Record<string, V>>, names: readonly string[]): Record<string, V>`

The entries of `object` whose key is not in `names`.

```ts
omit({ a: 1, b: 2, c: 3 }, ["a", "c"]); // {"b":2}
```

Proved about the result `r`:
- `forall(r, (k) => k in object && r[k] === object[k]) && forall(0, names.length, (i) => !(names[i] in r))`
- `forall(object, (k) => k in r || exists(0, names.length, (i) => names[i] === k))`

### `pickBy(object: Readonly<Record<string, V>>, test: (value: V) => boolean): Record<string, V>`

The entries of `object` whose value passes `test`.

```ts
pickBy({ a: 1, b: 5 }, (v) => v > 2); // {"b":5}
```

Requires:
- `!("__proto__" in object)`

Proved about the result `r`:
- `forall(r, (k) => k in object && r[k] === object[k] && test(object[k]))`
- `forall(object, (k) => implies(test(object[k]), k in r))`

### `omitBy(object: Readonly<Record<string, V>>, test: (value: V) => boolean): Record<string, V>`

The entries of `object` whose value does not pass `test`.

```ts
omitBy({ a: 1, b: 5 }, (v) => v > 2); // {"a":1}
```

Requires:
- `!("__proto__" in object)`

Proved about the result `r`:
- `forall(r, (k) => k in object && r[k] === object[k] && !test(object[k]))`
- `forall(object, (k) => test(object[k]) || k in r)`

### `mapValues(object: Readonly<Record<string, V>>, change: (value: V) => R): Record<string, R>`

A new object with the same keys, where each value went through `change`.

```ts
mapValues({ a: 1, b: 2 }, (v) => v * 10); // {"a":10,"b":20}
```

Requires:
- `!("__proto__" in object)`

Proved about the result `r`:
- `forall(r, (k) => k in object && r[k] === change(object[k])) && forall(object, (k) => k in r)`

### `invert(object: Readonly<Record<string, string>>): Record<string, string>`

Keys become values and values become keys. If two keys have the same value, one of them is kept.

```ts
invert({ a: "x", b: "y" }); // {"x":"a","y":"b"}
```

Requires:
- `forall(object, (k) => object[k] !== "__proto__")`

Proved about the result `r`:
- `forall(r, (k) => r[k] in object && object[r[k]] === k) && forall(object, (k) => object[k] in r)`

### `findKey(object: Readonly<Record<string, V>>, test: (value: V) => boolean): string | undefined`

A key whose value passes `test`, or undefined.

```ts
findKey({ a: 1, b: 5 }, (v) => v > 2); // "b"
```

Proved about the result `r`:
- `(r === undefined ? forall(object, (k) => !test(object[k])) : r in object && test(object[r]))`

### `zipObject(names: readonly string[], values: readonly V[]): Record<string, V>`

An object with `names` as keys and the values at the same positions. For a name that comes twice, the last one counts.

```ts
zipObject(["a", "b"], [1, 2]); // {"a":1,"b":2}
```

Requires:
- `names.length <= values.length && forall(0, names.length, (i) => names[i] !== "__proto__")`

Proved about the result `r`:
- `forall(0, names.length, (i) => names[i] in r)`
- `forall(r, (k) => exists(0, names.length, (i) => names[i] === k && r[k] === values[i]))`

### `countBy(xs: readonly T[], name: (x: T) => string): Record<string, int>`

How many items have each name.

```ts
countBy(["one", "two", "three"], (x) => String(x.length)); // {"3":2,"5":1}
```

Requires:
- `forall(0, xs.length, (i) => name(xs[i]) !== "__proto__")`

Proved about the result `r`:
- `forall(0, xs.length, (i) => name(xs[i]) in r && r[name(xs[i])] === countNameTo(xs, name, name(xs[i]), xs.length))`
- `forall(r, (k) => r[k] > 0 && exists(0, xs.length, (i) => name(xs[i]) === k))`

### `keyBy(xs: readonly T[], name: (x: T) => string): Record<string, T>`

The items under their names. If two have the same name, the last one is kept.

```ts
keyBy(["a", "bb", "cc"], (x) => String(x.length)); // {"1":"a","2":"cc"}
```

Requires:
- `forall(0, xs.length, (i) => name(xs[i]) !== "__proto__")`

Proved about the result `r`:
- `forall(0, xs.length, (i) => name(xs[i]) in r)`
- `forall(r, (k) => name(r[k]) === k && exists(0, xs.length, (i) => xs[i] === r[k]))`

### `groupBy(xs: readonly T[], name: (x: T) => string): Record<string, T[]>`

The items in groups, each under the name that its items have.

```ts
groupBy(["one", "two", "three"], (x) => String(x.length)); // {"3":["one","two"],"5":["three"]}
```

Requires:
- `forall(0, xs.length, (i) => name(xs[i]) !== "__proto__")`

Proved about the result `r`:
- `forall(0, xs.length, (i) => name(xs[i]) in r)`
- `forall(r, (k) => forall(0, r[k].length, (j) => name(r[k]![j]) === k))`
- `forall(0, xs.length, (i) => exists(0, r[name(xs[i])].length, (j) => r[name(xs[i])]![j] === xs[i]))`

### `isEqual(a: T, b: T): boolean`

Whether `a` and `b` have the same contents, however deep. NaN equals NaN, 0 equals -0, a field that is missing equals one
that is undefined, and the order in a `Map`, `Set` or object does not count. Works on every type that `equal` does, except
on instances of classes. This code is tested, not proved, because no contract can look inside every type.

```ts
isEqual({ a: [1, 2] }, { a: [1, 2] }); // true
```

Tested, not proved, about the result `r`:
- `r === equal(a, b)`

### `isEqualWith(a: Readonly<Record<string, V>>, b: Readonly<Record<string, V>>, same: (x: V, y: V) => boolean): boolean`

Whether `a` and `b` have the same keys, and `same` accepts the two values under each.

```ts
isEqualWith({ a: "X" }, { a: "x" }, (x, y) => x.toLowerCase() === y.toLowerCase()); // true
```

Proved about the result `r`:
- `r === (forall(a, (k) => k in b && same(a[k], b[k])) && forall(b, (k) => k in a))`

### `isMatchWith(object: Readonly<Record<string, V>>, source: Readonly<Record<string, V>>, same: (x: V, y: V) => boolean): boolean`

Whether every key of `source` is in `object`, and `same` accepts the two values under it. Other keys of `object` do not count.

```ts
isMatchWith({ a: 1, b: 2 }, { a: 1 }, (x, y) => x === y); // true
```

Proved about the result `r`:
- `r === forall(source, (k) => k in object && same(object[k], source[k]))`

### `assignWith(a: Readonly<Record<string, V>>, b: Readonly<Record<string, V>>, join: (x: V, y: V) => V): Record<string, V>`

Everything in `a` and `b`. Where both have a key, `join` makes one value of the two.

```ts
assignWith({ a: 1, b: 1 }, { b: 2, c: 3 }, (x, y) => Math.max(x, y)); // {"a":1,"b":2,"c":3}
```

Requires:
- `!("__proto__" in b)`

Proved about the result `r`:
- `forall(r, (k) => k in a || k in b)`
- `forall(a, (k) => k in r && (k in b || r[k] === a[k]))`
- `forall(b, (k) => k in r && r[k] === (k in a ? join(a[k], b[k]) : b[k]))`

### `merge(a: Readonly<Record<string, Readonly<Record<string, V>>>>, b: Readonly<Record<string, Readonly<Record<string, V>>>>): Record<string, Record<string, V>>`

Everything in `a` and `b`, two levels deep: where both have a key, the two objects under it are merged, and there `b` wins.
The result shares nothing with `a` and `b` in these two levels.

```ts
merge({ ui: { dark: 0, size: 12 } }, { ui: { dark: 1 }, net: { retries: 3 } }); // {"ui":{"dark":1,"size":12},"net":{"retries":3}}
```

Requires:
- `!("__proto__" in a) && !("__proto__" in b) && forall(b, (k) => !("__proto__" in b[k]))`

Proved about the result `r`:
- `forall(r, (k) => k in a || k in b) && forall(a, (k) => k in r) && forall(b, (k) => k in r)`
- `forall(r, (k) => forall(r[k], (j) => (k in b && j in b[k]) || (k in a && j in a[k])))`
- `forall(b, (k) => forall(b[k], (j) => j in r[k] && r[k]![j] === b[k]![j]))`
- `forall(a, (k) => forall(a[k], (j) => j in r[k] && ((k in b && j in b[k]) || r[k]![j] === a[k]![j])))`

### `defaultsDeep(object: Readonly<Record<string, Readonly<Record<string, V>>>>, other: Readonly<Record<string, Readonly<Record<string, V>>>>): Record<string, Record<string, V>>`

`object` with what is missing filled in from `other`, two levels deep.

```ts
defaultsDeep({ ui: { size: 14 } }, { ui: { size: 12, dark: 1 } }); // {"ui":{"size":14,"dark":1}}
```

Requires:
- `!("__proto__" in object) && !("__proto__" in other) && forall(object, (k) => !("__proto__" in object[k]))`

Proved about the result `r`:
- `forall(r, (k) => k in object || k in other) && forall(object, (k) => k in r) && forall(other, (k) => k in r)`
- `forall(r, (k) => forall(r[k], (j) => (k in object && j in object[k]) || (k in other && j in other[k])))`
- `forall(object, (k) => forall(object[k], (j) => j in r[k] && r[k]![j] === object[k]![j]))`
- `forall(other, (k) => forall(other[k], (j) => j in r[k] && ((k in object && j in object[k]) || r[k]![j] === other[k]![j])))`

## Values of unknown type

`import { … } from "tsproof/std/unknown"`

### `isString(x: unknown): x is string`

Whether `x` is a string.

```ts
isString("a"); // true
```

Proved about the result `r`:
- `r === (typeof x === "string")`

### `isNumber(x: unknown): x is number`

Whether `x` is a number, including NaN and infinities.

```ts
isNumber(0 / 0); // true
```

Proved about the result `r`:
- `r === (typeof x === "number")`

### `isBoolean(x: unknown): x is boolean`

Whether `x` is true or false.

```ts
isBoolean(0); // false
```

Proved about the result `r`:
- `r === (typeof x === "boolean")`

### `isNullish(x: unknown): x is null | undefined`

Whether `x` is null or undefined.

```ts
isNullish(null); // true
```

Proved about the result `r`:
- `r === (x === null || x === undefined)`

### `isObject(x: unknown): x is object`

Whether `x` is an object or array. `typeof null` is "object" too, but null does not count here.

```ts
isObject(null); // false
```

Proved about the result `r`:
- `r === (typeof x === "object" && x !== null)`

### `stringOr(x: unknown, other: string): string`

`x` if it is a string, or else `other`.

```ts
stringOr(5, "none"); // "none"
```

Proved about the result `r`:
- `r === (typeof x === "string" ? x : other)`

### `finiteOr(x: unknown, other: number): number`

`x` if it is a number other than NaN and the infinities, or else `other`.

```ts
finiteOr(1 / 0, 7); // 7
```

Proved about the result `r`:
- `Object.is(r, typeof x === "number" && Number.isFinite(x) ? x : other)`

### `intOr(x: unknown, other: int): int`

`x` if it is a whole number in the safe range, or else `other`. Text such as "5" is not converted.

```ts
intOr("5", 0); // 0
```

Proved about the result `r`:
- `(typeof x === "number" && Number.isSafeInteger(x) ? r === x : r === other)`

### `isStrings(x: unknown): x is string[]`

Whether `x` is an array with only strings in it. An array with holes is not.

```ts
isStrings(["a", 1]); // false
```

Proved about the result `r`:
- `r === (Array.isArray(x) && forall(0, x.length, (i) => typeof x[i] === "string"))`

### `isNumbers(x: unknown): x is number[]`

Whether `x` is an array with only numbers in it. An array with holes is not.

```ts
isNumbers([1, 2.5]); // true
```

Proved about the result `r`:
- `r === (Array.isArray(x) && forall(0, x.length, (i) => typeof x[i] === "number"))`

### `castArray(x: unknown): readonly unknown[]`

`x` itself if it is an array, or else an array with only `x` in it.

```ts
castArray("a"); // ["a"]
```

Proved about the result `r`:
- `(Array.isArray(x) ? r.length === x.length && forall(0, r.length, (i) => typeof r[i] === typeof x[i]) : r.length === 1 && typeof r[0] === typeof x)`

### `isLength(x: unknown): x is int`

Whether `x` can be the length of an array: a whole number from 0 to 2^53 - 1.

```ts
isLength(-1); // false
```

Proved about the result `r`:
- `r === (typeof x === "number" && Number.isSafeInteger(x) && x >= 0)`

### `isArrayLikeObject(x: unknown): boolean`

Whether `x` is an object, not a function, with a `length` that passes `isLength`. Arrays are.

```ts
isArrayLikeObject({ length: 2 }); // true
```

Proved about the result `r`:
- `r === (typeof x === "object" && x !== null && "length" in x && typeof x.length === "number" && Number.isSafeInteger(x.length) && x.length >= 0)`

### `isArrayLike(x: unknown): boolean`

Whether `x` is a string, or passes `isArrayLikeObject`.

```ts
isArrayLike("abc"); // true
```

Proved about the result `r`:
- `r === (typeof x === "string" || (typeof x === "object" && x !== null && "length" in x && typeof x.length === "number" && Number.isSafeInteger(x.length) && x.length >= 0))`

### `toNumber(x: unknown): number`

`x` as a number, by the rules of `Number(x)`. Anything that is no number, string, boolean or null gives NaN, also an
object, because its own code could run otherwise.

```ts
toNumber(" 12.5 "); // 12.5
```

Proved about the result `r`:
- `Object.is(r, typeof x === "number" ? x : typeof x === "string" || typeof x === "boolean" || x === null ? Number(x) : NaN)`

### `toFinite(x: unknown): number`

`toNumber(x)`, but 0 for NaN and the largest number there is for an infinity.

```ts
toFinite("1e999"); // 1.7976931348623157e+308
```

Proved about the result `r`:
- `Object.is(r, finiteOf(typeof x === "number" ? x : typeof x === "string" || typeof x === "boolean" || x === null ? Number(x) : NaN))`

### `toInteger(x: unknown): number`

`toFinite(x)` without its fraction. The result can be too large for an `int`, so its type is `number`.

```ts
toInteger("-3.7"); // -3
```

Proved about the result `r`:
- `Object.is(r, Math.trunc(finiteOf(typeof x === "number" ? x : typeof x === "string" || typeof x === "boolean" || x === null ? Number(x) : NaN)))`

### `toSafeInteger(x: unknown): int`

`toInteger(x)` as an `int`: anything beyond the safe range becomes the end of it.

```ts
toSafeInteger(Infinity); // 9007199254740991
```

Proved about the result `r`:
- `implies(typeof x === "number" && Number.isSafeInteger(x), r === x)`
- `implies(typeof x === "number" && x >= 9007199254740991, r === 9007199254740991)`
- `implies(typeof x === "number" && x <= -9007199254740991, r === -9007199254740991)`
- `implies((typeof x === "number" && Number.isNaN(x)) || typeof x === "object" || typeof x === "undefined", r === 0)`

### `toLength(x: unknown): int`

`toSafeInteger(x)` between 0 and 4294967295, the greatest length of an array.

```ts
toLength(-5); // 0
```

Proved about the result `r`:
- `0 <= r && r <= 4294967295`
- `implies(typeof x === "number" && Number.isSafeInteger(x) && x >= 0 && x <= 4294967295, r === x)`

## For contracts only

These define what totals and counts mean. Calling them in running code throws an error.

### `addTo(xs: readonly number[], n: int): number`

Sum of the first `n` items, added from left to right and rounded after each step as `+` does.

Defined as `n <= 0 ? 0 : addTo(xs, n - 1) + xs[n - 1]`.

### `addByTo(xs: readonly T[], value: (x: T) => number, n: int): number`

Like `addTo`, for what `value` gives for each item.

Defined as `n <= 0 ? 0 : addByTo(xs, value, n - 1) + value(xs[n - 1])`.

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

### `foldFrom(xs: readonly T[], f: (total: int, x: T) => int, start: int, from: int): int`

What `f` makes of `start` and the items from position `from` on, beginning with the last.

Defined as `from >= xs.length ? start : f(foldFrom(xs, f, start, from + 1), xs[from])`.

### `sizeTo(xss: readonly (readonly T[])[], n: int): int`

How many items the first `n` arrays hold together.

Defined as `n <= 0 ? 0 : sizeTo(xss, n - 1) + xss[n - 1].length`.

### `sizeByTo(xs: readonly T[], make: (x: T) => U[], n: int): int`

How many items `make` gives for the first `n` items together.

Defined as `n <= 0 ? 0 : sizeByTo(xs, make, n - 1) + make(xs[n - 1]).length`.

### `repeatTo(s: string, n: int): string`

`s` written `n` times in a row.

Defined as `n <= 0 ? "" : repeatTo(s, n - 1) + s`.

### `escapeRegExpTo(text: string, n: int): string`

The first `n` characters of `text`, as `escapeRegExp` writes them.

Defined as `n <= 0 ? "" : escapeRegExpTo(text, n - 1) + escapedCharacter(text.charAt(n - 1))`.

### `deburrTo(text: string, n: int): string`

The first `n` characters of `text`, as `deburr` writes them.

Defined as `n <= 0 ? "" : deburrTo(text, n - 1) + plainCharacter(text.charAt(n - 1))`.

### `countNameTo(xs: readonly T[], name: (x: T) => string, key: string, n: int): int`

How many of the first `n` items have the name `key`.

Defined as `n <= 0 ? 0 : countNameTo(xs, name, key, n - 1) + (name(xs[n - 1]) === key ? 1 : 0)`.

### `finiteOf(n: number): number`

`n` without NaN and infinities: 0 for NaN, and the largest number there is, with the same sign, for an infinity.

Defined as `Number.isNaN(n) ? 0 : n === Infinity ? 1.7976931348623157e308 : n === -Infinity ? -1.7976931348623157e308 : n`.
