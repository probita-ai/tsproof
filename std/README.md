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

## Arrays

`import { … } from "tsproof/std/array"`

### `first(xs: readonly int[]): int`

First item.

```ts
first([4, 7, 9]); // 4
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `r === xs[0]`

### `last(xs: readonly int[]): int`

Last item.

```ts
last([4, 7, 9]); // 9
```

Requires:
- `xs.length > 0`

Proved about the result `r`:
- `r === xs[xs.length - 1]`

### `nth(xs: readonly int[], i: int): int`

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

### `take(xs: readonly int[], n: int): int[]`

A new array with the first `n` items, or all of them if there are fewer.

```ts
take([4, 7, 9], 2); // [4,7]
```

Requires:
- `n >= 0`

Proved about the result `r`:
- `r.length === Math.min(n, xs.length)`
- `forall(0, r.length, (i) => r[i] === xs[i])`

### `drop(xs: readonly int[], n: int): int[]`

A new array without the first `n` items.

```ts
drop([4, 7, 9], 2); // [9]
```

Requires:
- `n >= 0`

Proved about the result `r`:
- `r.length === Math.max(xs.length - n, 0)`
- `forall(0, r.length, (i) => r[i] === xs[n + i])`

### `concat(xs: readonly int[], ys: readonly int[]): int[]`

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

### `fill(xs: int[], value: int): void`

Sets every item to `value`, changing the array itself.

```ts
const xs = [4, 7, 9]; fill(xs, 0); xs; // [0,0,0]
```

Proved about the array afterwards:
- `xs.length === old(xs).length`
- `forall(0, xs.length, (i) => xs[i] === value)`

### `swap(xs: int[], i: int, j: int): void`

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

### `tail(xs: readonly int[]): int[]`

A new array with everything but the first item. Empty if there is nothing left.

```ts
tail([4, 7, 9]); // [7,9]
```

Proved about the result `r`:
- `r.length === Math.max(xs.length - 1, 0)`
- `forall(0, r.length, (i) => r[i] === xs[i + 1])`

### `initial(xs: readonly int[]): int[]`

A new array with everything but the last item. Empty if there is nothing left.

```ts
initial([4, 7, 9]); // [4,7]
```

Proved about the result `r`:
- `r.length === Math.max(xs.length - 1, 0)`
- `forall(0, r.length, (i) => r[i] === xs[i])`

### `takeRight(xs: readonly int[], n: int): int[]`

A new array with the last `n` items, or all of them if there are fewer.

```ts
takeRight([4, 7, 9], 2); // [7,9]
```

Requires:
- `n >= 0`

Proved about the result `r`:
- `r.length === Math.min(n, xs.length)`
- `forall(0, r.length, (i) => r[i] === xs[xs.length - r.length + i])`

### `dropRight(xs: readonly int[], n: int): int[]`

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

### `reverse(xs: int[]): void`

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

### `at(xs: readonly int[], positions: readonly int[]): int[]`

A new array with the items at the given positions, in that order.

```ts
at([4, 7, 9], [2, 0]); // [9,4]
```

Requires:
- `forall(0, positions.length, (i) => 0 <= positions[i] && positions[i] < xs.length)`

Proved about the result `r`:
- `r.length === positions.length`
- `forall(0, r.length, (i) => r[i] === xs[positions[i]])`

### `replaceAll(xs: int[], next: readonly int[]): void`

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

### `removeAt(xs: int[], position: int): int`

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
- `implies(s.includes(separator), s.endsWith(r) && r.length === s.length - s.indexOf(separator) - separator.length)`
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

### `repeatTo(s: string, n: int): string`

`s` written `n` times in a row.

Defined as `n <= 0 ? "" : repeatTo(s, n - 1) + s`.
