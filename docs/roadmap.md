# Roadmap

What tsproof can't do yet and is planned. Nothing here has a date. If one of these matters to you, say so on its issue, or [suggest something else](https://github.com/probita-ai/tsproof/issues/new).

## Language

- [Support arrays of objects and nested arrays](https://github.com/probita-ai/tsproof/issues/13): Arrays can hold numbers, booleans and strings today.
- [Allow replacing an array or object held in a field](https://github.com/probita-ai/tsproof/issues/14): For example `this.items = next`.
- [Support generic functions](https://github.com/probita-ai/tsproof/issues/16): Prove a function once for every type.
- [Let contracts describe when a function throws](https://github.com/probita-ai/tsproof/issues/18): Today every `throw` must be proved unreachable.
- [Support Map and Set](https://github.com/probita-ai/tsproof/issues/20): Lookups, counting and removing duplicates.
- [Allow contracts on constructors, static methods, getters and setters](https://github.com/probita-ai/tsproof/issues/21): Only instance methods can have contracts today.
- [Support async functions](https://github.com/probita-ai/tsproof/issues/22): Other code can run at every `await`.
- [Support more string methods](https://github.com/probita-ai/tsproof/issues/39): For example `replace`, `trim` and `toUpperCase`.
- [Support functions that take a function as a parameter](https://github.com/probita-ai/tsproof/issues/40): So that you can write and prove helpers such as `takeWhile`.
- [Support objects used as dictionaries](https://github.com/probita-ai/tsproof/issues/42): `Record<string, T>` and keys held in a variable.
- [Support functions that return functions and keep state](https://github.com/probita-ai/tsproof/issues/44): For example `once` and `memoize`.
- [Support values of unknown type](https://github.com/probita-ai/tsproof/issues/47): Checking and converting data from outside.
- [Support random values](https://github.com/probita-ai/tsproof/issues/46): Prove what holds for every outcome of `Math.random()`.

## Library

[The full list of functions](https://github.com/probita-ai/tsproof/issues/49) shows which are done, which are planned and which are not.

- [Prove that sorting keeps the original items](https://github.com/probita-ai/tsproof/issues/23): The sort example proves order and length only.
- [Add more array functions](https://github.com/probita-ai/tsproof/issues/36): For example `range`, `reverse` and `takeRight`.
- [Add set operations on arrays](https://github.com/probita-ai/tsproof/issues/37): `union`, `intersection`, `difference`, `xor` and `without`.
- [Add padding, repeating and trimming](https://github.com/probita-ai/tsproof/issues/38): For strings.
- [Add functions that split and combine arrays](https://github.com/probita-ai/tsproof/issues/41): `chunk`, `zip` and `flatten`. Needs nested arrays first.
- [Add number functions](https://github.com/probita-ai/tsproof/issues/43): `mean`, and rounding to a number of decimals.
- [Add copying, comparing and merging objects](https://github.com/probita-ai/tsproof/issues/48): For example `clone`, `isEqual` and `merge`.

## Trust

- [Confirm proofs with a second solver](https://github.com/probita-ai/tsproof/issues/26): So that one Z3 bug can't cause a false pass.

## Tools

- [Publish the VS Code extension](https://github.com/probita-ai/tsproof/issues/27): It has to be built from the repository today.
