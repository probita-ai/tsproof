# Roadmap

What tsproof can't do yet and is planned. Nothing here has a date. If one of these matters to you, say so on its issue, or [suggest something else](https://github.com/probita-ai/tsproof/issues/new).

## Language

- [Support arrays of objects and nested arrays](https://github.com/probita-ai/tsproof/issues/13): Arrays can hold numbers, booleans and strings today.
- [Allow replacing an array or object held in a field](https://github.com/probita-ai/tsproof/issues/14): For example `this.items = next`.
- [Support array methods that take a function](https://github.com/probita-ai/tsproof/issues/15): `map`, `filter`, `every`, `some`, `find` and `reduce`.
- [Support generic functions](https://github.com/probita-ai/tsproof/issues/16): Prove a function once for every type.
- [Let contracts describe when a function throws](https://github.com/probita-ai/tsproof/issues/18): Today every `throw` must be proved unreachable.
- [Support Map and Set](https://github.com/probita-ai/tsproof/issues/20): Lookups, counting and removing duplicates.
- [Allow contracts on constructors, static methods, getters and setters](https://github.com/probita-ai/tsproof/issues/21): Only instance methods can have contracts today.
- [Support async functions](https://github.com/probita-ai/tsproof/issues/22): Other code can run at every `await`.

## Library

- [Prove that sorting keeps the original items](https://github.com/probita-ai/tsproof/issues/23): The sort example proves order and length only.
- [Add more functions to tsproof/std](https://github.com/probita-ai/tsproof/issues/24): Strings, new arrays and in-place changes.

## Trust

- [Confirm proofs with a second solver](https://github.com/probita-ai/tsproof/issues/26): So that one Z3 bug can't cause a false pass.

## Tools

- [Publish the VS Code extension](https://github.com/probita-ai/tsproof/issues/27): It has to be built from the repository today.
