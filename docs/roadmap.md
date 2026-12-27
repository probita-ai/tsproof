# Roadmap

What tsproof can't do yet and is planned. Nothing here has a date. If one of these matters to you, say so on its issue, or [suggest something else](https://github.com/probita-ai/tsproof/issues/new).

## Language

- [Finish contracts on classes](https://github.com/probita-ai/tsproof/issues/21): Facts that hold for every object of a class, and `super.method()`.
- [Support async functions](https://github.com/probita-ai/tsproof/issues/22): Other code can run at every `await`.
- [Support more string methods](https://github.com/probita-ai/tsproof/issues/39): `parseInt`, and helpers that split text into words, such as `camelCase`.
- [Support functions that return functions and keep state](https://github.com/probita-ai/tsproof/issues/44): For example `once` and `memoize`, and callbacks that change something, as in `forEachRight`.
- [Support values of unknown type](https://github.com/probita-ai/tsproof/issues/47): `typeof`, `Array.isArray` and type guards work. Reading the items and fields of unknown arrays and objects does not yet.

## Library

[The full list of functions](https://github.com/probita-ai/tsproof/issues/49) shows which are done, which are planned and which are not.

- [Add functions that copy, compare and merge objects](https://github.com/probita-ai/tsproof/issues/48): For example `cloneDeep`, `isEqual` and `merge`, for objects of any type. `{ ...a, ...b }` and `equal(a, b)` in contracts are done.

## Trust

- [Confirm proofs with a second solver](https://github.com/probita-ai/tsproof/issues/26): So that one Z3 bug can't cause a false pass.

## Tools

- [Publish the VS Code extension](https://github.com/probita-ai/tsproof/issues/27): It has to be built from the repository today.
