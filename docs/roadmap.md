# Roadmap

What tsproof can't do yet and is planned. Nothing here has a date. If one of these matters to you, say so on its issue, or [suggest something else](https://github.com/probita-ai/tsproof/issues/new).

## Language

- [Support functions that return functions and keep state](https://github.com/probita-ai/tsproof/issues/44): For example `once` and `memoize`, and callbacks that change something, as in `forEachRight`.
- [Support values of unknown type](https://github.com/probita-ai/tsproof/issues/47): Type guards can check fields and items. Using an unknown array as one of objects, `instanceof`, and more conversions do not work yet.

## Library

[The full list of functions](https://github.com/probita-ai/tsproof/issues/49) shows which are done, which are planned and which are not.

- [Support more string methods](https://github.com/probita-ai/tsproof/issues/39): `deburr`, `unescape`, `escapeRegExp` and `startCase` are left.
- [Add functions that copy, compare and merge objects](https://github.com/probita-ai/tsproof/issues/48): For example `cloneDeep`, `isEqual` and `merge`, for objects of any type. `{ ...a, ...b }`, `structuredClone` and `equal(a, b)` in contracts are done.

## Tools

- [Publish the VS Code extension](https://github.com/probita-ai/tsproof/issues/27): It has to be built from the repository today.
