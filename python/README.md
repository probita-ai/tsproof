# pyproof

Prove that Python functions keep their promises, for every input, with [Z3](https://github.com/Z3Prover/z3).

**Early work, not on PyPI yet.** It is the Python counterpart of [tsproof](https://github.com/probita-ai/tsproof).

```python
from pyproof import ensures, requires

def clamp(x: int, lo: int, hi: int) -> int:
    requires(lo <= hi)
    ensures(lambda r: lo <= r <= hi)
    return max(lo, min(x, hi))
```

```
$ pyproof check examples
✓ verified    clamp  2/2 goals, always ends  examples/basics.py:6
```

## Contracts

| Write | Where | Meaning |
| --- | --- | --- |
| `requires(p)` | Top of a function | Callers must make sure of `p` |
| `ensures(lambda r: p)` | Top of a function | `p` holds for the result `r`. Parameters mean the values passed in. Use `lambda:` if nothing is returned |
| `invariant(p)` | Top of a loop | `p` holds each time the loop decides whether to go on |
| `decreases(n)` | Top of a `while` loop or a recursive function | `n` gets smaller each time and is not negative, so it ends |
| `assert p` | Anywhere | Proved, not only tested |

In a `for i in range(a, b)` loop, an invariant is also checked with `i == b`, when the loop is done. `all(...)` and `any(...)` over a `range` can be used in all of them.

The contracts do nothing when your program runs, but Python still works out what is passed to `requires`, `invariant` and `decreases`. An `all(...)` there costs time.

## What it checks

- Every promise, for every path
- Every index is in the list. Negative indexes count from the end, as in Python
- Nothing is divided by zero. `//` and `%` round down, as in Python
- `requires` can be met by some input, and `ensures` says something

`int` has no upper limit in Python, so there is no overflow.

A result is `verified`, `not proved`, `unsupported`, or `conditional` if it relies on a function that is not proved. Only `verified` everywhere exits with 0. "May not end" means the promises hold if the function returns, but it is not proved that it does.

## What it supports

- `int`, `bool`, and reading from `list[int]` and `list[bool]`, with type annotations
- `if`, `while`, `for i in range(...)`, `break`, `continue`, `return`, `assert`
- `+`, `-`, `*`, `//`, `%`, comparisons, `and`, `or`, `not`, `a if c else b`
- `len`, `abs`, `min`, `max`
- Calls to functions with contracts in the same file

Anything else is refused with the line it is on. It is never guessed.

## Limits

- Types are taken from the annotations. Python doesn't check those, so use a type checker too
- Running out of memory or stack is not covered
- Code elsewhere that replaces a function or a builtin while the program runs is not seen
- A list must not be changed by another thread during a call

## Work on it

```
uv venv && uv pip install -e . pytest
.venv/bin/pytest
```

`tests/fuzz.py` writes random functions, runs them, and reports any proof that a real run contradicts.
