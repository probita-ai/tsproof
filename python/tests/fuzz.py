"""Writes random functions, runs them on every small input, and compares that with what pyproof says.

    python tests/fuzz.py --seed 1 --count 200

Inputs are limited to a small range, so the smallest and largest results are known exactly. A promise just inside
them must never be proved, and a counterexample must be a real one.
"""

from __future__ import annotations

import argparse
import itertools
import random
from collections.abc import Callable
from typing import Any

from pyproof.verify import check

PARAMS = {"p": range(-3, 4), "q": range(-3, 4), "c": (False, True), "xs": [list(x) for n in range(3) for x in itertools.product((-1, 0, 2), repeat=n)]}
LIMITS = """    requires(-3 <= p <= 3 and -3 <= q <= 3)
    requires(len(xs) <= 2 and all(xs[i] == -1 or xs[i] == 0 or xs[i] == 2 for i in range(len(xs))))
"""


class Skip(Exception):
    """The input is not allowed, or the run takes too long."""


class Broken(Exception):
    """Something pyproof should have noticed."""


class Writer:
    def __init__(self, rng: random.Random, helper: bool) -> None:
        self.r, self.helper, self.n = rng, helper, 0

    def number(self, names: list[str], depth: int = 2) -> str:
        r = self.r
        if depth == 0 or r.random() < 0.25:
            return r.choice([*names, *names, str(r.randint(-3, 3)), "len(xs)"])
        a, b = self.number(names, depth - 1), self.number(names, depth - 1)
        k = r.randrange(12)
        if k < 5:
            return f"({a} {r.choice('+-*')} {b})"
        if k < 7:
            return f"({a} {r.choice(['//', '%'])} {r.choice([b, '2', '-2', '3', '-3'])})"
        if k == 7:
            return f"{r.choice(['min', 'max'])}({a}, {b})"
        if k == 8:
            return f"abs({a})"
        if k == 9:
            return f"xs[{r.choice([a, '0', '-1'])}]"
        if k == 10 and self.helper:
            return f"h({a}, {b}, {self.truth(names, 0)}, xs)"
        return f"({a} if {self.truth(names, depth - 1)} else {b})"

    def truth(self, names: list[str], depth: int = 1) -> str:
        r = self.r
        if depth and r.random() < 0.4:
            a, b = self.truth(names, depth - 1), self.truth(names, depth - 1)
            return r.choice([f"({a} and {b})", f"({a} or {b})", f"(not {a})", f"({a} == {b})"])
        if r.random() < 0.2:
            return "c"
        if r.random() < 0.15:
            i = f"i{self.n}"
            self.n += 1
            return f"{r.choice(['all', 'any'])}(xs[{i}] {r.choice(['<', '<=', '==', '!='])} {r.choice(names)} for {i} in range({r.choice(['0, ', '', '1, '])}len(xs)))"
        a, b = self.number(names, depth), self.number(names, depth)
        if r.random() < 0.2:
            return f"{a} {r.choice(['<', '<='])} {b} {r.choice(['<', '==', '!='])} {self.number(names, 0)}"
        return f"{a} {r.choice(['<', '<=', '>', '>=', '==', '!='])} {b}"

    def block(self, names: list[str], indent: int, depth: int, loop: bool = False) -> list[str]:
        pad, out, names = " " * indent, [], list(names)
        for _ in range(self.r.randint(1, 3)):
            k = self.r.randrange(10)
            if k < 4:
                v = self.r.choice(["a", "b", "d"])
                out.append(f"{pad}{v} = {self.number(names)}")
                if v not in names:
                    names.append(v)
            elif k == 4 and "a" in names and "b" in names:
                out.append(pad + self.r.choice(["a, b = b, a", "a += b", "b -= a", "a //= 2", "b %= -3"]))
            elif k == 5:
                out.append(f"{pad}if {self.truth(names)}:\n" + "\n".join(self.block(names, indent + 4, 0, loop)))
                if self.r.random() < 0.5:
                    out.append(f"{pad}else:\n" + "\n".join(self.block(names, indent + 4, 0, loop)))
            elif k == 6:
                out.append(f"{pad}if {self.truth(names)}:\n{pad}    return {self.number(names)}")
            elif k == 7 and loop:
                out.append(f"{pad}if {self.truth(names)}:\n{pad}    {self.r.choice(['break', 'continue'])}")
            elif k >= 8 and depth:
                i = f"k{self.n}"
                self.n += 1
                if self.r.random() < 0.5:
                    span = self.r.choice(["len(xs)", "3", "p", "q, p", "1, len(xs)", "a" if "a" in names else "2"])
                    out += [f"{pad}for {i} in range({span}):", f"{pad}    invariant({self.truth([*names, i], 0)})"] if self.r.random() < 0.5 else [f"{pad}for {i} in range({span}):"]
                    out += self.block([*names, i], indent + 4, depth - 1, True)
                else:
                    top = self.r.choice(["3", "p", "len(xs)"])
                    out += [f"{pad}{i} = {self.r.choice(['0', 'q'])}", f"{pad}while {i} < {top}:", f"{pad}    invariant({self.r.choice(['True', self.truth([*names, i], 0)])})", f"{pad}    decreases({top} - {i})"]
                    step = f"{pad}    {i} += {self.r.choice(['1', '1', '2', 'abs(p)'])}"
                    inner = self.block([*names, i], indent + 4, depth - 1, True)
                    out += [step, *inner] if self.r.random() < 0.6 else [*inner, step]
        return out or [f"{pad}pass"]

    def function(self, name: str) -> str:
        body = self.block(["p", "q"], 4, 1)
        return f"def {name}(p: int, q: int, c: bool, xs: list[int]) -> int:\n{LIMITS}    ensures(PROMISE)\n" + "\n".join(body) + f"\n    return {self.number(['p', 'q'], 1)}\n"


def load(source: str) -> Callable[..., Any]:
    """The function as it really runs, but where broken contracts are noticed."""
    steps = [0]

    def requires(ok: bool) -> None:
        if not ok:
            raise Skip

    def invariant(ok: bool) -> None:
        steps[0] += 1
        if steps[0] > 20:
            raise Skip
        if not ok:
            raise Broken("invariant")

    def needed(ok: bool) -> None:
        if not ok:
            raise Broken("requires")

    source = source.replace("requires(p <= 3)", "needed(p <= 3)")
    def limited(*args: int) -> range:
        if len(range(*args)) > 20:
            raise Skip
        return range(*args)

    env: dict[str, Any] = {"range": limited, "needed": needed, "requires": requires, "ensures": lambda f: None, "invariant": invariant, "decreases": lambda n: None}
    exec("\n".join(x for x in source.splitlines() if not x.startswith("from pyproof")), env)

    def run(*args: Any) -> Any:
        steps[0] = 0
        return env["f"](*args)

    return run


def outcomes(source: str) -> list[tuple[tuple[Any, ...], Any]]:
    run, out = load(source), []
    for args in itertools.product(*PARAMS.values()):
        try:
            out.append((args, run(*args)))
        except Skip:
            pass
        except (IndexError, ZeroDivisionError, UnboundLocalError, Broken) as e:
            out.append((args, e))
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=random.randrange(10**6))
    parser.add_argument("--count", type=int, default=100)
    args = parser.parse_args(argv)
    rng, tally, problems = random.Random(args.seed), {}, 0

    def problem(what: str, source: str, detail: object) -> None:
        nonlocal problems
        problems += 1
        print(f"\n{what}: {detail}\n{source}")

    for _ in range(args.count):
        helper, before, h = rng.random() < 0.3, "", None
        if helper:
            low = rng.randint(-4, 0)
            before = f"def h(p: int, q: int, c: bool, xs: list[int]) -> int:\n    requires(p <= 3)\n    ensures(lambda r: r >= p + {low} and (c or r == p + {low}))\n    return p + {low} + (abs(q) if c else 0)\n\n\n"
        body = before + Writer(rng, helper).function("f")
        real = outcomes(body.replace("PROMISE", "lambda r: True"))
        good = [r for _, r in real if type(r) is int]
        fails = len(good) != len(real)
        low, high = (min(good), max(good)) if good else (0, 0)
        # The first is true exactly when nothing else goes wrong. The others are not.
        for promise, true in ((f"{low} <= r <= {high}", True), (f"r > {low}", False), (f"r != {rng.choice(good) if good else 0}", False)):
            source = "from pyproof import decreases, ensures, invariant, requires\n\n\n" + body.replace("PROMISE", f"lambda r: {promise}")
            try:
                reports = {r.name: r for r in check(source, 3000)}
            except Exception as e:
                problem("CRASH", source, repr(e))
                continue
            f = reports["f"]
            tally[f.status] = tally.get(f.status, 0) + 1
            if f.status in ("verified", "conditional") and (fails or (good and not true)):
                problem("FALSE PROOF", source, next((x for x in real if type(x[1]) is not int or not eval(promise, {"r": x[1]})), None))
            for x in f.failures:
                # A run does not look at an invariant when a loop goes round zero times.
                if x.reason == "false" and not x.abstract and x.kind != "invariant":
                    if "?" in "".join(x.example.values()):
                        continue
                    values = tuple(eval(v) for v in x.example.values())
                    try:
                        r = load(source)(*values)
                        wrong = x.kind != "ensures" or eval(promise, {"r": r})
                    except Skip:
                        wrong = True
                    except (IndexError, ZeroDivisionError, Broken):
                        wrong = False
                    if wrong:
                        problem("WRONG COUNTEREXAMPLE", source, (x.kind, x.text, x.example, x.result))
    print(f"seed {args.seed}: {problems} problem(s). {tally}")
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
