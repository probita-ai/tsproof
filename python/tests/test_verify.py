"""ok_ functions must be proved, bad_<kind>_ must fail with that kind of goal, and no_ must be refused."""

from pathlib import Path

import pytest

from pyproof.cli import main
from pyproof.verify import check

HEAD = "from pyproof import decreases, ensures, invariant, requires\n"


def wrong(source: str, head: str = HEAD) -> list[str]:
    out = []
    for r in check(head + source):
        if r.name.startswith("ok_"):
            good = r.status == "verified"
        elif r.name.startswith("no_"):
            good = r.status == "unsupported"
        elif r.name.startswith("bad_"):
            good = r.status == "not proved" and r.failures[0].kind == r.name.split("_")[1]
        else:
            continue
        if not good:
            out.append(f"{r.name}: {r.status} {r.message} {[(f.kind, f.text) for f in r.failures]}")
    return out


def test_numbers() -> None:
    assert wrong("""
def ok_floor(a: int, b: int) -> int:
    requires(b != 0)
    ensures(lambda r: a == b * r + a % b)
    return a // b
def ok_negative() -> int:
    ensures(lambda r: r == -4)
    return 7 // -2
def ok_remainder() -> int:
    ensures(lambda r: r == -1)
    return 7 % -2
def ok_sign(a: int, b: int) -> int:
    requires(b < 0)
    ensures(lambda r: b < r <= 0)
    return a % b
def bad_ensures_sign(a: int, b: int) -> int:
    requires(b != 0)
    ensures(lambda r: r >= 0)
    return a % b
def bad_division(a: int, b: int) -> int:
    ensures(lambda r: r == a // b)
    return a // b
def ok_large(a: int) -> int:
    ensures(lambda r: r > a)
    return a + 1
def ok_chain(a: int) -> bool:
    ensures(lambda r: r == (a > 0 and a < 5))
    return 0 < a < 5
def no_mixed(a: int, b: bool) -> bool:
    ensures(lambda r: r)
    return a == b
def no_true_division(a: int) -> int:
    ensures(lambda r: r == a)
    return a / 1
def no_truthy(a: int) -> bool:
    ensures(lambda r: r)
    return not a
""") == []


def test_lists() -> None:
    assert wrong("""
def ok_last(xs: list[int]) -> int:
    requires(len(xs) > 0)
    ensures(lambda r: r == xs[len(xs) - 1])
    return xs[-1]
def bad_index(xs: list[int]) -> int:
    ensures(lambda r: r == r + 0 and len(xs) >= 0 and r == xs[0])
    return xs[0]
def bad_index_end(xs: list[int]) -> int:
    requires(len(xs) > 0)
    ensures(lambda r: r > 0)
    return xs[len(xs)]
def bad_index_contract(xs: list[int]) -> int:
    ensures(lambda r: r == xs[5])
    return 0
def ok_guarded(xs: list[int]) -> bool:
    ensures(lambda r: not r or len(xs) > 0)
    return len(xs) > 0 and xs[0] == 1
def no_change(xs: list[int]) -> int:
    ensures(lambda r: r == 0)
    xs[0] = 1
    return 0
def no_append(xs: list[int]) -> int:
    ensures(lambda r: r == 0)
    xs.append(1)
    return 0
""") == []


def test_loops() -> None:
    assert wrong("""
def ok_count(n: int) -> int:
    requires(n >= 0)
    ensures(lambda r: r == n)
    k = 0
    for i in range(n):
        invariant(k == i)
        k += 1
    return k
def bad_ensures_empty(n: int) -> int:
    ensures(lambda r: r == n)
    k = 0
    for i in range(n):
        invariant(k == i)
        k += 1
    return k
def bad_invariant(n: int) -> int:
    requires(n > 0)
    ensures(lambda r: r == n)
    k = 0
    for i in range(n):
        invariant(k == i and i < n)
        k += 1
    return k
def bad_ensures_forgotten(n: int) -> int:
    ensures(lambda r: r == 0)
    k = 0
    for i in range(n):
        k += 1
    return k
def bad_decreases(n: int) -> int:
    ensures(lambda r: r >= n)
    k = 0
    while k < n:
        decreases(n - k)
        k += 0
    return k
def bad_ensures_break(n: int) -> int:
    ensures(lambda r: r >= n)
    k = 0
    while k < n:
        decreases(n - k)
        k += 1
        if k == 3:
            break
    return k
def no_after(n: int) -> int:
    ensures(lambda r: r == n - 1)
    for i in range(n):
        pass
    return i
def no_counter(n: int) -> int:
    ensures(lambda r: r == n)
    for i in range(n):
        i = 0
    return n
""") == []


def test_calls() -> None:
    assert wrong("""
def ok_inc(n: int, by: int = 1) -> int:
    requires(by > 0)
    ensures(lambda r: r > n)
    return n + by
def ok_use(n: int) -> int:
    ensures(lambda r: r > n + 1)
    return ok_inc(n=ok_inc(n), by=2)
def bad_ensures_only_promise(n: int) -> int:
    ensures(lambda r: r == n + 1)
    return ok_inc(n)
def bad_requires(n: int) -> int:
    ensures(lambda r: r > n)
    return ok_inc(n, n)
def ok_short(n: int) -> bool:
    ensures(lambda r: r or n != 0)
    return n == 0 or ok_inc(1, abs(n)) > 1
def ok_sum(n: int) -> int:
    requires(n >= 0)
    ensures(lambda r: 2 * r == n * (n + 1))
    decreases(n)
    return 0 if n == 0 else n + ok_sum(n - 1)
def bad_decreases_forever(n: int) -> int:
    ensures(lambda r: r > 0)
    decreases(n)
    return bad_decreases_forever(n)
def ok_nothing(n: int) -> None:
    requires(n > 0)
    ensures(lambda: n >= 1)
    assert n > 0
def bad_return(n: int) -> int:
    ensures(lambda r: r == n)
    if n > 0:
        return n
def bad_assert(n: int) -> int:
    ensures(lambda r: r == n)
    assert n != 7
    return n
def ok_entry(n: int) -> int:
    ensures(lambda r: r == n + 1)
    n += 1
    return n
def bad_ensures_entry(n: int) -> int:
    ensures(lambda r: r == n)
    n += 1
    return n
""") == []


def test_promises_that_say_nothing() -> None:
    reports = check(HEAD + """
def a(n: int) -> int:
    requires(n > 0 and n < 0)
    ensures(lambda r: r == 1)
    return 2
def b(n: int) -> int:
    ensures(lambda r: r == r)
    return n
""")
    assert [r.failures[0].reason for r in reports] == ["contradiction", "trivial"]


def test_relying_on_what_is_not_proved() -> None:
    reports = {r.name: r for r in check(HEAD + """
def lie(n: int) -> int:
    ensures(lambda r: r == 5)
    return n
def user() -> int:
    ensures(lambda r: r == 5)
    return lie(1)
def far() -> int:
    ensures(lambda r: r == 5)
    return user()
def even(n: int) -> bool:
    ensures(lambda r: r)
    return odd(n)
def odd(n: int) -> bool:
    ensures(lambda r: r)
    return even(n)
""")}
    assert [reports[n].status for n in ("lie", "user", "far", "even")] == ["not proved", "conditional", "conditional", "verified"]
    assert not reports["even"].terminates


@pytest.mark.parametrize("extra", [
    "def len(xs): return 7", "len = lambda xs: 7", "import other as len", "for len in [1]: pass", "from other import *",
    "def change():\n    global len\n    len = None", "requires = print", "def ok_size(xs): return 1", "class int: pass",
])
def test_names_with_another_meaning(extra: str) -> None:
    source = "def ok_size(xs: list[int]) -> int:\n    requires(True)\n    ensures(lambda r: r == len(xs))\n    return len(xs)\n"
    assert wrong(source) == []
    for text in (extra + "\n" + source, source + extra + "\n"):
        assert all(r.status == "unsupported" for r in check(HEAD + text)), extra


def test_refused_places() -> None:
    assert wrong("""
class C:
    def no_method(self, n: int) -> int:
        ensures(lambda r: r == n)
        return n
async def no_async(n: int) -> int:
    ensures(lambda r: r == n)
    return n
@cache
def no_decorated(n: int) -> int:
    ensures(lambda r: r == n)
    return n
def no_local_len(xs: list[int], len: int) -> int:
    ensures(lambda r: r == len(xs))
    return 0
def no_late(n: int) -> int:
    n += 1
    ensures(lambda r: r == n)
    return n
def no_unsure(c: bool) -> int:
    ensures(lambda r: r == 1)
    if c:
        x = 1
    return x
def no_generator(n: int) -> int:
    ensures(lambda r: r == n)
    yield 1
    return n
def no_walrus(n: int) -> int:
    ensures(lambda r: r == n)
    return (m := n)
def no_call_in_all(n: int) -> bool:
    ensures(lambda r: r)
    return all(ok_id(i) == i for i in range(n))
def ok_id(n: int) -> int:
    ensures(lambda r: r == n)
    return n
""") == []


@pytest.mark.parametrize("line", ["import pyproof", "import pyproof as p", "from pyproof import ensures as e", "from pyproof import *"])
def test_imports_that_would_hide_contracts(line: str) -> None:
    with pytest.raises(ValueError, match="import contracts by name"):
        check(line)


def test_examples_and_command_line(capsys: pytest.CaptureFixture[str], tmp_path: Path) -> None:
    assert main(["check", str(Path(__file__).parent.parent / "examples")]) == 0
    assert "5 verified" in capsys.readouterr().out
    bad = tmp_path / "bad.py"
    bad.write_text(HEAD + "def f(n: int) -> int:\n    ensures(lambda r: r > n)\n    return n\n")
    assert main(["check", str(bad)]) == 1
    assert "counterexample: n = 0, result = 0" in capsys.readouterr().out
    bad.write_text("def f(:")
    assert main(["check", str(bad)]) == 1
    bad.write_text("x = 1")
    assert main(["check", str(bad)]) == 1
