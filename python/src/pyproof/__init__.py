"""Contracts for Python functions. They do nothing when the program runs; `pyproof check` proves them."""

from collections.abc import Callable

__all__ = ["decreases", "ensures", "invariant", "requires"]


def requires(condition: bool) -> None:
    """What callers must make sure of. Write it at the top of the function."""


def ensures(promise: Callable[..., bool]) -> None:
    """What holds for the result, as in `ensures(lambda r: r >= 0)`. Parameters mean the values passed in."""


def invariant(condition: bool) -> None:
    """What holds each time a loop is about to decide whether to go on. Write it at the top of the loop."""


def decreases(measure: int) -> None:
    """A whole number that gets smaller each time round, or with each recursive call, and is not negative."""
