"""Functions that pyproof proves."""

from pyproof import decreases, ensures, invariant, requires


def clamp(x: int, lo: int, hi: int) -> int:
    requires(lo <= hi)
    ensures(lambda r: lo <= r <= hi)
    ensures(lambda r: r == x or r == lo or r == hi)
    return max(lo, min(x, hi))


def index_of(xs: list[int], x: int) -> int:
    ensures(lambda r: -1 <= r < len(xs))
    ensures(lambda r: r == -1 or xs[r] == x)
    ensures(lambda r: r != -1 or all(xs[i] != x for i in range(len(xs))))
    for i in range(len(xs)):
        invariant(all(xs[j] != x for j in range(i)))
        if xs[i] == x:
            return i
    return -1


def largest(xs: list[int]) -> int:
    requires(len(xs) > 0)
    ensures(lambda r: all(xs[i] <= r for i in range(len(xs))))
    ensures(lambda r: any(xs[i] == r for i in range(len(xs))))
    best = xs[0]
    for i in range(1, len(xs)):
        invariant(all(xs[j] <= best for j in range(i)))
        invariant(any(xs[j] == best for j in range(i)))
        best = max(best, xs[i])
    return best


def binary_search(xs: list[int], x: int) -> int:
    requires(all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs))))
    ensures(lambda r: -1 <= r < len(xs))
    ensures(lambda r: r == -1 or xs[r] == x)
    ensures(lambda r: r != -1 or all(xs[i] != x for i in range(len(xs))))
    lo, hi = 0, len(xs)
    while lo < hi:
        invariant(0 <= lo <= hi <= len(xs))
        invariant(all(xs[i] < x for i in range(lo)))
        invariant(all(xs[i] > x for i in range(hi, len(xs))))
        decreases(hi - lo)
        mid = (lo + hi) // 2
        if xs[mid] < x:
            lo = mid + 1
        elif xs[mid] > x:
            hi = mid
        else:
            return mid
    return -1


def gcd(a: int, b: int) -> int:
    requires(a >= 0 and b >= 0)
    ensures(lambda r: r >= 0)
    decreases(b)
    return a if b == 0 else gcd(b, a % b)
