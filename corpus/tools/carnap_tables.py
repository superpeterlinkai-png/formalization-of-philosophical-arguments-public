"""Recalculate Carnap & Bar-Hillel (1952), Table V and Carnap (1966), Tables 1–2.

Independent numerical checks. The Lean arguments use the indicated integer
bounds. Their statistical and textual premises are not theorems of arithmetic.
Uses only the standard library.
"""
from fractions import Fraction as Q
from math import factorial, isqrt, log2
from statistics import NormalDist


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def atan_reciprocal(m, n):
    """Taylor polynomial for atan(1/m), through degree 2n+1."""
    return sum(Q((-1)**i, (2*i + 1) * m**(2*i + 1)) for i in range(n+1))


def constant_bounds():
    # Machin's identity for pi and alternating upper/lower sums.
    lo = 16*atan_reciprocal(5, 17) - 4*atan_reciprocal(239, 18)
    hi = 16*atan_reciprocal(5, 18) - 4*atan_reciprocal(239, 17)
    scale = 10**20
    a = isqrt((scale**2)//(2*hi))
    b = isqrt((scale**2)//(2*lo)) + 1
    require(a*a*2*hi <= scale**2 < b*b*2*lo, "normalizer")
    return Q(a, scale), Q(b, scale)


def integral(left, right, n):
    """Integrate truncated exp(-z²/2) after z=(F-70)/10, |z| ≤ 2.6.

    Taylor's remainder at nonpositive arguments gives a lower bound for odd n
    and an upper bound for even n. This works across zero as well.
    """
    x, y = Q(left - 70, 10), Q(right - 70, 10)
    return sum((y**(2*i+1) - x**(2*i+1)) / ((-2)**i * factorial(i) * (2*i+1))
               for i in range(n+1))


def audit(verbose=False):
    # First two columns as printed in MIT TR 247, Table V. Entries are
    # numerators over 64. The column order in the later text is reversed.
    messages = list(range(1, 7)) + list(range(59, 65))
    first = [1]*12
    second = [1, 2, 3, 4, 5, 6, 59, 60, 61, 62, 63, 64]
    require(len(messages) == len(first) == len(second), "Table V")
    for n, printed_cumulative, printed_increase in zip(messages, first, second):
        cont = Q(n, 64)
        delta = cont - Q(n-1, 64)
        require((printed_cumulative, printed_increase) == (64*delta, 64*cont), n)
        if verbose:
            info = log2(64/(64-n)) if n < 64 else float("inf")
            print(f"V  m={n:2}   cont={cont}   change={delta}   inf={info:.5f}")

    scale = 10**6
    c, d = constant_bounds()
    # Published order. Intervals are the actual endpoints in Table 1 and
    # the integer endpoints in Table 2. No truncation of the Gaussian.
    forecasts = [(70, 71, 39827), (69, 72, 119087), (86, 87, 10233), (84, 89, 52040)]
    rounded = [(64, 77, 483783), (62, 79, 604084), (60, 81, 705678),
               (57, 83, 806399), (54, 87, 900635), (51, 90, 948533),
               (47, 94, 981078), (44, 96, 990677)]
    target = [50, 60, 70, 80, 90, 95, 98, 99]
    for i, (left, right, k) in enumerate(forecasts+rounded):
        lower, upper = c * integral(left, right, 35), d * integral(left, right, 36)
        require(Q(k, scale) < lower <= upper < Q(k+1, scale), (left, right))
        if i >= 4:
            width = right - left
            require(left == 70-width//2 and right == 70+(width+1)//2, width)
            # Width for the intended mass on a continuous scale. The book
            # picks nearby integer widths, with no guarantee of that mass.
            w = 2*(NormalDist(70, 10).inv_cdf(.5+target[i-4]/200) - 70)
            require(abs(width - w) < 0.5, (width, w))
        if verbose:
            print(f"{left}–{right} °F   {k/scale:.6f} < P < {(k+1)/scale:.6f}")

    print("Carnap numerical checks completed (1952 table V, 1966 tables 1 and 2).")


if __name__ == "__main__":
    audit(verbose=True)
