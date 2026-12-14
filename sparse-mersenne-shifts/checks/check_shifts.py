"""Finite exact checks for Sparse changes of denominator in reciprocal Mersenne sums."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd, lcm

if not __debug__:
    raise SystemExit("Run without -O so that the assertions are checked.")


@cache
def w(n, b=1):
    """The weight at exponent n for shift b."""
    return Q(1, (1 << n) - b)


@cache
def T(n):
    return Q(1, 2**n) + Q(1, 3 * 4**n)


def expand(x, start, stop, b=4):
    """Execute all steps starting at or before stop, including two-index steps."""
    r, n, last, terms = x, start, 0, []
    while n <= stop:
        assert 0 < r <= T(n - 1)
        if r <= T(n):
            n += 1
            continue
        if r > w(n):
            shift = 1
        else:
            n += 1
            shift = b
            assert n >= 2 * last
            last = n
        r -= w(n, shift)
        terms.append((n, shift))
        n += 1
    assert 0 < r <= T(n - 1)
    assert r + sum(w(i, t) for i, t in terms) == x
    return terms, n, r


def check_steps():
    tested = 0
    for n in range(4, 161):
        z = Q(1, 2**n)
        assert T(n - 1) < w(n) + T(n)
        assert w(n) - w(n + 1, 4) == z/2 - z**3 / ((1 - z) * (1 - 2*z))
        # Both decision boundaries, a point between them, the obstruction
        # xi_n, and the largest remainder allowed at the start of the step.
        for x in (T(n), (T(n) + w(n))/2, w(n) - z**3, w(n), T(n - 1)):
            terms, _, _ = expand(x, n, 2*n + 2)
            if T(n) < x <= w(n):
                assert terms[0] == (n + 1, 4)
                assert terms[1:n] == [(j, 1) for j in range(n + 2, 2*n + 1)]
            elif x <= T(n):
                assert terms[0][0] > n
            else:
                assert terms[0] == (n, 1)
            tested += 1
        if n >= 7:
            # In L_n successive terms from k=4 have ratio less than 3z/2.
            upper = z + z*z + 9*z**3/7 + 27*z**4 / (15 * (1 - 3*z/2))
            assert upper - (w(n) - z**3) < 2*z**3
            j = 3*n//2 - 1
            assert w(j, 3) - w(j) > Q(2, 4**j) > 2*z**3
            assert w(j, 3) - w(j, 2) > 4*z**3
    print(f"Shift 4: {tested} decision tests for n=4..160")
    print("Shift 3: cost of the last forced change exceeds the surplus for n=7..160")


def check_estimates():
    for n in range(4, 257):
        z = Q(1, 2**n)
        for b in (Q(11, 3), 4):
            v = w(n + 1, b)
            assert v < T(n)
            assert 0 < w(n) - v < T(n + 1)
            assert z**3 / (7 * (1 - z)) + v - w(n + 1) < z*z
        assert w(n, 3) - w(n) < z
        assert z + z*z + 9*z**3/7 > w(n)
        # For shift 2 the coefficients from k=2 onwards are at most 2/3.
        assert z + 2*z*z / (3 * (1 - z)) < w(n) - z**3
        if n >= 5:
            f = 1 / ((1 - z) * (1 - 4*z))
            assert f > 1 + 5*z and 3*f < 4
            assert 16*z**4 / (3 * (1 - 4*z*z)) < 6*z**4 < 10*z**3
            assert 4*z*z / (3 * (1 - 2*z)) < 2*z*z
            assert 4*z*z / (1 - 8*z*z) < 5*z*z
    print("Step estimates at 11/3 and 4 and coverage bounds at 2 and 3 for n=4..256")
    print("Forcing inequalities for s=5..256")


def check_change_blocks():
    def coefficient(b, k):
        return (b - 1) * Q(4**k - 1, 3 * 4**k)

    assert coefficient(Q(7, 2), 1) == Q(5, 8)
    assert coefficient(Q(7, 2), 2) == Q(25, 32)
    for b in (Q(3073, 1024), Q(49, 16), Q(13, 4), Q(7, 2), Q(11, 3), 4):
        k = 1
        while coefficient(b, k) <= Q(2, 3):
            k += 1
        assert coefficient(b, k) < 1
        for n in range(32, 97):
            gain = sum(w(j, b) - w(j) for j in range(n + 1, n + k + 1))
            # For every R_n < r <= w_n the shortfall is between
            # gain - (w_n - T_n) and gain. It stays fixed through 2n.
            assert gain > coefficient(b, k) / 4**n
            assert w(n) - T(n) < gain < Q(1, 4**n)
            assert n + k <= 2*n
            for j in range(n + k, 2*n + 1):
                assert T(j) > gain
        print(f"Shift {b}: block length {k}, shortfall bounds for n=32..96")


def check_denominators():
    def A(s):
        return (2**(s - 2) - 1) * (2**s - 1)

    paths = 0
    for first in range(3, 10):
        for offsets in product((-2, -1, 0, 1), repeat=4):
            s = first
            D = 4*A(s)
            correction = w(s, 4) - w(s)
            assert correction == Q(3, D)
            for offset in offsets:
                t = 2*s + offset
                G = gcd(D // 4, A(t))
                new_D = lcm(D, 4*A(t))
                correction += w(t, 4) - w(t)
                assert (new_D * correction).denominator == 1
                ratio = Q(new_D, D * 4**(2*(t - s)))
                assert ratio < Q(4, G * 4**(offset + 2))
                if offset == -2:
                    assert G % (2**(s - 2) - 1) == 0
                s, D = t, new_D
            paths += 1
    print(f"Correction denominators: {paths} paths of four steps each")

    # In the persistent t=2s-1 case, test two returns for each odd m.
    # Modular exponentiation avoids forming the full Mersenne number.
    for m in range(3, 32, 2):
        order = next(v for v in range(1, m) if pow(2, v, m) == 1)
        for v in (order, 2*order):
            t = 1 + 2**v * (m - 1)
            assert t % m == 0 and pow(2, t, 2**m - 1) == 1
    print("Recurring factors: two returns for each odd m=3..31")

    # No spacing. Test a cluster, a long jump, then another cluster.
    # For j>=3 the correction is <7*4**(-j), so the tail starting
    # at t is less than 10*4**(-t), even if every position is used.
    for stop in range(5, 13):
        S = sum(range(3, stop + 1))
        approx = Q(1, 2) - sum(w(j, 4) - w(j) for j in range(3, stop + 1))
        q = approx.denominator
        assert q <= 2 * 4**S
        for d in range(2, 10):
            t = (d + 2)*S
            sample = sum(w(j, 4) - w(j) for j in range(t, t + 5))
            assert 0 < sample < Q(10, 4**t) < Q(1, q**d)
    print("Clustered changes: 64 denominator and tail comparisons")


def check_forcing():
    # Compose from the inside out. Check the two endpoints separately,
    # including equality at the upper endpoint of the innermost interval.
    changes = [6 * 2**i for i in range(7)]
    m = 2*changes[-1] - 1
    endpoints = []
    for y0 in (Q(1, 2**m), w(m)):
        y = y0
        for s in reversed(changes):
            t = Q(1, 2**s)
            assert 2*t*t <= y <= w(2*s - 1)
            x = w(s, 4) + sum(w(j) for j in range(s + 1, 2*s - 1)) + y
            # Bound the sum of all shifted terms past s through the cubic
            # term, then bound the rest by a geometric series of ratio 2t.
            upper = t + 4*t**2/3 + 16*t**3/7 + 64*t**4 / (15 * (1 - 2*t))
            assert 2*t < w(s) + upper < x < w(s - 1)
            assert w(2*s - 2) + y > 4*t*t / (1 - 8*t*t)
            y = x
        endpoints.append(y)
        # Stop just before m, since a step at m can also consume m+1.
        terms, n, r = expand(y, 4, m - 1)
        expected = [(j, 4 if j == s else 1)
                    for s in changes for j in range(s, 2*s - 1)]
        assert terms == expected and n == m and r == y0
        terms, _, _ = expand(r, m, m)
        assert terms == ([] if y0 < w(m) else [(m + 1, 4)])
    assert endpoints[1] - endpoints[0] == Q(1, 2**m * (2**m - 1))
    print("Both endpoints of J_7: changes at", changes, "through", m)


def check_examples():
    r = w(4) - w(5, 4)
    assert r == Q(13, 420)
    assert r - w(6) - w(7) - w(8) == Q(8933, 2720340) > w(9)
    assert expand(w(4), 4, 9)[0] == [(5, 4), (6, 1), (7, 1), (8, 1), (9, 1)]
    x = Q(1, 2) - w(2) - w(3)
    assert x == Q(1, 42)
    terms, n, r = expand(x, 4, 256)
    assert n == 257 and 0 < r <= T(256)
    assert all(t == 1 for _, t in terms)
    print("1/15: first change at 5, ordinary terms at 6..9")
    print(f"1/2: {len(terms) + 2} terms through 256 including 2 and 3, no changes, positive remainder")


if __name__ == "__main__":
    check_steps()
    check_estimates()
    check_change_blocks()
    check_denominators()
    check_forcing()
    check_examples()
