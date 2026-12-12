"""Exact checks of the arithmetic examples and the signed graph construction."""

from itertools import combinations, combinations_with_replacement, product
from math import isqrt, prod


def residues():
    counts = {9: 0, 13: 0}
    for q in range(7, 3000, 2):
        if q % 20 in counts and all(q % i for i in range(2, isqrt(q) + 1)):
            assert (5 in {x*x % q for x in range(q)}) == (q % 20 == 9)
            counts[q % 20] += 1
    assert 11**2 % 29 == 5 and all(x*x % 13 != 5 for x in range(13))
    return sum(counts.values())


def divisions():
    primes = (2, 3, 5, 7, 11, 13)
    indices = primes + tuple(p*q for p, q in combinations_with_replacement(primes, 2))
    # Test equality of the two linear forms on every standard basis vector.
    count = 0
    for d, q in product(primes, repeat=2):
        if d == q:
            continue
        for powers in product(range(4), repeat=4):
            rest = [p for p in primes if p not in (d, q)]
            m = prod(p**v for p, v in zip(rest, powers))
            y = d*m
            for t in indices:
                correction = sum(t == d*p and q*y % p == 0 for p in primes if p != d)
                assert int(m % t == 0) == (int(y % t == 0) - int(t == d)
                                           - correction + int(t == d*q))
                count += 1
    return count


def graph():
    # Two sets of size two with arbitrary internal edges and vertex weights.
    P, Q = (0, 1), (2, 3)
    cases = 0
    for x in product(range(-2, 3), repeat=6):
        for gamma in (-2, -1, 1, 2):
            edges = {(0, 1): x[4], (2, 3): x[5]}
            def weight(S):
                return sum(x[v] for v in S) + sum(
                    edges.get(edge, gamma) for edge in combinations(S, 2))
            wp, wq, both = map(weight, (P, Q, P + Q))
            assert both - wp - wq == 4*gamma
            S = max((P, Q, P + Q), key=lambda v: abs(weight(v)))
            assert 3*abs(weight(S)) >= 4*abs(gamma)
            # M = 4/3, so ceil(sqrt(3M)) = 2. Stop at the first crossing.
            j = next(k for k in range(1, len(S) + 1) if 3*abs(weight(S[:k])) >= 4)
            assert 3*abs(weight(S[:j])) - 4 <= 3*2*j
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(f"{residues()} primes passed the two residue-class tests.")
    print(f"{divisions()} basis-coefficient checks of the two divisions passed.")
    print(f"{graph()} signed graphs passed the cross-weight and first-crossing tests.")
