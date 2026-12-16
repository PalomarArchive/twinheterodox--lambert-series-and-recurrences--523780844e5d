"""Exact finite checks for Reciprocal mass of rational Lambert sums.

Use Python 3.9 or newer, with assertions enabled. No external input.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod


def valuation(n, p):
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def primes(n):
    return [p for p in range(2, n + 1) if all(p % i for i in range(2, p))]


def divisors(n):
    return {d for d in range(1, n + 1) if n % d == 0}


def block_start(k):
    """Certify ceil(exp(k)) using rational endpoints for the Taylor series."""
    term = partial = F(1)
    for j in range(1, 91):
        term *= F(k, j)
        partial += term
    # After the first omitted term, every ratio is smaller than 1/2.
    assert 2*k < 92
    upper = partial + 2*term*F(k, 91)
    n = int(partial) + 1
    assert n-1 < partial < upper < n
    return n


def example():
    """Test the blocks and the selection by prime rank in Section 2.1."""
    last = None
    members = 0
    powers = []
    scale = 2**64
    for k in range(3, 13):
        lo, hi = block_start(k), block_start(k+1)
        block = [d for d in range(lo, hi) if d % k == 0]
        assert len(block) == (hi-1)//k - (lo-1)//k
        assert all(d > k and d2-d == k for d, d2 in zip(block, block[1:]))
        if last is not None:
            assert block[0] - last <= 2*k - 1
        if k in (3, 4):
            assert (block[0], block[-1]) == {3: (21, 54), 4: (56, 148)}[k]
        powers.extend(d for d in block if (d & (d-1)) == 0)
        # Round each reciprocal down, allowing one unit per summand above it.
        lower = sum(scale//d for d in block)
        assert F(1, k) - F(2, lo) <= F(lower, scale)
        assert F(lower+len(block), scale) <= F(1, k) + F(2, lo)
        members += len(block)
        last = block[-1]
    print("Members in blocks 3 through 12:", members)

    # Restrict d to the powers of two in A0. For 1 <= j0 < j <= 20,
    # check that j0*4096 != j*d. Any such collision would require d < 4096,
    # and the largest eligible power below 4096 is 128.
    assert powers == [64, 128, 4096]
    assert block_start(3) > 20
    pairs = list(combinations(range(1, 21), 2))
    for j0, j in pairs:
        assert j0*powers[-1] > j*powers[-2]
    print("Powers of two and pairs of multipliers:", powers, len(pairs))

    # Interlacing works for every finite list of increasing primes.
    ps = primes(1000)
    trials = 0
    for i in range(2, 17):
        sums = [F(0)] * i
        for rank, p in enumerate(ps, 1):
            sums[rank % i] += F(1, p)
            assert max(sums) - min(sums) <= F(1, ps[0])
            assert sums[0] == min(sums)
            trials += 1
    print("Prime rank and prefix tests:", trials)


def records():
    """Use every possible centre through 220, allowing both signs."""
    offsets = 0
    for t in range(2, 221):
        P, p = max((p ** valuation(t, p), p) for p in primes(t) if t % p == 0)
        removed = divisors(t) - divisors(t // p)
        assert removed == {d for d in divisors(t) if d % P == 0}
        # At a record no smaller supported d is divisible by P.
        for sign in (-1, 1):
            def coeff(d):
                return sign if d == t else (0 if d % P == 0 else d % 5 - 2)
            assert sum(map(coeff, divisors(t))) - sum(map(coeff, divisors(t//p))) == sign
        A = (P // p) * (p // 2)
        assert P <= 3 * A and 2 * A <= P
        for k in range(p):
            z = A + k * P
            radius = (P - 1) // 3
            for s in range(-radius, radius + 1):
                new = (t+s) // p**valuation(t+s, p) * p**valuation(z+s, p)
                assert new == (t // p if s == 0 else t+s)
                offsets += 1
    print("Record centres and shifted comparisons:", 219, offsets)


def lifts():
    """Average over one full period of the free lift for each possible h."""
    tests = 0
    for t, p, P in [(24, 2, 8), (36, 3, 9), (25, 5, 25), (14, 7, 7)]:
        A = (P // p) * (p // 2)
        for J in [4, 9, 27, 60]:
            for h in range(1, 151):
                power = p**valuation(h, p)
                h0 = h//power
                period = power//gcd(power, P)
                hits = sum((t+s) % h0 == 0 and (A+k*P+s) % power == 0
                           for s in range(-2, J-2) for k in range(period))
                assert h * hits <= period * P * (2*J + t)
                tests += 1
    print("Averages over higher prime-power digits:", tests)


def deletion():
    """Enumerate every subfamily of the listed (position, divisor) tests.

    Each bit of a large integer labels one residue n in a full period.
    The sizes of events are computed by counting bits.
    """
    subsets = steps = cases = 0
    for J, moduli, trial in [
        (2, (9, 25), (3, 5, 9, 15, 25, 45, 75)),
        (3, (5, 7, 11), (5, 35, 55, 77, 385))
    ]:
        N = prod(moduli)
        ps = [p for p in primes(max(moduli)) if N % p == 0]
        tests = list(product(range(J), trial))
        def at(j, d):
            return sum(1 << n for n in range((-j) % d, N, d))
        hits = [at(*test) for test in tests]
        all_bits = (1 << N) - 1
        family = [all_bits]
        for hit in hits:
            family.extend([v & ~hit for v in family])
        subsets += len(family)
        for d in trial:
            # Delete every exclusion involving one of d's primes.
            keep = sum(1 << i for i, (_, e) in enumerate(tests) if gcd(d, e) == 1)
            prob = prod(F(p-J, p) for p in ps if d % p == 0)
            js = [(i, hits[i]) for i, (_, e) in enumerate(tests) if e == d]
            later = at(J+1, d)
            for mask, event in enumerate(family):
                relaxed = family[mask & keep]
                assert event & ~relaxed == 0
                assert count(relaxed)*prob <= count(event)
                for i, hit in js:
                    if mask >> i & 1:
                        continue
                    extra = count(event & hit)
                    assert extra*d*prob <= count(event)
                    assert count(family[mask | (1 << i)]) == count(event) - extra
                    steps += 1
                assert count(event & later)*d*prob <= count(event)
                cases += 1
    print("Exclusion families, added exclusions, prime deletions:", subsets, steps, cases)


def count(mask):
    return bin(mask).count("1")


def subsets_of(s, k):
    return (frozenset(t) for t in combinations(s, k))


def transfer():
    """Check truncated inclusion-exclusion against exact histogram counts."""
    stages = intersections = 0
    for J, y, ps in [(2, 11, (3, 5, 7, 11)), (3, 26, (5, 7, 11))]:
        powers = {}
        for p in ps:
            v = 1
            while p**(v+1) <= y:
                v += 1
            powers[p] = v
        period = prod(p**v for p, v in powers.items())
        def outcome(n):
            return frozenset((p, j, min(valuation(n+j, p), powers[p]))
                             for p in ps for j in range(J) if (n+j) % p == 0)
        exact = Counter(outcome(n) for n in range(1, period+1))
        # Compare with the product of the individual prime laws.
        for s, mult in exact.items():
            value = F(1)
            for p in ps:
                vals = [v for q, _, v in s if p == q]
                if vals:
                    v, = vals
                    value *= F(1, p**v) * (1 if v == powers[p] else F(p-1, p))
                else:
                    value *= F(p-J, p)
            assert value == F(mult, period)
        for start, step, length in [(1, 1, 17), (27, 2, 119), (100, 13, 1151)]:
            assert gcd(step, period) == 1
            trial = Counter(outcome(start+i*step) for i in range(length))
            hist = []
            for data in [exact, trial]:
                sums = Counter()
                for s, n in data.items():
                    for k in range(len(s)+1):
                        for t in subsets_of(s, k):
                            sums[t] += n
                hist.append(sums)
            ref, actual = hist
            for s in ref:
                assert abs(period*actual[s] - length*ref[s]) <= period * 2**len(s)
                intersections += 1
            for data, sums in [(exact, ref), (trial, actual)]:
                for K in range(1, len(ps)+2):
                    # Exact configurations below K, omitting larger terms.
                    approx, error = Counter(), Counter()
                    for t, n in sums.items():
                        if len(t) > K:
                            continue
                        for k in range(min(K-1, len(t))+1):
                            for s in subsets_of(t, k):
                                if len(t) == K:
                                    error[s] += n
                                else:
                                    approx[s] += (-1)**(len(t)-k)*n
                    U = sum(v for t, v in sums.items() if len(t) == K)
                    assert sum(error.values()) == (2**K - 1) * U
                    assert sum(v for t, v in data.items() if len(t) >= K) <= U
                    for s in ref:
                        if len(s) < K:
                            assert abs(data[s]-approx[s]) <= error[s]
                    stages += 1
    print("Intersection comparisons and truncation stages:", intersections, stages)


def dilations():
    """Compare direct rational arithmetic with regrouping at the common base."""
    tests = 0
    for b in [2, 3, 5]:
        weights = [None] + [F(1, b**n-1) for n in range(1, 25)]
        for mask in range(1 << 6):
            A = {i+1 for i in range(6) if mask >> i & 1}
            sums = [sum(weights[d*j] for d in A) for j in range(1, 5)]
            for c in product([-1, 0, 1], repeat=4):
                direct = sum(x*v for x, v in zip(c, sums))
                by_n = [sum(c[j-1] for j in range(1, 5) if n % j == 0 and n//j in A)
                        for n in range(1, 25)]
                assert direct == sum(h*w for h, w in zip(by_n, weights[1:]) if h)
                tests += 1
    print("Regroupings at powers of bases 2, 3 and 5:", tests)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    example()
    records()
    lifts()
    deletion()
    transfer()
    dilations()
