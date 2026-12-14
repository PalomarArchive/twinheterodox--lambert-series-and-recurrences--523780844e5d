"""Check the spacing threshold in Sparse changes of denominator in reciprocal Mersenne sums."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial, gcd, isqrt


@lru_cache(maxsize=None)
def w(i):
    return Q(1, (1 << i) - 1)


def v(i):
    return Q(1, (1 << i) - 4)


def gain(i):
    return v(i) - w(i)


def tail(i):
    """Bounds on R_i obtained by retaining the first two geometric powers."""
    z = Q(1, 1 << i)
    return z + z*z/3, z + z*z/(3*(1-z))


def forcing():
    # Compare the endpoints with a competitor using every later changed term.
    for s in range(5, 65):
        t = Q(1, 1 << s)
        ordinary = sum(w(i) for i in range(s+1, 2*s-1))
        prefix = v(s) + ordinary
        low, high = 2*t*t, w(2*s-1)
        future = t + 4*t*t/(3*(1-2*t))
        assert 2*t < w(s) + future < prefix + low
        assert prefix + high < w(s-1)
        assert 4*t*t/(1-8*t*t) < low + w(2*s-2)
        assert high < v(2*s-1)
        assert 0 < low - gain(2*s-2) < high - gain(2*s-2) < tail(2*s-2)[0]
    print("Forcing and the earlier switch: 60 pairs of interval endpoints.")
    # Follow a finite stack of nested intervals using exact rational endpoints.
    for s in (5, 6, 10, 17, 31):
        lo, hi = Q(1, 1 << (16*s-1)), w(16*s-1)
        for a in (8*s, 4*s, 2*s, s):
            block = v(a) + sum(w(i) for i in range(a+1, 2*a-1))
            lo, hi = block + lo, block + hi
            assert Q(1, 1 << (a-1)) < lo < hi < w(a-1)
    print("Nested forcing intervals: 5 starting exponents, 4 blocks each.")


def certify_band(t, low, high):
    """One sequence of ordinary choices works on this entire closed band."""
    # Maintain enclosing integers in units of 1/scale. Round outwards at
    # each subtraction. The test for an omission uses a lower bound on R_i.
    scale = 1 << (4*t + 16)
    left, right = low*scale, high*scale
    a = left.numerator // left.denominator
    b = -(-right.numerator // right.denominator)
    for i in range(t+1, 2*t-3):
        floor_term = scale // ((1 << i) - 1)
        if a > floor_term + 1:
            a -= floor_term + 1
            b -= floor_term
        else:
            assert 3*b <= 3*(scale >> i) + (scale >> (2*i)), (t, i)
        assert 0 < a <= b
    return t-4


def fallback():
    for n in range(4, 251):
        lower, upper = tail(n)
        assert 0 < w(n)-upper < w(n)-lower < gain(n+1)
        assert gain(n+1)*4**n < Q(9, 10)
        assert tail(2*n)[0]-gain(n+1) > Q(1, 10*4**n)
    print("Standard block bounds: every failure index from 4 to 250.")
    samples = list(range(20, 122, 2)) + [128, 144, 192, 256]
    pairs = steps = 0
    for N in samples:
        n = N // 2
        block = v(n+1) + sum(w(i) for i in range(n+2, N+1))
        for t in range(N+1, 2*N-3):
            # The upper bound on Delta_t even includes the endpoint R_t.
            gap = w(t) - tail(t)[0]
            assert 0 < gap * 4**t < Q(67, 100)
            residual = gain(N) - gain(t)
            assert 0 < residual-gap < residual < min(Q(4, 4**N), tail(t)[0])
            # Exhibit a prefix that puts us in this situation. At d=0
            # the trial hits w_t exactly. For 0<d<Delta_t it hits the gap.
            D = {N+1, t}
            if t > N+2:
                D.add(N+2)
            r = sum(w(i) for i in D) + gain(N)
            assert tail(n)[1] < block + r - gap <= block + r < w(n)
            assert 0 < r - gap < r < tail(N)[0]
            assert 0 < gain(N)-gap < gain(N) < tail(t)[0]
            A = 4**t * (Q(3, 4**N) + Q(15, 8**N))
            assert 0 < 4**t * gain(N) - A < Q(64 * 4**t, 16**N) <= Q(1, 4)
            assert 3 < 4**t * gain(t) < Q(3001, 1000)
            assert not Q(272, 100) < A % 16 < Q(370, 100)
            steps += certify_band(t, residual-gap, residual)
            pairs += 1
    print(f"Fallback and residues: {len(samples)} even N, {pairs} entire bands.")
    print(f"Ordinary decisions certified on those bands: {steps}.")


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def prime_margins():
    # Check both extremal real ratios in each branch. The conditions are
    # affine on each branch, including the singleton integer endpoint C.
    tests = 0
    for m in range(1, 1001):
        for shift in (0, 1):
            lo = max(Q(8, 5), m + Q(3*shift, 4))
            hi = m + Q(3+shift, 4)
            k = m + shift
            p = next(n for n in range(k+1, 2*k+1) if prime(n))
            assert hi + Q(1, 4) <= p <= 2*lo - Q(1, 4)
            tests += 1
    print(f"Prime selection: {tests} intervals of real failure ratios.")
    tests = 0
    for K in range(5, 33):
        J = 1 << (K*K)   # Small lower test value for J at this K.
        C = 20*K
        L, H = J // (100*C), 16*C
        for p in range(2, 2*C+1):  # Check also nonprime multipliers.
            assert (p-1)*(J+L) < p*J-(p-1)*H
            last = p*(J+L) + 4*H
            assert last <= p*J + J//8
            assert last < (p+1)*J - p*H
            assert last < 2*(p*J - (p-1)*H)
            tests += 1
    print(f"Separation of the multiplier intervals: {tests} checks.")


def carry_identity():
    # Three states per position in each word. Independently truncate the
    # reciprocal by removing its exact geometric remainder after floor(M/i)
    # terms. Compare with the integer generated one binary digit at a time.
    indices = range(13, 17)
    M = 60

    def scaled(i, shift):
        if not shift:
            return 0
        r = M // i
        return ((1 << M) - (1 << (M-r*i))*shift**r) // ((1 << i)-shift)

    tests = 0
    for choices in product((0, 1, 4), repeat=2*len(indices)):
        left, right = choices[:4], choices[4:]
        target = 0
        F = [0]*(M+1)
        for i, a, b in zip(indices, left, right):
            target += scaled(i, b) - scaled(i, a)
            g = int(b != 0) - int(a != 0)
            change = int(b == 4) - int(a == 4)
            for h in range(1, M//i+1):
                F[h*i] += g + (4**(h-1)-1)*change
        carry = 0
        for digit in F[1:]:
            carry = 2*carry + digit
        assert carry == target
        tests += 1
    print(f"Truncated signed sums and integer carries: {tests} pairs of words.")
    # Exhaust the small digit strings following a zero difference.
    for digits in product((-1, 0, 1), repeat=8):
        for initial in (-1, 1):
            carry = 2*initial
            for digit in digits:
                carry = 2*carry + digit
            assert abs(carry) >= 1 + 2**8
    print("Growth after a zero digit: 13122 signed continuations.")


def aligned_sums():
    P, width = 7, 48
    y = factorial(P)
    totals = []
    for h in range(1, P+1):
        totals.append(sum(Q(1, 2**v) for v in range(1, width+1) if (y+v) % h == 0))
    tests = 0
    for signs in product((-1, 0, 1), repeat=P):
        if not signs[1]:
            continue
        finite = sum(s*t for s, t in zip(signs, totals))
        total = sum(Q(s, 2**h-1) for h, s in enumerate(signs, 1))
        assert abs(total-finite) <= Q(P, 2**width)
        assert abs(total-round(total)) >= Q(1, 21)
        tests += 1
    print(f"Aligned multiplier sums, second sign nonzero: {tests} patterns.")


def exclusions():
    # Test all the exclusion centers p/h for three finite prime intervals.
    # The centers are exact rationals in units of j. Perturbing u/j by
    # at most tolerance/h in either direction models a forbidden change.
    tests = 0
    for ratio in (2048, 2251, 4096):
        primes = [p for p in range(5*ratio//4+1, (7*ratio+3)//4) if prime(p)]
        assert len(primes) > 2*13+12
        tolerance = Q(1, 16*ratio)
        # Different primes must not have intersecting exclusion intervals.
        # It suffices to check even the largest possible h+h' against 1.
        assert 2*max(primes)*tolerance < 1
        for p in primes:
            for h in range(1, p):
                assert gcd(p, h) == 1
                tests += 1
    print(f"Prime exclusion intervals: {tests} reduced centers checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are checked.")
    forcing()
    fallback()
    prime_margins()
    carry_identity()
    aligned_sums()
    exclusions()
