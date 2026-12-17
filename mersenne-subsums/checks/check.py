"""Reproducible finite tests for the reciprocal Mersenne subsum paper.

Use ordinary Python 3.9+ with assertions enabled. All comparisons are exact.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm, prod

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def w(n):
    return Q(1, 2**n - 1)


def initial_checks():
    assert Q(1, 2) - w(2) - w(3) == Q(1, 42) < w(4)
    assert sum(map(w, range(2, 13))) + Q(2, 2**12) < Q(607, 1000)
    # In units of 2^-16 the initial remainder is 256.75.
    r = Q(1027, 2**18)
    low = sum(w(j) for j in range(9, 25))
    assert (low + Q(2, 2**24))*2**16 < Q(25634, 100) < r*2**16
    assert r*2**16 == Q(1027, 4) < 257 < w(8)*2**16
    assert Q(1, 4**9) < r - low - Q(2, 2**24) < r - low < Q(1, 4**8)
    for sign, word, milli in [(1, [8, 11, 12, 13, 14, 15], 1725),
                              (-1, [9, 10], 436), (0, [9, 10, 10], 374)]:
        v = 2**16 * (r + Q(sign, 1024) - sum(map(w, word)))
        assert milli < 1000*v < milli+1 and 0 < v < 2
    print("Opening identities, beta bound and three trials at n = 8 passed.")


# Integer enclosures with unit 2^-512. For each weight the floor error is
# less than one unit. The omitted tail R_512 is less than two units.
D = 512
unit = 1 << D
weight = [0] + [unit // (2**i-1) for i in range(1, D+1)]
tail = [sum(weight[h+1:]) for h in range(D+1)]
err = 4*D + 4


def trials():
    # Construct targets backwards. At t the chosen word ends with the
    # rejected weight. The true remainder there is w_t or w_t - 4^-t/3.
    # The two settings distinguish endpoint and interior failure.
    count = 0
    pairs = 0
    for N in range(12, 77):
        t = 2*N + 1
        T = 19*N//10
        assert T < t and 2*t < D
        for sign, n in [(1, N), (-1, N), (0, N), (0, N//2), (0, 2)]:
            rows = []
            for k in range((122*N+99)//100, 126*N//100+1):
                word = [0]*(t+1)
                word[t] = 1
                if sign == 1:
                    word[n] = 1
                    for d in range(k+1, t):
                        word[d] = 1
                else:
                    for d in range(n+1, k+1):
                        word[d] = 1
                    word[k] += (sign == 0)
                rows.append((k, word))
                for inside in (0, 1):
                    offset = inside * ((unit >> (2*t))//3)
                    assert tail[t] + err < weight[t] - offset
                    value = sum(weight[d]*word[d] for d in range(n, t+1)) - offset
                    r = value - sign*(unit >> k)
                    assert tail[n] + err < r < weight[n] - err
                    if sign == 0:
                        assert (unit >> (2*N+2)) + err < r-tail[n]
                        assert r-tail[n] < (unit >> (2*N)) - err
                    for d in range(n, t):
                        value -= word[d]*weight[d]
                        if d >= k:
                            assert err < value < tail[d] - err
                    assert value == weight[t] - offset
                    count += 1
            for (k, a), (l, b) in combinations(rows, 2):
                i = next(d for d in range(t+1) if a[d] != b[d])
                assert i == k+(sign != 0) and abs(a[i]-b[i]) == 1
                assert all(a[d]-b[d] == (1 if sign == 1 else -1)
                           for d in range(k+1, l))
                pairs += 1
    print(f"Prescribed second failures: {count} trials and {pairs} word comparisons.")


def readings():
    # Compare a rational sum with its first 24 positions plus exact tails.
    # Then test the integrality and recurrence of all its signed carries.
    count = 0
    for c in product((-2, -1, 0, 1, 2), repeat=6):
        f = [0] + list(c)
        s = sum(f[d]*w(d) for d in range(1, 7))
        carry = 0
        for y in range(1, 25):
            carry = 2*carry + sum(f[d] for d in range(1, 7) if y % d == 0)
            if y in (6, 13, 24):
                # 2^y mod (2^d-1) is congruent to 2^(y mod d).
                rest = sum(f[d]*(2**(y % d))*w(d) for d in range(1, 7))
                assert s*(2**y) == carry + rest
                count += 1
    for c in (-2, -1, 1, 2):
        for digits in product((-1, 0, 1), repeat=8):
            a = 2*c
            for bit in digits:
                a = 2*a + bit
            assert abs(a) >= 1+2**8
    print(f"Signed divisor readings: {count} identities and {4*3**8} carry paths.")


def isprime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n)+1))


def marked_primes():
    # Finite CRT illustration. The ten prescribed p give exact quotients
    # on the two open intervals. No asymptotic sieve conclusion is presumed.
    H = 256
    scale = 135000
    primes = [p for p in range(106000, 112000) if isprime(p)]
    groups = [[p for p in primes if a*p < scale*1000 < (a+10)*p][:5]
              for a in (1225, 1245)]
    P = sum(groups, [])
    assert len(set(P)) == 10
    step = lcm(*range(1, H+1))**2
    y = 0
    for p in P:
        mod = p*p
        y += step * (((p-4-y)*pow(step, -1, mod)) % mod)
        step *= mod
    for p in P:
        assert (y+4) % (p*p) == p
        assert all((y+j) % p for j in range(1, H+1) if j != 4)
    for p in range(2, H+1):
        if isprime(p):
            pk = p
            while pk <= H:
                pk *= p
            for j in range(1, H+1):
                assert gcd(y+j, pk) == gcd(j, pk)
    N = (y+4)//scale
    ks = [(a*N+99)//100 for a in (122, 124, 126)]
    ds = [(y+4)//p for p in P]
    for i, d in enumerate(ds):
        assert ks[i//5] < d < ks[i//5+1] and d < 2*N
    for sign in (-1, 0, 1):
        totals = [sum((d < k) if sign != 1 else (d > k) for d in ds) for k in ks]
        assert totals == ([10, 5, 0] if sign == 1 else [0, 5, 10])
    assert 16 - max(5, 5, 16-10) == 10
    assert Q(607+2, 1000) < Q(10, 16)
    print("Ten-prime residues, quotients, arc and three orders passed.")
    print("Marked primes:", *P)


def sieve():
    # Finite Bonferroni tests, including blocks with more hits than the cutoff.
    cases = 0
    for z in product(range(10), repeat=3):
        m = (2, 4, 6)
        u = [sum((-1)**r * comb(hits, r) for r in range(order+1))
             for hits, order in zip(z, m)]
        loss = sum(comb(z[i], m[i])*prod(u[:i]+u[i+1:]) for i in range(3))
        assert prod(u)-loss <= int(not any(z)) <= prod(u)
        cases += 1
    H = 256
    assert 40*H*Q(1, 1000*H) == Q(4, 100)
    # e < 3 and exp(x) <= 1/(1-x) for 0 <= x < 1.
    b = (3*Q(21, 100)**10)**H
    assert b/(1-b) < Q(1, 10000)
    assert 1/(1-Q(14, 10*H)) < Q(101, 100)
    j = H+1
    first = 4**10 * Q(2*j*9*(1000*j)**2, 2**j)*Q(101, 100)**j
    ratio = Q(101, 200)*Q(j+1, j)**3
    assert first < Q(1, 10**50) and ratio < Q(52, 100)
    assert first/(1-ratio) < Q(1, 1000)
    print(f"Bonferroni bounds: {cases} cases. Sieve exponents and weighted tail passed.")


def fixed_input_trials():
    """One starting remainder per row. All bounds are in units of 4^-t / 6."""
    N, k0 = 30000, 37200
    t = 2*N + 1
    # 2.7 < e < 2.75 gives 10 < log N < 11.
    # Bound exp(log N / 512000) between 1+x and 1/(1-x).
    assert Q(11, 4)**10 < N < Q(27, 10)**11
    assert t < 2*N*(1 + Q(10, 512000)) < 2*N/(1 - Q(11, 512000)) < t+1
    unit_n = 6 << (2*(t-N))
    # R_t and w_t, hence the midpoint m of the gap, lie strictly between
    # 2^-t and 2^-t + 2*4^-t. At k0 the residual (deficit for +) is m.
    low = 6 << t
    high = low + 12
    window = range(122*N//100, 126*N//100 + 1)

    def offset(row, k):
        # For k >= 4, after factoring out 4^-k, the terms after m=2
        # in the expansion of R_k - 2^-k sum to at most 1/(2^k - 1).
        assert 4 <= k < t
        v = 1 << (2*(t-k))
        if row == "repeat":  # -g_k
            return -6*v, -4*v
        return 2*v, 3*v  # R_k - 2^-k, in the addition and subtraction rows

    for row in ("add", "subtract", "repeat"):
        a, b = offset(row, k0)
        # Fix epsilon (add) or alpha (other rows) to m - offset(k0).
        # The upper bound puts it below g_N. The repeat scale is N.
        lo, hi = low-b, high-a
        assert unit_n//4 < lo < hi < 2*unit_n//3
        counts = [0, 0, 0]
        for k in window:
            a, b = offset(row, k)
            # The residual or deficit stays below R_(t-1), so every
            # choice from k+1 to t-1 is forced and avoids failure.
            assert 0 < lo+a < hi+b < 2*low
            if k == k0:
                # Exactly m. Complementing about R_(t-1)/2 fixes m.
                counts[1] += 1
            elif hi+b < low:
                counts[0] += 1
            else:
                assert lo+a > high
                counts[2] += 1
        assert counts == [600, 1, 600]
    print(f"Fixed inputs at N = {N}: {3*len(window)} trials, one failure per row at {t}.")


def digit_shifts():
    tested = matched = 0
    for ell in range(1, 9):
        q = (1 << ell) - 1
        scale = 1 << (ell + 4)
        for word in range(scale):
            tested += 1
            if word >> ell != word & 15:
                continue
            # Every continuation lies between word/scale and (word+1)/scale.
            # Subtract the same integer from q times both endpoints.
            first = q*word - scale*(word >> 4)
            assert -scale//16 <= first <= first+q <= scale//16
            matched += 1
    print(f"Four-digit comparisons: {tested} blocks, {matched} matches for shifts 1 to 8.")


def signed_one():
    weights = tuple(w(i) for i in range(1, 9))
    tail_bound = Q(1, 2**8) + Q(1, 4**8)
    possible = []
    for word in product((-1, 0, 1), repeat=8):
        if abs(1 - sum(c*v for c, v in zip(word, weights))) <= tail_bound:
            possible.append(word)
    assert possible == [(1,) + (0,)*7]
    print(f"Signed target 1: one possible prefix among {3**8} words of length eight.")


def signs_and_lengths():
    lengths = moves = 0
    for n in range(2, 91):
        length = Q(1, 2**(2*n+4))
        for k in range(8):
            assert length == Q(1, 2**((2*n+17)*2**k-13))
            length = length**2 / 8192
            lengths += 1
        old = Q(0)
        for i in range(n+1, 3*n//2+1):
            increase = w(n) - old - 2*w(i)
            old += w(i)
            assert increase == w(n) - w(i) - old
            assert 0 < increase < Q(1, 4**n)
            if i < 3*n//2:
                assert increase < w(3*n//2)
            moves += 1
    print(f"Nested interval lengths: {lengths}. Signed block changes: {moves}.")


if __name__ == "__main__":
    initial_checks()
    trials()
    fixed_input_trials()
    readings()
    marked_primes()
    sieve()
    digit_shifts()
    signed_one()
    signs_and_lengths()
    print("All finite checks passed.")
