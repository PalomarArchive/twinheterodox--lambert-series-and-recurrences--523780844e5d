"""Finite arithmetic checks for Linear independence of Lambert sums over power classes.

Run with standard Python 3.9 or newer and assertions enabled.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt, prod


def primes(n):
    return [p for p in range(2, n + 1) if all(p % j for j in range(2, isqrt(p) + 1))]


def valuation(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def classes():
    # Generate classes from their representatives without factoring n.
    limit = 4096
    total = 0
    for r in range(1, 6):
        powers = [p**r for p in primes(limit) if p**r <= limit]
        seen = {}
        for u in range(1, limit + 1):
            if any(u % h == 0 for h in powers):
                continue
            k = 1
            while u * k**r <= limit:
                n = u * k**r
                assert n not in seen
                seen[n] = u
                k += 1
        assert len(seen) == limit
        for n, u in seen.items():
            for h in powers:
                if h > n:
                    break
                if n % h == 0:
                    assert seen[n // h] == u
        if r == 2:
            assert [n for n in seen if seen[n] == 2][:5] == [2, 8, 18, 32, 50]
            assert [n for n in seen if seen[n] == 3][:5] == [3, 12, 27, 48, 75]
        total += len(seen)
    print("Unique power class assignments:", total)


def quotient(poly, numerator):
    """Exact long division from the high end, returning None for nonzero remainder."""
    h = max(i for i, c in enumerate(poly) if c)
    rem = list(numerator)
    out = [0] * (len(rem)-h)
    for j in reversed(range(len(out))):
        q = Fraction(rem[h+j], poly[h])
        out[j] = q
        for i in range(h+1):
            rem[i+j] -= q*poly[i]
    return None if any(rem) else out


def negative():
    # Two formal rows indexed by 1 and 3. Specialize the point mass
    # at 3 to each lambda, then check ordinary polynomial divisibility.
    cases = dependent = 0
    for r in range(2, 7):
        rows = list(product((0, 1), repeat=r))
        num = [1] + [0]*(r-1) + [-1]
        full = [2*(a-b) for a, b in zip(num+[0], [0]+num)]
        for A, B in product(rows, repeat=2):
            used = {row for row in (A, B) if any(row)}
            if not used:
                continue
            no_odd = not (A[0] or B[0])
            same = len(used) == 1 and quotient(min(used), num) is not None
            expected = no_odd or same
            obs = []
            for z in range(1, r+4):
                P = [a+z*b for a, b in zip(A, B)]
                obs.append(quotient(P, [c*P[0] for c in full]) is not None)
            assert all(obs) == expected
            if r == 2:
                odd = {i for i, row in enumerate((A, B)) if row[0]}
                even = {i for i, row in enumerate((A, B)) if row[1]}
                assert expected == (not odd or not even or odd == even)
            cases += 1
            dependent += expected
    # Check the relation in Section 3.3 coefficient by coefficient.
    limit = 8192
    coeff = Counter()
    for k in range(1, isqrt(limit)+1):
        n = k*k
        if n % 2 == 1:
            coeff[n] -= 1
            coeff[2*n] += 2
        else:
            coeff[n] += 1
        for j, w in [(1, 1), (2, -2), (4, -2), (8, 2)]:
            coeff[j*n] += w
    assert all(coeff[n] == 0 for n in range(1, limit+1))
    print("Zero coefficients in the relation for squares:", limit)
    print("Pairs of power-of-two patterns / dependence cases:", cases, dependent)


def mixed_edits():
    # Expand in x = 1/b. For the negative base -b^j the coefficient
    # at x^m from the n-th summand is (-1)^(m/j) if j*n divides m.
    limit = 8192
    squares = [x*x for x in range(isqrt(limit)+1)]
    represented = {x+y for x in squares for y in squares if 0 < x+y <= limit}
    coeff = [0] * (limit+1)
    for n in represented:
        for step, weight in ((1, 1), (2, -4), (4, 2)):
            for m in range(step*n, limit+1, step*n):
                coeff[m] += weight
        for m in range(n, limit+1, n):
            coeff[m] += (-1)**m
    assert all(v == 0 for v in coeff[1:])
    print("Zero geometric coefficients for sums of two squares:", limit)

    # Every divisor of 2^i 3^j appears in this rectangle. Use both
    # odd multipliers 1 and 3 to test convolution where the rows meet.
    levels = 6
    grid = [(i, j, 2**i*3**j) for i in range(levels) for j in range(3)]
    divisors = {m: [n for _, _, n in grid if m % n == 0] for _, _, m in grid}
    rows = list(product((0, 1), repeat=levels))
    comparisons = 0
    for r in range(1, 6):
        # Positive-base multipliers for C before multiplying by D.
        terms = [(1, 1), (2, -2), (2**r, -2), (2**(r+1), 2)]
        for first, second in product(rows, repeat=2):
            # Change the two rows freely. At odd part 9 keep all r-th powers.
            indicator = {m: (first[i], second[i], int(i % r == 0 and 2 % r == 0))[j]
                         for i, j, m in grid}
            counts = {m: sum(indicator[n] for n in divs)
                      for m, divs in divisors.items()}
            for i, j, m in grid:
                series = 0
                for odd, weight in ((1, 1), (3, -2)):
                    if m % odd:
                        continue
                    h = m // odd
                    series += weight * ((-1)**h * counts[h] +
                              sum(w*counts[h//d] for d, w in terms if h % d == 0))
                # Summation over binary levels telescopes the factor 1-z.
                predicted = 0
                if i:
                    for e in range(j+1):
                        n = 2**i*3**e
                        g = indicator[n] - (indicator[n//2**r] if i >= r else 0)
                        predicted += 2*g*(1 if e == j else -1)
                assert series == predicted, (r, first, second, m, series, predicted)
                comparisons += 1
    print("Geometric coefficients after changes at odd parts 1 and 3:", comparisons)


def records():
    # Include a sign change and several records attained at higher prime powers.
    cap = 1200
    coeff = [0 if n % 6 not in (0, 2, 3) else (-1)**n for n in range(cap + 1)]
    F = [0] * (cap + 1)
    for d in range(1, cap + 1):
        for n in range(d, cap + 1, d):
            F[n] += coeff[d]
    pp = primes(cap)
    last, checked, offsets, higher = 1, 0, 0, 0
    for t in range(2, cap + 1):
        if not coeff[t]:
            continue
        P, p = max((p**valuation(t, p), p) for p in pp if t % p == 0)
        if P <= last:
            continue
        last = P
        assert F[t] - F[t // p] == coeff[t]
        A = P // p * (p // 2)
        assert 3*A >= P >= 2*A
        for s in range(-((P-1)//3), (P-1)//3 + 1):
            d = (t+s) // p**valuation(t+s, p) * p**valuation(A+s, p)
            assert d == (t+s if s else t // p)
            offsets += 1
        checked += 1
        higher += P > p
    assert higher
    print("Prime-power records / higher powers / offsets:", checked, higher, offsets)


def signed_table(r, seed, size):
    return {es: 1 if not any(es) else
            (sum((i+seed+2)*e for i, e in enumerate(es)) + prod(e+1 for e in es)) % 3 - 1
            for es in product(range(r), repeat=size)}


def Fbox(table, r, bounds):
    # Enumerate divisor exponents directly, including any repeated prime factors.
    return sum(table[tuple(e % r for e in es)]
               for es in product(*(range(h+1) for h in bounds)))


def paired():
    # t=6, x=5, y=41, u=7^2*13. Coefficients vanish off 6 times
    # products of the four list primes. Each nonzero pattern includes a(6)=1.
    x, y, u = 5, 41, 7**2*13
    n1, n2 = 6*x**4, 6*x**3*y
    assert (n1, n2) == (3750, 30750)
    assert (n1-n2) % 36 == (n1+3) % 9 == (n2+3) % 9 == 0
    assert gcd(x*y, u) == 1 and (x-y) % 36 == 0
    count = comparisons = 0
    errors = {2: -2, 3: 1, 4: 2, 6: -1, 9: -1, 12: 1, 18: 1, 36: -2}
    for r, b, m, seed in product(range(1, 4), (2, 3), (1, 2), (0, 1, 2)):
        D = r*b**m
        table = signed_table(r, seed, 4)
        a = Fbox(table, r, (D, 0, 2*D, D))
        d = Fbox(table, r, (D-1, 1, 2*D, D))
        assert (a-1) % b**m == d % b**m == 0
        left, right = 6*(x*u)**D, 6*x**(D-1)*y*u**D
        for j in range(1, 6):
            if j == m:
                continue
            for k in range(j+1):
                scale = 17**(r*b*k)
                for i in range(1, 21):
                    pair = [(n+j-m)*scale+i-j for n in (left, right)]
                    sums = [sum(c for e, c in errors.items() if val % e == 0)
                            for val in pair]
                    assert sums[0] == sums[1]
                    comparisons += 1
        count += 1
    print("Signed central pairs / paired error sums:", count, comparisons)


def interpolation():
    # The exponents of v are 2,1,0. It shares primes with w in two examples.
    count = 0
    for r, b, initial in product(range(1, 5), range(2, 6),
                                 [(0, 0, 2), (1, 3, 1), (4, 2, 0)]):
        table = signed_table(r, 1, 3)
        terms = [Fbox(table, r, (initial[0]+2*r*b*k, initial[1]+r*b*k, initial[2]))
                 for k in range(7)]
        for j in range(1, 7):
            assert sum((-1)**k*comb(j, k)*terms[k] for k in range(j+1)) % b**j == 0
            count += 1
    print("Finite differences with composite and prime bases:", count)


def local_roots():
    assert all((u**4+1) % 7 for u in range(7))
    assert ((2**4+1)*2**4+1) % 7 == 0
    assert valuation((72**4+1)*2**4+1, 7) == 3
    # b=r=2, m=1, J=3, H=14. For each of the i assigned primes,
    # prescribe t=x=y=1 locally, then combine the local choices by CRT.
    rows = [(j, k) for j in (2, 3) for k in range(1, j+1)]
    H = 14
    ps = iter(p for p in primes(12000) if p > 2000)
    local = []
    for j, k in rows:
        for i in range(1, 13):
            if i == j:
                continue
            for _ in range(i):
                p = next(ps)
                powers = {pow(u, 4, p): u for u in range(1, p)}
                for v in range(1, p):
                    a = (1-j-(i-j)*pow(v, -4*k, p)) % p
                    if a not in powers or any((a+h-1) % p == 0 for h in range(1, H+1)):
                        continue
                    zeros = [(l, t, h) for l, t in rows for h in range(1, H+1)
                             if ((a+l-1)*pow(v, 4*t, p)+h-l) % p == 0]
                    if zeros == [(j, k, i)]:
                        break
                else:
                    raise AssertionError((p, j, k, i))
                u = powers[a]
                factor = v**(4*k)
                for e in (1, 2, 3):
                    value = (u**4+j-1)*factor+i-j
                    digit = ((int(e == 3)-value//p**e)*pow(4*u**3*factor, -1, p)) % p
                    u += digit*p**e
                assert valuation((u**4+j-1)*factor+i-j, p) == 3
                local.append((p, u, v, (j, k, i)))
    Q = prod(p**4 for p, *_ in local)
    U = V = 0
    for p, u, v, _ in local:
        part = Q//p**4
        unit = part*pow(part, -1, p**4)
        U += unit*u
        V += unit*v
    U, V = U % Q, V % Q
    assert gcd(U*V, Q) == 1
    for p, u, v, target in local:
        z, w = U % p**4, V % p**4
        assert (z, w) == (u, v)
        assert all((z**4+h-1) % p for h in range(1, H+1))
        for j, k in rows:
            base = (z**4+j-1)*w**(4*k)
            for i in range(1, H+1):
                assert valuation(base+i-j, p) == (3 if (j, k, i) == target else 0)
    print("Assigned primes / positions tested after CRT:", len(local), len(local)*H*(len(rows)+1))



def bounds(bits):
    # Two blocks of three possible hits. Use orders two and one.
    counts = [sum(bits[:3]), sum(bits[3:])]
    gaps = [comb(w, 2) for w in counts]
    top = [1-w+g for w, g in zip(counts, gaps)]
    hi = prod(top)
    lo = hi - gaps[0]*top[1] - gaps[1]*top[0]
    assert lo <= int(not any(bits)) <= hi
    return lo, hi


def fourier():
    # The forbidden unit at each prime is 1. A nonprincipal unit character
    # sums to 1 there and to -1 on the complement, so all Fourier
    # coefficients with the same active set agree in this finite model.
    moduli = (5, 7, 11, 13, 17, 19)
    vectors = tuple(product(range(2), repeat=6))
    cases = 0
    for deleted in vectors:
        if sum(deleted) > 2:
            continue
        options = [[0] if dead else [0, 1] for dead in deleted]
        for active in product(*options):
            def multiplicity(bits):
                return prod(1 if bit else (-1 if live else p-2)
                            for bit, live, p, dead in zip(bits, active, moduli, deleted)
                            if not dead)
            brute = [sum(multiplicity(bits)*bounds(bits)[side] for bits in product(*options))
                     for side in (0, 1)]
            # Independently expand the product of the two upper polynomials,
            # subtracting all terms of degree two in either block once each.
            expanded = [0, 0]
            for use in product(*options):
                if any(a > u for a, u in zip(active, use)):
                    continue
                i, j = sum(use[:3]), sum(use[3:])
                if max(i, j) > 2:
                    continue
                term = (-1)**(i+j)*prod(p-1 for p, u, dead in zip(moduli, use, deleted)
                                         if not u and not dead)
                expanded[1] += term
                expanded[0] += term*(1-int(i == 2)-int(j == 2))
            assert expanded == brute
            cases += 1
    print("Block-sieve Fourier comparisons after deletions:", 2*cases)


def conditional():
    # Exhaustive draw tuples, then independent recursion on products modulo Q.
    pool = [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
    Q, wanted, excluded = 19, 7, (3, 5, 7, 11, 13, 17)
    modulus = Q*prod(excluded)
    laws = Counter({1: 1})
    for _ in range(3):
        nxt = Counter()
        for r, c in laws.items():
            for p in pool:
                nxt[r*p % modulus] += c
        laws = nxt
    observed, predicted = Counter(), Counter()

    def status(z):
        return (z % Q == wanted, all(z % p != 1 for p in excluded))

    for tup in product(pool, repeat=4):
        observed[tup[0], status(prod(tup))] += 1
    for p in pool:
        for r, c in laws.items():
            predicted[p, status(p*r)] += c
    assert observed == predicted
    total = sum(observed.values())
    class_size = sum(c for (_, (target, _)), c in observed.items() if target)
    joint = sum(observed[p, (True, True)] for p in pool)
    assert 0 < joint < class_size < total
    for p in pool:
        hits = observed[p, (True, True)]
        assert hits and Fraction(hits, joint) == (Fraction(1, len(pool)) *
                 Fraction(predicted[p, (True, True)], len(pool)**3) / Fraction(joint, total))
    print("Draw tuples / prescribed class / class and survival:", total, class_size, joint)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    classes()
    negative()
    mixed_edits()
    records()
    paired()
    interpolation()
    local_roots()
    fourier()
    conditional()

