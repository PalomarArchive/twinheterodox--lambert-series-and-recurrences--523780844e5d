"""Finite examples for Rational relations among Lambert sums over quadratic forms.

Run with Python 3.9 or later. All tests use integers and the standard library.
"""

from itertools import product
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Enable assertions. Do not use python -O.")


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def discr(q):
    a, c, d = q
    return c*c - 4*a*d


def value(q, z):
    a, c, d = q
    x, y = z
    return a*x*x + c*x*y + d*y*y


def primitive(z):
    return gcd(*z) == 1


def residue(z, m):
    return z[0] % m, z[1] % m


def T(q, z):
    a, c, d = q
    x, y = z
    return -c*x - 2*d*y, 2*a*x + c*y


def image(q, u, v, z):
    s, t = T(q, z)
    return u*z[0] + v*s, u*z[1] + v*t


# (form, modulus, u, v). The first two cases use the common prime 397.
CASES = (
    ((1, 0, 3), 1, 17, 3),
    ((1, 0, 11), 1, 1, 3),
    ((2, -1, 3), 3, -2, 3),
    ((2, 2, 2), 2, 5, 2),
    ((3, 1, 2), 2, -3, 2),
    ((1, 1, -1), 3, -8, 3),
    ((2, 1, 0), 3, 4, 3),
    ((1, 0, -2), 3, 19, 6),
    ((1, 3, 2), 2, -3, 2),
    ((0, 1, 0), 3, 4, 3),
)


def matrix_checks():
    q = (1, 0, 11)
    assert image(q, 1, 3, (1, 1)) == (-65, 7)
    assert value(q, (-65, 7)) == 397 * 12
    assert image(q, 1, -3, (-65, 7)) == (397, 397)
    assert [u*u - discr(q)*v*v for q, _, u, v in CASES[:2]] == [397, 397]
    total = forwards = backwards = divisible = zero = 0
    for q, m, u, v in CASES:
        D = discr(q)
        p = u*u - D*v*v
        assert prime(p) and (2*D) % p and (u-1) % m == v % m == 0
        for z in product(range(-45, 46), repeat=2):
            x, y = z
            n = value(q, z)
            s, t = T(q, z)
            assert T(q, (s, t)) == (D*x, D*y)
            assert value(q, (s, t)) == -D*n and x*t-y*s == 2*n
            images = [image(q, u, w, z) for w in (v, -v)]
            for w, pair in zip((v, -v), images):
                assert image(q, u, -w, pair) == (p*x, p*y)
                assert value(q, pair) == p*n
                assert residue(pair, m) == residue(z, m)
            total += 1
            if n <= 0:
                continue
            if primitive(z):
                assert any(map(primitive, images))
                forwards += 1
            if n % p:
                continue
            good = [(a//p, b//p) for a, b in images if a % p == b % p == 0]
            assert good
            for pair in good:
                assert value(q, pair) == n//p
                assert residue(pair, m) == residue(z, m)
                assert not primitive(z) or primitive(pair)
            backwards += 1
            divisible += int(n % (p*p) == 0)
            zero += int(x % p == y % p == 0)
    assert divisible > zero > 0
    print(f"Matrix identities: {total} inputs on {len(CASES)} forms")
    print(f"Primitive forward tests: {forwards}. Descents: {backwards}")
    print(f"Descents with p dividing the quotient: {divisible}, including {zero} zero vectors mod p")


def values(q, limit, m=1):
    """Enumerate every pair in a positive definite ellipse, without T."""
    a, c, d = q
    D = -discr(q)
    assert a > 0 and D > 0
    # 4aQ = (2ax+cy)^2 + D y^2.
    ymax = isqrt(4*a*limit//D)
    result = set()
    for y in range(-ymax, ymax + 1):
        r = isqrt(4*a*limit-D*y*y)
        lo = -((r+c*y)//(2*a))
        hi = (r-c*y)//(2*a)
        for x in range(lo, hi+1):
            if x == y == 0:
                continue
            n = value(q, (x, y))
            assert 1 <= n <= limit
            i, j = residue((x, y), m)
            result.add((n, i, j, False))
            if primitive((x, y)):
                result.add((n, i, j, True))
    return result


def ellipse_checks():
    size = 640
    tests = 0
    for q, m, u, v in CASES:
        D = discr(q)
        if D >= 0:
            continue
        p = u*u - D*v*v
        data = values(q, p*size, m)
        for n, x, y, prim in product(range(1, size+1), range(m), range(m), (False, True)):
            assert ((n, x, y, prim) in data) == ((p*n, x, y, prim) in data)
            tests += 1
    print(f"Exhaustive positive definite representation tests by residue: {tests}")


def diagonal(k, limit):
    # Independent loop over nonnegative pairs for x^2+k y^2.
    return {x*x+k*y*y for y in range(isqrt(limit//k)+1)
            for x in range(isqrt(limit-k*y*y)+1) if x or y}


def examples():
    N = 12000
    tables = {k: diagonal(k, N) for k in (1, 3, 4, 11, 17)}
    pattern = lambda n, ks: tuple(k for k in ks if n in tables[k])
    first = {}
    for n in range(1, 13):
        first.setdefault(pattern(n, (3, 11)), n)
    assert first == {(3, 11): 1, (3,): 3, (11,): 11, (): 2}
    assert 12 in tables[11] and 3 not in tables[11]
    primes = (23, 19, 47, 149, 103, 157, 53, 1237)
    targets = ((), (3,), (11,), (17,), (3, 11), (3, 17), (11, 17), (3, 11, 17))
    for p, yes in zip(primes, targets):
        assert prime(p) and pattern(p, (3, 11, 17)) == yes
    assert 53 == 3**2+11*2**2 == 6**2+17
    print("Four least exponents and all eight prime witnesses verified")
    H = {n for n, _, _, prim in values((1, 1, 1), N) if not prim}
    assert H == tables[3]
    S = tables[1]
    for n in range(1, N+1):
        rhs = int(n in S) - int(n % 2 == 0 and n//2 in S) + int(n % 4 == 0 and n//4 in S)
        assert rhs == int(n in tables[4])
    print(f"Delone-Watson pair and the same-field identity: {N} exponents each")
    # At n = j*p each surviving contribution is from a divisor of j.
    checks = 0
    for j in range(1, 19):
        for p, yes in zip(primes, targets):
            entries = [(i, pattern(j*p//i, (3, 11, 17))) for i in range(j, 19) if j*p % i == 0]
            assert entries == [(j, yes)]
            checks += 1
    print(f"Least-index isolation: {checks} rows")

    # Test the exceptional-set inclusion on a fixed sample, with signs and overlaps.
    M = N//4
    edits = {1 << j for j in range(N.bit_length()) if 1 << j <= N}
    rules = [(1, 3, 2), (2, 11, -3), (4, 3, 1), (5, 11, 1)]
    F = {j*d for j, _, _ in rules for d in edits if j*d <= N}
    def aggregate(n, changes):
        return sum(c for j, k, c in rules if n % j == 0 and
                   ((n//j in tables[k]) != (n//j in changes)))
    original = [aggregate(n, set()) for n in range(N+1)]
    edited = [aggregate(n, edits) for n in range(N+1)]
    assert all(original[n] == edited[n] or n in F for n in range(1, N+1))
    tests = discrepancies = 0
    # Inert primes in both fields preserve both norm tests under squaring.
    for p in (7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if not all(pow(-k, (p-1)//2, p) == p-1 for k in (3, 11)):
            continue
        for n in range(1, min(M, N//(p*p))+1):
            k = p*p*n
            assert original[n] == original[k]
            if edited[n] != edited[k]:
                assert n in F or k in F
                discrepancies += 1
            tests += 1
    assert tests and discrepancies
    print(f"Edited coefficient tests: {tests}, all {discrepancies} changes explained")



def rank_one_checks():
    # In coordinates X,Y with Q=6X^2, test the reverse direction and
    # construct Y' without any search bound on the possible representations.
    cases = repairs = 0
    for p, m in ((7, 3), (11, 5), (13, 4), (17, 8)):
        assert prime(p) and 6 % p and p % m == 1
        for x, y in product(range(-28, 29), repeat=2):
            if not x or not primitive((x, y)):
                continue
            pair = (x, y)
            if x % p == 0:
                assert primitive((x//p, y))
                assert residue((x//p, y), m) == residue(pair, m)
                assert 6*x*x == p*p*(6*(x//p)**2)
            # Adding m*x preserves gcd with x. If p|y then p does not divide m*x.
            new_y = y if y % p else y + m*x
            repairs += int(new_y != y)
            assert residue((p*x, new_y), m) == residue(pair, m)
            assert primitive((p*x, new_y))
            cases += 1
    print(f"Rank-one primitive lifts: {cases}, including {repairs} repaired coordinates")


def field_checks():
    # Rows indexed by one form and one base power, columns by all three
    # forms and indices at least the row index. Each row must be a unit vector.
    ks = (1, 2, 3)
    bound = 6
    limit = 4000
    h = 1
    for j in range(1, bound+1):
        h *= j
    all_values = {k: diagonal(k, bound*limit) for k in ks}
    primitive_values = {k: {n for n, _, _, prim in values((1, 0, k), limit) if prim}
                        for k in ks}
    def obstructs(k, a):
        return any(a % p == 0 and a % (p*p) and pow(-k, (p-1)//2, p) == p-1
                   for p in inert_candidates)
    inert_candidates = [p for p in range(7, limit+1) if prime(p)]
    witnesses = []
    for k in ks:
        w = next(a for a in sorted(primitive_values[k]) if gcd(h, a) == 1
                 and all(obstructs(t, a) for t in ks if t != k))
        witnesses.append(w)
        for j in range(1, bound+1):
            n = j*w
            nonzero = [(t, i) for t in ks for i in range(j, bound+1)
                       if n % i == 0 and n//i in all_values[t]]
            assert nonzero == [(k, j)]
    print(f"Distinct-field witnesses for k = 1, 2, 3: {witnesses}, {bound*len(ks)} rows")

    # A prime cannot single out k = 6. The two earlier primes do so together.
    w = 11*29
    assert w == 319 == value((1, 0, 6), (5, 7)) and primitive((5, 7))
    assert prime(11) and prime(29) and gcd(h, w) == 1
    fourth = diagonal(6, bound*w)
    assert w in fourth and 11 not in fourth and 29 not in fourth
    for k, p in ((1, 11), (3, 11), (2, 29)):
        assert pow(-k, (p-1)//2, p) == p-1
    quotients = 0
    for j0 in range(1, bound+1):
        for j in range(1, bound+1):
            m, rem = divmod(j0*w, j)
            if rem:
                continue
            assert j0 % j == 0
            assert all(m % p == 0 and m % (p*p) != 0 for p in (11, 29))
            assert all(m not in all_values[k] for k in ks)
            if j >= j0:
                assert j == j0 and m in fourth
            quotients += 1
    print(f"Composite witness 319 for k = 6: {bound} indices, {quotients} integral quotients")


if __name__ == "__main__":
    matrix_checks()
    ellipse_checks()
    examples()
    rank_one_checks()
    field_checks()
