"""Exact finite checks for Variation of the coefficients of a rational Lambert sum."""

from itertools import combinations, product
from math import factorial, gcd, prod
from operator import ne

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def selection():
    n = ones = changes = 0
    last = None
    for j in range(1, 13):
        length = 2**j
        if j > 1:
            assert n >= (j-1) * length
        for _ in range(j):
            for value in (1, 0):
                for _ in range(length):
                    n += 1
                    ones += value
                    changes += last is not None and value != last
                    last = value
                    assert 0 <= 2*ones - n <= length
            assert n == 2*ones
        assert changes == j*(j+1)-1
    print(f"Opening selection: {n} prefixes, {ones} selected, {changes} changes")


def growing_period():
    # Index i in the byte string represents the decision at n = i + 1.
    decisions = bytearray()
    for j in range(1, 5):
        prev, x = len(decisions), 2**factorial(j)
        period = bytes([1])*j + bytes([0])*j
        complete, rest = divmod(x-prev, 2*j)
        decisions.extend(period*complete)
        decisions.extend(period[:rest])
        assert len(decisions) == x
        assert 0 <= 2*decisions.count(1) - x <= j*(j+1)//2
        with memoryview(decisions) as f:
            # map stops at the shorter input, so every translate is in range.
            unit = sum(map(ne, f, f[1:]))
            shifted = sum(map(ne, f, f[2*j:]))
            assert shifted <= prev
            if x-prev >= 2*j:
                assert f[prev:x-2*j] == f[prev+2*j:]
        assert (unit, shifted) == [(1, 0), (2, 0), (21, 2), (4194309, 38)][j-1]
    print(f"Growing period: through {x}, shift 1 gives {unit} changes, shift {2*j} gives {shifted}")

    tests = 0
    for j in range(2, 65):
        for h in range(1, j):
            disagreements = sum((i//j)%2 != ((i+h)//j)%2 for i in range(2*j))
            assert disagreements == 2*h
            tests += 1
    print(f"Fixed shifts: {tests} run lengths and shifts with exactly twice the shift in changes")


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def faces(d, k):
    """Bit masks of coordinate k-faces. Bit j is the value at vertex j."""
    vertices = range(1 << d)
    for active in vertices:
        if active.bit_count() != k:
            continue
        for fixed in vertices:
            if active & fixed == 0:
                yield sum(1 << (fixed | x) for x in vertices if x & ~active == 0)


def boolean():
    count = covers = 0
    for dim in range(1, 5):
        vertices = range(1 << dim)
        mask = [sum(1 << x for x in vertices if x & ~s == 0) for s in vertices]
        # Monomial x_s is one precisely on the supersets of s.
        monomial = [sum(1 << x for x in vertices if x & s == s) for s in vertices]
        for table in range(1 << (1 << dim)):
            supports = [s for s in vertices if (table & mask[s]).bit_count() % 2]
            rebuilt = 0
            for s in supports:
                rebuilt ^= monomial[s]
            assert rebuilt == table
            count += 1
            if table == 0:
                continue
            # Strongest necessary covering, j = 1 + valuation of the weight.
            j = 1 + v2(table.bit_count())
            found = False
            for size in range(1, min(j, len(supports))+1):
                for group in combinations(supports, size):
                    union = 0
                    for m in group:
                        union |= m
                    if size - 1 + dim - union.bit_count() < j:
                        found = True
                        break
                if found:
                    break
            assert found
            covers += 1
    print(f"Boolean polynomials: {count} truth tables, {covers} nonzero weights checked")


def transitions():
    # An up or down count is tested separately, including when both are odd.
    cases = implications = 0
    masks = {k: list(faces(3, k)) for k in range(1, 4)}
    for left, right in product(range(256), repeat=2):
        up, down = right & ~left, left & ~right
        diff = right.bit_count() - left.bit_count()
        assert diff == up.bit_count() - down.bit_count()
        cases += 1
        for k0 in range(1, 4):
            if diff % 2**k0:
                for k in range(1, 3//k0+1):
                    assert any((face & movement).bit_count() % 2
                               for face in masks[k] for movement in (up, down))
                    implications += 1
    print(f"Oriented transitions: {cases} table pairs, {implications} face tests")

    def rectangle(i, j, r, s):
        return sum(1 << (4*y+x) for x in (i, i+r) for y in (j, j+s))

    large = rectangle(0, 0, 3, 3)
    tiles = [rectangle(i, j, 1, 1) for i, j in product(range(3), repeat=2)]
    for t in range(1 << 16):
        assert ((large & t).bit_count() -
                sum((tile & t).bit_count() for tile in tiles)) % 2 == 0
    print("Parity telescoping: 65536 tables on a 4 by 4 grid")


def boxes():
    # Compare unit differences with the sum of the entire table.
    tested = passed = 0
    for side, dim, blocks in [(2, 4, [(0, 1), (2, 3)]),
                              (2, 4, [(0,), (1,), (2, 3)]),
                              (3, 2, [(0,), (1,)]),
                              (3, 2, [(0, 1)])]:
        points = list(product(range(side), repeat=dim))
        rows = []
        for block in blocks:
            for x in points:
                if any(x[i] == side-1 for i in block):
                    continue
                plus, minus = [], []
                for bits in product((0, 1), repeat=len(block)):
                    y = list(x)
                    for i, bit in zip(block, bits):
                        y[i] += bit
                    (plus if (len(bits)-sum(bits)) % 2 == 0 else minus).append(
                        points.index(tuple(y)))
                rows.append((plus, minus))
        for array in product(range(side), repeat=len(points)):
            tested += 1
            if all(sum(array[i] for i in pos) == sum(array[i] for i in neg)
                   for pos, neg in rows):
                assert sum(array) % side**len(blocks) == 0
                passed += 1
    print(f"Missing coordinates: {tested} arrays, {passed} with vanishing differences")


def projection():
    tests = merged = 0
    for k in range(1, 65):
        for j in range(1, 2*k+2):
            d = k+1-j
            r = 1
            while r < d:
                r *= 2
            values = [j*(r-x) - (x*x-(k+1)*x) for x in range(r+1)]
            lost = len(values)-len(set(values))
            if d > 0:
                assert lost == (d+1)//2 and 8*lost >= r+1
                merged += 1
            else:
                assert lost == 0
            tests += 1
    assert [3*x-x*x for x in range(5)] == [0, 2, 2, 0, -4]
    print(f"Reflected digits: {tests} projections, {merged} early projections")

    # Three digits of different lengths, including negative second entries.
    rows = list(product(range(2), range(3), range(5)))
    kappa, radix = 5, 256
    for j in range(1, 65):
        vectors = [tuple(j*(r-x) - (x*x-kappa*x)
                         for r, x in zip((1, 2, 4), row)) for row in rows]
        code = [sum(v*radix**i for i, v in enumerate(vector)) for vector in vectors]
        assert len(set(vectors)) == len(set(code))
        for col in zip(*vectors):
            assert max(col)-min(col) < radix
        if j >= kappa:
            assert len(set(code)) == len(rows)
    print("Concatenation: 30 rows at 64 depths")


def prescribed():
    tests = 0
    for a in range(1, 65):
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
            power = 1
            while a % (p*power) == 0:
                power *= p
            d = p+1 if power > 1 else (3 if p == 2 else 2)
            modulus = p
            while modulus <= max(22, max(abs(power+d*(j-9)) for j in range(1, 23))):
                modulus *= p
            for alpha in (1, 47):
                n = alpha*(-9 + power*pow(d, -1, modulus)) % modulus
                for j in range(1, 201):
                    small = gcd(n+j*alpha, modulus)
                    value = power+d*(j-9)
                    assert value and value % small == 0
                    if j <= 22:
                        assert small < modulus and value % (small*p)
                    if j == 9:
                        assert small == power
                    tests += 1
    print(f"Small prime congruences: {tests} valuation comparisons")

    cases = 0
    for p, exponent, earlier in product((11, 13, 17, 19), range(1, 7), range(1, 6)):
        modulus = p**(exponent+1)
        for j in range(1, 501):
            part = gcd(p**exponent+101*(j-earlier), modulus)
            if j == earlier:
                assert part == p**exponent
            else:
                assert (j-earlier)**2 % part == 0
                if j <= 10:
                    assert part == 1
            cases += 1
    print(f"Allocated prime powers: {cases} depth comparisons")


def divisors(factors):
    return [prod(p**e for (p, _), e in zip(factors, exps))
            for exps in product(*(range(a+1) for _, a in factors))]


def paired():
    # Labels 101 and 103 differ by two. The remaining part is 107*109.
    w = 107*109
    pairs = tests = walks = 0
    for side, powers in product((2, 3, 4), ((), (1,), (2,), (1, 1), (2, 1))):
        primes = (5, 7)[:len(powers)]
        steps = [p**r for p, r in zip(primes, powers)]
        factors = [(p, side*r-1) for p, r in zip(primes, powers)]
        small = [(2, 2), (3, 1)]
        fixed = small + factors + [(11, 1)]
        g = 101*103*prod(p**a for p, a in fixed)
        rows = {}
        for label, other in [(101, 103), (103, 101)]:
            div = divisors(fixed + [(other, 1), (107, 1), (109, 1)])
            assert max(div)*label == g*w and len(div) == len(set(div))
            rows[label] = [d for d in div if (g//label) % d]
        for f in (lambda n: (n*n+3*n+7) % 19, lambda n: n.bit_count() % 2,
                  lambda n: n % 2, lambda n: (n//113) % 3):
            target = sum(map(f, rows[103])) - sum(map(f, rows[101]))
            recorded = 0

            def difference(n):
                return sum((-1)**bits.count(0)*f(n*prod(q for q, bit in zip(steps, bits)
                                                         if bit))
                           for bits in product((0, 1), repeat=len(steps)))

            for d in divisors(small+[(11, 1)]):
                for v in (107, 109, w):
                    for offsets in product(*(range(r) for r in powers)):
                        base = d*v*prod(p**t for p, t in zip(primes, offsets))
                        array = {}
                        for z in product(range(side), repeat=len(steps)):
                            m = base*prod(q**i for q, i in zip(steps, z))
                            array[z] = f(101*m)-f(103*m)
                        total = sum(array.values())
                        recorded += total
                        tests += 1
                        if total % side == 0:
                            continue
                        for z in product(range(side-1), repeat=len(steps)):
                            m = base*prod(q**i for q, i in zip(steps, z))
                            lo, hi = 101*m, 103*m
                            if difference(lo) == difference(hi):
                                continue
                            assert (g*w) % (lo*prod(steps)) == 0
                            assert (g*w) % (hi*prod(steps)) == 0
                            # Locate a change by bisecting the walk of step two.
                            a, b = lo, hi
                            while b-a > 2:
                                mid = a + 2*((b-a)//4)
                                if difference(a) == difference(mid):
                                    a = mid
                                else:
                                    b = mid
                            assert b == a+2 and difference(a) != difference(b)
                            assert a < 103*(m//v)*v and a >= 101*(m//v)*v
                            walks += 1
                            break
                        else:
                            raise AssertionError("Missing mixed change")
            assert recorded == target
            pairs += 1
    print(f"Paired divisor counts: {pairs} identities, {tests} boxes, {walks} change witnesses")


def doubled():
    total = 0
    for k in range(3, 8):
        supports = []
        for j in range(k):
            for choices in product((0, 1), repeat=k-1):
                support = frozenset((i, side) for i, side in
                                    zip((i for i in range(k) if i != j), choices))
                supports.append(support)
        assert len(set(supports)) == k*2**(k-1)
        assert all(len(s) == k-1 for s in supports)
        total += len(supports)*(len(supports)-1)//2
    print(f"Doubled forms: {total} pairs with distinct supports")


if __name__ == "__main__":
    selection()
    growing_period()
    boxes()
    boolean()
    transitions()
    projection()
    prescribed()
    paired()
    doubled()
