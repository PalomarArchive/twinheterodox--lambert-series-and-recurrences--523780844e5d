"""Exact finite checks for Rational subsums with fixed sparse Mersenne shifts."""
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
from random import Random

if not __debug__:
    raise RuntimeError("Run this script without Python optimization flags.")


def w(d):
    return F(1, (1 << d)-1)


def small_slots():
    beta0 = sum(w(d) for d in range(2, 13))
    beta = beta0 + F(2, (1 << 13)-1)
    eps = F(1, 128)
    assert F(606, 1000) < beta0 < beta < F(607, 1000)
    for bits in product(range(2), repeat=3):
        slots = [F(a, b) for a, b in zip(bits, (2, 4, 4))]
        # The three slots together have capacity one. The rest allow at most beta.
        largest_c = min(beta/2, beta + sum(slots)-1+eps)
        assert sum(z*z for z in slots) > largest_c+eps
    u = beta/2+eps
    assert u/(1-u) < F(46, 100)
    assert F(46, 100)*F(5, 4)+F(1, 8) < F(3, 4)
    print("Largest-slot cases checked:", 8)

    # All binary words to length 12. The strict exception in the repeated-digit bound is the lone half.
    for mask in range(4096):
        word = [j for j in range(1, 13) if (mask >> (12-j)) & 1]
        value = F(mask, 4096)
        repeats = sum(F(1, (1 << j)*((1 << j)-1)) for j in word)
        assert repeats <= value
        assert (repeats == value) == (mask in (0, 2048))
        for a in range(2, 10):
            assert sum(F(1, 1 << (a*j)) for j in word) <= value**a
    print("Binary words checked:", 4096)


def carry():
    # Compute the tail by modular arithmetic on each rational weight, and
    # independently sum its binary copies. No truncation of the infinite tail.
    cases = 0
    for d in range(3, 37):
        for step in (d, d-1):
            offset = d-step
            den = (1 << d) - (1 << offset)
            for y in range(0, 4*d+4):
                residue = F(pow(2, y, den), den)
                start = d if y < d else d + (1 + (y-d)//step)*step
                tail = F(1, 1 << (start-y))/(1-F(1, 1 << step))
                assert residue == tail
                if step == d-1 and y and y % step == 0:
                    assert residue == F(1, 2)+F(1, den)
                if d <= y <= 2*d-2:
                    assert residue == (1 << y)*(F(1, den)-F(1, 1 << d))
                cases += 1
    print("Exact single-term binary tails checked:", cases)


def gaps():
    # Place the target in the gap just below v_n. Even the largest
    # allowed infinite tail is bounded above by the geometric estimate.
    cases = 0
    for n in range(3, 10):
        primary = F(1, 1 << n)
        upper = primary + F(2, 3)*primary**2/(1-primary)
        gap = primary + F(5, 6)*primary**2
        assert upper < gap < w(n)
        for bits in product((1, 2), repeat=n-2):
            terms = [F(1, (1 << d)-b) for d, b in enumerate(bits, start=3)]
            assert 0 < terms[-1]-gap < 3*primary**2
            for selected in product((0, 1), repeat=n-3):
                target = gap + sum(v*b for v, b in zip(terms, selected))
                remainder = target
                for v, bit in zip(terms, selected):
                    assert (remainder >= v) == bool(bit)
                    if bit:
                        remainder -= v
                assert remainder == gap
                overshoot = terms[-1]-gap
                used = [v for v, b in zip(terms, selected) if b] + [terms[-1]]
                for y in range(n, 2*n-1):
                    reading = sum(F(pow(2, y, v.denominator), v.denominator)
                                  for v in used)
                    assert reading > (1 << y)*overshoot
                    assert (reading - (1 << y)*(target+overshoot)).denominator == 1
                cases += 1
    print("First-failure tests through index 9:", cases)


def ds(n):
    # Enumerate divisors directly, independently of the block decomposition.
    small = {a for a in range(1, isqrt(n)+1) if n % a == 0}
    return small | {n//a for a in small}


def plant(T, H):
    # U/4, U/12, U/6, U/3 are the root, its third, twice and four times its third.
    U = 2681078400
    offsets = {t*j for t in T for j in range(1, H+1)}
    later = {t*(j-1) for t in T for j in range(1, H+1)}
    assert U//12+1 == 811*275491
    assert ds(U//12+1) == {1, 811, 275491, 811*275491}
    chosen, protected, shared = set(), set(), set()
    for s in sorted(offsets):
        assert U % s == 0
        u = U//s+1
        factors = ds(u)
        assert min(factors-{1}) > max(offsets)
        for h in ds(s):
            assert h*u not in protected
            protected.add(h*u)
            for v in factors-{1, u}:
                d = h*v
                assert d not in chosen
                chosen.add(d)
                if sum(s % t == 0 and 1 <= s//t <= H and (s//t) % h == 0
                       for t in T) > 1:
                    shared.add(d)
    assert chosen.isdisjoint(protected)
    assert {811, 275491} <= shared
    assert all((U+z) % (d-1) for z in later for d in chosen)
    # An old change at 17 gives a common first-place digit if selected.
    assert 17 not in protected | chosen
    assert all((U//t) % 16 == 0 for t in T)
    print("Block U =", U, "changes =", len(chosen), "protected =", len(protected),
          "shared changes =", len(shared))
    return U, chosen


def copies():
    T, H = (3, 4, 6, 8, 12), 3
    U, chosen = plant(T, H)
    E = set(chosen) | {17}
    n = U*5//28
    assert n < U//4 < U//3 < 2*n
    # Compare direct divisibility, not counts computed from the decomposition.
    rows = []
    labels = {17}
    for t in T:
        y = U//t
        for j in range(1, H+1):
            assert all(y % a == 0 for a in ds(j))
            z = y+j
            large = {d for d in ds(z) if H < d <= n}
            target = {y//a+j//a for a in ds(j) if y//a+j//a <= n}
            changed = {d for d in E if H < d <= n and (z-1) % (d-1) == 0}
            assert changed == ({17} if j == 1 else set())
            assert large-E == target
            rows.append((large-E, changed, target, j))
            labels.update(large | target)
    print("Exact index-set comparisons:", len(rows))
    rng = Random(257)
    cnt = 0
    for _ in range(2048):
        selected = {d for d in sorted(labels) if rng.getrandbits(1)}
        for regular, moved, expected, j in rows:
            observed = len(regular & selected)+len(moved & selected)
            assert observed-int(17 in selected and j == 1) == len(expected & selected)
            cnt += 1
    print("Shared-selection coefficient comparisons:", cnt)


def block_crt():
    hits = 0
    for d in range(3, 100):
        for k in range(1, 17):
            for l in range(17):
                # U=ad-k. A complete cycle of a runs modulo d-1.
                sols = [a for a in range(1, d) if (a*d-k+l) % (d-1) == 0]
                assert len(sols) == 1 and (sols[0]+l-k) % (d-1) == 0
                hits += 1
    print("Consecutive-divisor CRT classes:", hits)


def differences():
    # 0 omits an index, 1 takes the ordinary term, 2 takes the changed one.
    n = 6
    positions = range(1, n+1)
    words = product(*(range(2 if d < 3 else 3) for d in positions))
    # Clear all denominators once, including the d in the reciprocal norm.
    scale = lcm(*positions, *((1 << d)-b for d in positions
                              for b in range(1, 2 if d < 3 else 3)))
    totals = {}
    for word in words:
        totals[word] = sum(scale//((1 << d)-b)
                           for d, b in enumerate(word, 1) if b)
    cases = 0
    for x, y in product(totals, repeat=2):
        combined = norm = disagreements = 0
        for d in positions:
            a = (x[d-1] == 1) - (y[d-1] == 1)
            b_next = (x[d] == 2) - (y[d] == 2) if d < n else 0
            c = 2*a + b_next
            assert (c % 2 == 1) == (b_next != 0)
            assert (c == 0) == (a == 0 and b_next == 0)
            combined += c*(scale//((1 << d)-1))
            norm += abs(c)*(scale//d)
            if x[d-1] != y[d-1]:
                disagreements += scale//d
        assert combined == 2*(totals[x]-totals[y])
        assert norm <= 4*disagreements
        cases += 1
    assert cases == (2**2 * 3**4)**2
    print("Pairs of selections through index 6:", cases)


if __name__ == "__main__":
    small_slots()
    carry()
    gaps()
    copies()
    block_crt()
    differences()
