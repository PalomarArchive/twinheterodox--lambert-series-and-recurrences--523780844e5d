"""A two-test CRT example, scaled down to one early depth and three retained depths."""

from itertools import count, product
from math import isqrt, prod


def prime(n):
    return n > 1 and all(n % v for v in range(2, isqrt(n)+1))


def crt(prescriptions):
    x, mod = 0, 1
    for a, m in prescriptions:
        x += mod * ((a-x)*pow(mod, -1, m) % m)
        mod *= m
    return x + mod


def avoid(values, p):
    return next(v for v in range(p) if all((v+r) % p for r in values))


def tests():
    ds, bs = (7, 13), (0, 6)
    W0 = prod(d*d for d in ds)
    delta = 6*W0
    alpha = next(v for v in count(47) if prime(v) and prime(v+delta))
    qs, cs = (alpha, alpha+delta), (0, 7*delta)
    rows = (*ds, *qs)
    H = 4
    h = {(u, k): ds[u]*k-bs[u] for u in range(2) for k in range(1, H+1)}
    rho = {(i, u, k): qs[i]*v-cs[i]
           for i in range(2) for (u, k), v in h.items()}
    offsets = [v for (_, _, k), v in rho.items() if k > 1]
    assert len(set(offsets)) == 12 and len(set(rho.values())) == 13
    signals = [rho[i, 0, 2] for i in range(2)]
    # At every signal require the center 3 in one experiment, omit it in
    # another. Avoid the exceptional primes 2 and 5 there, and one large
    # exceptional prime at all retained offsets.
    x0 = crt([(b, d*d) for b, d in zip(bs, ds)])
    base = [(alpha*x0, W0)]
    base += [(c+q*avoid(h.values(), q), q*q) for c, q in zip(cs, qs)]
    base += [(avoid(signals, p), p) for p in (2, 5)]
    nxt = (v for v in count(max(max(rows), max(offsets)-min(offsets))+1) if prime(v))
    large = next(nxt)
    base.append((avoid(offsets, large), large))
    marks = [[next(nxt), next(nxt)] for _ in range(2)]
    checked = 0
    for center in (0, 1):
        for bits in product(range(2), repeat=2):
            for powers in product((1, 2), repeat=4):
                conditions = base + [(-signals[0] if center else avoid(signals, 3), 3)]
                for i in range(2):
                    for j, p in enumerate(marks[i]):
                        v = powers[2*i+j]
                        if bits[i]:
                            conditions.append((p**v-signals[i], p**(v+1)))
                        else:
                            conditions.append((avoid(offsets, p), p))
                n = crt(conditions)
                for (i, u, k), shift in rho.items():
                    m, rem = divmod(n + shift, ds[u]*qs[i])
                    assert not rem and m > 0 and m % ds[u] and m % qs[i]
                    if k == 1:
                        continue
                    assert all(m % p for p in (*rows, large))
                    sig = u == 0 and k == 2
                    if sig:
                        assert m % 2 and m % 5 and (m % 3 == 0) == bool(center)
                    for l, group in enumerate(marks):
                        for j, p in enumerate(group):
                            v = powers[2*l+j] if sig and l == i and bits[i] else 0
                            assert m % p**v == 0 and m % p**(v+1) != 0
                    checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(f"{tests()} retained quotients passed all congruence and exact-power tests.")
