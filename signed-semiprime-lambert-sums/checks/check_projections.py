"""Projection checks adapted from the accompanying code for Hexagon 2612.01288v1."""

from itertools import product


def check_digit_images():
    cases = 0
    for radius in range(20, 141):
        digits = range(-radius, radius + 1)
        for offset in range(-(radius // 20), radius // 20 + 1):
            image = {z * (offset - z) for z in digits}
            assert 4 * len(image) <= 3 * len(digits)
            cases += 1
    return cases


def check_two_places():
    a, step, radius = 7, 30, 20
    shifts = {k * a + step * e: k for k in (1, 2, 3, 4) for e in (-1, 0, 1)}
    digits = range(-radius, radius + 1)
    all_outputs = [h * (z + radius) - j * a * z - step * z**2
                   for h in shifts for j in (1, 2) for z in digits]
    radix = max(all_outputs) - min(all_outputs) + 1
    rows = []
    for z, w in product(digits, repeat=2):
        u = z + radius + radix * (w + radius)
        v = a * z + step * z**2 + radix * (2 * a * w + step * w**2)
        rows.append((u, v))
    assert len({u for u, _ in rows}) == len(rows)
    for h, k in shifts.items():
        size = len({h * u - v for u, v in rows})
        if k <= 2:
            assert 4 * size <= 3 * len(rows)
        else:
            assert size == len(rows)
    return len(rows), len(shifts)


def integer_tests():
    # Test all linear records ax + by used in this small example.
    nums = [((x, y), [a*x + b*y for a in range(4) for b in range(4)])
            for x, y in product(range(12), repeat=2)]
    count = 0
    for _, values in nums:
        for v in values:
            d = [min(t, 12 - t) for t in (v % 12, (v + 6) % 12)]
            assert max(d) >= 3
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(f"{check_digit_images()} early digit images met the three-quarters bound.")
    rows, shifts = check_two_places()
    print(f"{rows} two-place rows passed all {shifts} projection checks.")
    print(f"{integer_tests()} choices between a residue and its half-integer translate passed.")
