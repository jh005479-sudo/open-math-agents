"""Finite checks for the binary Pauli rank gap. Python 3.8+, standard library."""
from collections import Counter
from itertools import combinations, product
from random import Random


def parity(x):
    return bin(x).count("1") % 2


def bracket(x, y, n):
    low = (1 << n) - 1
    return parity(((x & (y >> n)) ^ ((x >> n) & y)) & low)


def pt_numerators(weights, n):
    d = 1 << n
    sign = [(-1) ** parity(x & (x >> n) & (d - 1)) for x in range(d * d)]
    return [sum(w * sign[y ^ x] for x, w in weights.items()) for y in range(d * d)]


def packed(x):
    n = len(x)
    return sum(((v & 1) << i) + ((v >> 1) << (n + i)) for i, v in enumerate(x))


def obstruction():
    weights = {x: 1 for x in (1, 2, 6, 14, 18, 26, 29, 30, 35, 40, 52, 63)}
    weights.update({x: 2 for x in (0, 5, 15, 22, 37, 47, 54, 60)})
    assert len(weights) == 20 and sum(weights.values()) == 28
    signed = pt_numerators(weights, 3)
    assert Counter(signed) == {0: 43, 8: 15, 16: 5, 24: 1}
    again = pt_numerators(dict(enumerate(signed)), 3)
    assert all(again[x] == 64 * weights.get(x, 0) for x in range(64))
    planes = {(0, *sorted((u, v, u ^ v))) for u, v in combinations(range(1, 64), 2)
              if not bracket(u, v, 3)}
    assert len(planes) == 315 and all(any(i not in weights for i in L) for L in planes)
    print("20-point distribution PPT; no supported isotropic plane through zero out of 315")


def sharpness():
    cross = [(0, 0), (1, 1), (2, 2), (3, 0), (3, 1), (3, 2)]
    for n in range(2, 6):
        d = 1 << n
        weights = {packed(pair + anc): 1 for pair in cross
                   for anc in product((0, 2), repeat=n - 2)}
        total = len(weights)
        signed = pt_numerators(weights, n)
        assert set(signed) == {0, d} and sum(x > 0 for x in signed) == total == 3 * d // 2
        if n == 2:
            multipliers = [sum((-1) ** bracket(x, y, n) for x in weights)
                           for y in range(d * d)]
            assert Counter(map(abs, multipliers)) == {6: 1, 2: 15}
            assert sum(map(abs, multipliers)) == 6 * total > d * total
        else:
            v = 1 << (2 * n - 1)  # Z on the last, completely dephased qubit
            assert all(bracket(x, v, n) == 0 and (x ^ v) in weights for x in weights)
            assert all(signed[x] == signed[x ^ v] for x in range(d * d))
    print("Sharp examples and their PT have ranks 6, 12, 24, 48; cross realignment passed")


def triangles(points, n):
    for a, b, c in combinations(points, 3):
        if bracket(a ^ b, a ^ c, n):
            return a, b, c
    raise AssertionError("No nonisotropic triangle")


def linear_functional(rows, rhs, width):
    # Gauss-Jordan over F2, with the value in bit 'width'.
    a = [x | (r << width) for x, r in zip(rows, rhs)]
    for column in range(width):
        pivot = next(i for i in range(column, width) if (a[i] >> column) & 1)
        a[column], a[pivot] = a[pivot], a[column]
        for i in range(width):
            if i != column and (a[i] >> column) & 1:
                a[i] ^= a[column]
    return sum((a[i] >> width) << i for i in range(width))


def geometry():
    assert all(m * (d * d - m) > (d * d - 1) * (m - d) ** 2
               for d in (4, 8) for m in range(d, 3 * d // 2))
    rng = Random(184029)
    tests = 0
    for n in range(4, 10):
        for _ in range(24):
            width = 2 * n
            basis = [1 << i for i in range(width)]
            for _ in range(8 * width):
                i, j = rng.sample(range(width), 2)
                basis[i] ^= basis[j]
            base = rng.randrange(1 << width)
            pts = [base] + [base ^ u for u in basis]
            first = triangles(pts, n)
            second = triangles([x for x in pts if x not in first], n)
            tags = [int(x in second) for x in pts]
            h = linear_functional(basis, [tag ^ tags[0] for tag in tags[1:]], width)
            mask = (1 << n) - 1
            v = ((h & mask) << n) | (h >> n)
            tags_check = [bracket(x ^ base, v, n) ^ tags[0] for x in pts]
            assert tags_check == tags and v
            for tri in (first, second):
                u, w = tri[0] ^ tri[1], tri[0] ^ tri[2]
                assert not bracket(u, v, n) and not bracket(w, v, n)
                assert all(bracket(u ^ j, w ^ k, n) for j in (0, v) for k in (0, v))
            tests += 1
    print("Six Parseval base cases and", tests, "affine-basis triangle separations passed")


if __name__ == "__main__":
    obstruction()
    sharpness()
    geometry()
