"""Exact independent checks of the odd-exponent Weyl channel construction."""

from itertools import product
from math import prod


def points(e, r):
    return list(product(range(e), repeat=r))


def add(x, y, e):
    return tuple((a + b) % e for a, b in zip(x, y))


def sub(x, y, e):
    return tuple((a - b) % e for a, b in zip(x, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def neg(x, e):
    return tuple(-a % e for a in x)


def shift_polynomial(p, i):
    return [p[(j - i) % len(p)] for j in range(len(p))]


def conjugate(p):
    return [p[-j % len(p)] for j in range(len(p))]


def multiply(p, q):
    e = len(p)
    return [sum(p[i] * q[(j - i) % e] for i in range(e)) for j in range(e)]


def partial_transpose_seed(weights, group, e):
    """Direct Bell-projector partial transpose, with its center factor traced."""
    result = {}
    for x, y in product(group, repeat=2):
        c = [0] * e
        for b in group:
            c[dot(b, sub(x, y, e)) % e] += weights[add(x, y, e), b]
        result[x, y] = c
    return result


def block_seed(stages, group, e):
    seeds = [partial_transpose_seed(p, group, e) for p in stages]
    differences = []
    for front in product(group, repeat=len(stages) - 1):
        last = tuple(-sum(v) % e for v in zip(*front)) if front else (0,) * len(group[0])
        differences.append((*front, last))
    out = {}
    for x, y in product(group, repeat=2):
        total = [0] * e
        for d in differences:
            z = [1] + [0] * (e - 1)
            for rho, delta in zip(seeds, d):
                z = multiply(z, rho[add(x, delta, e), add(y, delta, e)])
            total = [a + b for a, b in zip(total, z)]
        out[x, y] = total
    return out


def convolution(p, q, group, e):
    return {(a, b): sum(w * q[sub(a, u, e), sub(b, v, e)] for (u, v), w in p.items())
            for a, b in product(group, repeat=2)}


def check_composition(stages, group, e):
    k = (e - 1) // 2
    assert len(stages) == 2 * k
    first, second = (block_seed(s, group, e) for s in (stages[:k], stages[k:]))
    sigma = {xy: conjugate(row) for xy, row in first.items()}
    tau = {(x, y): conjugate(second[neg(x, e), neg(y, e)]) for x, y in second}
    expected = stages[0]
    for p in stages[1:]:
        expected = convolution(expected, p, group, e)
    assert sum(expected.values()) == prod(sum(p.values()) for p in stages)
    for u, v in product(group, repeat=2):
        got = [0] * e
        for x, y in product(group, repeat=2):
            term = multiply(tau[add(y, u, e), add(x, u, e)], sigma[x, y])
            term = shift_polynomial(term, dot(v, sub(x, y, e)))
            got = [a + b for a, b in zip(got, term)]
        got[0] -= len(group) * expected[u, v]
        # The only integral relation between 1,zeta,...,zeta^(e-1) for prime e.
        assert len(set(got)) == 1, (e, u, v, got)
    return len(expected)


def horodecki(a, b):
    if a == 0:
        return 6 if b == 0 else 0
    return 4 if a == 1 else 1


def correlated_two_qutrit(which):
    group = points(3, 2)
    out = {}
    for a, b in product(group, repeat=2):
        # Invertible symplectic shear, followed by a displacement.
        sign = 1 if which == 0 else -1
        u = ((a[0] + which) % 3, (a[1] + sign * a[0]) % 3)
        v = ((b[0] - sign * b[1]) % 3, (b[1] + 1 + which) % 3)
        out[u, v] = horodecki(a[0], b[0]) * horodecki(a[1], b[1])
    assert len(out) == 81 and sum(out.values()) == 441
    return out


def five_level_noise(stage):
    group = points(5, 1)
    w = {label: 8 for label in product(group, repeat=2)}
    extra = [((stage, 1), 3), ((2, stage + 1), 5), ((stage + 1, stage + 3), 7)]
    for (a, b), amount in extra:
        w[(a % 5,), (b % 5,)] += amount
    assert sum(w.values()) == 215 and 5 * 8 > sum(t for _, t in extra)
    return w


def composite_exponent():
    # For the four doubled-multiplier factors at e=9, test every difference
    # tuple at both Weyl generators and two further displacements.
    e, k = 9, 4
    half, kinv = pow(2, -1, e), pow(k, -1, e)
    samples = 0
    for w in product(range(e), repeat=k):
        t = sum(w) * kinv % e
        dev = tuple((wi - t) % e for wi in w)
        assert sum(dev) % e == 0 and tuple((t + d) % e for d in dev) == w
        for u, v in ((1, 0), (0, 1), (4, 7), (8, 8)):
            shifted_t = sum((j + u) % e for j in w) * kinv % e
            phase = sum(2 * v * (j + half * u) for j in w)
            assert shifted_t == (t + u) % e
            assert (phase + v * (t + half * u)) % e == 0
            samples += 1
    return samples


def check_horodecki():
    # The Choi partial transpose on the off-diagonal pair has diagonals 4,1
    # and off-diagonal 2 after multiplying by 21.
    assert horodecki(1, 0) * horodecki(2, 0) == (horodecki(0, 0) // 3) ** 2
    squared = []
    for u, v in product(range(3), repeat=2):
        f = [0, 0, 0]
        for a, b in product(range(3), repeat=2):
            f[(b * u - v * a) % 3] += horodecki(a, b)
        z = multiply(f, conjugate(f))
        assert z[1] == z[2]
        squared.append(z[0] - z[2])
    assert sorted(squared) == [36] * 6 + [63] * 2 + [441]
    gap = 3 * 21 - 21 - 6 * 6
    assert gap > 0 and 4 * 63 > gap ** 2


def main():
    check_horodecki()
    qutrit = check_composition([correlated_two_qutrit(i) for i in range(2)], points(3, 2), 3)
    five = check_composition([five_level_noise(i) for i in range(4)], points(5, 1), 5)
    nine = composite_exponent()
    print(f'Correlated 2-qutrit composition: all {qutrit} Bell weights agree exactly.')
    print(f'Four 5-level stages: all {five} Bell weights agree exactly.')
    print(f'Composite exponent 9: all {nine} coordinate/phase tests pass.')


if __name__ == '__main__':
    main()
