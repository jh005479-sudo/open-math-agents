"""Exact finite-graph checks of pairing, projector propagation and energy bounds."""
from fractions import Fraction
from functools import cache


LENGTH = 6
SITES = 2 * LENGTH
STATES = 1 << SITES


def site(column, row):
    return row * LENGTH + column % LENGTH


EDGES = [(site(x, y), site(x + 1, y)) for x in range(LENGTH) for y in range(2)]
EDGES += [(site(x, 0), site(x, 1)) for x in range(LENGTH)]
COLORS = [[site(x, y) for x in range(LENGTH) for y in range(2)
           if (x + y) % 2 == color] for color in range(2)]


def spin(s, i):
    return 1 - 2 * ((s >> i) & 1)


WEIGHTS = [1 << sum(spin(s, i) == spin(s, j) for i, j in EDGES) for s in range(STATES)]
PARTITION = sum(WEIGHTS)


def correlations():
    """Unnormalized exact spin correlations by the Walsh–Hadamard transform."""
    values = WEIGHTS.copy()
    half = 1
    while half < STATES:
        for base in range(0, STATES, 2 * half):
            for j in range(base, base + half):
                k = j + half
                values[j], values[k] = values[j] + values[k], values[j] - values[k]
        half *= 2
    return values


def check_pairing(values):
    @cache
    def pairing_numerator(mask):
        if not mask:
            return 1
        i = mask & -mask
        rest = mask ^ i
        return sum(values[i | (1 << j)] * pairing_numerator(rest ^ (1 << j))
                   for j in range(SITES) if rest & (1 << j))

    count = 0
    for mask, value in enumerate(values):
        size = mask.bit_count()
        if size % 2:
            assert value == 0
        elif size:
            assert value >= 0
            assert value * PARTITION ** (size // 2 - 1) <= pairing_numerator(mask)
            i = mask & -mask
            rest = mask ^ i
            for j in range(SITES):
                if rest & (1 << j):
                    assert value * PARTITION >= values[i | (1 << j)] * values[rest ^ (1 << j)]
            count += 1
    return count


def dot(u, v):
    return sum(w * a * b for w, a, b in zip(WEIGHTS, u, v)) / PARTITION


def pairs(i):
    bit = 1 << i
    for a in range(STATES):
        if not a & bit:
            yield a, a | bit


def conditional(v, i):
    result = [None] * STATES
    for a, b in pairs(i):
        mean = (WEIGHTS[a] * v[a] + WEIGHTS[b] * v[b]) / (WEIGHTS[a] + WEIGHTS[b])
        result[a] = result[b] = mean
    return result


def sweep(v, adjoint=False):
    order = reversed(COLORS) if adjoint else COLORS
    for color in order:
        for i in color:
            v = conditional(v, i)
    return v


def energy(v):
    total = Fraction(0)
    for i in range(SITES):
        for a, b in pairs(i):
            factor = Fraction(WEIGHTS[a] * WEIGHTS[b], WEIGHTS[a] + WEIGHTS[b])
            total += factor * (v[a] - v[b]) ** 2
    return total / PARTITION


def observable(mask, values):
    mean = Fraction(values[mask], PARTITION)
    return [Fraction(1 - 2 * ((s & mask).bit_count() % 2)) - mean for s in range(STATES)]


def check_propagation(left, right, values):
    u = observable(left, values)
    v = observable(right, values)
    assert dot(u, v) > 0
    projected = sweep(v)
    assert dot(u, sweep(projected, adjoint=True)) == dot(u, v)
    assert energy(projected) <= 9 * (dot(v, v) - dot(projected, projected))
    return dot(u, v)


def main():
    values = correlations()
    assert values[0] == PARTITION
    print("ladder states", STATES, "positive even support masks checked", check_pairing(values))
    odd = check_propagation(1 << site(0, 0), 1 << site(3, 1), values)
    even = check_propagation((1 << site(0, 0)) | (1 << site(0, 1)),
                             (1 << site(3, 0)) | (1 << site(3, 1)), values)
    assert odd == Fraction(505, 4537)
    assert even == Fraction(774400, 185259321)
    print("odd covariance preserved after P*P", odd)
    print("centered even covariance preserved after P*P", even)
    print("both detectability energy checks passed")


if __name__ == "__main__":
    main()
