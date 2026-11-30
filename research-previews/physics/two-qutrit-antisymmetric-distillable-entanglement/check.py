"""Exact spot checks for the antisymmetric-state filters and branch bounds."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def antisymmetric_entries(dimension):
    """Build I-F as a sum of unnormalized wedge projectors."""
    entries = Counter()
    for a, b in combinations(range(dimension), 2):
        coordinates = [((a, b), 1), ((b, a), -1)]
        for row, x in coordinates:
            for column, y in coordinates:
                entries[row + column] += x * y
    return entries


def check_filter(d, k):
    input_entries = antisymmetric_entries(d)
    references = list(product(range(k), repeat=4))
    output_entries = {
        (a, b, e, f): int(a == e and b == f) - int(a == f and b == e)
        for a, b, e, f in references
    }
    multiplicity = comb(d - 1, k - 1)
    total_weight = 0
    participation = Counter()
    for subset in combinations(range(d), k):
        participation.update(subset)
        trace = 0
        for a, b, e, f in references:
            entry = input_entries[subset[a], subset[b], subset[e], subset[f]]
            assert entry == output_entries[a, b, e, f]
            if a == e and b == f:
                trace += entry
        assert trace == k * (k - 1)
        total_weight += trace
    assert all(participation[i] == multiplicity for i in range(d))
    rate = Fraction(total_weight, multiplicity * d * (d - 1))
    assert rate == Fraction(k - 1, d - 1)
    return rate


@dataclass(frozen=True)
class Gaussian:
    """Gaussian integer with exact components."""
    real: int = 0
    imag: int = 0

    def __add__(self, other):
        return Gaussian(self.real + other.real, self.imag + other.imag)

    def __sub__(self, other):
        return Gaussian(self.real - other.real, self.imag - other.imag)

    def __mul__(self, other):
        return Gaussian(self.real * other.real - self.imag * other.imag,
                        self.real * other.imag + self.imag * other.real)

    def conjugate(self):
        return Gaussian(self.real, -self.imag)

    def norm_sq(self):
        return self.real * self.real + self.imag * self.imag


def gram(matrix):
    return [[sum((row[i].conjugate() * row[j] for row in matrix), Gaussian())
             for j in range(2)] for i in range(2)]


def determinant_2(a, b, c, d):
    return a * d - b * c


def check_branch(a, b):
    p, q = gram(a), gram(b)
    gram_determinants = [determinant_2(g[0][0], g[0][1], g[1][0], g[1][1])
                         for g in (p, q)]
    assert all(z.imag == 0 and z.real >= 0 for z in gram_determinants)
    expected = gram_determinants[0].real * gram_determinants[1].real
    state = [[left[0] * right[1] - left[1] * right[0] for right in b]
             for left in a]
    minors = (determinant_2(state[i][r], state[i][s], state[j][r], state[j][s])
              for i, j in combinations(range(len(a)), 2)
              for r, s in combinations(range(len(b)), 2))
    # Squared Frobenius norm of the second exterior power of the state matrix.
    actual = sum(z.norm_sq() for z in minors)
    assert actual == expected
    trace = sum((p[i][j] * q[j][i] for i, j in product(range(2), repeat=2)),
                Gaussian())
    assert trace.imag == 0 and trace.real >= 0 and trace.real ** 2 >= 4 * actual


def main():
    tests = [(d, k) for d in range(2, 8) for k in range(2, d + 1)]
    rates = {(d, k): check_filter(d, k) for d, k in tests}
    print(f"All {len(tests)} subset filters passed. d=3 to k=2: {rates[3, 2]}.")
    rng = Random(73)
    for n in range(96):
        def matrix(rows):
            return [[Gaussian(rng.randrange(-3, 4), rng.randrange(-3, 4))
                     for _ in range(2)] for _ in range(rows)]
        a, b = matrix(2 + n % 3), matrix(2 + (n // 3) % 3)
        if n % 4 == 0:
            for row in a:
                row[1] = row[0] * Gaussian(1, 2)
        check_branch(a, b)
    print("All 96 Gaussian-integer branch examples passed.")


if __name__ == "__main__":
    main()
