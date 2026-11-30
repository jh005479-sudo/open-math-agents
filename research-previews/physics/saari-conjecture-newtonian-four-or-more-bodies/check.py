"""Exact finite identities in the cuboid and on a twelve-body three-axis example."""
from collections import defaultdict
from fractions import Fraction


def character(mask, vertex):
    return (-1) ** ((mask & vertex).bit_count())


def check_cube():
    """Check every Walsh coefficient of every single-shell force on every mass basis."""
    count = 0
    for mass_basis in range(8):
        for coordinate in range(3):
            i = 1 << coordinate
            for flip in range(1, 8):
                for frequency in range(8):
                    force = 0
                    for vertex in range(8):
                        source = vertex ^ flip
                        # Coefficient of X_i / |q_source-q_vertex|³ in the force.
                        displacement = character(i, source) - character(i, vertex)
                        force += character(frequency, vertex) * character(mass_basis, source) * displacement
                    projected = Fraction(force, 8)
                    expected = 0
                    if flip & i and frequency == mass_basis ^ i:
                        expected = -2 * character(mass_basis, flip)
                    assert projected == expected
                    count += 1
            if mass_basis:
                assert any((mass_basis ^ (1 << j)).bit_count() >= 2 for j in range(3))
    # The Laplace-integrand factorization, as formal polynomial coefficients.
    for basis in range(8):
        for i in (1, 2, 4):
            polynomial = {0: 1}
            for j in (1, 2, 4):
                if j != i:
                    polynomial.update({term | j: value * character(basis, j)
                                       for term, value in list(polynomial.items())})
            for term, value in polynomial.items():
                assert character(basis, i | term) == character(basis, i) * value
    return count


def on_axis(axis, value):
    return tuple(value if axis == i else 0 for i in range(3))


def squared_distance(a, b):
    return sum((u-v)**2 for u, v in zip(a, b))


def check_cross():
    """Treat every inverse cube symbolically, indexed by its squared distance."""
    radii = (5, 7, 9)
    points = [on_axis(i, sign*r) for i, r in enumerate(radii) for sign in (1, -1)]
    points += [(0, 0, 0), (2, 0, 0), (-1, 0, 0), (0, 3, 0), (0, 0, -4), (0, 0, 6)]
    masses = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    diameter_squared = max(squared_distance(a, b) for a in points for b in points)
    for i, radius in enumerate(radii):
        positive, negative = points[2*i:2*i+2]
        radial_weights = defaultdict(Fraction)
        actual = [defaultdict(Fraction) for _ in range(3)]
        for target, sign in ((positive, 1), (negative, -1)):
            for source, mass in zip(points, masses):
                distance = squared_distance(target, source)
                if distance:
                    for j in range(3):
                        actual[j][distance] += Fraction(sign*mass*(source[j]-target[j]), 2)
        for source, mass in zip(points, masses):
            if source == positive or source == negative:
                radial_weights[4*radius**2] += mass
            elif all(source[j] == 0 for j in range(3) if j != i):
                for length in (radius-source[i], radius+source[i]):
                    radial_weights[length**2] += Fraction(mass*length, 2*radius)
            else:
                assert source[i] == 0
                radial_weights[squared_distance(positive, source)] += mass
        assert all(weight > 0 and 0 < length <= diameter_squared
                   for length, weight in radial_weights.items())
        assert sum(radial_weights.values()) == sum(masses)
        for j in range(3):
            for distance in actual[j].keys() | radial_weights.keys():
                expected = -radius*radial_weights[distance] if i == j else 0
                assert actual[j][distance] == expected


if __name__ == '__main__':
    count = check_cube()
    check_cross()
    print(f'PASS: {count} cuboid force coefficients, 24 Laplace factorizations,')
    print('and three independent formal force identities on twelve unequal masses.')
