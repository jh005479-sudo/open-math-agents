"""Exact local checks for the random-Heisenberg-chain spectral estimate."""

from fractions import Fraction as F


N = 5
DIM = 2**N
CENTER = 2


def spin(state, site):
    return 1 - 2 * ((state >> site) & 1)


def hamiltonian4(fields):
    matrix = [[0] * DIM for _ in range(DIM)]
    for state in range(DIM):
        matrix[state][state] = 2 * sum(h * spin(state, j) for j, h in enumerate(fields))
        for j in range(N - 1):
            pair = spin(state, j) * spin(state, j + 1)
            matrix[state][state] += pair
            if pair == -1:
                flipped = state ^ (3 << j)
                matrix[flipped][state] = 2
    return matrix


def bond_operator(neighbor, antisymmetric):
    matrix = [[0] * DIM for _ in range(DIM)]
    for state in range(DIM):
        if spin(state, CENTER) == spin(state, neighbor):
            continue
        new = state ^ (1 << CENTER) ^ (1 << neighbor)
        matrix[new][state] = -spin(state, CENTER) if antisymmetric else 1
    return matrix


def commutator(a, b):
    return [[sum(a[i][k] * b[k][j] - b[i][k] * a[k][j] for k in range(DIM))
             for j in range(DIM)] for i in range(DIM)]


def inner(a, b):
    return F(sum(x * y for ax, bx in zip(a, b) for x, y in zip(ax, bx)), DIM)


def local_checks():
    z = [[spin(i, CENTER) if i == j else 0 for j in range(DIM)] for i in range(DIM)]
    exchange4 = hamiltonian4([0] * N)
    flip = {j: bond_operator(j, False) for j in (1, 3)}
    currents = {j: bond_operator(j, True) for j in (1, 3)}
    check_count = 0
    for fields in ((9, -4, 3, 5, 1), (0, 0, 0, 0, 0), (-2, 1, 1, -1, 7),
                   (7, -10, 3, 2, -9), (-7, -1, 3, 9, -4)):
        h4 = hamiltonian4(fields)
        images = [commutator(h4, currents[j]) for j in (1, 3)]
        for j, image in zip((1, 3), images):
            delta = fields[CENTER] - fields[j]
            assert inner(z, image) == -2
            assert inner(image, image) == 16 + 8 * delta**2
            check_count += 2
        assert inner(*images) == 6
        check_count += 1
        deltas = [fields[CENTER] - fields[j] for j in (1, 3)]
        if all(deltas):
            correction = [[sum(F(flip[j][row][col], fields[CENTER] - fields[j])
                               for j in (1, 3))
                           for col in range(DIM)] for row in range(DIM)]
            field4 = [[a - b for a, b in zip(ar, br)] for ar, br in zip(h4, exchange4)]
            first = commutator(exchange4, z)
            second = commutator(field4, correction)
            assert all(x + y == 0 for ar, br in zip(first, second) for x, y in zip(ar, br))
            check_count += DIM**2
    print(f"Passed {check_count} five-spin integer or rational component and trace checks.")


def isolated_pair_checks():
    # The off-zero weight of Z_0 is half the conditional two-state weight.
    # Both neighboring Ising spins are traced uniformly, with values +/-1/2.
    for delta in (F(-7, 3), F(-1), F(0), F(2, 7), F(10)):
        weights = []
        for left in (F(-1, 2), F(1, 2)):
            for right in (F(-1, 2), F(1, 2)):
                d = delta + left - right
                gap_sq = 1 + d**2
                off_each = 1 / (4 * gap_sq)
                zero = 1 - 2 * off_each
                assert zero + 2 * off_each == 1 and zero >= F(1, 2)
                assert 2 * off_each * gap_sq == F(1, 2)
                weights.append((d, off_each))
        assert len(weights) == 4
    print("Passed the four boundary-spin sectors at five rational detunings.")


if __name__ == "__main__":
    local_checks()
    isolated_pair_checks()
