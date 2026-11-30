"""Exact finite-dimensional test of the rank-five tangent-space bound."""

from fractions import Fraction as F
from itertools import combinations


def matrix(n, m, entry):
    return [[F(entry(i, j)) for j in range(m)] for i in range(n)]


def transpose(m):
    return [list(c) for c in zip(*m)]


def multiply(a, b):
    return matrix(len(a), len(b[0]), lambda i, j: sum(a[i][k]*b[k][j] for k in range(len(b))))


def householder(v):
    n = sum(x*x for x in v)
    return matrix(len(v), len(v), lambda i, j: (i == j) - F(2*v[i]*v[j], n))


def rank(m):
    a = [r.copy() for r in m]
    row = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(row, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[row], a[pivot] = a[pivot], a[row]
        for i in range(row+1, len(a)):
            if a[i][col]:
                c = a[i][col]/a[row][col]
                a[i] = [x-c*y for x, y in zip(a[i], a[row])]
        row += 1
    return row


def coordinates(indices):
    return ([(a, a, 'D') for a in indices]
            + [(a, b, s) for a, b in combinations(indices, 2) for s in ('R', 'I')])


def marginal_column(basis, x, target):
    a, b, key = x
    product_ab = multiply(transpose(basis[a]), basis[b])
    values = []
    for k, l, s in target:
        real, imag = product_ab[k][l], product_ab[3+k][l]
        real_t, imag_t = product_ab[l][k], product_ab[3+l][k]
        if key == 'D':
            v = imag if s == 'I' else real
        elif key == 'R':
            v = imag-imag_t if s == 'I' else real+real_t
        else:
            v = real-real_t if s == 'I' else -imag-imag_t
        values.append(v)
    return values


def main():
    identity = matrix(3, 3, lambda i, j: int(i == j))
    unitaries = [identity]
    for first, second in [((1, 2, 3), (2, -1, 2)), ((2, 0, 1), (1, 1, -1)),
                          ((3, 1, 0), (1, -2, 1)), ((1, 1, 2), (-1, 3, 1))]:
        unitaries.append(multiply(householder(first), householder(second)))
    phases = [(0,0,0),(0,1,2),(1,0,1),(2,1,0),(0,3,1)]
    i_powers = [(1,0),(0,1),(-1,0),(0,-1)]
    def complexify(u, phase):
        def entry(i, j):
            real, imag = i_powers[phase[i%3]]
            multiplier = real if i//3 == j//3 else (imag if i >= 3 else -imag)
            return multiplier*u[i%3][j%3]
        return matrix(6,6,entry)
    unitaries = [complexify(u,h) for u,h in zip(unitaries,phases)]
    assert all(multiply(transpose(u), u) == matrix(6,6,lambda i,j: int(i==j)) for u in unitaries)
    # An invertible 5-by-5 minor over C also proves that these unitaries
    # are independent over C. Check via their ten real vectorizations.
    vectors = [[u[i][j] for i in range(6) for j in range(3)] for u in unitaries]
    i_vectors = [[-x for x in v[9:]]+v[:9] for v in vectors]
    assert rank(vectors+i_vectors) == 10
    target = coordinates(range(3))
    source = coordinates(range(5))
    gamma = {x: marginal_column(unitaries, x, target) for x in source}
    assert rank(transpose([gamma[x] for x in source])) == 9
    # X_i is the normalized mixture of four unitaries, omitting i. All three
    # X_i are channels of rank four, with a rank-five barycenter.
    columns = []
    for omit in range(3):
        supported = coordinates([j for j in range(5) if j != omit])
        assert len(supported) == 16 and rank(transpose([gamma[x] for x in supported])) == 9
        for x in supported:
            col = [F(0)] * 52  # Three 9-coordinate marginals and the 25-coordinate sum.
            col[9*omit:9*(omit+1)] = gamma[x]
            col[27+source.index(x)] = F(1)
            columns.append(col)
    joint_rank = rank(transpose(columns))
    assert len(columns) == 48 and joint_rank == 43
    print(f"Full marginal rank 9. Three rank-four supports inside rank five: "
          f"{len(columns)} real unknowns, joint rank {joint_rank}, tangent dimension {48-joint_rank}.")


if __name__ == "__main__":
    main()
