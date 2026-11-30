"""Exact qutrit Choi matrix checks over the third cyclotomic field."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product


@dataclass(frozen=True)
class Eisenstein:
    a: F
    b: F = F(0)

    def __add__(self, other):
        other = scalar(other)
        return Eisenstein(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Eisenstein(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-scalar(other))

    def __mul__(self, other):
        other = scalar(other)
        return Eisenstein(self.a * other.a - self.b * other.b,
                          self.a * other.b + self.b * other.a - self.b * other.b)

    __rmul__ = __mul__

    def conjugate(self):
        return Eisenstein(self.a - self.b, -self.b)

    def inverse(self):
        norm = self * self.conjugate()
        assert norm.b == 0 and norm.a != 0
        return F(1, norm.a) * self.conjugate()


def scalar(value):
    return value if isinstance(value, Eisenstein) else Eisenstein(F(value))


ZERO, ONE = scalar(0), scalar(1)
ROOT = [ONE, Eisenstein(F(0), F(1)), Eisenstein(F(-1), F(-1))]
SITES = list(product(range(3), repeat=2))


def matrix(rows, cols, entry):
    return [[scalar(entry(i, j)) for j in range(cols)] for i in range(rows)]


def rank(a):
    a = [row.copy() for row in a]
    n = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(n, len(a)) if a[i][j] != ZERO), None)
        if pivot is None:
            continue
        a[n], a[pivot] = a[pivot], a[n]
        pivot_inv = a[n][j].inverse()
        for i in range(n+1, len(a)):
            if a[i][j] != ZERO:
                c = a[i][j] * pivot_inv
                a[i] = [x - c*y for x, y in zip(a[i], a[n])]
        n += 1
    return n


def barycenter(matrices):
    n, d = len(matrices), len(matrices[0])
    return matrix(d, d, lambda i, j: F(1, n)*sum(m[i][j] for m in matrices))


def marginal(j):
    return matrix(3, 3, lambda a, b: sum(j[3*a+k][3*b+k] for k in range(3)))


ID3 = matrix(3, 3, lambda i, j: int(i == j))


def lift_block(b):
    def entry(x, y):
        i, j = SITES[x]
        k, l = SITES[y]
        return b[(j-i) % 3][(l-k) % 3] if (i+j-k-l) % 3 == 0 else ZERO
    return matrix(9, 9, entry)


def symmetric_example():
    normal = [1, 2, 2]
    orthogonal = [[int(i == j) - F(2*normal[i]*normal[j], 9) for j in range(3)] for i in range(3)]
    columns = [[ROOT[i] * orthogonal[i][j] for j in range(3)] for i in range(3)]
    def entry(i, j):
        return F(1, 14)*sum((k+1)**2 * columns[i][k]*columns[j][k].conjugate() for k in range(3))
    block = matrix(3, 3, entry)
    qu = lift_block(block)
    assert any(z.b for row in block for z in row)
    assert rank(qu) == 9 and marginal(qu) == ID3
    parts = []
    for t in range(3):
        b = [sum((k+1)*ROOT[(t*k) % 3]*columns[i][k] for k in range(3)) for i in range(3)]
        pure = matrix(3, 3, lambda i, j: F(1, 14)*b[i]*b[j].conjugate())
        lifted = lift_block(pure)
        assert rank(lifted) == 3 and marginal(lifted) == ID3
        parts.append(lifted)
    assert barycenter(parts) == qu
    print("Three rank-three channels: full complex example, all Choi entries and marginals agree.")


def five_channel_example():
    # Vectorized Weyl unitaries have squared norm three. Their positive
    # outer products are the Choi matrices of unitary channels.
    bells = []
    for a, b in SITES:
        v = [ROOT[(b*i) % 3] if (i+a-j) % 3 == 0 else ZERO for i, j in SITES]
        bells.append(matrix(9, 9, lambda i, j: v[i]*v[j].conjugate()))
    assert all(rank(z) == 1 and marginal(z) == ID3 for z in bells)
    weights = [{0: 5, 1: 2, 2: 2}, {3: 5, 1: 3, 4: 1}, {4: 4, 5: 5},
               {6: 5, 2: 3, 7: 1}, {7: 4, 8: 5}]
    parts = [
        matrix(9, 9, lambda i, j: sum(F(k, 9)*bells[t][i][j] for t, k in row.items()))
        for row in weights
    ]
    assert all(sum(row.values()) == 9 and min(row.values()) > 0 for row in weights)
    assert all(rank(z) <= 3 and marginal(z) == ID3 for z in parts)
    j = matrix(9, 9, lambda i, k: F(int(i == k), 3))
    assert rank(j) == 9 and barycenter(parts) == j
    r = matrix(9, 9, lambda i, k: F(1, 4)*(5*j[i][k]-parts[0][i][k]))
    assert rank(r) == 8 and marginal(r) == ID3 and barycenter(parts[1:]) == r
    print("Five rank-at-most-three channels: exact full-rank barycenter and rank-eight residual.")


if __name__ == "__main__":
    five_channel_example()
    symmetric_example()
