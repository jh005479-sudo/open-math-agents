"""Gaussian-integer checks for a full-rank qutrit example."""

from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Gaussian:
    real: int = 0
    imag: int = 0

    def __add__(self, other):
        return Gaussian(self.real + other.real, self.imag + other.imag)

    def __sub__(self, other):
        return Gaussian(self.real - other.real, self.imag - other.imag)

    def __mul__(self, other):
        return Gaussian(self.real * other.real - self.imag * other.imag,
                        self.real * other.imag + self.imag * other.real)

    def conj(self):
        return Gaussian(self.real, -self.imag)


ZERO = Gaussian()
ONE = Gaussian(1)
I = Gaussian(0, 1)


def matrix(m, n, entry):
    return [[entry(i, j) for j in range(n)] for i in range(m)]


def multiply(A, B):
    return matrix(len(A), len(B[0]), lambda i, j:
                  sum((A[i][k] * B[k][j] for k in range(len(B))), ZERO))


def adjoint(A):
    return matrix(len(A[0]), len(A), lambda i, j: A[j][i].conj())


def det2(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def adjugate3(A):
    def entry(i, j):
        minor = [[A[r][c] for c in range(3) if c != i] for r in range(3) if r != j]
        return Gaussian((-1)**(i+j)) * det2(minor)
    return matrix(3, 3, entry)


def tr_input(A):
    return matrix(3, 3, lambda a, b: sum((A[3*i+a][3*i+b] for i in range(3)), ZERO))


def tr_output(A):
    return matrix(3, 3, lambda i, j: sum((A[3*i+a][3*j+a] for a in range(3)), ZERO))


def real_rank(rows):
    B = [[Fraction(x) for x in row] for row in rows]
    row = 0
    for col in range(len(B[0])):
        pivot = next((i for i in range(row, len(B)) if B[i][col]), None)
        if pivot is None:
            continue
        B[row], B[pivot] = B[pivot], B[row]
        divisor = B[row][col]
        B[row] = [x/divisor for x in B[row]]
        for i in range(row+1, len(B)):
            factor = B[i][col]
            B[i] = [x-factor*y for x,y in zip(B[i], B[row])]
        row += 1
    return row


def main():
    U = [[ONE, I, ZERO], [ZERO, ONE, ONE], [ZERO, ZERO, ONE]]
    R2 = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
    R3 = [[1, 0, 1], [1, 1, 0], [0, 1, 1]]
    blocks = [U] + [multiply(adjoint(adjugate3(U)), matrix(3, 3, lambda i, j: Gaussian(R[i][j])))
                    for R in (R2,R3)]
    identity3 = matrix(3, 3, lambda i, j: Gaussian(int(i == j)))
    assert multiply(U, adjugate3(U)) == identity3
    for block, real in zip(blocks[1:], (R2,R3)):
        assert multiply(adjoint(U), block) == matrix(3, 3, lambda i,j: Gaussian(real[i][j]))
        assert multiply(block, adjugate3(block)) == matrix(3, 3, lambda i,j: Gaussian(2 * (i == j)))
    L = matrix(9, 9, lambda i,j: blocks[i//3][i%3][j%3] if i//3 == j//3 else ZERO)
    basis = []
    for i in range(9):
        for j in range(i,9):
            H = matrix(9, 9, lambda a,b: Gaussian(int((a,b) in {(i,j),(j,i)})))
            Y = tr_output(multiply(multiply(L,H),adjoint(L)))
            assert Y == adjoint(Y)
            basis.append([Y[a][a].real for a in range(3)] +
                         [z for a in range(3) for b in range(a+1,3)
                          for z in (Y[a][b].real, Y[a][b].imag)])
    assert real_rank(basis) == 7

    r = [0,-1,1,2,-2,-1,-1,0,-2]
    G = matrix(9, 9, lambda i,j: Gaussian(int(i == j) + 8*r[i]*r[j]))
    J = multiply(multiply(L,G),adjoint(L))
    M = tr_output(J)
    adj = adjugate3(M)
    determinant = multiply(M,adj)
    assert determinant == matrix(3, 3, lambda i,j: Gaussian(216020 * (i == j)))

    pt = matrix(9, 9, lambda i,j: J[3*(i//3) + j%3][3*(j//3) + i%3])
    minor = det2([[pt[a][b] for b in (3,8)] for a in (3,8)])
    assert minor == Gaussian(-9048)

    lift = matrix(9, 9, lambda i,j: adj[i//3][j//3] if i%3 == j%3 else ZERO)
    A = multiply(J,lift)
    A2 = multiply(A,A)
    C1, C2, C3 = map(tr_input,(A,A2,multiply(A2,A)))
    assert all(B == adjoint(B) for B in (C1,C2,C3))
    assert C1 != determinant
    word = multiply(multiply(C1,C2),C3)
    imag = sum(word[i][i].imag for i in range(3))
    invariant = Fraction(imag, 216020**6)
    assert invariant == Fraction(-3154331247438152, 8506205717427000625)
    print('Real marginal dimension 7; det M = 216020; partial transpose minor = -9048')
    print('Nonunital example; imaginary LU invariant:', invariant)


if __name__ == '__main__':
    main()
