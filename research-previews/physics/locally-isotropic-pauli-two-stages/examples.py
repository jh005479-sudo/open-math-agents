"""Exact matrix and finite Pauli controls, using only Python 3.10+."""
from fractions import Fraction
from itertools import product


def sign(bits):
    return -1 if bits.bit_count() % 2 else 1


def bit(x, k):
    return (x >> k) & 1


def matrix_example():
    # Tensor factors are reordered as Alice (3 qubits), Bob (3 qubits).
    # Construct 240 J in the computational basis using 2P and 2(I-P).
    size = 64
    matrix = [[0] * size for _ in range(size)]
    for i, j in product(range(size), repeat=2):
        a, b = divmod(i, 8)
        c, d = divmod(j, 8)
        pp, qq = 1, 1
        for k in range(3):
            u, v, w, x = bit(a,k), bit(b,k), bit(c,k), bit(d,k)
            p = int(u == v and w == x)
            pp *= p
            qq *= 2 * int(u == w and v == x) - p
        matrix[i][j] = 3 * pp + qq
    assert sum(matrix[i][i] for i in range(size)) == 240
    for i, j in product(range(size), repeat=2):
        a, b = divmod(i, 8)
        c, d = divmod(j, 8)
        swap, complement = 1, 1
        for k in range(3):
            u, v, w, x = bit(a,k), bit(b,k), bit(c,k), bit(d,k)
            value = int(u == x and v == w)
            swap *= value
            complement *= 2 * int(u == w and v == x) - value
        assert matrix[8*a+d][8*c+b] == 3 * swap + complement
    pt = [3*(-1)**k + 3**k for k in range(4)]
    assert pt == [4, 0, 12, 24]
    # W* tensor W has real entries even when the Hermitian Pauli W has an i phase.
    total = 0
    for x, z in product(range(8), repeat=2):
        val = sum(sign((a ^ b) & z) * matrix[8*a+b][8*(a^x)+(b^x)]
                  for a, b in product(range(8), repeat=2))
        assert val == [240, -48, 48, 16][(x | z).bit_count()]
        total += abs(val)
    assert Fraction(total, 240) == 10 > 8
    print("8-by-8 grouped state: all 4096 transpose entries and 64 Pauli correlations passed.")


def support(v, n):
    return (v | (v >> n)) & ((1 << n)-1)


def symplectic(x, y, n):
    return sign(((x >> n) & y) ^ ((y >> n) & x))


def four_sites():
    n, size = 4, 16
    p = [9,0,0,0,0,3,0,0,0,0,3,0,0,0,0,1]
    q = [3,3,3,0,3,0,0,0,3,0,0,0,0,0,0,1]
    labels = range(size**2)
    p, q = [[v[support(x,n)] for x in labels] for v in (p,q)]
    # Full Bell-label partial transpose, eigenvalues up to a positive scale.
    for v in (p,q):
        assert all(sum(v[x] * sign((x^y) & ((x^y) >> n))
                       for x in labels) >= 0 for y in labels)
    r = [sum(p[x] * q[t^x] for x in labels) for t in labels]
    lam = [Fraction(sum(symplectic(a,x,n)*r[x] for x in labels),sum(r)) for a in labels]
    assert all(lam[a] == lam[support(a,n)] for a in labels)
    costs = [sum(sign(s & support(a,n))*lam[a] for a in labels) for s in range(size)]
    assert costs[3] == Fraction(-4,5)
    assert sum(costs) == size
    print("16-by-16 grouped example: both 256-entry PPT transforms and full convolution passed.")
    print("Eight-party endpoint weight for support-sign mask 3 =", costs[3]/size)


if __name__ == "__main__":
    matrix_example()
    four_sites()
