"""Exact nine-site control of eigenbasis pinching and four interface cancellations."""
from fractions import Fraction as F
from collections import defaultdict


def operator(entries):
    out = defaultdict(F)
    for i, j, v in entries:
        out[i, j] += v
    return {ij: x for ij, x in out.items() if x}


def add(*terms):
    return operator((i, j, k * v) for k, A in terms for (i, j), v in A.items())


def multiply(A, B):
    rows = defaultdict(list)
    for (j, k), b in B.items():
        rows[j].append((k, b))
    return operator((i, k, a * b) for (i, j), a in A.items() for k, b in rows[j])


def comm(A, B):
    return add((1, multiply(A, B)), (-1, multiply(B, A)))


def inner(A, B, dim):
    return sum((x * B.get(ij, 0) for ij, x in A.items()), F()) / dim


def identity(n):
    return {(i, i): F(1) for i in range(1 << n)}


def local_spin(n, site):
    return {(i, i): F(1 - 2 * ((i >> site) & 1)) for i in range(1 << n)}


def exchange(n, j):
    entries = []
    for k in range(1 << n):
        diff = ((k >> j) ^ (k >> (j + 1))) & 1
        entries.append((k, k, F(1 - 2 * diff, 4)))
        if diff:
            entries.append((k ^ (3 << j), k, F(1, 2)))
    return operator(entries)


def hamiltonian(fields):
    n = len(fields)
    return add(*[(h / 2, local_spin(n, i)) for i, h in enumerate(fields)],
               *[(1, exchange(n, j)) for j in range(n - 1)])


def shift_local(A, n, start, width):
    entries = []
    for high in range(1 << (n - start - width)):
        for low in range(1 << start):
            exterior = (high << (width + start)) + low
            entries.extend((exterior + (i << start), exterior + (j << start), a)
                           for (i, j), a in A.items())
    return operator(entries)


def solve(rows, rhs):
    mat = [row[:] + [b] for row, b in zip(rows, rhs)]
    n = len(mat)
    for i in range(n):
        pivot = next(j for j in range(i, n) if mat[j][i])
        mat[i], mat[pivot] = mat[pivot], mat[i]
        diag = mat[i][i]
        mat[i] = [v / diag for v in mat[i]]
        for j in range(n):
            if j != i and mat[j][i]:
                t = mat[j][i]
                mat[j] = [a - t * b for a, b in zip(mat[j], mat[i])]
    return [row[-1] for row in mat]


def block(fields, W):
    n = len(fields)
    dim = 1 << n
    spins = [local_spin(n, j) for j in range(n)]
    M = add(*[(1, z) for z in spins])
    H = hamiltonian(fields)
    shifted = add((1 / W, H), (F(1, 2), M))
    powers = [identity(n)]
    for _ in range(1, dim):
        powers.append(multiply(powers[-1], shifted))
    gram = [[inner(A, B, dim) for B in powers] for A in powers]

    # A Hermitian matrix with dim independent powers has simple spectrum.
    # Its pinching is the Hilbert--Schmidt projection onto those powers.
    def pinched(A):
        coefficients = solve(gram, [inner(A, B, dim) for B in powers])
        return add(*zip(coefficients, powers))

    assert pinched(M) == M
    E = [pinched(z) for z in spins]
    assert add(*[(1, z) for z in E]) == M
    for z, ez in zip(spins, E):
        assert not comm(ez, H) and not comm(ez, M) and pinched(ez) == ez
        assert inner(ez, ez, dim) == inner(ez, z, dim)
        assert inner(ez, ez, dim) < 1
    return E


def check():
    n = 9
    W = F(13)
    fields = [F(7, 9), F(-9, 5), F(8, 3), F(31, 10), F(-1, 3),
              F(5, 4), F(-17, 9), F(13, 7), F(3, 11)]
    L = [shift_local(Z, n, 1, 3) for Z in block(fields[1:4], W)]
    R = [shift_local(Z, n, 5, 3) for Z in block(fields[5:8], W)]
    center = local_spin(n, 4)
    left_selected, left_far = L[2], add((1, L[0]), (1, L[1]))
    right_selected, right_far = add((1, R[0]), (1, R[1])), R[2]
    Q = add((1, left_selected), (1, center), (1, right_selected))
    total = comm(hamiltonian(fields), Q)
    interfaces = [(1, comm(exchange(n, 0), left_selected)),
                  (-1, comm(exchange(n, 3), left_far)),
                  (-1, comm(exchange(n, 4), right_far)),
                  (1, comm(exchange(n, 7), right_selected))]
    assert all(A for _, A in interfaces)
    assert total == add(*interfaces) and total
    assert inner(center, Q, 1 << n) == 1
    norm2 = inner(Q, Q, 1 << n)
    assert 1 < norm2 < 4
    print("PASS two exact three-site spectral pinch maps; six individual "
          "spins; nine-site four-interface identity, exact overlap one")
    print("nonzero commutator entries:", len(total))
    print("squared normalized Hilbert--Schmidt norm:", norm2)


def site_count_control():
    from random import Random
    rng = Random(157700)
    d, k = 13, 9
    q = [F(1)] * k + [F(1, 3), F(-2, 5), F(3, 7), F(-8, 11)]
    qnorm = sum(v * v for v in q)
    cases = bad_sites = 0
    for number in range(80):
        # Orthogonal product of exact 3-4-5 rotations in random coordinate planes.
        basis = [[F(i == j) for j in range(d)] for i in range(d)]
        for _ in range(12 + number % 7):
            i, j = rng.sample(range(d), 2)
            a, b = basis[i], basis[j]
            basis[i] = [(3 * x + 4 * y) / 5 for x, y in zip(a, b)]
            basis[j] = [(-4 * x + 3 * y) / 5 for x, y in zip(a, b)]
        for rank in [1, 3, 6, 9, 12]:
            # The selected rows are an orthonormal basis of the range of P.
            rows = basis[:rank]
            coefficients = [sum(a * b for a, b in zip(row, q)) for row in rows]
            projected = [sum(row[j] * coef for row, coef in zip(rows, coefficients))
                         for j in range(d)]
            residual = [a - b for a, b in zip(q, projected)]
            bad = [j for j in range(k) if 4*qnorm*sum(row[j]**2 for row in rows) < 1]
            assert all(abs(residual[j]) > F(1, 2) for j in bad)
            assert len(bad) <= 4 * sum(x*x for x in residual[:k])
            assert qnorm - sum(c*c for c in coefficients) == sum(x*x for x in residual)
            cases += 1
            bad_sites += len(bad)
    assert 0 < bad_sites < cases * k
    print("PASS", cases, "exact spectral projection controls;", bad_sites,
          "bad-site instances")


if __name__ == '__main__':
    check()
    site_count_control()
