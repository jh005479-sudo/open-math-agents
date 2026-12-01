"""Exact checks for two stages of binary Pauli noise. Python 3.10+, standard library."""
from itertools import combinations


def quadratic(a, n):
    return ((a & (a >> n)) & ((1 << n) - 1)).bit_count() % 2


def symplectic(a, b, n):
    return (((a & (b >> n)) ^ (b & (a >> n))) & ((1 << n) - 1)).bit_count() % 2


def sign(bit):
    return 1 - 2 * bit


def weight_array(n, labels):
    result = [0] * (1 << (2 * n))
    for label in labels:
        result[label] += 1
    return result


def translated(weights, i):
    return [weights[j ^ i] for j in range(len(weights))]


def partial_numerator(weights, n):
    signs = [sign(quadratic(a, n)) for a in range(len(weights))]
    return [sum(w * signs[i ^ j] for i, w in enumerate(weights))
            for j in range(len(weights))]


def graph_check(n, u):
    d = 1 << n
    assert quadratic(u, n) == 1
    vertices = [a for a in range(1, d*d) if quadratic(a, n) == symplectic(u, a, n)]
    assert len(vertices) == (d - 2) * (d + 1) // 2
    rows = [sum(1 << b for b, t in enumerate(vertices) if symplectic(a, t, n))
            for a in vertices]
    assert all(row.bit_count() == d*d // 4 for row in rows)
    for i, j in combinations(range(len(vertices)), 2):
        adjacent = (rows[i] >> j) & 1
        assert (rows[i] & rows[j]).bit_count() == d*d // 8 + adjacent * d // 4
    return len(vertices)


def projected(weights, n):
    d = 1 << n
    total = sum(weights)
    trans = partial_numerator(weights, n)
    assert min(trans) >= 0 and sum(trans) == d * total
    fourier = [sum(w * sign(symplectic(a, x, n)) for x, w in enumerate(weights))
               for a in range(d*d)]
    laws = {}
    for u in range(d*d):
        if not quadratic(u, n):
            continue
        h = [d*w + trans[x ^ u] for x, w in enumerate(weights)]
        norm = sum(f*f for a, f in enumerate(fourier) if quadratic(a, n) == symplectic(u, a, n))
        assert 2 * norm <= d * total*total
        assert d*d * sum(v*v for v in h) == 4*d*d*norm
        mass = [v for v in h if v]
        uniform = len(mass) == 2*d and len(set(mass)) == 1
        assert uniform == (2 * norm == d * total*total)
        # h is stored over 2*d*total and A_p=norm/total^2.
        variance_num = sum(v * (d*v*total - 2*norm)**2 for v in h)
        assert variance_num <= 4*d*total * (norm-total*total) * (d*total*total-2*norm)
        laws[u] = (h, uniform, norm)
    return laws


def check_pair(p, q, n):
    d = 1 << n
    a, b = sum(p), sum(q)
    hp, hq = projected(p, n), projected(q, n)
    r = [sum(w * q[i ^ x] for x, w in enumerate(p)) for i in range(d*d)]
    s = partial_numerator(r, n)
    assert sum(r) == a*b and sum(s) == d*a*b
    attained = 0
    for u in hp:
        h1, flat1, norm1 = hp[u]
        h2, flat2, norm2 = hq[u]
        for i in range(d*d):
            gap = a*b - d*r[i] - s[i ^ u]
            assert gap >= 0
            discrepancy = sum((a*h2[x] - b*h1[x ^ i])**2 for x in range(d*d))
            assert 4*d*gap*a*b == (2*a*a*(d*b*b-2*norm2) + 2*b*b*(d*a*a-2*norm1)
                                    + discrepancy)
            predicted = flat1 and flat2 and all(a*h2[x] == b*h1[x ^ i] for x in range(d*d))
            assert (gap == 0) == predicted
            attained += gap == 0
    return r, s, attained


def transpose(m):
    return list(map(list, zip(*m)))


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in transpose(b)] for row in a]


def integer_psd(matrix):
    """Symmetric fraction-free Schur elimination; a zero PSD pivot requires a zero row."""
    assert matrix == transpose(matrix)
    m = [row.copy() for row in matrix]
    prev = 1
    for k in range(len(m)):
        pivot = m[k][k]
        assert pivot >= 0
        if not pivot:
            assert all(m[k][j] == 0 for j in range(k + 1, len(m)))
            continue
        for i in range(k + 1, len(m)):
            for j in range(i, len(m)):
                value, remainder = divmod(pivot*m[i][j] - m[i][k]*m[k][j], prev)
                assert remainder == 0
                m[i][j] = m[j][i] = value
        prev = pivot


def realified(re, im):
    return [rr + [-x for x in ii] for rr, ii in zip(re, im)] + [
        ii + rr for rr, ii in zip(re, im)]


def skew_matrix_test(p, q):
    # R is five times a real orthogonal Givens rotation. The two J's are
    # disjoint skew planes. U=R(J1+i J2)R^t/25 is genuinely complex.
    rot = [[5, 0, 0, 0], [0, 3, -4, 0], [0, 4, 3, 0], [0, 0, 0, 5]]
    parts = []
    for start in (0, 2):
        skew = [[0]*4 for _ in range(4)]
        skew[start][start + 1] = 1
        skew[start + 1][start] = -1
        parts.append(matmul(matmul(rot, skew), transpose(rot)))

    # Construct its action in physical Bell vectors, independently of the
    # Pauli expansion proof. All entries below have common denominator 100.
    def bell_matrix(mat):
        return [[sum(sign(((i >> 2) & t).bit_count() % 2)
                     * sign(((j >> 2) & t).bit_count() % 2)
                     * mat[t ^ (i & 3)][t ^ (j & 3)] for t in range(4))
                 for j in range(16)] for i in range(16)]
    re, im = map(bell_matrix, parts)
    zero = [[0]*16 for _ in range(16)]
    full = realified(re, im)
    split = [realified(re, zero), realified(zero, im)]
    assert all(m[i][j] == -m[j][i] for m in (re, im)
               for i in range(16) for j in range(16))
    assert len({i ^ j for i in range(16) for j in range(16) if re[i][j] or im[i][j]}) >= 3
    assert all(quadratic(i ^ j, 2) for i in range(16) for j in range(16) if re[i][j] or im[i][j])

    r, s, _ = check_pair(p, q, 2)
    # Directly form the normalized Choi matrix numerator and the partial
    # transpose in computational basis. The Bell vectors have norm 2.
    d, total = 4, sum(p)*sum(q)
    vecs = [[(sign(((k >> 2) & a).bit_count() % 2) if b == a ^ (k & 3) else 0)
             for a in range(4) for b in range(4)] for k in range(16)]
    choi = [[sum(r[k]*v[i]*v[j] for k, v in enumerate(vecs)) for j in range(16)] for i in range(16)]
    pt = [[choi[(i & 12) | (j & 3)][(j & 12) | (i & 3)] for j in range(16)] for i in range(16)]
    pt_bell = matmul(matmul(vecs, pt), transpose(vecs))
    assert all(pt_bell[i][j] == (d*s[i] if i == j else 0) for i in range(16) for j in range(16))
    cs = [total - d*w for w in r] * 2
    bs = s * 2
    offdiag = []
    for ws in ([full], split):
        gram = [matmul(w, transpose(w)) for w in ws]
        assert all(sum(g[i][j] for g in gram) == (100**2 if i == j else 0)
                   for i in range(32) for j in range(32))
        # All matrices have common denominator 100^2 * 4 * total.
        outputs = [matmul([[x * bs[k] for k, x in enumerate(row)] for row in w], transpose(w))
                   for w in ws]
        value = [[(100**2*cs[i] if i == j else 0) - sum(o[i][j] for o in outputs)
                  for j in range(32)] for i in range(32)]
        integer_psd(value)
        offdiag.append(sum(cs[i] != cs[j] and value[i][j] != 0
                           for i in range(32) for j in range(32)))
    assert all(offdiag)
    print("Noncommuting complex skew-unitary and two-Kraus matrices passed exact PSD checks:", offdiag)


def main():
    graphs = []
    for n in range(2, 6):
        d = 1 << n
        odd = [a for a in range(d*d) if quadratic(a, n)]
        tested = odd if n <= 3 else odd[:1]
        for u in tested:
            vertices = graph_check(n, u)
        graphs.append((len(tested), vertices))
    print("Graph (number of orientations, vertices) by qubit count 2–5:", graphs)
    # Little-endian labels for Mueller-Hermes's two-qubit cross.
    cross = [(0, 0), (1, 1), (2, 2), (3, 0), (3, 1), (3, 2)]
    pack = lambda a, b: (a & 1) | (b & 1) << 1 | (a >> 1) << 2 | (b >> 1) << 3
    p = weight_array(2, [pack(a, b) for a, b in cross])
    pt = partial_numerator(p, 2)
    assert sorted(set(pt)) == [0, 4]
    assert max(4*p[i]+pt[j] for i in range(16) for j in range(16) if quadratic(i ^ j, 2)) == 8
    # Apply a Clifford transvection to give the second stage a different support.
    q = weight_array(2, [(i ^ 6 if symplectic(i, 6, 2) else i) ^ 2 for i, w in enumerate(p) if w])
    skew_matrix_test(p, q)
    rank16 = [3, 5, 11, 14, 18, 21, 25, 29, 33, 34, 48, 50, 57, 59, 60, 63]
    p3 = weight_array(3, rank16)
    rotated = weight_array(3, [i ^ 19 if symplectic(i, 19, 3) else i for i in rank16])
    dephase = weight_array(3, [z << 3 for z in range(8)])
    mixture = [3*x + y for x, y in zip(rotated, dephase)]
    cases = [(p3, rotated), (p3, mixture), (dephase, translated(dephase, 11))]
    counts = [check_pair(f, g, 3)[-1] for f, g in cases]
    assert counts[2] > 0
    print("Single-stage cross maximum 1/3; exact two-stage pair and equality checks:", counts)


if __name__ == "__main__":
    main()
