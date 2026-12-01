"""Exact Pfaffian, compression and dual checks with the Python 3.10+ standard library."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod

MASK = 0xCDE7FEBA85A8A43EF580392B675E5E47


def parity(x):
    return x.bit_count() % 2


def walsh(values):
    result = list(values)
    half = 1
    while half < len(result):
        for start in range(0, len(result), 2*half):
            for i in range(start, start+half):
                x, y = result[i], result[i+half]
                result[i], result[i+half] = x+y, x-y
        half *= 2
    return result


def strictly_positive(matrix):
    """Fraction-free Schur complements. The successive pivots are the leading minors."""
    a = [row.copy() for row in matrix]
    previous = 1
    for h in range(len(a)):
        pivot = a[h][h]
        if pivot <= 0:
            return False
        for i in range(h+1, len(a)):
            for j in range(h+1, len(a)):
                numerator = pivot*a[i][j] - a[i][h]*a[h][j]
                val, remainder = divmod(numerator, previous)
                assert remainder == 0
                a[i][j] = val
        previous = pivot
    return True


def check_support():
    d, k = 128, 7
    signs = [1-2*((MASK >> x) & 1) for x in range(d)]
    for low in range(8):
        assert any(prod(signs[low + 8*sum(bit*(1 << i) for i, bit in zip(axes, corner))]
                        for corner in product((0, 1), repeat=3)) == -1
                   for axes in combinations(range(4), 3))
    count = 0
    for a in range(1, d):
        derivative = walsh([s*signs[x^a] for x, s in enumerate(signs)])
        assert max(map(abs, derivative)) < d  # No derivative is an affine character.
        for b in range(d):
            if not parity(a&b):
                continue
            block = [[derivative[b^i^j]*(-1)**parity(a&j) for j in range(k)] for i in range(k)]
            assert all(block[i][j] == -block[j][i] for i in range(k) for j in range(k))
            remainder = [[3*d*d*(i == j)-5*sum(row[i]*row[j] for row in block)
                          for j in range(k)] for i in range(k)]
            assert strictly_positive(remainder)
            count += 1
    assert count == 8128
    print("All 8,128 skew-Pauli compressions satisfy eta < 3/5; all eight phase slices fail the quadratic test.")


FOUR_PERMS = [(p, (-1)**sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4)))
              for p in permutations(range(4))]


def check_overlaps():
    for d in (8, 16):
        frame = [[(1-2*((MASK >> x) & 1))*(-1)**parity(x&j) for j in range(7)] for x in range(d)]
        # A rational ambient rotation across two rows. Keep the common scale.
        first, last = frame[0], frame[-1]
        frame = [[5*y for y in row] for row in frame]
        frame[0] = [3*x+4*y for x, y in zip(first, last)]
        frame[-1] = [-4*x+3*y for x, y in zip(first, last)]
        assert all(sum(row[i]*row[j] for row in frame) == 25*d*(i == j)
                   for i in range(7) for j in range(7))
        fours = list(combinations(range(7), 4))
        plane_sums = {}
        for rows in combinations(range(d), 4):
            a, b, c, e = rows
            if a^b^c^e:
                continue
            direction = tuple(sorted((a^b, a^c, a^e)))
            values = plane_sums.setdefault(direction, [0]*len(fours))
            for i, cols in enumerate(fours):
                values[i] += sum(sign*prod(frame[row][cols[p[h]]] for h, row in enumerate(rows))
                                 for p, sign in FOUR_PERMS)
        pfaffian_squares = [0]*len(fours)
        for a in range(1, d):
            for b in range(d):
                if not parity(a&b):
                    continue
                omega = {(i,j): sum((-1)**parity(b&x)*frame[x][i]*frame[x^a][j] for x in range(d))
                         for i, j in combinations(range(7), 2)}
                for p, (i,j,k,l) in enumerate(fours):
                    pf = omega[i,j]*omega[k,l] - omega[i,k]*omega[j,l] + omega[i,l]*omega[j,k]
                    pfaffian_squares[p] += pf*pf
        assert all(3*d*sum(v[i]**2 for v in plane_sums.values()) == 2*pfaffian_squares[i]
                   for i in range(len(fours)))
    print("Every four-index Pfaffian overlap matches the affine-plane formula on both rationally rotated frames.")


def check_coefficients():
    seven = set(range(7))
    triples = list(combinations(range(7), 3))
    fours = [tuple(sorted(seven-set(t))) for t in triples]
    fano = [i for i,(a,b,c) in enumerate(triples) if a^b^c == 7]
    pairs = list(combinations(range(7), 2))
    rows = {i:[int(set(p) <= set(t)) for t in triples] for i,p in enumerate(pairs)}
    rows[238] = [int(set((0,1)).isdisjoint(t)) for t in triples]
    rows[239] = [int(set((0,2)).isdisjoint(t)) for t in triples]
    certs = {
        "1277": {238:2},
        "1367": {17:1,19:1,20:1,238:1,239:1},
        "1377": {238:2,239:2},
        "2277": {238:4},
        "2377": {15:2,16:2,17:2,18:2,19:2,20:2,238:2},
    }
    old_errors = [F(1),F(1,2),F(1),F(2),F(1)]
    final_coefficients = []
    for (key, cert), old_error in zip(certs.items(), old_errors):
        cuts = tuple(map(int, key))
        weights = [sum(all(v < cut for v,cut in zip(order,cuts)) for order in permutations(f))
                   for f in fours]
        assert all(sum(n*rows[j][i] for j,n in cert.items()) >= w for i,w in enumerate(weights))
        target = sum(weights[i] for i in fano)
        assert sum(n*(2 if j >= 238 else 1) for j,n in cert.items()) == target
        new_error = sum(n*(F(7,3) if j >= 238 else 1) for j,n in cert.items())-target
        final_coefficients.append(min(new_error,old_error)/prod(factorial(cuts.count(c)) for c in set(cuts)))
    assert final_coefficients == [F(1,3),F(1,2),F(1,2),F(1,3),F(1,3)]
    for d, z, upper in ((32,F(19,20),F(775,10**8)), (64,F(63,64),F(115,10**30)),
                        (128,F(127,128),F(725,10**81)), (256,F(255,256),F(276,10**185))):
        v = 6*z/7
        tail = sum(comb(d-2,j)*v**j*(1-v)**(d-2-j) for j in range(6))
        assert F(d*(d-1),2)*tail/((1-z)**5*(1+5*z)) < upper
    assert F(56,49)/64 == F(1,56)
    print("All five revised LP coefficients and the Haar exceptional-probability bounds pass in exact arithmetic.")


if __name__ == "__main__":
    check_support()
    check_overlaps()
    check_coefficients()
