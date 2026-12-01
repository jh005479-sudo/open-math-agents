"""Exact finite controls for Spectrum.md. Python 3.10+, standard library only."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod
from collections import Counter

WEDGES = list(combinations(range(7), 2))
PAIRS = [(0, 1), (2, 3), (4, 5)]


def coefficient(i, j, s):
    left, right = WEDGES[i], WEDGES[j]
    labels = left + right
    if len(set(labels)) != 4:
        return 0
    contains = [h for h, pair in enumerate(PAIRS) if set(pair).issubset(labels)]
    if len(contains) != 2:
        return 0
    inversions = sum(x > y for p, x in enumerate(labels) for y in labels[p+1:])
    a, b = contains
    return (-1)**inversions * s[a] * s[b]


def check_operator(s):
    lam = [x*x for x in s]
    alpha = sum(lam)
    h = sum(x*y for x, y in combinations(lam, 2))
    gamma = (alpha-2*h)/3
    assert all(x+gamma >= 0 for x in lam)
    rows = [[coefficient(i, j, s) for j in range(21)] for i in range(21)]
    squared = [[sum(rows[i][k]*rows[j][k] for k in range(21) if rows[i][k] and rows[j][k])
                for j in range(21)] for i in range(21)]
    one_body = [x for z in lam for x in (z,z)] + [0]
    pair_ids = [WEDGES.index(p) for p in PAIRS]
    direct = [[F(0) for _ in range(21)] for _ in range(21)]
    for i, (a,b) in enumerate(WEDGES):
        direct[i][i] = one_body[a]+one_body[b]+gamma
    for i,j in product(range(3), repeat=2):
        direct[pair_ids[i]][pair_ids[j]] += s[i]*s[j]
    residual = [[direct[i][j]-squared[i][j] for j in range(21)] for i in range(21)]
    expected = [[F(0) for _ in range(21)] for _ in range(21)]
    for i,(a,b) in enumerate(WEDGES):
        if i in pair_ids:
            expected[i][i] = lam[a//2]+gamma
        else:
            expected[i][i] = one_body[a]+one_body[b]+gamma-one_body[a]*one_body[b]
            assert expected[i][i] >= 0
    for i,j in combinations(range(3),2):
        k = 3-i-j
        assert 1-lam[k] >= 0
        for a,b in product((i,j), repeat=2):
            expected[pair_ids[a]][pair_ids[b]] += (1-lam[k])*s[a]*s[b]
    assert residual == expected
    assert h == sum(coefficient(i,j,s)**2 for i,j in combinations(range(21),2))/F(3)
    return len(WEDGES)


def main():
    for lam in product((0,1), repeat=3):
        alpha = sum(lam)
        h = sum(x*y for x,y in combinations(lam,2))
        assert all(alpha+3*x-2*h >= 0 for x in lam)
    cases = list(combinations_with_replacement((F(0),F(1,5),F(1,2),F(2,3),F(1)), 3))
    assert all(check_operator(s) == 21 for s in cases)
    multipliers = {"1277":2, "1367":2, "1377":4, "2277":4, "2377":2}
    limits = {key: F(m,prod(factorial(x) for x in Counter(key).values()))
              for key,m in multipliers.items()}
    assert limits == {"1277":1,"1367":2,"1377":2,"2277":1,"2377":1}
    samples = list(product((F(0),F(1,4),F(1,2)), repeat=4))
    for a,b,c,e in samples:
        weights = {"1":a,"2":b,"3":c,"6":e,"7":F(1)}
        val = sum(m*prod(weights[x] for x in key) for key,m in limits.items())
        assert val == a*b+2*a*c+b*b+b*c+2*a*c*e <= F(3,2)
    assert val == F(3,2)
    print(f"All {len(cases)} exact full 21-dimensional operator blocks, eight cube vertices and {len(samples)} spectral controls passed.")


if __name__ == "__main__":
    main()
