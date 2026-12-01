"""Exact three-qubit examples and the intersection-weight check, Python 3.8+."""
from collections import Counter
from itertools import combinations


def parity(x):
    return bin(x).count("1") & 1


def form(x, y):
    return parity(((x & (y >> 3)) ^ ((x >> 3) & y)) & 7)


def sign(x):
    return (-1) ** parity(x & (x >> 3) & 7)


def transform(s):
    return [sum(sign(x ^ y) for x in s) for y in range(64)]


def example():
    s = [3, 5, 11, 14, 18, 21, 25, 29, 33, 34, 48, 50, 57, 59, 60, 63]
    q = transform(s)
    assert Counter(q) == {0: 48, 8: 16}
    t = [i for i, x in enumerate(q) if x == 8]
    for support in (s, t):
        assert all({form(x, v) for x in support} == {0, 1} for v in range(1, 64))
        abs_fourier = [abs(sum((-1) ** form(x, v) for x in support)) for v in range(64)]
        assert Counter(abs_fourier) == {0: 27, 4: 32, 8: 4, 16: 1}
        assert sum(abs_fourier) == 176 > 8 * len(support)
    print("Both rank-16 Bell laws have full affine span and realignment sum 176/16 > 8.")


def lagrangians():
    spaces = {(0,)}
    for _ in range(3):
        larger = set()
        for L in spaces:
            for x in range(1, 64):
                if x not in L and all(not form(x, y) for y in L):
                    larger.add(tuple(sorted((*L, *(x ^ y for y in L)))))
        spaces = larger
    assert len(spaces) == 135
    return [frozenset(L) for L in spaces]


def two_spaces():
    ls = lagrangians()
    pt = {L: transform(L) for L in ls}
    assert all(Counter(data) == {0: 56, 8: 8} for data in pt.values())
    tested = 0
    for L, K in combinations(ls, 2):
        if len(L & K) != 1:
            continue
        for V, W in ((L, K), (K, L)):
            # Every two nonzero weights in W can be compared in a common
            # four-point logical branch of a measurement direction in V.
            for x, y in combinations(W - {0}, 2):
                assert any(form(x, v) and form(y, v) for v in V)
        # A residual c*delta_0 in the probability law gives opposite signs
        # on zero eigenvalues of the transposes of BOTH baseline dephasings.
        assert {sign(x) for x in range(64) if not pt[L][x] and not pt[K][x]} == {-1, 1}
        tested += 1
    assert tested == 4320
    print("All 4,320 transverse Lagrangian pairs passed the weight and sign checks.")


if __name__ == "__main__":
    example()
    two_spaces()
