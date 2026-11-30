#!/usr/bin/env python3
"""Exact algebra and finite-matrix cross-checks for the width-six BB family."""

from fractions import Fraction
from itertools import product
from math import comb


def multiply(left, right):
    result = set()
    for i, j in left:
        for k, h in right:
            result.symmetric_difference_update({(i + k, (j + h) % 6)})
    return result


one = {(0, 0)}
x = {(1, 0)}
y = {(0, 1)}
a = {(3, 0), (0, 1), (0, 2)}
b = {(0, 3), (1, 0), (2, 0)}
f = {(0, 2), (0, 1), (0, 0)}
u0 = {(0, 2), (0, 0)}
v0 = multiply(u0, f)
px = {(2, 0), (1, 0), (0, 0)}
h = {(1, 1), (1, 0), (0, 1)}


def times(poly, pair):
    return tuple(multiply(poly, component) for component in pair)


def cycles():
    assert not multiply(v0, f)
    assert b == px ^ multiply(y ^ one, f)
    assert a ^ multiply(x ^ one, b) == multiply(f, h)
    assert multiply(h, x ^ y) == multiply(y ^ one, px) ^ multiply(x ^ one, f)
    first = (v0, multiply(x ^ one, v0))
    u = multiply(u0, x ^ y)
    second = (u, multiply(x ^ one, u) ^ multiply(y ^ one, v0))
    combined = tuple(l ^ r for l, r in zip(first, second))
    answer = [first, times(y, first), combined, times(y, combined),
              times(x, first), times(multiply(x, y), first)]
    for pair in answer:
        assert multiply(a, pair[0]) == multiply(b, pair[1])
    assert multiply(multiply(x ^ one, x ^ one), multiply(b, b)) == {(6, 0), (0, 0)}
    return answer


# F4 element c + d omega is held in the binary digits of an integer.
def f4_mul(left, right):
    value = (left if right & 1 else 0) ^ ((left << 1) if right & 2 else 0)
    return value ^ 7 if value & 4 else value


def dual_mul(left, right):
    c, d = left
    e, g = right
    return f4_mul(c, e), f4_mul(c, g) ^ f4_mul(d, e)


def dual_power(value, n):
    result = (1, 0)
    for _ in range(n):
        result = dual_mul(result, value)
    return result


def evaluate(poly, xval, yval):
    c = d = 0
    for i, j in poly:
        p, q = dual_mul(dual_power(xval, i), dual_power(yval, j))
        c ^= p
        d ^= q
    return c, d


points = (((2, 0), (2, 1)), ((2, 0), (3, 0)), ((2, 2), (3, 1)))


def labels(pair):
    u, v = pair
    u1 = evaluate(u, *points[0])[1]
    v1 = evaluate(v, *points[0])[1]
    phi1 = u1 ^ f4_mul(3, v1)
    phi2 = evaluate(u, *points[1])[0]
    phi3 = evaluate(u, *points[2])[1]
    return phi1, phi2, phi3


def rank(words):
    basis = {}
    for word in words:
        while word:
            pivot = word.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = word
                break
            word ^= basis[pivot]
    return len(basis)


def mask(pair, width):
    value = 0
    for block, poly in enumerate(pair):
        for i, j in poly:
            value ^= 1 << (block * 6 * width + (i % width) * 6 + j % 6)
    return value


def dual(pair):
    # x^2 times inversion and block swap puts support back in columns 0..2.
    return tuple({(2 - i, (-j) % 6) for i, j in poly} for poly in reversed(pair))


def finite_matrix_check(width, words):
    generators = []
    xchecks = []
    adjoints = tuple({(-k, -h) for k, h in poly} for poly in (a, b))
    for i in range(width):
        for j in range(6):
            shift = {(i, j)}
            generators.append(mask(times(shift, (b, a)), width))
            xchecks.append(mask(times(shift, adjoints), width))
    expected_k = 12 if width % 2 == 0 else 8
    zrank = rank(generators)
    xrank = rank(xchecks)
    assert 12 * width - zrank - xrank == expected_k
    words = words[:expected_k // 2]
    zwords = [mask(pair, width) for pair in words]
    xwords = [mask(dual(pair), width) for pair in words]
    assert all((v & w).bit_count() % 2 == 0 for v in zwords for w in xchecks)
    assert all((v & w).bit_count() % 2 == 0 for v in xwords for w in generators)
    assert all((v & w).bit_count() % 2 == 0 for v in xwords for w in zwords)
    assert rank(generators + zwords) == zrank + len(words)
    assert rank(xchecks + xwords) == xrank + len(words)
    print(f"l={width}, k={expected_k}, independent directions={len(zwords)+len(xwords)}")


def overlap(weight, p):
    s = 1 - p
    r = p / 3
    total = 0
    for i in range(weight + 1):
        for j in range(weight + 1 - i):
            other = weight - i - j
            ways = comb(weight, i) * comb(weight-i, j) * 2**other
            mass = min(s**i * r**(weight-i), s**j * r**(weight-j))
            total += ways * mass
    return total


def brute_overlap(weight, p):
    law = [1 - p, p / 3, p / 3, p / 3]
    total = 0
    for word in product(range(4), repeat=weight):
        mass = flip = 1
        for cell in word:
            mass *= law[cell]
            flip *= law[cell ^ 1]
        total += min(mass, flip)
    return total


def verify():
    words = cycles()
    assert [(evaluate(a, *q), evaluate(b, *q)) for q in points] == [
        ((0, 1), (0, 3)), ((0, 0), (0, 0)), ((0, 0), (0, 0))]
    for xval, yval in points:
        assert dual_power(xval, 6) == dual_power(yval, 6) == (1, 0)
    for poly_pair, expected in [(words[0], (27,0,0,27,27,0)), (words[2], (17,5,0,60,20,5))]:
        column_masks = tuple(sum(1 << j for i, j in poly if i == col)
                             for poly in poly_pair for col in range(3))
        assert column_masks == expected
    weights = [sum(map(len, pair)) for pair in words]
    signatures = [labels(pair) for pair in words]
    print("weights:", weights, "detector values:", signatures)
    assert weights == [12] * 6
    def packed(values):
        return sum(v << (2*i) for i,v in enumerate(values))
    assert rank(packed(v[:2]) for v in signatures[:4]) == 4
    assert rank(packed(v) for v in signatures) == 6
    # Allow each type its own placement parity in the x^3 translation.
    for shifts in product((0, 3), repeat=6):
        signatures_after = [labels(times({(k, 0)}, w)) for k, w in zip(shifts, words)]
        assert rank(map(packed, signatures_after)) == 6
    for boundary in [(b, a), times(x, (b, a)), times(y, (b, a))]:
        assert labels(boundary) == (0, 0, 0)
    for pair in words:
        assert labels(times({(6, 0)}, pair)) == labels(pair)
        assert all(0 <= i <= 2 for poly in pair + dual(pair) for i, _ in poly)
    for width in range(6, 61, 3):
        finite_matrix_check(width, words)
    for p in map(Fraction, ("0", "1/100", "3/4", "19/20", "1")):
        for w in range(1, 5):
            assert overlap(w, p) == brute_overlap(w, p)
        for w in set(weights):
            q = overlap(w, p)
            assert 0 <= q <= 1
            assert q >= (2*p/3)**w
            assert q >= comb(w, w//2) * ((1-p)*p/3)**(w//2)
            if p == Fraction(3,4):
                assert q == 1
    print("terminal-idle overlap verified by exhaustive enumeration through four locations")
    p = Fraction(1, 100)
    q = overlap(12, p)
    print(f"p=1/100, exact twelve-site overlap {q}")
    for width, d in ((6, 6), (9, 10), (12, 12)):
        k = 12 if width % 2 == 0 else 8
        m, rem = divmod(d * (width // 3), k)
        success_bound = ((1 + (1-q)**(m+1))/2)**rem * ((1 + (1-q)**m)/2)**(k-rem)
        print(f"l={width}, block-failure lower bound at p=0.01: {float(1-success_bound):.9g}")


if __name__ == "__main__":
    verify()
