"""Exact rational enclosures for the n=1 packet-occupation thresholds."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

GRID = 10**15
TERMS = 16


def floor_grid(x):
    return Q((x.numerator * GRID) // x.denominator, GRID)


def ceil_grid(x):
    return -floor_grid(-x)


def sqrt_bounds(x):
    assert x >= 0
    k = isqrt((x.numerator * GRID**2) // x.denominator)
    return Q(k, GRID), Q(k + 1, GRID)


def reduced_log(x):
    """For 1 <= x <= 2, use the positive atanh series and geometric tail."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    term = z
    partial = Q(0)
    for j in range(TERMS):
        partial += 2 * term / (2*j + 1)
        term *= z*z
    tail = 2*term / ((2*TERMS + 1)*(1-z*z))
    return floor_grid(partial), ceil_grid(partial + tail)


LOG2 = reduced_log(Q(2))


def log_bounds(x):
    assert x > 0
    s = x.numerator.bit_length() - x.denominator.bit_length()
    y = x * Q(2)**(-s)
    if y < 1:
        s -= 1
        y *= 2
    lo, hi = reduced_log(y)
    a, b = sorted((s*LOG2[0], s*LOG2[1]))
    return a+lo, b+hi


@lru_cache(maxsize=512)
def entropy(x):
    if x == 0:
        return Q(0), Q(0)
    a, b = log_bounds(1+x)
    c, d = log_bounds(x)
    return (1+x)*a-x*d, (1+x)*b-x*c


def conditional(x, y):
    a, b = entropy(x)
    c, d = entropy(y)
    e, f = entropy(x+1-y)
    return a+c-f, b+d-e


def exclude_below(cap, delta):
    """Exhaust all y with N<=cap, using a dyadic cover adaptively."""
    todo = [(Q(0), min(Q(1), cap), 0)]
    leaves = 0
    max_depth = 0
    while todo:
        left, right, depth = todo.pop()
        # N<=cap imposes x<=X_cap(y); X_cap decreases.
        _, u = sqrt_bounds(cap-left)
        _, v = sqrt_bounds(2*(1-left))
        x_upper = ceil_grid((u+v)**2-2)
        if x_upper < 0 or conditional(x_upper, right)[1] < delta[0]:
            leaves += 1
            max_depth = max(max_depth, depth)
            continue
        assert depth < 32, 'Inconclusive interval'
        middle = (left+right)/2
        todo.extend([(left, middle, depth+1), (middle, right, depth+1)])
    return leaves, max_depth


def verify_witness(x, y, cap, delta):
    assert x >= 0 and 0 <= y <= 1
    assert conditional(x, y)[0] >= delta[1]
    _, u = sqrt_bounds(x+2)
    v, _ = sqrt_bounds(2*(1-y))
    assert u >= v and y+(u-v)**2 < cap


def symmetric_comparison(cap):
    assert 0 <= cap <= 4
    a, b = sqrt_bounds(1 + 4*cap - cap*cap/2)
    # At fixed mean on both sides, s(s+1)=cap-cap^2/8.
    sl, su = (a-1)/2, (b-1)/2
    gl, _ = entropy(sl)
    _, gu = entropy(su)
    return 2*gl-2*LOG2[1], 2*gu-2*LOG2[0]


def run(delta, label, lower, upper, wx, wy, sym_lower, sym_upper):
    leaves, depth = exclude_below(Q(lower), delta)
    verify_witness(Q(wx), Q(wy), Q(upper), delta)
    assert symmetric_comparison(Q(sym_lower))[1] < delta[0]
    assert symmetric_comparison(Q(sym_upper))[0] > delta[1]
    print(f'{label}: free interior ({lower}, {upper}), {leaves} cells, '
          f'max depth {depth}; equal means ({sym_lower}, {sym_upper})')


if __name__ == '__main__':
    run((Q(0), Q(0)), 'zero entropy change', '0.33510', '0.33513',
        '.775736', '.184087', '.40015', '.40017')
    run(LOG2, 'one bit of purification', '1.05823', '1.05826',
        '.624153', '.573440', '1.05878', '1.05880')
