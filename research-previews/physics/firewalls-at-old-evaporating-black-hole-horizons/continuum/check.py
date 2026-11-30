"""Rational quadrature of the Minkowski reference occupation and response margins."""
from fractions import Fraction as Q
from math import isqrt

GRID = 10**12
CELLS = 8192


def sqrt_bounds(q):
    m = isqrt(q.numerator*GRID**2 // q.denominator)
    return Q(m, GRID), Q(m+1, GRID)


def density(t):
    """Rationalized squared difference (sqrt(2t)-sqrt(t+1))^2."""
    a, b = sqrt_bounds(2*t)
    c, d = sqrt_bounds(t+1)
    return (t-1)**2 / (b+d)**2, (t-1)**2 / (a+c)**2


def down(q):
    return q.numerator * GRID // q.denominator


def up(q):
    return -down(-q)


def certificate():
    left = Q(9, 10)
    width = Q(1, 5*CELLS)
    lo = hi = 0
    for index in range(CELLS):
        right = left+width
        # Each cell lies entirely on one side of the minimum at 1.
        assert right <= 1 or left >= 1
        upper_at, lower_at = (left, right) if right <= 1 else (right, left)
        lo += down(density(lower_at)[0])
        hi += up(density(upper_at)[1])
        left = right
    assert left == Q(11, 10)
    lower, upper = Q(lo, CELLS*GRID), Q(hi, CELLS*GRID)
    assert Q('0.0004176') < lower <= upper < Q('0.0004186')
    # Allow the entire error in a compact switching approximation.
    epsilon = Q(1, 10**6)
    vacuum = 2*upper + epsilon
    one_bit_excess = Q('1.05823') - upper - epsilon
    zero_excess = Q('0.33510') - upper - epsilon
    assert vacuum < Q('0.00084')
    assert one_bit_excess > Q('1.0578')
    assert zero_excess > Q('0.33468')
    assert one_bit_excess > 1250*vacuum
    print('Minkowski reference occupation:', lower, upper)
    print('certified vacuum response < 0.00084; zero-drop excess > 0.33468;')
    print('one-bit excess > 1.0578 and > 1250 times the vacuum response.')


def upper_log(x, a):
    """Certify log(x)<a with a lower Taylor bound on exp(a)."""
    product = total = Q(1)
    for j in range(1, 45):
        product *= a/j
        total += product
    assert a > 0 and x < total
    return a


def entropy_continuity(eps, prime, log_bounds, bits):
    p = eps**2
    d = (prime-eps)/(1+prime)
    # sqrt(2)<3/2 and sqrt(1+p)<1.01 in both cases.
    assert 2 < Q(3, 2)**2 and 1+p < Q('1.01')**2
    dark_mean = (Q(3, 2) + Q(3, 2)*eps + Q('1.01'))**2
    assert (1+dark_mean/(1-p))/2 < 4
    a, b, c = (Q(t) for t in log_bounds)
    l1 = upper_log(1+4/d, a)
    l2 = upper_log((1+prime)/prime, b)
    l3 = upper_log(1/d, c)
    bound = (2*prime+4*d)*(1+l1) + prime*(1+l2) + 2*d*(1+l3)
    log2_lower = 2*(Q(1, 3)+Q(1, 3)**3/3)
    assert bound < bits*log2_lower
    print('bright occupation exceeds', p, 'with continuity bound', bound)


if __name__ == '__main__':
    certificate()
    entropy_continuity(Q('.025'), Q('.026'), ('8.4', '3.7', '7'), 1)
    entropy_continuity(Q('.055'), Q('.057'), ('7.7', '3', '6.3'), 2)
