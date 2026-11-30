"""Directed rational tests for the three-qubit quantum magic witness bounds."""
from fractions import Fraction as F
from math import comb, isqrt

SCALE = 10**12
SQRT7_8_UP = F(935414346694, SCALE)
SQRT42_INV5_UP = F(771516749811, SCALE)
L4_UP = F(1366025403785, SCALE)
Q = F(2008199, 10**6)
ONE = F(1)
Q_START = F(2014999, 10**6)


def sqrt_bounds(value):
    if value < 0:
        raise ValueError('square root of negative rational')
    m = isqrt((value.numerator*SCALE**2)//value.denominator)
    return F(m, SCALE), F(m+1, SCALE)


def incompatible(q0, q1, x0, x1):
    """Reject by Wang's eigenvalue compression or the two cubic-moment bounds."""
    if 2*x1**2-8*x0+(8-q0)*L4_UP-1 < 0:
        return True
    a0, a1 = x0-1, x1-1
    h0 = max(F(0), q0-x1**2-a1**2/7)
    h1 = q1-x0**2-a0**2/7
    if h1 < 0:
        return True
    cubic = x1**3-a0**3/49-3*a0*h0/7+SQRT42_INV5_UP*h1*sqrt_bounds(h1)[1]
    return cubic < 5*q0-F(15, 2)


def certified_box(q0, q1, x0, x1):
    if q1 > Q or x0 < F(1353, 1000):
        return False
    error = sqrt_bounds(q1-2)[1]
    one_error = SQRT7_8_UP*error
    a = x0-1
    h = q1-x0*x0-a*a/7
    if h < 0:
        return True
    second = -a/7+sqrt_bounds(F(6, 7)*h)[1]
    if second > F(32, 100):
        return False
    # For r_i in INCREASING order, these come from the centered residual.
    return (2-x0+one_error < 15*F(483, 10000)
            and 2-second-one_error > 15*F(106, 1000)
            and x0-second-sqrt_bounds(2*(q1-2))[1] > 15*F(6, 100))


def run_boxes():
    # The prior Q bound and q>2 give 1.25 <= lambda_max < L4.
    # Split Q explicitly so a crossing box cannot straddle its exact rational value.
    jobs = [(F(2), Q, F(5, 4), L4_UP), (Q, Q_START, F(5, 4), L4_UP)]
    counts = [0, 0, 0]
    while jobs:
        q0, q1, x0, x1 = jobs.pop()
        if incompatible(q0, q1, x0, x1):
            counts[0] += 1
        elif certified_box(q0, q1, x0, x1):
            counts[1] += 1
        else:
            counts[2] += 1
            assert counts[2] < 100000, 'certificate failed to terminate within its box budget'
            if q1-q0 > x1-x0:
                mid = (q1+q0)/2
                jobs.extend([(q0, mid, x0, x1), (mid, q1, x0, x1)])
            else:
                mid = (x1+x0)/2
                jobs.extend([(q0, q1, x0, mid), (q0, q1, mid, x1)])
    return counts


def check_volume():
    # If the least eigenvalue is <= 0.0411, the Hilbert-Schmidt vectors
    # cannot have sufficient overlap for a negative witness expectation.
    u = F(1327, 1000)
    a0 = F(8969, 100000)
    norm2 = Q - F(1, 8)
    radius2 = F(1, 120)
    assert (L4_UP-F(1,8))**2 < u*u*F(7,8)
    assert (F(1,8)-F(411,10000))**2 > a0*a0*F(7,8)
    assert u*u*radius2 < a0*a0*norm2
    assert u*a0+sqrt_bounds((norm2-u*u)*(radius2-a0*a0))[1] < F(1,8)
    # Auxiliary sharp off-axis and two-level checks.
    assert 2+(L4_UP-1)+SQRT7_8_UP*sqrt_bounds(Q-2)[1] < 15*F(164,1000)
    assert (1-sqrt_bounds(F(7,15))[1])/8 > (L4_UP-1)/(8*L4_UP-1)
    # Condition on an independent Haar pure vector within squared overlap 39/40.
    a = (F(1, 8)-F(483, 10000))*sqrt_bounds(F(120))[0]
    t = (39*a-sqrt_bounds(1-a*a)[1])/(40*SQRT7_8_UP)
    z = F(861, 1000)
    assert t > z
    cap_coefficient = 31*F(comb(62, 31), 4**31)
    direction = cap_coefficient*40**7*(1-z*z)**31/(62*z)
    assert direction < F(7, 10**9)
    # For the radial fraction, square both sides of the desired estimate.
    radial_squared = (15/(8*Q-1))**63
    assert radial_squared > (1-F(129,1000))**2
    assert F(129,1000)*direction < F(1, 10**9)
    return direction


if __name__ == '__main__':
    assert SQRT7_8_UP**2 > F(7, 8)
    assert SQRT42_INV5_UP**2 > F(25, 42)
    assert (2*L4_UP-1)**2 > 3
    counts = run_boxes()
    direction = check_volume()
    print('PASS: boxes rejected, certified, divided:', *counts)
    print('Directional fraction upper bound < 7e-9, volume fraction < 1e-9.')
