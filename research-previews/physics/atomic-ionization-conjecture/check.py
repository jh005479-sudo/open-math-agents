"""Rational enclosures of the formula and independent quadrature of the shell law."""
from fractions import Fraction as F
from math import atan, cos, exp, log, sqrt

SCALE = 10**22


def down(x):
    return F((x * SCALE).__floor__(), SCALE)


def up(x):
    return F((x * SCALE).__ceil__(), SCALE)


def root(x, n):
    """Bound a positive nth root by neighboring grid rationals."""
    low, high = 0, SCALE
    while F(high, SCALE) ** n < x:
        high *= 2
    while high - low > 1:
        mid = (high + low) // 2
        if F(mid, SCALE) ** n <= x:
            low = mid
        else:
            high = mid
    lo, hi = F(low, SCALE), F(high, SCALE)
    assert lo**n <= x <= hi**n
    return lo, hi


def atan_small(x):
    assert 0 <= x < F(1, 3)
    terms = [(-1)**j * x**(2*j+1) / (2*j+1) for j in range(34)]
    return down(sum(terms)), up(sum(terms[:-1]))


def atan_large(lo, hi):
    """Machin's identity and atan(x) = pi/4 + atan((x-1)/(x+1))."""
    fifth, tiny = atan_small(F(1, 5)), atan_small(F(1, 239))
    pi4 = (4*fifth[0] - tiny[1], 4*fifth[1] - tiny[0])
    u, v = (lo - 1)/(lo + 1), (hi - 1)/(hi + 1)
    return down(pi4[0] + atan_small(u)[0]), up(pi4[1] + atan_small(v)[1])


def exp_negative(x):
    assert 0 <= x <= 3
    terms = [F(1)]
    for j in range(1, 40):
        terms.append(-terms[-1] * x / j)
    return down(sum(terms)), up(sum(terms[:-1]))


def reciprocal(s):
    a, b = F(s-1, 2), F(s+1, 2)
    k0, k1 = root(a*b, 2)
    angle0, angle1 = atan_large(b/k1, b/k0)
    h0, h1 = down(angle0/k1), up(angle1/k0)
    lower = 1 + exp_negative(2*a*h1)[0] / s
    upper = 1 + exp_negative(2*a*h0)[1] / s
    return lower, upper


def cubic_upper(x):
    return root(x, 3)[1]


def remainder(d, c):
    A = 3*cubic_upper(F(3, 10))
    d13 = cubic_upper(d)
    a1 = max(A*d+c*d13, A*cubic_upper(9*d*d/4)+c*cubic_upper(16*d**3/81))
    a2 = d/84
    a3 = c*cubic_upper(25*d/144)/5
    a4 = c*d13/84
    z13 = root(F(4), 3)[0]
    return a1 + a2/z13 + a3/z13**2 + a4/4


def numerical_shell_quotient(s, bins):
    """Midpoint rule in radius r, summing the original shell pair kernel."""
    a, b = (s-1)/2, (s+1)/2
    k = sqrt(a*b)
    h = atan(b/k)/k
    first, last = exp(-h), exp(h)
    dr = (last-first)/bins
    mass = high_moment = denominator = numerator = 0.0
    for i in range(bins):
        r = first + (i+0.5)*dr
        w = dr*r**(-a-1)*cos(k*log(r))
        rs = r**s
        # Cross pairs j<i have max(r_i,r_j)=r_i; diagonal counted once.
        numerator += w*(rs*mass + high_moment)/r + w*w*rs/r
        mass += w
        high_moment += w*rs
        denominator += w*rs/r
    return numerator / (mass*denominator)


def main():
    values = {}
    for s, digits in ((2, 8701569016), (3, 9205346822)):
        lo, hi = reciprocal(s)
        assert F(digits, 10**10) < 1/hi <= 1/lo < F(digits+1, 10**10)
        values[s] = hi
        coarse = numerical_shell_quotient(s, 8192)
        fine = numerical_shell_quotient(s, 32768)
        assert abs(fine - float(1/hi)) < 2e-9
        assert abs(fine - float(1/hi)) < abs(coarse - float(1/hi))
        print(f"s={s}, enclosed beta midpoint {float((1/lo+1/hi)/2):.12f},"
              f" original-shell midpoint estimates {coarse:.12f}, {fine:.12f}")
    assert F(11492180295, 10**10) < reciprocal(2)[0] <= values[2] < F(11492180296, 10**10) < F(1149219, 10**6)
    d = F(1086326, 10**6)
    assert F(10863251751, 10**10) < reciprocal(3)[0] <= values[3] < F(10863251752, 10**10) < d
    c2 = F(15855, 10000)
    # c^6=(4/sqrt(3))^6 (2*1.456/9)^2, HPS (7.34).
    assert F(4**6, 3**3) * (2 * F(1456, 1000) / 9)**2 < c2**6
    c1 = c2 / root(F(4), 3)[0]
    for spins, c, bound in ((1, c1, 3470), (2, c2, 3897)):
        upper = remainder(d, c)
        assert upper < F(bound, 1000)
        print(f"{spins} spin state(s): certified remainder coefficient < {bound/1000:.3f}")


if __name__ == "__main__":
    main()
