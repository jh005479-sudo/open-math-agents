"""Rational enclosures for the annulus, Fourier gap and strict-binding corollary."""
from fractions import Fraction as F
from math import factorial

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



def shell_check():
    v = F(151, 150)
    indices = range(9)
    trial_radii = [v**(20*j) for j in indices]
    masses = [v**(-21*j) for j in indices]
    s_powers = [v**(62*j) for j in indices]
    moment = sum(w*v**(42*j) for j, w in enumerate(masses))
    energy = sum(masses[i]*masses[j]*(s_powers[i]+s_powers[j]) /
                 (2*max(trial_radii[i], trial_radii[j])) for i in indices for j in indices)
    quotient = energy / (sum(masses)*moment)
    transformed = sum(v**(21*abs(i-j))+v**(-41*abs(i-j)) for i in indices for j in indices)
    denominator = sum(v**(21*abs(i-j))+v**(-21*abs(i-j)) for i in indices for j in indices)
    assert quotient == transformed/denominator
    assert F(92473, 100000) < quotient < F(92474, 100000) < F(37, 40)
    assert 1 / ((1+F(3, 40))*(1+F(3, 40)**2)) == F(64000, 69187) > F(37, 40)
    print(f"81 ordered shell pairs, original quotient and transformed quotient agree at {float(quotient):.12f}")


def fourier_check():
    H = F(26, 5)
    assert sum((H/2)**j / factorial(j) for j in range(11)) > F(40, 3)
    x = H/20
    last = x**8/factorial(8)
    geometric_tail = last*(x/9)/(1-x/10)
    assert sum(x**j/factorial(j) for j in range(9)) + geometric_tail < F(13, 10)
    fifth, tiny = atan_small(F(1, 5)), atan_small(F(1, 239))
    assert F(157, 50) < 4*(4*fifth[0] - tiny[1]) <= 4*(4*fifth[1] - tiny[0]) < H
    y = (F(157, 50)/H)**2
    m = F(61, 20)
    gap = m*y/(m*m+y) - F(23, 200)
    assert gap == F(1359, 32674900) > 0

    # Independent finite witness at s=31/10, on log radii 20*i*log(1291/1250).
    # Sylvester pivots check the signed-measure Gram matrix, which reaches
    # almost the full admissible log diameter. The Fourier estimate proves all grids.
    v = F(1291, 1250)
    assert v**160 < F(40, 3)**2
    gram = [[(v**abs(i-j)+v**(-61*abs(i-j)))/2 for j in range(9)] for i in range(9)]
    for j in range(len(gram)):
        pivot = gram[j][j]
        assert pivot > 0
        for i in range(j+1, len(gram)):
            factor = gram[i][j]/pivot
            for k in range(j+1, len(gram)):
                gram[i][k] -= factor*gram[j][k]
    print(f"Reflected Fourier gap >= {gap}; all nine exact independent dipole pivots positive")


def atomic_check():
    s = F(31, 10)
    lo, hi = reciprocal(s)
    print(f"beta={float(1/hi):.12f}, reciprocal={float(lo):.12f}")
    assert F(9234840555, 10**10) < 1/hi <= 1/lo < F(9234840556, 10**10)
    assert F(10828, 10000) < lo <= hi < F(108286, 100000)
    smoothing = (s/2)*(s/2-1)*(F(4, 15)+(2-s/2)*F(8, 105)/2+(2-s/2)*F(448, 625)/4)
    f = F(314, 1000)
    assert 0 < smoothing < f
    c2 = F(15855, 10000)
    assert F(4**6, 3**3) * (2*F(1456, 1000)/9)**2 < c2**6
    A2 = ((s*s-1)/8)*c2
    A1 = A2 / root(F(4), 3)[0]
    assert A2 < F(1707, 1000) and A1 < F(1076, 1000)
    for u, c, A, bound in [(1, F(3, 4), A1, F(348, 100)), (2, F(7, 10), A2, F(413, 100))]:
        assert c**3/4 < F(1, 8)
        limits = []
        for xl, xu in [(lo, hi), (F(9, 4), F(9, 4))]:
            lower_root = root(xl, 3)[0]
            upper_root = root(xu, 3)[1]
            upper = (hi*(A+f*c*c)/lower_root**2
                     + hi*f*c*c*A/(root(F(4), 3)[0]**2*lower_root**4)
                     + (hi/c+s*c*c/3)*upper_root)
            assert upper < bound
            limits.append(float(upper))
        print(f"spin multiplicity {u}, bounds at the two endpoints: {limits[0]:.8f}, {limits[1]:.8f}")


if __name__ == "__main__":
    shell_check()
    fourier_check()
    atomic_check()
