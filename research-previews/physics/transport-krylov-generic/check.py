"""Exact finite checks for the absorbing-transport examples. Python 3 standard library."""
from fractions import Fraction as Q
from math import factorial


def polynomial(values, x):
    return sum(a*x**j for j, a in enumerate(values))


def lagrange_inverse(nodes):
    # (1 - product(1 - z/lambda)) / z
    poly = [Q(1)]
    for eigen in nodes:
        extended = poly + [Q(0)]
        for j, coefficient in enumerate(poly):
            extended[j+1] -= coefficient/eigen
        poly = extended
    return [-c for c in poly[1:]]


def positive_exp_bounds(x, order=40):
    assert x >= 0 and x < order+2
    terms = [x**j/factorial(j) for j in range(order+2)]
    lower = sum(terms[:-1])
    upper = lower + terms[-1]/(1-x/(order+2))
    return lower, upper


def checks():
    nodes = [Q(3, 2), Q(2), Q(5, 2)]
    coeff = lagrange_inverse(nodes)
    assert coeff == [Q(47,30), Q(-4,5), Q(2,15)]
    assert all(polynomial(coeff, s)*s == 1 for s in nodes)
    print("Three-mode finite inverse: 47/30 - (4/5)z + (2/15)z^2.")

    # On I=[0,1] with k=c=1 the weight is exp(2x).
    lower, upper = positive_exp_bounds(Q(2))
    w0lo, w0hi = (lower-1)/2, (upper-1)/2
    w1lo, w1hi = (lower+1)/4, (upper+1)/4
    w2lo, w2hi = (lower-1)/4, (upper-1)/4
    varlo, varhi = w2lo-w1hi**2/w0lo, w2hi-w1lo**2/w0hi
    assert Q(220,1000) < varlo < varhi < Q(221,1000)
    assert varlo > Q(1,12)
    print("Unit-interval weighted variance: between 0.220 and 0.221.")

    # For T(t)g_j=exp(-lambda_j t)g_j, Gaussian smoothing rescales g_j.
    # Its *relative* solution error with the Taylor polynomial is independent
    # of that rescaling. Use epsilon=1/4 and n=N+1 square to keep L rational.
    count = 0
    for root_n in (4, 6, 8, 10, 12, 16):
        n = root_n**2
        L = Q(root_n,4)
        for s in nodes:
            z = s*L
            p = sum((-s)**j*L**(j+1)/factorial(j+1) for j in range(n))
            rel = abs(1-s*p)
            exp_lo, exp_hi = positive_exp_bounds(z, order=60)
            exact_tail_lo, exact_tail_hi = 1/exp_hi, 1/exp_lo
            truncation = z**(n+1)/factorial(n+1)
            assert exact_tail_lo - truncation <= rel <= exact_tail_hi + truncation
            assert rel > 0
            count += 1
    print(f"Gaussian-smoothed eigenmode rate tests: {count} exact rational enclosures.")


if __name__ == "__main__":
    checks()
