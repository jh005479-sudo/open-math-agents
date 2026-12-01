"""Integer interval certificate for the two clamped Orr energy eigenvalues."""
from fractions import Fraction as F


N = 8192
S = 10**28
L = F(1659, 1000)


def atan_bounds(denominator, terms):
    x = F(1, denominator)
    value = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(terms))
    nxt = (-1)**terms * x**(2*terms+1) / (2*terms+1)
    return min(value, value+nxt), max(value, value+nxt)


def pi_bounds():
    a, b = atan_bounds(5, 33)
    c, d = atan_bounds(239, 10)
    return 16*a-4*d, 16*b-4*c


def prod(x, y):
    endpoints = [a*b for a in x for b in y]
    return min(endpoints), max(endpoints)


def minus(x, y):
    return x[0]-y[1], x[1]-y[0]


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(x, k):
    return prod(x, (k, k))


def gram_entry_tail(j):
    # Beyond N, 1/w_n differs from n^-4 by at most 6 |n|^-6.
    e = F(12, (5-j)*N**(5-j))
    if j == 1:
        return -e, e
    p = 4-j
    integral = 2 * (N+F(1, 2))**(1-p) / (p-1)
    midpoint_error = F(p, 12) * (N-F(1, 2))**(-p-1)
    return integral-midpoint_error-e, integral+e


def test(k, rho, expected_sign):
    a = k/L
    p, q = a.as_integer_ratio()
    u, v = rho.as_integer_ratio()
    denominator = q**4 * v
    def weight_numerator(n):
        return v*(p*p+q*q*n*n)**2 - u*p*q**3*n
    assert 2*a*a + a**4/N**2 + rho*a/N < 5
    assert F(5, 1-F(5, N*N)) < 6
    lo = [0, 0, 0]
    hi = [0, 0, 0]
    for n in range(-N, N+1):
        w = weight_numerator(n)
        if n == 1:
            assert w < 0
            continue
        assert w > 0
        for j, num in enumerate((denominator, n*denominator, n*n*denominator)):
            lo[j] += (S*num)//w
            hi[j] -= (-S*num)//w
    m = [add((F(x, S), F(y, S)), gram_entry_tail(j)) for j,(x,y) in enumerate(zip(lo, hi))]
    det = minus(prod(m[0], m[2]), prod(m[1], m[1]))
    assert det[0] > 0
    w1 = F(weight_numerator(1), denominator)
    # The only negative weight is at n=1. The exact positivity test is
    # sign(w1 det(M) + (1,1) adj(M) (1,1)^T).
    gap = add(scale(det, w1), minus(add(m[0], m[2]), scale(m[1], 2)))
    assert (gap[0] > 0 if expected_sign > 0 else gap[1] < 0)
    return gap


def main():
    pl, ph = pi_bounds()
    windows = [
        (1, '4.488887880', '4.488887884', '177.2141902', '177.2141905'),
        (2, '6.830251550', '6.830251555', '269.6475230', '269.6475233'),
    ]
    energy_windows = []
    for k, a, b, low, high in windows:
        g0 = test(k, F(a), 1)
        g1 = test(k, F(b), -1)
        assert F(low) < 4*pl**2*F(a)
        assert 4*ph**2*F(b) < F(high)
        energy_windows.append((F(low), F(high)))
        print('harmonic', k, 'energy threshold in', (low, high),
              'signed determinant margins >', f'{float(g0[0]):.2e}', f'{float(-g1[1]):.2e}')
    # All |k|>=3: 16 sqrt(3) alpha^2/9, using sqrt(3)>19/11.
    assert 3*11**2 > 19**2
    assert F(16*19, 9*11)*(2*pl*3/L)**2 > 395
    r1, r2 = (t[0] for t in energy_windows)
    for r, floor in [(200, F(2,3)), (210, F(1,2)), (225,F(38,100)), (250,F(15,100))]:
        fraction = (F(1,r)-1/r2)/(1/r1-1/r2)
        assert fraction > floor
        print('at Re', r, 'fraction of dissipation in the fundamental >', floor)
    # Clamped streamfunction 16 y^2(1-y)^2. At y=1/2 the field is 1,
    # has derivative 0 and second derivative -16; its defect has L1 >=32.
    y = F(1,2)
    f=16*y*y*(1-y)**2
    fp=32*y*(1-y)*(1-2*y)
    fpp=32*(1-6*y+6*y*y)
    assert f == 1 and fp == 0 and f*fpp-fp*fp == -16
    assert 32 > 2*ph**2
    print('clamped quartic defect test passed')


if __name__ == '__main__':
    main()
