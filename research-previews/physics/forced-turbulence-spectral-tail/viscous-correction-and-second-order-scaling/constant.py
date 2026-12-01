"""Outward rational enclosure of the universal longitudinal kernel variation constant."""
from fractions import Fraction as Q
from math import atan, factorial, floor, isqrt, pi


def atan_bounds(x, terms):
    a = sum(((-1)**j*x**(2*j+1)/(2*j+1) for j in range(terms)), Q())
    b = a + (-1)**terms*x**(2*terms+1)/(2*terms+1)
    return min(a,b), max(a,b)


def pi_bounds():
    a,b = atan_bounds(Q(1,5), 23)
    c,d = atan_bounds(Q(1,239), 8)
    lower,upper=16*a-4*d,16*b-4*c
    D=10**24
    lo,hi=Q(3141592653589793238462643,D),Q(3141592653589793238462644,D)
    assert lo < lower < upper < hi
    return lo,hi


def trig_bounds(x, p):
    # p=1 uses sin; p=0 uses cos. All arguments belong to [0,1].
    assert 0 <= x <= 1
    term = x**p
    a = term
    for j in range(1,10):
        term *= -x*x/((2*j+p-1)*(2*j+p))
        a += term
    b = a - term*x*x/((19+p)*(20+p))
    return min(a,b), max(a,b)


def sign_interval(j, d, plo, phi):
    n=j+1
    a,b= n*plo-d,n*phi-d
    sl,su=trig_bounds(d,1)
    cl,cu=trig_bounds(d,0)
    return (a*a-3)*sl-3*b*cu, (b*b-3)*su-3*a*cl


def root_range(j, plo, phi):
    n=j+1
    # Floating point proposes endpoints only. The two independent rational
    # sign bounds and the analytic uniqueness decide whether they are valid.
    t=n*pi
    d=0.
    for _ in range(23):
        t=n*pi-d
        d=atan(3*t/(t*t-3))
    scale=10**13
    center=floor(d*scale)
    for radius in (3, 30, 300, 3000):
        a,b=Q(center-radius,scale),Q(center+radius,scale)
        if sign_interval(j,a,plo,phi)[1]<0 and sign_interval(j,b,plo,phi)[0]>0:
            return n*plo-b, n*phi-a
    raise ArithmeticError("unable to certify proposed root bracket")


def sqrt_bounds(x):
    D=10**24
    k=isqrt(x.numerator*D*D//x.denominator)
    return Q(k,D),Q(k+1,D)


def main():
    plo,phi=pi_bounds()
    J=256
    scale=10**19
    lo_sum=hi_sum=0
    for j in range(1,J+1):
        lo,hi=root_range(j,plo,phi)
        lower = 1/sqrt_bounds(hi**4+3*hi**2+9)[1]
        upper = 1/sqrt_bounds(lo**4+3*lo**2+9)[0]
        lo_sum += int(lower*scale)
        hi_sum += -((-upper*scale).numerator//(-upper*scale).denominator)
    # For n=j+1>=N the term is between (1-1/n^2)/(pi^2*n^2)
    # and (1+4/n^2)/(pi^2*n^2). Euler's sum of reciprocal squares gives
    # the main tail, and its remaining n^-4 error has an integral bound.
    N=J+2
    removed=sum((Q(1,n*n) for n in range(1,N)),Q())
    tail4=Q(1,3*(N-1)**3)
    lo=1+6*(Q(lo_sum,scale) + Q(1,6)-(removed+tail4)/plo**2)
    hi=1+6*(Q(hi_sum,scale) + Q(1,6)-(removed-4*tail4)/phi**2)
    a,b=Q(14182248,10**7),Q(14182250,10**7)
    assert a < lo < hi < b
    print("PASS 256 certified extrema and infinite tail: 1.4182248 < C < 1.4182250")
    print("outward endpoints in units of 1e-10:",floor(lo*10**10),-floor(-hi*10**10))


if __name__ == '__main__':
    main()
