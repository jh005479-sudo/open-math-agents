"""Fixed-point intervals for the separation-dependent two-Gaussian STFT problem."""
from math import isqrt

DEN = 1 << 256


class Interval:
    """Endpoints are integers in units of 2^-256; every operation rounds outward."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo = lo
        self.hi = hi

    @classmethod
    def number(cls, n, d=1):
        assert d > 0
        return cls(n*DEN//d, -((-n*DEN)//d))

    def __add__(self, other):
        if isinstance(other, int):
            return Interval(self.lo+other*DEN, self.hi+other*DEN)
        return Interval(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other,int):
            a,b = self.lo*other,self.hi*other
            return Interval(min(a,b),max(a,b))
        products = (self.lo*other.lo, self.lo*other.hi,
                    self.hi*other.lo, self.hi*other.hi)
        return Interval(min(products)//DEN,-((-max(products))//DEN))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other,int):
            assert other > 0
            return Interval(self.lo//other,-((-self.hi)//other))
        assert other.lo > 0
        inv = Interval(DEN**2//other.hi,-((-DEN**2)//other.lo))
        return self * inv

    def sqrt(self):
        assert self.lo >= 0
        upper = isqrt(self.hi*DEN)
        return Interval(isqrt(self.lo*DEN),upper+(upper*upper < self.hi*DEN))

    def square(self):
        a,b = self.lo**2,self.hi**2
        low = 0 if self.lo <= 0 <= self.hi else min(a,b)
        return Interval(low//DEN, -((-max(a,b))//DEN))


def with_remainder(value, term):
    radius = max(abs(term.lo), abs(term.hi))
    return value + Interval(-radius, radius)


def arctan_reciprocal(d):
    x = Interval.number(1, d)
    factor = -x.square()
    power = x
    total = x
    for k in range(1, 60):
        power = power * factor
        total += power / (2*k + 1)
    return with_remainder(total, power * factor / 121)


PI = 16*arctan_reciprocal(5) - 4*arctan_reciprocal(239)
ONE = Interval.number(1)


def exp_unit(half_separation):
    x = -PI / (24*half_separation**2)
    term = value = ONE
    for k in range(1, 70):
        term = term*x/k
        value += term
    return with_remainder(value, term*x/70)


def power(base, exponent):
    result = ONE
    while exponent:
        if exponent % 2:
            result = result*base
        exponent //= 2
        base = base.square()
    return result


def hull(lo, hi):
    return Interval(lo.lo, hi.hi)


def case(a):
    unit = exp_unit(a)
    e = power(unit, 24*a**4)
    pp = (1-e.square())/2
    rho = (1+Interval.number(2).sqrt()*a)/(PI*a*a)
    n = 12*a
    data = [power(unit, 3*(2*j+1)**2) for j in range(n+1)]
    gaussian = [power(unit, 12*j*j) for j in range(2*n+1)]
    beta = [8*a*a*ONE/(PI*(4*a**4+(2*j+1)**2)) for j in range(n+1)]
    m0 = sum(b*d.square() for b,d in zip(beta[:n],data))
    # After n, consecutive data ratios are at most exp(-12*pi/a) < 1/2.
    assert a <= 10 and (power(unit, 12*(2*n+2)).hi < DEN//2)
    m = hull(m0, m0+2*beta[n]*data[n].square())/pp
    signed = [((-1)**j)*beta[j]*data[j] for j in range(n)]
    norm2 = Interval.number(0)
    for i in range(n):
        for j in range(i+1):
            gram = (gaussian[i-j] - gaussian[i+j+1])/2
            norm2 += (1 if i==j else 2)*signed[i]*signed[j]*gram
    norm = Interval(max(0,norm2.lo),norm2.hi).sqrt()
    tail = 2*beta[n]*data[n]
    sum_norm = Interval(max(0,(norm-tail).lo),(norm+tail).hi)
    projected = sum_norm.square()/pp-e*m.square()
    assert projected.lo > 0
    gap = 2*e/(1+e.square()) + m
    lower_lambda = 1-e*gap
    assert lower_lambda.lo*20>13*DEN
    # t is the relative decrease in the spectral gap after optimizing the mode.
    t = hull(projected/((1+rho)*gap),projected/(lower_lambda*gap))
    root = (1-t).sqrt()
    gain = t/(root*(1+root))
    coefficient = 81*ONE/(32*Interval.number(3).sqrt()*PI)
    expected = coefficient*power(unit, 8*a**4)/a
    normalized_gain = gain/expected
    c_over_leading = (2*ONE/(PI*a*gap*(1-t))).sqrt()
    return normalized_gain, gain, c_over_leading


def endpoints(x, digits):
    scale = 10**digits
    return (x.lo*scale//DEN, -((-x.hi*scale)//DEN))


if __name__ == '__main__':
    bounds = {2:(6962,9095), 3:(8033,9523), 4:(8579,9716),
              6:(9103,9868), 8:(9351,9925), 10:(9493,9952)}
    for a, expected in bounds.items():
        comparison, gain, relative = case(a)
        verified = endpoints(comparison,4)
        assert expected[0] <= verified[0] <= verified[1] <= expected[1]
        print(a, 'gain / asymptotic, in 1e-4:', verified,
              'C / leading in 1e-8:', endpoints(relative,8), flush=True)
