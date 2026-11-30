"""Enclose the ideal complex l1 threshold and finite-dimensional corrections."""
import json
from math import isqrt

DEN = 1 << 220


class Interval:
    """Endpoints are integers in units of 2^-220; every operation rounds outward."""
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


ROOT_PI = (16*arctan_reciprocal(5) - 4*arctan_reciprocal(239)).sqrt()
QUARTER = Interval.number(1, 4)
ONE = Interval.number(1)


def tails(a):
    """Gaussian and erfc tails E=exp(-a^2), H=sqrt(pi)*erfc(a)."""
    assert 0 <= a.lo <= a.hi <= 5*DEN//4
    factor = -a.square()
    term = ONE
    exponential = ONE
    integral = ONE
    for k in range(1, 66):
        term = term * factor / k
        exponential += term
        integral += term / (2*k+1)
    omitted = term * factor / 66
    exponential = with_remainder(exponential, omitted)
    integral = a * with_remainder(integral, omitted / 133)
    return exponential, ROOT_PI - 2*integral


def independent_tails(a):
    """Laplace continued fraction H/E and reciprocal positive Taylor series for E."""
    convergents = []
    for depth in (1400, 1401):
        remainder = Interval.number(0)
        for j in range(depth, 0, -1):
            remainder = Interval.number(j, 2)/(a+remainder)
        convergents.append(ONE/(a+remainder))
    factor = Interval(min(v.lo for v in convergents), max(v.hi for v in convergents))
    term = ONE
    total = ONE
    for k in range(1, 70):
        term = term*a.square()/k
        total += term
    next_term = term*a.square()/70
    assert a.square().hi < 35*DEN
    exponential = ONE/Interval(total.lo, total.hi+2*next_term.hi)
    return exponential, exponential*factor


def parametrization(a, evaluator=tails):
    e, h = evaluator(a)
    rho = h / (2*a + h)
    delta = rho*(1 - a.square()) + (1-rho)*e
    return rho, delta


def invert_decreasing(f, steps):
    lo, hi = DEN, 5*DEN//4
    assert f(Interval(lo, lo)).lo > 0 and f(Interval(hi, hi)).hi < 0
    for _ in range(steps):
        mid = (lo+hi)//2
        value = f(Interval(mid, mid))
        if value.lo > 0:
            lo = mid
        else:
            assert value.hi < 0
            hi = mid
    return Interval(lo, hi)


def moments(a, rho):
    e, h = tails(a)
    g = e-a*h
    var = g-h.square()/4
    v = rho/2 + (1-rho)*var
    phi = rho*(1+a.square()) + (1-rho)*g
    curvature = rho + (1-rho)*e
    slope = ONE/(1+a.square()-g)
    return phi, v/rho, v/curvature, slope


def decimal_bounds(x, digits):
    scale = 10**digits
    low = x.lo*scale//DEN
    high = -((-x.hi*scale)//DEN)
    assert 0 <= low <= high
    assert low*DEN < x.lo*scale and x.hi*scale < high*DEN
    def fmt(k):
        return f"{k//scale}.{k%scale:0{digits}d}"
    return [fmt(low), fmt(high)]


def finite_crossing(n, rho_star):
    # n below is always divisible by four.
    s = n*rho_star.lo//DEN
    assert s == n*rho_star.hi//DEN and (n*rho_star.lo) % DEN > 0
    rho = Interval.number(s+1, n)
    a = invert_decreasing(lambda x: parametrization(x)[0]-rho, 42)
    phi, bias_bound, _, _ = moments(a, rho)
    gap = n*(phi-QUARTER) - bias_bound
    assert gap.lo > 0
    return n, s, decimal_bounds(gap, 6)


def main():
    a = invert_decreasing(lambda x: parametrization(x)[1]-QUARTER, 142)
    rho, _ = parametrization(a)
    # Widen the tested alpha endpoints slightly to give each sign a fixed margin.
    safety = DEN//10**38
    left, right = a.lo-safety, a.hi+safety
    assert parametrization(Interval(left, left), independent_tails)[1].lo > QUARTER.hi
    assert parametrization(Interval(right, right), independent_tails)[1].hi < QUARTER.lo
    second_rho, _ = parametrization(Interval(left, right), independent_tails)
    assert decimal_bounds(second_rho, 32) == decimal_bounds(rho, 32)
    _, finite, correction, slope = moments(a, rho)
    assert finite.hi*1000 < 1056*DEN
    assert 25652713*DEN < correction.lo*10**8 < correction.hi*10**8 < 25652714*DEN
    print("optimal alpha", decimal_bounds(a, 32))
    print("inverse slope", decimal_bounds(slope, 12))
    print("finite-n bias ceiling coefficient", decimal_bounds(finite, 12))
    print("limiting bias coefficient", decimal_bounds(correction, 12))
    for n in (256, 1024, 262144, 1000000):
        print("n, largest support below quarter, next-support margin", *finite_crossing(n, rho))
    print(json.dumps({"interval": decimal_bounds(rho, 32)}))


if __name__ == "__main__":
    main()
