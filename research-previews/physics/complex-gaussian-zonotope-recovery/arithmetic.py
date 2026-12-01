"""Fixed-point directed arithmetic for the Gaussian probability certificate."""
from math import isqrt
DEN = 1 << 1024


class Interval:
    """Endpoints are integers in units of 2^-1024; every operation rounds outward."""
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
        a,b,c,d=self.lo,self.hi,other.lo,other.hi
        if a>=0:
            if c>=0: low,high=a*c,b*d
            elif d<=0: low,high=b*c,a*d
            else: low,high=b*c,b*d
        elif b<=0:
            if c>=0: low,high=a*d,b*c
            elif d<=0: low,high=b*d,a*c
            else: low,high=a*d,a*c
        elif c>=0: low,high=a*d,b*d
        elif d<=0: low,high=b*c,a*c
        else: low,high=min(a*d,b*c),max(a*c,b*d)
        return Interval(low//DEN,-((-high)//DEN))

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
    for k in range(1, 270):
        power = power * factor
        total += power / (2*k + 1)
    return with_remainder(total, power * factor / 541)


PI = 16*arctan_reciprocal(5) - 4*arctan_reciprocal(239)
ROOT_PI = PI.sqrt()
QUARTER = Interval.number(1, 4)
ONE = Interval.number(1)


def ipower(value, k):
    result = ONE
    if k < 0:
        return ONE / ipower(value, -k)
    while k:
        if k % 2:
            result = result * value
        k //= 2
        if k:
            value = value.square()
    return result


def F(x):
    return Interval.number(x.numerator, x.denominator)


def text(value,places=9):
    fac = 10**places
    low = value.lo*fac//DEN
    high = -((-value.hi*fac)//DEN)
    assert high-low <= 1
    return f"[{low},{high}]/10^{places}"


