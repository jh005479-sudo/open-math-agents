"""Closed binary fixed-point intervals. Every outward rounding uses Python integers."""
from math import isqrt

SCALE = 1 << 100


def ceildiv(n, d):
    return -((-n) // d)


class Interval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        if isinstance(other, int):
            return Interval(self.lo + other*SCALE, self.hi + other*SCALE)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, int):
            a, b = self.lo*other, self.hi*other
            return Interval(min(a, b), max(a, b))
        products = (self.lo*other.lo, self.lo*other.hi,
                    self.hi*other.lo, self.hi*other.hi)
        return Interval(min(products)//SCALE, ceildiv(max(products), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int):
            assert other > 0
            return Interval(self.lo//other, ceildiv(self.hi, other))
        assert other.lo > 0
        reciprocal = Interval(SCALE**2//other.hi, ceildiv(SCALE**2, other.lo))
        return self * reciprocal

    def decimal(self, digits=9):
        k = 10**digits
        return f"[{self.lo*k//SCALE}/{k}, {ceildiv(self.hi*k, SCALE)}/{k}]"


def rat(n, d=1):
    assert d > 0
    return Interval(n*SCALE//d, ceildiv(n*SCALE, d))


def sqrt_interval(x):
    assert x.lo >= 0
    return Interval(isqrt(x.lo*SCALE), isqrt(x.hi*SCALE) + 1)


def log_near_one(x):
    """Log on [1,2] via 2*atanh((x-1)/(x+1))."""
    assert SCALE <= x.lo <= x.hi <= 2*SCALE
    z = (x - 1)/(x + 1)
    z2, term = z*z, z
    result = term
    for j in range(1, 36):
        term = term*z2
        result += term/(2*j+1)
    # 2*(1/3)^73/(73*(1-1/9)) is less than one binary unit.
    return 2*result + Interval(0, 1)


LOG2 = log_near_one(rat(2))


def log_point(encoded):
    assert encoded > 0
    exponent = encoded.bit_length() - SCALE.bit_length()
    if exponent >= 0:
        mantissa = rat(encoded, SCALE << exponent)
    else:
        mantissa = rat(encoded << (-exponent), SCALE)
    return log_near_one(mantissa) + exponent*LOG2


def log_interval(x):
    return Interval(log_point(x.lo).lo, log_point(x.hi).hi)


def exp_interval(x):
    assert -64*SCALE <= x.lo <= x.hi <= 64*SCALE
    u = x/64
    total = rat(1)
    for j in range(30, 0, -1):
        total = 1 + (u*total)/j
    # e / 31! < 2^-100 for |u| <= 1.
    total += Interval(-1, 1)
    for _ in range(6):
        total = total * total
    return total


def integer_power(x, n):
    assert n >= 0
    result = rat(1)
    while n:
        if n % 2:
            result = result * x
        x = x*x
        n //= 2
    return result


def power(x, numerator, denominator):
    return exp_interval((numerator * log_interval(x))/denominator)


def arctan_reciprocal(d):
    x = rat(1, d)
    term, result = x, x
    for j in range(1, 30):
        term = -term*x*x
        result += term/(2*j+1)
    # The last included term is negative. The alternating error is <2^-100.
    return result + Interval(0, 1)


PI = 16*arctan_reciprocal(5) - 4*arctan_reciprocal(239)


def log_gamma_without_constant(z):
    """Stirling at z>=16, minus 0.5 log(2 pi), with first omitted term as bound."""
    assert z.lo >= 16*SCALE
    value = (z - rat(1, 2))*log_interval(z) - z
    for degree, numerator, denominator in [(1, 1, 12), (3, -1, 360), (5, 1, 1260),
                                           (7, -1, 1680), (9, 1, 1188)]:
        value += rat(numerator, denominator) / integer_power(z, degree)
    bound = rat(691, 360360) / integer_power(z, 11)
    return value + Interval(-bound.hi, 0)


def gamma_ratio(x, y):
    """Gamma(x)/Gamma(y) for the positive arguments used in this certificate."""
    prod = rat(1)
    for j in range(16):
        prod = prod*(y+j)/(x+j)
    return prod * exp_interval(log_gamma_without_constant(x+16) - log_gamma_without_constant(y+16))
