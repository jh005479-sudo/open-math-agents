"""Certified full-space directional STFT stability for a two-Gaussian object."""
import json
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
SCALE = 10**52
LAMBDA = Interval.number(9792549112495438761334174334633627390771703698731357, SCALE)
WEIGHTS = (
    -606331581705887055511797272496765871073446796441157,
    22390711319715870224840580088225643019277219048925,
    -160883360766654097991154905880208247477604696313,
    -189456419907860718360159359580213572490806315,
    4875423108965457169411775019139860707407075,
    -5593376658829766728747777160611552297504,
    -58203983404309133752307465964806329194,
    107339578680496845557361323276689724,
    399273606871512432804476585573624,
    -856117086056190451361150550842,
    -1878387711014929216366379609,
    4133203197996286006229923,
    6733871020886387019853,
    -13716079315034106241,
    -19507539642667857,
    33285408615706,
)


def gaussian_unit():
    """The common base exp(-pi/8), enclosed by the alternating Taylor series."""
    term = total = ONE
    step = -PI/8
    assert -DEN < step.lo <= step.hi < 0
    for k in range(1, 65):
        term = term*step/k
        total += term
    return with_remainder(total, term*step/65)


def magnitude(interval):
    return Interval(0, max(abs(interval.lo), abs(interval.hi)))


def main():
    weights = [Interval.number(v, SCALE) for v in WEIGHTS]
    n = len(weights)
    base = gaussian_unit()
    powers = [ONE]
    for _ in range(4*(2*n+1)**2+4):
        powers.append(powers[-1]*base)
    assert powers[4].hi*4 < DEN

    pp = (1-powers[16])/2
    s = 2*ONE/(1+powers[16])
    d = [(-1)**j*powers[4+(2*j+1)**2] for j in range(n+1)]
    # h = p + sum_j w_j v_j. Its norm exceeds one half by triangle inequality.
    assert pp.lo*100 > 49*DEN
    assert sum(magnitude(w).hi for w in weights)*10 < DEN
    ph = pp+sum(w*v for w,v in zip(weights,d))
    residual = magnitude(s*ph-LAMBDA)
    for j in range(n):
        beta = 8*ONE/(PI*(4+(2*j+1)**2))
        row = [(powers[4*(j-k)**2]-powers[4*(j+k+1)**2])/2 for k in range(n)]
        vh = d[j]+sum(w*v for w,v in zip(weights,row))
        residual += magnitude(beta*vh+LAMBDA*weights[j])

    # For j >= n every omitted Gaussian decays by a factor < 1/4 per step.
    # beta_j decreases for j >= n and each ||v_j|| is at most one.
    tail = magnitude(d[n])+sum(magnitude(w)*powers[4*(n-k)**2]/2 for k,w in enumerate(weights))
    beta_n = 8*ONE/(PI*(4+(2*n+1)**2))
    residual += 2*beta_n*tail
    # dist(lambda,spec(L)) <= ||(L-lambda)h||/||h||. The unique positive
    # eigenvalue is the spectral point in this interval.
    error = 2*residual.hi
    assert error*10**38 < DEN
    top = LAMBDA+Interval(-error,error)
    assert top.lo*10 > 9*DEN and top.hi < DEN
    constant = (2*ONE/(1-top)).sqrt()
    low_text = "9.81877592920030487536663400054540651"
    high_text = "9.81877592920030487536663400054540652"
    scale = 10**35
    lo = int(low_text.replace(".", ""))
    hi = int(high_text.replace(".", ""))
    assert hi == lo + 1 and len(low_text.split(".")[1]) == 35
    assert lo*DEN < constant.lo*scale and constant.hi*scale < hi*DEN
    print("spectral error strictly less than 1e-38, full-space interval width 1e-35")
    print(json.dumps({"interval": [low_text, high_text]}))


if __name__ == "__main__":
    main()
