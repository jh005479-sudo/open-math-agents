"""Exact integer-directed benchmark for block-size-two real-Haar recovery."""
from functools import lru_cache
import sys
from math import comb, isqrt
from fractions import Fraction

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
    for k in range(1, 270):
        power = power * factor
        total += power / (2*k + 1)
    return with_remainder(total, power * factor / 541)


PI = 16*arctan_reciprocal(5) - 4*arctan_reciprocal(239)
ROOT_PI = PI.sqrt()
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


def add_symmetric(value, radius):
    return Interval(value.lo - radius, value.hi + radius)


def unsigned_convolution(a, b, size):
    # Put each coefficient in a base 2^(8*width) digit.  No convolution
    # coefficient reaches the digit base, so one integer product is exact.
    max_a, max_b = max(a), max(b)
    if not max_a or not max_b:
        return [0]*size
    width = ((min(len(a),len(b))*max_a*max_b).bit_length()+7)//8
    aa = int.from_bytes(b"".join(x.to_bytes(width,"little") for x in a),"little")
    bb = int.from_bytes(b"".join(x.to_bytes(width,"little") for x in b),"little")
    data = memoryview((aa*bb).to_bytes(width*(len(a)+len(b)),"little"))
    return [int.from_bytes(data[i*width:(i+1)*width],"little") for i in range(size)]


def convolution(a, b, size):
    # Centers and radii are integers in units of 1/DEN. Offset signs in the
    # center product; bound the three radius terms before the final division.
    av = [(x.lo+x.hi)//2 for x in a]
    bv = [(x.lo+x.hi)//2 for x in b]
    ra = [x.hi-y for x,y in zip(a,av)]
    rb = [x.hi-y for x,y in zip(b,bv)]
    sa, sb = max(0,-min(av)), max(0,-min(bv))
    center = unsigned_convolution([x+sa for x in av], [x+sb for x in bv],size)
    first = unsigned_convolution([abs(x) for x in av],rb,size)
    second = unsigned_convolution(ra,[abs(y) for y in bv],size)
    both = unsigned_convolution(ra,rb,size)
    result = []
    pa = pb = 0
    for j in range(size):
        pa += av[j]
        pb += bv[j]
        value = center[j] - sa*pb - sb*pa - (j+1)*sa*sb
        error = first[j]+second[j]+both[j]
        result.append(Interval((value-error)//DEN,-((-(value+error))//DEN)))
    return result


def inv_sqrt_coefficients(h, degree):
    coeff = [ONE]
    for i in range(1, degree+1):
        coeff.append(-h*coeff[-1]*(2*i-1)/(2*i))
    return coeff


def base_orthants(s, largest, panels):
    """Integrate the Plackett recurrence from infinity down to s on rigorous complex disks."""
    if largest < 2:
        return [ONE, ONE/2][:largest+1]
    half = Fraction(largest, 2)
    step = 1/((s+half)*panels)
    initial = [Interval.number(1, 2**k) for k in range(largest+1)]
    zero = Interval.number(0)
    for panel in range(panels):
        start = panel*step
        eta = half*step/(1-half*start)
        radius = (1+1/eta)/2
        magnitudes = [Fraction(1), Fraction(1,2)]
        for k in range(2, largest+1):
            kernel = comb(k,2)*step/(6*(1-half*start)**2*(1-eta*radius)**2)
            magnitudes.append(Fraction(initial[k].hi, DEN)+radius*kernel*magnitudes[k-2])
        degree = 8
        while max(magnitudes)*radius**(-degree)/(radius-1) > Fraction(1,10**(24+2*largest)):
            degree += 8
        previous = [[initial[k]]+[zero]*degree for k in (0,1)]
        next_initial = initial[:2]
        for k in range(2, largest+1):
            z0, z1, z2 = k-1-half, k-2-half, k-half
            a, b, c = [F(z*step/(1+z*start)) for z in (z0,z1,z2)]
            factor = -F(comb(k,2)*step/(1+z0*start))/(2*PI*F((1+z1*start)*(1+z2*start)).sqrt())
            left = inv_sqrt_coefficients(b, degree)
            right = inv_sqrt_coefficients(c, degree)
            paired = convolution(left, right, degree)
            kernel = []
            for coeff in paired:
                kernel.append(coeff - (a*kernel[-1] if kernel else zero))
            image = convolution(kernel, previous[k%2], degree)
            coeffs = [initial[k]] + [factor*y/(j+1) for j,y in enumerate(image)]
            tail = magnitudes[k]*radius**(-degree)/(radius-1)
            next_initial.append(add_symmetric(sum(coeffs, zero), F(tail).hi))
            previous[k%2] = coeffs
        initial = next_initial
        if panels > 1:
            print(f"orthant panel {panel+1}/{panels} passed at degree {degree}", flush=True)
    return initial


@lru_cache(maxsize=None)
def ray_integral(m,t):
    # Integral of a^m exp(-t*a^2/2) over the positive axis.
    value = (PI/(2*t)).sqrt() if m%2 == 0 else ONE/t
    for j in range(m%2+2,m+1,2):
        value = value*(j-1)/t
    return value


def probabilities(n,s,codims,panels=1):
    q = n-s
    shift = 2*s-1
    largest = min(q, max(0,max(codims)-1-shift))
    orthants = base_orthants(s, largest, panels)
    coefficients = {}
    v = [Interval.number(0) for _ in range(2*q+1)]
    for k in range(largest+1):
        coefficients[k,0] = ipower((2*PI).sqrt(), k)*(Interval.number(s,s+k)).sqrt()*orthants[k]
        for l in range(k):
            value = (s+l)*coefficients[k-1,l]
            if l:
                value -= l*coefficients[k,l-1]
            coefficients[k,l+1] = value/(s+k)
        for l in range(k+1):
            angle = sum(((-1)**i*comb(q-k,i)*ray_integral(k-l,s+k+i)
                         for i in range(q-k+1)), Interval.number(0))
            assert angle.lo > 0 and coefficients[k,l].lo > 0
            term = (comb(q,k)*comb(k,l)*(s+k) * coefficients[k,l] * angle)/(2*PI*s).sqrt()
            v[k+l] += term
    return {r:2*sum((v[j] for j in range(r-1-shift,-1,-2)),Interval.number(0)) for r in codims}


def text(value,places=9):
    fac = 10**places
    low = value.lo*fac//DEN
    high = -((-value.hi*fac)//DEN)
    assert high-low <= 1
    return f"[{low},{high}]/10^{places}"


def width():
    integer = 11054389530334209572717137406608927505390927
    den = 10**43
    ll, rr = F(Fraction(integer,den)), F(Fraction(integer+1,den))
    for a, left in ((ll,True),(rr,False)):
        e, h = tails(a)
        rho = h/(2*a+h)
        objective = rho*(1-a.square())+(1-rho)*e
        assert objective.lo > QUARTER.hi if left else objective.hi < QUARTER.lo
    a = Interval(ll.lo,rr.hi)
    e, h = tails(a)
    rho = h/(2*a+h)
    g = e-a*h
    fourth = 2*(1+a.square())*e-a*(3+2*a.square())*h
    v = rho*(1+2*a.square())+(1-rho)*(fourth-g.square())
    sigma2 = 4*(v-QUARTER)
    width = sigma2.sqrt()/(2*(1+a.square()-g))
    print("critical conic variance per block",text(sigma2,14))
    print("one-standard-deviation support width per sqrt(n)",text(width,14))
    assert 13935746677796*DEN < width.lo*10**14 <= width.hi*10**14 < 13935746677797*DEN


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    if len(sys.argv) == 2 and sys.argv[1] == "--large":
        for n, s, panels, expected in ((128,11,6,554894204), (256,22,8,549615827)):
            probability = probabilities(n,s,[n//2],panels)[n//2]
            assert expected*DEN < probability.lo*10**9 <= probability.hi*10**9 < (expected+1)*DEN
            print(f"(n,s,real equations)=({n},{s},{n//2}):",text(probability),flush=True)
        return
    if len(sys.argv) != 1:
        raise SystemExit("usage: python3 -I -S -B check.py [--large]")
    width()
    forecasts = {
        (2,1): [2,3], (4,1): [2], (12,1): [6], (12,2): [6],
        (18,6): list(range(16,26)), (32,2): [16], (32,3): [16],
        (64,5): [32], (64,6): [32],
    }
    for (n,s), rs in forecasts.items():
        for r, probability in probabilities(n,s,rs,3 if n >= 32 else 1).items():
            print(f"(n,s,real equations)=({n},{s},{r}):",text(probability))
            if (n,s,r) == (2,1,2):
                target = 1-ONE/Interval.number(2).sqrt()
                assert probability.lo <= target.hi and target.lo <= probability.hi


if __name__ == '__main__':
    main()
