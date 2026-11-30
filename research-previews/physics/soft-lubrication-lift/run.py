"""Verify a rational enclosure of the maximum Winkler-foundation lift."""
from fractions import Fraction
from math import isqrt
import json


DEN = 1 << 60


class Interval:
    """Endpoints are integers in units of 2^-60; every operation rounds outward."""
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

    def hull(self, other):
        return Interval(min(self.lo,other.lo),max(self.hi,other.hi))

    def square(self):
        a,b = self.lo**2,self.hi**2
        low = 0 if self.lo <= 0 <= self.hi else min(a,b)
        return Interval(low//DEN, -((-max(a,b))//DEN))


def atan_small(x):
    """Alternating series through x^19 with the first omitted term as a radius."""
    assert max(abs(x.lo),abs(x.hi))*2 < DEN
    x2 = x.square()
    term = x
    total = x
    for k in range(1,10):
        term = -term*x2
        total += term/(2*k+1)
    remainder = term*x2/21
    radius = max(abs(remainder.lo),abs(remainder.hi))
    return total + Interval(-radius,radius)


QUARTER_PI = 4*atan_small(Interval.number(1,5))-atan_small(Interval.number(1,239))


def global_envelope(c):
    a = (c-1).sqrt()
    b = (3*c/2-1).sqrt()
    # theta = arctan(1/b), reduced to a short alternating series.
    theta = QUARTER_PI + atan_small((1-b)/(1+b))
    den = 1+b.square()
    sin2 = 2*b/den
    sin4 = 4*b*(b.square()-1)/den.square()
    integral = ((4-3*c)*theta/8 + (c-1)*sin2/4 - c*sin4/32)
    first_moment = Interval.number(2,9)/c
    return 6*(a*integral + first_moment) + 8*(a*b+b.square()/2)/(9*c.square())


def check_global():
    # For c>=3, the analytic 38/(9c) upper bound is < 1.8762.
    assert Fraction(38,27) < Fraction(18762,10000)
    pending = [Interval(DEN,3*DEN)]
    count = 0
    while pending:
        box = pending.pop()
        # The argument of atan is safely reduced on boxes of c-width <= 1/8.
        if box.hi-box.lo <= DEN//8 and global_envelope(box).hi*10000 < 18762*DEN:
            count += 1
        else:
            middle = (box.hi+box.lo)//2
            assert box.lo < middle < box.hi
            pending.extend((Interval(box.lo,middle),Interval(middle,box.hi)))
    print('Global flux intervals verified:',count)


def rhs_data(x, p, c):
    height = 1+x.square()+2*p
    assert height.lo > 0
    reciprocal = Interval.number(1)/height
    cube = reciprocal.square()*reciprocal
    f = 6*(height-c)*cube
    f_h = 6*(3*c-2*height)*cube*reciprocal
    return height,reciprocal,cube,f,f_h


def second(x, p, c):
    _,_,_,f,f_h = rhs_data(x,p,c)
    return f,f_h*(2*x+2*f)


def validated_step(x, p, h, c):
    # Enclose p on the whole cell by a first-crossing test. Order preservation
    # lets the Taylor endpoint computation use the two point initial values.
    width = 8*max(abs(h.lo),abs(h.hi))
    tube = Interval(p.lo-width,p.hi+width)
    cell = x.hull(x+h)
    height,inv,cube,f,f_h = rhs_data(cell,tube,c)
    assert max(abs(f.lo),abs(f.hi)) < 8*DEN
    speed = 2*cell+2*f
    f_hh = 36*(height-2*c)*cube*inv.square()
    third = f_hh*speed.square() + f_h*(2+2*f_h*speed)
    h2 = h.square()
    remainder = h2*h*third/6
    images = []
    for value in (p.lo,p.hi):
        singleton = Interval(value,value)
        fp,fpp = second(x,singleton,c)
        images.append(singleton+h*fp+h2*fpp/2+remainder)
    return Interval(images[0].lo,images[1].hi)


def shoot(c, side, radius=40, resolution=1024):
    # x runs on a dyadic grid. Both tails are enclosed analytically.
    h = Interval.number(-side,resolution)
    x = Interval.number(side*radius)
    leading = Interval.number(2,radius**3)
    correction = Interval.number(36,5*radius**5)
    p = (leading-correction).hull(leading) * (-side)
    values = []
    for n in range(radius*resolution+1):
        if n % (resolution//64) == 0:
            values.append(p)
        if n != radius*resolution:
            p = validated_step(x,p,h,c)
            x += h
    return values if side < 0 else values[::-1]


def check_local():
    low_c = Interval.number(19765845,10000000)
    high_c = Interval.number(19765855,10000000)
    low_left, low_right = shoot(low_c,-1),shoot(low_c,1)
    high_left, high_right = shoot(high_c,-1),shoot(high_c,1)
    assert low_left[-1].lo > low_right[0].hi
    assert high_left[-1].hi < high_right[0].lo
    # Each pair brackets the matched c by scalar ODE comparison. At x=0
    # both independent one-sided enclosures hold, so intersect those two.
    left = [a.hull(b) for a,b in zip(low_left,high_left)]
    right = [a.hull(b) for a,b in zip(low_right,high_right)]
    middle = Interval(max(left[-1].lo,right[0].lo),min(left[-1].hi,right[0].hi))
    nodes = left[:-1]+[middle]+right[1:]
    # Cauchy--Schwarz on each 1/64-length subinterval of [-40,40].
    bound = sum(64*(b-a).square().lo for a,b in zip(nodes,nodes[1:]))
    print('Lower energy certificate:',str(Fraction(bound,DEN)))
    assert bound*100000 > 51870*DEN

    # Local upper estimate via the Lipschitz variance bound on p'. The
    # endpoint differences and a bound for max |p''| control each panel.
    c = low_c.hull(high_c)
    h = Interval.number(1,64)
    zero_h = Interval(0,h.hi)
    upper = Interval.number(72,7*40**7).hi
    for i,(a,b) in enumerate(zip(nodes,nodes[1:])):
        x = Interval.number(i-40*64,64)
        cell = x.hull(x+h)
        tube = Interval(a.lo-8*h.hi,a.hi+8*h.hi)
        _,_,_,f,_ = rhs_data(cell,tube,c)
        assert max(abs(f.lo),abs(f.hi)) < 8*DEN
        tube = a + zero_h*f
        _,fpp = second(cell,tube,c)
        variance = h.square()*h*fpp.square()/12
        upper += 64*(b-a).square().hi + variance.hi
    print('Upper energy certificate at eta=2:',str(Fraction(upper,DEN)))
    assert upper*100000 < 51897*DEN


if __name__=='__main__':
    check_global()
    check_local()
    print(json.dumps({'interval':['0.5187','1.8762']}))
