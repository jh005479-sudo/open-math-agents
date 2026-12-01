"""Exact closed forms and direct positive radial brackets used to check the flux integration."""
from fractions import Fraction
from itertools import product
from math import comb, factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from arithmetic import DEN, F, ONE, PI, Interval
from verify import calculate

def radial(s, q, cells):
    # The numerator and denominator increase separately on each box. All masses
    # refer to the q-1 independent ratios after the largest radius is integrated.
    dim = q-1
    scale = 10**18
    factor = factorial(q)*2**(q-1)*s**q*cells**2
    low = high = 0
    for point in product(range(cells), repeat=dim):
        far = tuple(x+1 for x in point)
        lower_product = upper_product = 1
        for u, v in zip(point, far):
            lower_product *= u
            upper_product *= v
        den_low = s*(cells*cells+sum(x*x for x in point))+(cells+sum(point))**2
        den_high = s*(cells*cells+sum(x*x for x in far))+(cells+sum(far))**2
        low += scale*factor*lower_product // den_high**q
        high -= (-scale*factor*upper_product) // den_low**q
    return Fraction(low,scale), Fraction(high,scale)



def next_after_minimum(n,s):
    # acos(1/(s+1))=pi/2-atan(1/sqrt(s(s+2))). The alternating tail has decreasing terms.
    root=Interval.number(s*(s+2)).sqrt()
    u=ONE/root
    step=-u.square()
    power=u
    angle=u
    for i in range(1,120):
        power=step*power
        angle+=power/(2*i+1)
    tail=power*step/241
    angle=Interval(angle.lo+min(0,tail.lo),angle.hi+max(0,tail.hi))
    harmonic=sum((F(Fraction(1,i)) for i in range(s+2,n+1)), Interval.number(0))
    return (s+1)*(ONE+root*(PI/2-angle)*harmonic/2)/comb(n,s)

def main():
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    for n,s,m in ((4,1,1),(7,3,3),(7,1,2),(8,1,2),(12,2,3),(16,3,4)):
        actual,_,_=calculate(n,s,m)
        reference=Interval.number(1,comb(n,s)) if m==s else next_after_minimum(n,s)
        assert actual.lo<=reference.lo<=reference.hi<=actual.hi
        print((n,s,m),'closed form enclosed',flush=True)
    # Here q=4 or 5. These examples lie outside both m=s and m=s+1.
    for s,q,cells in ((2,4,64),(3,5,24)):
        n=s+q
        a,b=radial(s,q,cells)
        p,r=radial(s,q-1,cells)
        # The diagonal term carries the negative coefficient for q>2.
        f=Fraction(q*(n+1),2*n)
        lower=(1-Fraction(q,2))*b+f*p
        upper=(1-Fraction(q,2))*a+f*r
        actual,_,_=calculate(n,s,n-2)
        assert 1-upper<Fraction(actual.lo,DEN)<=Fraction(actual.hi,DEN)<1-lower
        assert upper-lower<Fraction(1,5)
        print((n,s,n-2),'direct positive radial bracket contains full result',flush=True)

if __name__=='__main__':
    main()
