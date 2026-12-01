"""Exact checks for the weighted Gaussian and positive-definite kernel bounds."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

# Each row gives n, maximal largest/mean, q and b in units of 10^-5,
# then (frequency in eighths, positive weight in units of 10^-5).
WITNESSES = [
    (10,"1.03",31716,105584,[(22,225143),(36,30684),(37,50860),(81,5112)]),
    (13,"1.1",39953,138929,[(22,334351),(36,91549),(37,87906),(50,11411),(51,32674),(90,732),(95,630)]),
    (20,"1.25",52859,169395,[(22,67372),(23,378123),(37,20523),(38,250595),(52,6571),(53,76663),(98,4225),(99,6132),(114,5509)]),
    (32,"1.5",67127,214458,[(22,1985),(23,641033),(38,471609),(39,26453),(53,249453),(67,4019),(68,65337),(113,10904),(128,8754),(129,505),(143,2597),(144,58)]),
    (72,"2",93521,299519,[(23,1064798),(37,148924),(38,924142),(52,336879),(53,473234),(67,339862),(68,136988),(81,10202),(82,195792),(96,20795),(97,31145),(142,1972),(144,879)]),
]
SCALE = 10**90

def bessel_upper(x):
    # Globally valid integrated cosine upper polynomial through even index.
    # Use fewer terms for small x. The interval recurrence keeps outward
    # integer rounding even when the intermediate terms are very large.
    terms = max(40, 2*((11*x.numerator + 20*x.denominator - 1)//(20*x.denominator) + 15))
    z = x*x/4
    lo = hi = upper = SCALE
    for j in range(1, terms+1):
        den = z.denominator*j*j
        lo = (lo*z.numerator)//den
        hi = -((-hi*z.numerator)//den)
        upper += hi if j%2==0 else -lo
    return min(F(1), F(upper,SCALE))

def verify_row(n, k, q, b, freq):
    asum = sum(w for f,w in freq)
    curvature = sum(w*f*f/2 for f,w in freq)
    c = (1-F(3,2*n))*k
    @lru_cache(None)
    def gap(r):
        return 1/r**3-c/r-b+q*r*r-sum(w*bessel_upper(f*r) for f,w in freq)
    a,z = F(1,8),F(12)
    assert q>0 and c>0 and b>0 and all(f>0 and w>0 for f,w in freq)
    assert 1/a**3-c/a-b-asum>0 and c*a*a<1
    assert q*z*z-c/z-b-asum>0
    todo=[(a,z)]
    cells=0
    while todo:
        left,right=todo.pop()
        second=12/left**5+2*c/left**3+2*q+curvature
        if min(gap(left),gap(right)) > second*(right-left)**2/8:
            cells+=1
        else:
            assert right-left>F(1,10**7), (n,left,right,gap(left),gap(right))
            mid=(left+right)/2
            todo.extend(((left,mid),(mid,right)))
    def bound(eta):
        return c*(b-(b+asum)*eta)/(2*q)
    h=k/n
    count=1//h
    eta_max=count*h*h+(1-count*h)**2
    assert bound(eta_max)>k*(1-F(3,2*n))
    # The bound using eta<=k/m minus k(1-3/(2m)) is affine in 1/m.
    assert bound(k/(n+1))>k*(1-F(3,2*(n+1))) and bound(0)>k
    print("largest/mean <=",k,"from",n,"bodies:",cells,"intervals")
    return cells

def gaussian_checks():
    # Integrals in the Mellin comparison, written with p=sqrt(y), z=sqrt(eta).
    # The exact identity follows by multiplying out the two polynomial segments.
    for p,z in [(F(19,20),F(1,9)),(F(4,5),F(3,5)),(F(7,10),F(7,10))]:
        assert 0<z<=p<=1
        def part0(v): return 2*(1-z*z)*v
        def part1(v): return F(2,3)*(1-z*z)*v**3
        def middle0(v): return -2*p*p/v-2*z*z*v
        def middle1(v): return 2*p*p*v-F(2,3)*z*z*v**3
        area=part0(p)+middle0(p/z)-middle0(p)
        moment=part1(p)+middle1(p/z)-middle1(p)
        assert area==4*p*(1-z) and moment==F(4,3)*p**3*(1/z-1)
    # Normalized linear radial profile at R=1: density 2(1-r^2)_+/pi.
    assert 2*(1-F(1,2))==1
    moment=2*(F(1,2)-F(1,3))
    l2=4*(1-2*F(1,2)+F(1,3))
    assert moment*l2==F(4,9)
    examples=[([(i,0) for i in range(20)],[3,2,1,4,10]*4),
              ([(0,0),(3,0),(0,4),(3,4)],[1,2,3,4]),
              ([(i*i,2) for i in range(80)],[1,3,1,2]*20)]
    for points,masses in examples:
        m=[F(x,sum(masses)) for x in masses]; eta=sum(w*w for w in m)
        cx=sum(w*x for (x,y),w in zip(points,m))
        cy=sum(w*y for (x,y),w in zip(points,m))
        xx=sum(w*(x-cx)**2 for (x,y),w in zip(points,m))
        yy=sum(w*(y-cy)**2 for (x,y),w in zip(points,m))
        xy=sum(w*(x-cx)*(y-cy) for (x,y),w in zip(points,m))
        I=xx+yy
        shape=4*(xx*yy-xy**2)/I**2
        d1=d3=F(0)
        for i,(x,y) in enumerate(points):
            for j in range(i):
                X,Y=points[j]; d2=(x-X)**2+(y-Y)**2; d=isqrt(d2)
                assert d*d==d2 and d>0
                d1+=2*m[i]*m[j]/d;d3+=2*m[i]*m[j]/d**3
        t=I*d3/d1
        assert 0<=shape<=1 and eta*(1+2*t+shape*t*t)>F(64,729)
    print("Gaussian profile, Mellin comparison and three rational configurations passed.")
    for k in (1,2,4,10):
        k=F(k)
        def excludes(n):
            return n>k and (1+(1-F(3,2*n))*k)**2*(k/n)<=F(64,729)
        n0=int(F(729,64)*k*(k+1)**2)+2
        while excludes(n0-1): n0-=1
        assert excludes(n0) and not excludes(n0-1)
        print("Gaussian alone, largest/mean <=",k,"from",n0)

if __name__=="__main__":
    gaussian_checks()
    total=0
    for n,k,q,b,data in WITNESSES:
        total+=verify_row(n,F(k),F(q,100000),F(b,100000),
                          [(F(f,8),F(w,100000)) for f,w in data])
    print("Combined continuous distance intervals:",total)
