"""Independent rational checks of exclusion counts, grids, and energy enclosures."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


def subsets(n):
    for bits in range(1 << n):
        yield [i for i in range(n) if (bits>>i)&1]


def laws():
    cases=0
    for n in range(3,10):
        for weights in ([n-i for i in range(n)], [2**i for i in range(n)], [1]+[0]*(n-1)):
            p = [F(x,sum(weights)) for x in weights]
            # Direct ordered enumeration, independently of either marginal formula.
            pi = {(i,j):p[i]/(n-1) for i,j in product(range(n),repeat=2) if i!=j}
            assert sum(pi.values())==1
            for j in range(n):
                assert sum(pi.get((i,j),0) for i in range(n))==(1-p[j])/(n-1)
            for E in subsets(n):
                a=sum(p[i] for i in E)
                b=F(len(E),n)
                direct=sum(pi.get((i,j),0) for i in E for j in E)
                assert direct == a*(b-F(1,n))/(1-F(1,n))
                cases += 1
    print("PASS",cases,"ordered same-set probabilities, including N=3 and concentrated first law")


def squared(v):
    return sum(x*x for x in v)


def chord2(v,w):
    return squared([x-y for x,y in zip(v,w)])


def grid(count, root_s, pole):
    # root_s is an exact rational square root of the exponent in this test.
    k = isqrt(count-1)+1
    g=[]
    for j in range(count):
        a,b=divmod(j,k)
        x,y=(F(2*i-k+1,2*k*root_s) for i in (a,b))
        v=x*x+y*y
        g.append((2*x/(1+v),2*y/(1+v),pole*(1-v)/(1+v)))
    return g


def inverse_sqrt_bounds(d2,den=10**14):
    # Directed integer square roots of den²/d² enclose the reciprocal chord.
    k = isqrt((den*den*d2.denominator)//d2.numerator)
    return F(k,den), F(k+1,den)


def grid_checks():
    checked=0
    for m in (1,2,3,4,5,9,10,17,35,64):
        s=25
        g=grid(m,5,-1)
        assert len(set(g))==m
        assert all(squared(v)==1 and v[2] <= -1+F(2,s) for v in g)
        upper=0
        for i,j in combinations(range(m),2):
            _,hi=inverse_sqrt_bounds(chord2(g[i],g[j]))
            upper+=2*hi
            checked+=1
        assert upper <= 32*m*m*5
    print("PASS",checked,"actual grid chord enclosures across ten full or partial grids")


def outward_power_root(q,power,scale=10**18):
    low,high=0,scale
    while high-low>1:
        mid=(high+low)//2
        if F(mid,scale)**power<=q:
            low=mid
        else:
            high=mid
    return F(low,scale),F(high,scale)


def actual_energy(n,s):
    root=isqrt(s)
    crossover=s*root
    k=1 if n<=crossover else n//crossover
    m=n-k
    rpower=F(1,m*crossover) if n<=crossover else F(k,m)**2
    rl,rh=outward_power_root(rpower,s-1)
    north=grid(k,root,1)
    south=grid(m,root,-1)
    den=(n-1)*(k+m*rpower)
    lo,hi=F(0),F(0)
    for points,weight in ((north,2),(south,2*rpower)):
        for v,w in combinations(points,2):
            a,b=inverse_sqrt_bounds(chord2(v,w))
            lo+=weight*a
            hi+=weight*b
    for v in north:
        for w in south:
            dot=sum(a*b for a,b in zip(v,w))
            assert dot<0
            # Distance grows with radius for these opposite directions.
            a,_=inverse_sqrt_bounds(1+rh*rh-2*rh*dot)
            _,b=inverse_sqrt_bounds(1+rl*rl-2*rl*dot)
            lo+=(1+rl*rpower)*a
            hi+=(1+rh*rpower)*b
    bound = (32*(k*k*int(k>1)+m*m*int(m>1)*rpower)*root
             +k*m*(1+rh*rpower)/((1+rl)*(1-F(2,s))))/den
    assert F(1,2)<lo/den<=hi/den<=bound
    return k,lo/den,hi/den


if __name__=="__main__":
    laws()
    grid_checks()
    # s=9 has crossover 27. All five cases use the actual algebraic radius.
    for n in (3,8,27,28,60):
        k,lo,hi=actual_energy(n,9)
        assert hi-lo < F(1,10**12)
        scale=10**10
        print("PASS N =",n,"outer =",k,"true energy in",
              (lo*scale).__floor__(),(hi*scale).__ceil__(),"/",scale)
