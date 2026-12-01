"""Exact cylinder measures for five consecutive letters of two Beatty words."""
from functools import cmp_to_key
from itertools import product
from math import isqrt

def sign(a,b,d):
    if a==0: return (b>0)-(b<0)
    if b==0 or (a>0)==(b>0): return (a>0)-(a<0)
    return ((a*a*d>b*b)-(a*a*d<b*b))*(1 if a>0 else -1)

def cylinders(d):
    # endpoints are {-j/sqrt(d)}, including zero and the right-hand endpoint one.
    points=[(0,0)]+[(1+isqrt(j*j//d),-j) for j in range(1,6)]+[(1,0)]
    points.sort(key=cmp_to_key(lambda p,q:sign(p[0]-q[0],p[1]-q[1],d)))
    cells=[]
    for (a,b),(c,e) in zip(points,points[1:]):
        # Evaluate at the midpoint via exact comparisons; both floor arguments are nonnegative.
        def floor_at(j):
            t=a+c
            u=b+e+2*j
            return max(k for k in range(10) if sign(t-2*k,u,d)>=0)
        word=[floor_at(j+1)-floor_at(j) for j in range(5)]
        assert all(n in (0,1) for n in word)
        cells.append((word,(c-a,e-b)))
    return cells

def main():
    mass=[[0]*4 for _ in range(5)]
    for (left,(a,b)),(right,(c,e)) in product(cylinders(2),cylinders(3)):
        hits=[k for k,(u,v) in enumerate(zip(left,right)) if u*v]
        if hits and hits[0]==0:
            assert len(hits)>=2
            g=hits[1]
            for i,v in enumerate((a*c,b*c,a*e,b*e)): mass[g][i]+=v
    assert [sum(c) for c in zip(*mass)] == [0,0,0,1]
    assert [sum(k*v[i] for k,v in enumerate(mass)) for i in range(4)] == [1,0,0,0]
    for k in range(1,5): print(k,mass[k])
if __name__=='__main__':main()
