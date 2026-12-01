"""Exact real tangent averages and the primal/dual qutrit simplex witness."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product

ETA = F(433,500)
TILT = (8,41)
VIRTUAL = ((9,25),(4,11))
I = [[F(i == j) for j in range(3)] for i in range(3)]
P = [[F(i == j == 0) for j in range(3)] for i in range(3)]
Q = [[I[i][j]-P[i][j] for j in range(3)] for i in range(3)]


def direction(p):
    a,b = p
    return F(b*b-a*a,b*b+a*a), F(2*a*b,b*b+a*a)


def coeff(virtual):
    h,k = direction(TILT)
    g,l = direction(virtual)
    s,d = k*l,h*g-1
    f = (1+d+d*d/4,s*(1+d/2+h*g/2),s*s,d*d/8,g*g*k*k/2,h*h*l*l/2)
    r = (s*s/4,h*g*s,s*s,1-(k*k+l*l)/2+s*s/8,
         k*k*(1-l*l/2),l*l*(1-k*k/2))
    def collected(b):
        a,b0,c,e,g,j=b
        return (a+2*b0,e+g+j,a-2*b0+c+e-g-j)
    first=(3*h*h-1)/2
    c=tuple(z+ETA*x/3+(1-ETA)*y/6
            for z,x,y in zip((first/3,(1-first)/9,0),collected(f),collected(r)))
    assert c[0]+3*c[1]+c[2] == 1
    return c,f,r


def outer(a,b):
    return [[x*y for y in b] for x in a]


def lin(*terms):
    return [[sum(c*M[i][j] for c,M in terms) for j in range(3)] for i in range(3)]


def moments():
    # Each listed permutation and sign choice gets the displayed weight.
    mid = F(625,1152)
    for x,y,q in [(5,0,1-mid),(0,5,1-mid),(3,4,mid),(4,3,mid)]:
        for a,b in product((1,-1),repeat=2):
            yield q/8, (F(0),F(a*x,5),F(b*y,5))


def avg_matrix(virtual, fs, gs):
    h,k = direction(TILT)
    g,l = direction(virtual)
    p = [1,0,0]
    obs = {pair:[lin((0,I)),lin((0,I))] for pair in combinations_with_replacement(range(3),2)}
    for w,u in moments():
        y=[h*a+k*b for a,b in zip(p,u)]
        z=[g*a+l*b for a,b in zip(p,u)]
        yt=[-k*a+h*b for a,b in zip(p,u)]
        zt=[-l*a+g*b for a,b in zip(p,u)]
        V=lin((1,outer(zt,yt)),(1,Q),(-1,outer(u,u)))
        Y=lin((1,I),(-1,outer(y,y)))
        Z=lin((1,I),(-1,outer(z,z)))
        for (i,j),(ff,gg) in obs.items():
            x=outer(V[i],V[j])
            if i!=j:
                x=lin((1,x),(1,outer(V[j],V[i])))
            for r,s in product(range(3),repeat=2):
                ff[r][s]+=w*x[r][s]
                gg[r][s]+=w*Z[i][j]*Y[r][s]*(1+(i!=j))
    for (i,j),raw in obs.items():
        for row,b in zip(raw,(fs,gs)):
            for r,s in product(range(3),repeat=2):
                matches=int((r,s)==(i,j) or (r,s)==(j,i))
                v=matches*(b[0] if i>0 else b[1] if j>0 else 0)
                if i==j and r==s:
                    v+=b[2] if i==0 and r==0 else b[5] if i==0 else b[4] if r==0 else b[3]
                assert row[r][s]==v


def simplex():
    rays = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
    effects = [lin((F(1,4),outer(s,s))) for s in rays]
    tally = [lin((0,I)) for _ in range(4)]
    for omitted in range(4):
        onb=[]
        for i in range(4):
            if i==omitted:
                continue
            w=[F(3*a-b,6) for a,b in zip(rays[i],rays[omitted])]
            onb.append(w)
            # Squared normalized ray overlap equals 25/27.
            assert sum(a*b for a,b in zip(rays[i],w))**2 / 3 == F(25,27)
            tally[i]=lin((1,tally[i]),(F(1,4),outer(w,w)))
        assert lin(*[(1,outer(w,w)) for w in onb]) == I
    assert all(t==lin((F(8,9),e),(F(1,36),I)) for t,e in zip(tally,effects))


def main():
    assert 4*ETA*ETA < 3
    pts=list(moments())
    assert sum(w for w,_ in pts)==1
    assert sum(w*x[1]**2 for w,x in pts)==F(1,2)
    assert sum(w*x[1]**4 for w,x in pts)==F(3,8)
    assert sum(w*x[1]**2*x[2]**2 for w,x in pts)==F(1,8)
    cs = []
    for v in VIRTUAL:
        c,f,g=coeff(v)
        avg_matrix(v,f,g)
        cs.append(c)
    A,B=cs
    assert A[2]>0>B[2]
    mix = -B[2]/(A[2]-B[2])
    final=tuple(mix*a+(1-mix)*b for a,b in zip(A,B))
    vis=final[0]
    assert final == (vis,(1-vis)/3,0)
    assert vis == F(46830944833303027454356302,71985696483471947771340625)
    assert mix == F(144230512894338092,189123429813474629)
    assert F(65055,100000)<vis<F(65056,100000)
    simplex()
    print('Real-plane mixture weight',mix)
    print('Real qutrit universal visibility',vis)
    print('216 real matrix entries, four simplex bases and 12 overlaps verified.')


if __name__=='__main__':
    main()
