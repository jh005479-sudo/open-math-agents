"""Exact tilted-plane protocol constants and independent finite complex quadrature."""
from fractions import Fraction as F
from itertools import product

ETA = F(40, 49)
PHYSICAL = (4, 21)
VIRTUAL = ((6, 13), (7, 15))


def direction(pair):
    p, q = pair
    return F(q*q-p*p, q*q+p*p), F(2*p*q, q*q+p*p)


def coefficients(virtual):
    """Coefficients of X, trace(X) I, T(X) from the sector expansion."""
    h, k = direction(PHYSICAL)
    g, l = direction(virtual)
    a, d = k*l, h*g-1
    c = (3*h*h-1)/2
    f = (1+d+d*d/6, a*(1+d/2), a*a, d*d/6, g*g*k*k/2, h*h*l*l/2)
    q = (a*a/6, h*g*a/2, a*a, 1-(k*k+l*l)/2+a*a/6,
         k*k*(1-l*l/2), l*l*(1-k*k/2))

    def convert(values):
        qq, off, pp, rq, rp, pq = values
        return (qq+2*off, rq+rp+pq, qq-2*off+pp+rq-rp-pq)

    first = (c/3, (1-c)/9, 0)
    out = tuple(u+ETA*x/3+(1-ETA)*y/6
                for u, x, y in zip(first, convert(f), convert(q)))
    assert out[0]+3*out[1]+out[2] == 1

    # Independent expressions from superoperator trace and a diagonal entry
    # on an orthonormal seed frame.
    overlap = h*g+k*l
    supertrace = (1+8*c)/3+ETA*(1+overlap)**2+(1-ETA)*(1+overlap**2)/2
    diagonal = h*h/3+ETA/3*(a*a+2*h*g+2*(1-h*g)**2/3)
    diagonal += (1-ETA)/6*(5*a*a/3+2-k*k-l*l)
    assert supertrace == 9*out[0]+3*out[1]+3*out[2]
    assert diagonal == sum(out)
    return out, f, q


# Gaussian integers are stored as pairs. A single common denominator for each
# flag or isometry keeps the independent matrix replay entirely integral.
def add(x,y):
    return (x[0]+y[0],x[1]+y[1])


def mul(x,y):
    return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])


def conj(x):
    return (x[0],-x[1])


def scale(n,x):
    return (n*x[0],n*x[1])


def unit_circle():
    return ((1,0),(0,1),(-1,0),(0,-1))


def tangents():
    # Endpoints with total mass 239/864 and interior with mass 625/864.
    # Their uniform mixture at z = 0, 1 or z = 9/25, 16/25 has E z = 1/2
    # and E z^2 = 1/3. Phase averaging supplies the complex moments.
    mid = F(625,864)
    assert (1-mid)/2+mid*F(9**2+16**2,2*25**2)==F(1,3)
    for (u,v), w in (((5,0),1-mid),((0,5),1-mid),
                      ((3,4),mid),((4,3),mid)):
        for phase, relative in product(unit_circle(),repeat=2):
            yield w/32, (scale(u,phase), scale(v,mul(phase,relative)))


def raw_check(virtual, fs, gs):
    """Check all 81 complex matrix entries of both conditional maps at p=e0."""
    h,k=direction(PHYSICAL)
    g,l=direction(virtual)
    # Reconstruct a common denominator even for nonprimitive input ratios.
    hd=PHYSICAL[0]**2+PHYSICAL[1]**2
    gd=virtual[0]**2+virtual[1]**2
    hn,kn,gn,ln=(int(n) for n in (h*hd,k*hd,g*gd,l*gd))
    vden=25*hd*gd
    denq=25*hd*hd
    denr=25*gd*gd
    keys=list(product(range(3),repeat=4))
    observed=[[(0,0) for _ in keys] for _ in range(2)]
    total=0
    for weight, tangent in tangents():
        # Write each distribution weight as an integer divided by 27648.
        weight*=27648
        assert weight.denominator==1
        weight=int(weight)
        total+=weight
        u=((0,0),)+tangent
        wy=tuple((5*hn,0) if i==0 else scale(kn,u[i]) for i in range(3))
        wz=tuple((5*gn,0) if i==0 else scale(ln,u[i]) for i in range(3))
        vy=tuple((-5*kn,0) if i==0 else scale(hn,u[i]) for i in range(3))
        vz=tuple((-5*ln,0) if i==0 else scale(gn,u[i]) for i in range(3))
        def project_complement(y,den):
            return [[add((den*int(i==j),0),scale(-1,mul(y[i],conj(y[j]))))
                     for j in range(3)] for i in range(3)]
        q=project_complement(wy,denq)
        r=project_complement(wz,denr)
        v=[[add(mul(vz[i],conj(vy[j])), scale(hd*gd,
                add((25*int(i==j and i!=0),0),scale(-1,mul(u[i],conj(u[j]))))))
            for j in range(3)] for i in range(3)]
        for idx,(i,j,s,t) in enumerate(keys):
            for obs,z in ((observed[0],mul(conj(v[i][s]),v[j][t])),
                          (observed[1],mul(r[j][i],q[s][t]))):
                obs[idx]=add(obs[idx],scale(weight,z))
    assert total==27648
    for row,coeffs,den in zip(observed,(fs,gs),(vden**2,denq*denr)):
        qq,off,pp,rq,rp,pq=coeffs
        for idx,(i,j,s,t) in enumerate(keys):
            match=int(i==s and j==t)
            predicted=match*(qq*int(i>0 and j>0)+off*int((i==0)!=(j==0)))
            if i==j and s==t:
                predicted+=(pp if i==0 and s==0 else
                            pq if i==0 else rp if s==0 else rq)
            assert row[idx]==(predicted*total*den,0)


def main():
    assert 3*ETA**2<2
    first,second=[coefficients(x) for x in VIRTUAL]
    for angle,(_,f,g) in zip(VIRTUAL,(first,second)):
        raw_check(angle,f,g)
    a,b=first[0],second[0]
    assert a[2]>0>b[2]
    mix=-b[2]/(a[2]-b[2])
    final=tuple(mix*x+(1-mix)*y for x,y in zip(a,b))
    vis=final[0]
    assert final==(vis,(1-vis)/3,0)
    assert F(56466,100000)<vis<F(56467,100000)
    print('mixture =',mix)
    print('visibility =',vis)
    print('Both channel decompositions and all 324 complex matrix entries passed.')


if __name__=='__main__':
    main()
