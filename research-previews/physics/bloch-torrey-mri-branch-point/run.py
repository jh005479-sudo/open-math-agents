"""Validated axisymmetric Neumann spectral and resolvent certificate."""
import json
import cmath
from fractions import Fraction as F
from math import comb, isqrt
from functools import lru_cache
import os
for variable in ("OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS","OMP_NUM_THREADS"):
    os.environ[variable]="1"
import numpy as np

RADIAL_BITS = 190
U = 1 << RADIAL_BITS
N = 65
B = 1 << 28
C = 1 << 12
LOW = F(5619,1000)
HIGH = F(5626,1000)
CUTOFF = 100


def ceil(n,d):
    return -((-n)//d)


def interval(x):
    v = F(x)*U
    return v.numerator//v.denominator, ceil(v.numerator,v.denominator)


def point_value(x):
    return (x*U,x*U)


def add(a,b):
    return a[0]+b[0], a[1]+b[1]


def sub(a,b):
    return a[0]-b[1], a[1]-b[0]


def mul(a,b):
    v = [x*y for x in a for y in b]
    return min(v)//U, ceil(max(v),U)


def divint(a,d):
    return a[0]//d, ceil(a[1],d)


def inverse(a):
    assert a[0]>0
    return U*U//a[1], ceil(U*U,a[0])


def sqrt_iv(a):
    assert a[0]>=0
    return isqrt(a[0]*U), isqrt(a[1]*U)+1


def magnitude(a):
    return max(-a[0],a[1])


def rational_series(l,count):
    p=[F(1)]
    for k in range(1,count+1):
        p.append(-p[-1]/(2*k*(2*l+2*k+1)))
    return p


def halves(values):
    row=values
    left,right=[row[0]],[row[-1]]
    while len(row)>1:
        row=[(a+b)//2 for a,b in zip(row,row[1:])]
        left.append(row[0]); right.append(row[-1])
    return left,right[::-1]


def neumann_roots(l):
    # For l=0 remove the known zero of the Neumann determinant at E=0.
    offset=int(l==0)
    coeff=rational_series(l,N+offset+1)
    c=[(l+2*(k+offset))*coeff[k+offset] for k in range(N+2)]
    # Twice the first omitted absolute term bounds both the tail and, with
    # the indicated derivative factor, its first derivative over [0,100].
    tail=abs(c[N+1])*CUTOFF**(N+1)
    assert 2*tail*U<1 and 2*tail*F(N+1,CUTOFF)*U<1
    assert F(CUTOFF*(N+4)**2,2*(N+2)*(2*(N+2)+1)*(N+1)**2)<F(1,2)
    controls=[]
    for i in range(N+1):
        value=sum(c[k]*CUTOFF**k*F(comb(i,k),comb(N,k)) for k in range(i+1))*U
        controls.append(value.numerator//value.denominator)
    roots=[]
    stack=[(controls,0,0)]
    while stack:
        v,left_index,depth=stack.pop()
        err=1+depth*N
        if min(v)>1 or max(v)+err< -1:
            continue
        if depth==105:
            sign1=v[0]>1 and v[-1]+err< -1
            sign2=v[0]+err< -1 and v[-1]>1
            assert sign1 or sign2
            # Derivatives of a Bernstein polynomial on this subinterval
            # have controls N times first differences divided by its width.
            deltas=[b-a for a,b in zip(v,v[1:])]
            assert min(deltas)>err+1 or max(deltas)<-err-1
            lo=F(CUTOFF*left_index,2**depth)
            hi=F(CUTOFF*(left_index+1),2**depth)
            roots.append((interval(lo)[0],interval(hi)[1]))
            continue
        a,b=halves(v)
        stack.extend(((a,2*left_index,depth+1),(b,2*left_index+1,depth+1)))
    return roots


def radial_polynomial(l,e):
    p=[interval(1)]
    for k in range(1,N+1):
        p.append(divint(mul(p[-1],(-e[1],-e[0])),2*k*(2*l+2*k+1)))
    next_max=abs(rational_series(l,N+1)[-1])*CUTOFF**(N+1)
    assert 2*next_max*U<1
    return p


def integral(first,second,exponent):
    a,p=first; b,q=second
    total=(0,0)
    for j,pj in enumerate(p):
        for k,qk in enumerate(q):
            total=add(total,divint(mul(pj,qk),3+a+b+2*j+2*k+exponent))
    # The two radial series have uniform tail at most 1/U.
    loss=1+ceil(sum(map(magnitude,p))+sum(map(magnitude,q))+1,U)
    return total[0]-loss,total[1]+loss


def angular(l):
    a=inverse(sqrt_iv(interval((2*l+1)*(2*l+3))))
    return (l+1)*a[0],(l+1)*a[1]


def approx(iv):
    # Grid center with a certified absolute error of at most 1/B.
    m=((iv[0]+iv[1])*B+U)//(2*U)
    assert m*U-iv[0]*B<=U and iv[1]*B-m*U<=U
    return m


def spectral_data():
    modes=[(0,interval(0))]
    for l in range(10):
        modes.extend((l,e) for e in neumann_roots(l))
    assert 10*11>=CUTOFF
    modes.sort(key=lambda mode:mode[1][0])
    assert len(modes)==15
    assert modes[1][0]==1 and 4*U<modes[1][1][0]<=modes[1][1][1]<5*U
    assert modes[2][1][0]>11*U
    assert all(e[0]>11*U for l,e in modes[1:] if l%2==0)
    basis=[(l,radial_polynomial(l,e)) for l,e in modes]
    norm=[inverse(sqrt_iv(integral(f,f,0))) for f in basis]
    d=len(modes)
    W=[[(0,0) for _ in modes] for _ in modes]
    V=[[(0,0) for _ in modes] for _ in modes]
    scales=[]; diag=[]; energies=[]
    for i,mode in enumerate(modes):
        l,e=mode
        # Use positive rational scalings selected from the spectral midpoint.
        mid=F(e[0]+e[1],2*U)
        s2=F(5,1)/((mid+2)*(mid+5))
        val=isqrt(s2.numerator*U**2//s2.denominator)
        scale=(val,val)
        scales.append(scale)
        ss=mul(scale,scale)
        diag.append(approx(ss));energies.append(approx(mul(ss,e)))
        assert ss[1]<=U//2+1
        for j in range(i+1):
            m=modes[j][0]
            product_norm=mul(norm[i],norm[j])
            if abs(l-m)==1:
                a=angular(min(l,m))
                W[i][j]=W[j][i]=mul(a,mul(product_norm,integral(basis[i],basis[j],1)))
            if abs(l-m) in (0,2):
                a=(0,0)
                for k in (l-1,l+1):
                    if k>=0 and abs(k-m)==1:
                        a=add(a,mul(angular(min(l,k)),angular(min(m,k))))
                V[i][j]=V[j][i]=mul(a,mul(product_norm,integral(basis[i],basis[j],2)))
    # The following rational trial vectors anchor the two eigenvalue tubes
    # at the self-adjoint field g=6i. Norms include the full omitted space.
    test_vectors=[
        (F(-7,5),[88369,45769,9479,-2025,1130,89,-876,5,-205,168,0,-27,0,130,-2]),
        (F(24,5),[46088,-81515,-34253,4929,-5704,-551,673,-36,418,-307,-2,101,0,-29,12])]
    for target,vector in test_vectors:
        residual=(0,0)
        for i in range(d):
            e=sub(modes[i][1],interval(target))
            e=mul(e,point_value(vector[i]))
            zv=(0,0); zsq=(0,0)
            for j in range(d):
                zv=add(zv,mul(W[i][j],point_value(vector[j])))
                zsq=add(zsq,mul(V[i][j],point_value(vector[j])))
            residual=add(residual,sub(mul(e,e),mul(point_value(12),mul(e,zv))))
            residual=add(residual,mul(point_value(36*vector[i]),zsq))
        assert 16*residual[1] < U*sum(v*v for v in vector)
    scaled=np.zeros((d,d),dtype=np.int64)
    tail_norm=0; potential_norm=0
    for i in range(d):
        rt=rw=0
        for j in range(d):
            a=V[i][j]
            for k in range(d):
                a=sub(a,mul(W[i][k],W[k][j]))
            ss=mul(scales[i],scales[j])
            rt+=magnitude(mul(ss,a))
            scaled_potential=mul(ss,W[i][j])
            rw+=magnitude(scaled_potential)
            scaled[i,j]=approx(scaled_potential)
        tail_norm=max(tail_norm,rt);potential_norm=max(potential_norm,rw)
    assert 100000*HIGH**2*tail_norm < 7*U*(CUTOFF-6-HIGH)
    assert 100000*36*tail_norm < 8*U*(CUTOFF-8-6)
    assert 100*potential_norm < 12*U
    return np.array(energies,dtype=np.int64), np.array(diag,dtype=np.int64), scaled


def norm_int(real,imag):
    sums=np.abs(real)+np.abs(imag)
    return int(max(sums.sum(axis=0).max(),sums.sum(axis=1).max()))


def inverse_test(data,lam,potential,variation,tail_units=8):
    # All center coordinates, coefficients and variations are on grid 1/B.
    e,ss,w=data
    lr,li=lam; qr,qi=potential
    d=len(e)
    assert d==15 and max(map(abs,(lr,li,qr,qi)))<=8*B
    real=(qr*w)//B
    imag=(qi*w)//B
    ind=np.diag_indices(d)
    real[ind]+=e-(lr*ss)//B
    imag[ind]-=(li*ss)//B
    assert max(np.abs(real).max(),np.abs(imag).max())<=8*B
    m=(real.astype(float)+1j*imag.astype(float))/B
    suggestion=np.linalg.inv(m)
    assert np.isfinite(suggestion).all() and np.max(abs(suggestion))*C < (1<<26)-1
    r=np.rint(suggestion.real*C).astype(np.int64)
    i=np.rint(suggestion.imag*C).astype(np.int64)
    assert max(np.abs(r).max(),np.abs(i).max()) <= 1<<26
    # Each product has 15 terms of size <= 2^26 * 8 * 2^28.
    er=i@imag-r@real
    ei=-(r@imag+i@real)
    er[ind]+=B*C
    assert max(np.abs(er).max(),np.abs(ei).max())<1<<54
    residual=norm_int(er,ei)
    invnorm=norm_int(r,i)
    # The spectral coefficients and centers of complex coordinates are each
    # within 1/B of their stored values; floor divisions cost another 1/B.
    data_rounding=40*d
    tail=ceil(tail_units*B,100000)
    return residual+invnorm*(variation+data_rounding+tail) < B*C


@lru_cache(maxsize=8192)
def arc_center(index,level,quarter,radius):
    den=1<<(level+1)
    num=2*index+1
    scale=(den**2+num**2)*radius.denominator
    x=(radius.numerator*(den**2-num**2)*B)//scale
    y=(radius.numerator*2*den*num*B)//scale
    return ((x,y),(-y,x),(-x,-y),(y,-x))[quarter%4]


def rank_two_torus(data):
    center,radius,field=F(2),F(9,2),F(6)
    checked=0
    for lquad in (0,1):
        for gquad in (-1,0):
            stack=[(0,0,0,0)]
            while stack:
                a,j,b,k=stack.pop()
                checked+=1
                assert max(j,k)<28
                x,y=arc_center(a,j,lquad,radius)
                lam=(x+int(B*center),y)
                q=arc_center(b,k,gquad+1,field)
                # The speed of (1-t^2+2it)/(1+t^2) on [0,1] is <= 2.
                vl=ceil(226*B,100*(1<<j))
                vg=ceil(73*B,100*(1<<k))
                if inverse_test(data,lam,q,vl+vg):
                    continue
                if vl>=vg:
                    stack.extend(((2*a,j+1,b,k),(2*a+1,j+1,b,k)))
                else:
                    stack.extend(((a,j,2*b,k+1),(a,j,2*b+1,k+1)))
    return checked


def real_segments(data):
    checked=0
    for part in ("upper","six","split"):
        stack=[(0,0)]
        while stack:
            i,k=stack.pop()
            checked+=1
            assert k<25
            mid=F(2*i+1,2**(k+1))
            if part!="upper":
                ls=6*B if part=="six" else int(F(2595,1000)*B)
                qs=int(B*(HIGH if part=="six" else LOW)*mid)
                var=ceil(7*B,20*(1<<k))
            else:
                ls=int(6*B*mid)
                qs=int(HIGH*B)
                var=ceil(3*B,2*(1<<k))
            if not inverse_test(data,(ls,0),(0,qs),var,7):
                stack.extend(((2*i,k+1),(2*i+1,k+1)))
    return checked



@lru_cache(maxsize=4096)
def model_cell(a,j):
    t=F(2*a+1,2**(j+1))
    gr=6*(1-t*t)/(1+t*t); gi=12*t/(1+t*t)
    rr=gr*gr-gi*gi; ri=2*gr*gi
    cr=F(13,6)+F(17,1250)*rr; ci=F(17,1250)*ri
    gstar=F(5622,1000)
    ur2=F(169,36)*(1-rr/gstar**2)
    ui2=-F(169,36)*ri/gstar**2
    guess=cmath.sqrt(complex(float(ur2),float(ui2)))
    ur,ui=round(guess.real*B),round(guess.imag*B)
    assert ur>=0 and ui<=0
    err=abs(F(ur*ur-ui*ui,B**2)-ur2)+abs(F(2*ur*ui,B**2)-ui2)
    assert err*B < 32
    length=isqrt(ur*ur+ui*ui)
    assert 7*B<10*length and length+1<4*B
    return (int(cr*B),int(ci*B)),(ur,ui),length,(int(-gi*B),int(gr*B))


def eigenvalue_tubes(data):
    count=0
    for sign in (-1,1):
        for quadrant in range(4):
            stack=[(0,0,0,0)]
            while stack:
                a,j,b,k=stack.pop()
                count+=1
                assert max(j,k)<30
                c,u,length,q=model_cell(a,j)
                x,y=arc_center(b,k,quadrant,F(1))
                ur,ui=u
                lam=(c[0]+sign*ur+(ur*x-ui*y)//(3*B),
                     c[1]+sign*ui+(ur*y+ui*x)//(3*B))
                # Radii are |u|/3, with u the continuous fourth-quadrant root.
                # Center, root, field, angle and grid-approximation errors.
                vg=ceil(123*B,100*(1<<j))+ceil((8*B+24*(1<<j))*B,(1<<j)*length)+6
                vl=ceil(length+1,6*(1<<k))
                if inverse_test(data,lam,q,vg+vl):
                    continue
                if vg>=vl:
                    stack.extend(((2*a,j+1,b,k),(2*a+1,j+1,b,k)))
                else:
                    stack.extend(((a,j,2*b,k+1),(a,j,2*b+1,k+1)))
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    data=spectral_data()
    assert 36*(1/F(25,2)+1/F(27,2)) < F(13,2)
    rank_two_boxes=rank_two_torus(data)
    segment_boxes=real_segments(data)
    tube_boxes=eigenvalue_tubes(data)
    print(f"Rank-two torus: {rank_two_boxes} boxes. Real segments: {segment_boxes} boxes. "
          f"Eigenvalue tubes: {tube_boxes} boxes.")
    print(json.dumps({"interval":["5.619","5.626"]}))


if __name__=="__main__":
    main()
