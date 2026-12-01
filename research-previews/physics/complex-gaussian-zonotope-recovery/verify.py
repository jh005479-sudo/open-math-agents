"""Directed Gaussian quadrature for the positive complex-Gaussian boundary flux."""
from fractions import Fraction as Q
from math import comb, factorial, cos, pi
from pathlib import Path
from sys import argv, path
path.insert(0,str(Path(__file__).resolve().parent))
from arithmetic import Interval, F, DEN, ONE, PI, ipower, text

ZERO=Interval.number(0)
HALF=ONE/2

def legendre(n,x):
    p,q=ONE,x
    if n==0: return p,ZERO
    for j in range(2,n+1):
        p,q=q,((2*j-1)*x*q-(j-1)*p)/j
    return q,p

def nodes(n, digits):
    """Obtain all n roots by disjoint sign brackets and exact interval Newton enclosure."""
    out=[]
    radius=Q(1,10**digits)
    for k in range(1,n+1):
        guess=cos(pi*(k-.25)/(n+.5))
        for _ in range(8):
            p,q=1.,guess
            for j in range(2,n+1): p,q=q,((2*j-1)*guess*q-(j-1)*p)/j
            guess-=q*(1-guess*guess)/(n*(p-guess*q))
        x=F(Q.from_float(guess))
        # Midpoint Newton iteration within the numerical seed; explicit exact sign brackets certify the result.
        for j in range(6):
            pn,pm=legendre(n,x)
            den=n*(pm-x*pn)
            if den.lo>0:
                mid=x-pn*(ONE-x.square())/den
            else:
                assert den.hi<0
                mid=x+pn*(ONE-x.square())/(-den)
            x=Interval((mid.lo+mid.hi)//2,(mid.lo+mid.hi)//2)
        center=Q(x.lo,DEN)
        left,right=F(center-radius),F(center+radius)
        xlo,xhi=legendre(n,left)[0],legendre(n,right)[0]
        assert xlo.hi<0<xhi.lo or xhi.hi<0<xlo.lo
        box=Interval(left.lo,right.hi)
        prev=legendre(n,box)[1]
        # At an exact root, (1-z^2)P'_n(z)=nP_{n-1}(z).
        weight=2*(ONE-box.square())/(n*n*prev.square())
        out.append((center,weight))
    out.sort(key=lambda v:v[0])
    assert -1<out[0][0]-radius and out[-1][0]+radius<1
    assert all(b[0]-a[0]>2*radius for a,b in zip(out,out[1:]))
    assert sum(w.lo for _,w in out)<=2*DEN<=sum(w.hi for _,w in out)
    return out

def advance(base,a,b,prec):
    """Taylor propagation of A(l,0) for every dimension, with analytic Gaussian tail control."""
    if a==b:return base
    L=len(base)-1
    h=b-a;radius=a+Q(1,2*max(1,L));r=h/radius
    r=Q(-(-(r*(1<<40)).numerator//(r*(1<<40)).denominator),1<<40)
    assert 0<r<1
    degree=4
    tail=2**L*r**(degree+1)/(1-r)
    while tail>Q(1,10**prec):
        degree+=4;tail*=r**4
    error=F(tail).hi
    result=[base[0]]
    previous=[[ONE]+[ZERO]*degree,[ZERO]*(degree+1)]
    for l in range(1,L+1):
        delta=F(l*h/(1+l*a))
        if l==1:
            forcing=[ZERO]*degree
        else:
            prev=previous[l%2]
            scale=F(1/(1+(l-1)*a))
            ratio=F((l-1)*h/(1+(l-1)*a))
            forcing=[]
            for u in prev[:degree]:
                forcing.append(scale*u-(ratio*forcing[-1] if forcing else ZERO))
        vals=[base[l]]
        for j in range(degree):
            vals.append(-delta*((2*j+1)*vals[-1]+(l-1)*forcing[j])/(2*j+2))
        v=sum(vals,ZERO)
        result.append(Interval(v.lo-error,v.hi+error))
        previous[l%2]=vals
    return result

def flux(q,c,x,base,leading=False):
    L=len(base)-1
    V=[ONE/(ONE+i*x) for i in range(q+1)]
    rows=[{} for _ in range(3)]
    moments={}
    for l in range(L+1):
        h={0:base[l]}
        for a in range(l):
            h[a+1]=V[l]*((ONE+a*x)*rows[(l-1)%3][a]-(a*x*h[a-1] if a else ZERO))
        rows[l%3]=h
        k=q-l;d=c-k;j=2*d-1
        if not (0<=k<c and j<=l):continue
        a=l-j
        def square(ell,b):
            current=rows[ell%3];other=rows[(ell-1)%3]
            e=ell-b-1
            return V[ell]*((ONE+e*x)*current[b]-(e*x*other[b+1] if e else ZERO))
        selfpart=2*h[a+1]+(a*square(l,a-1) if a else ZERO)+((j-1)*square(l-1,a) if j>1 else ZERO)
        cross=((a+2)*h[a+1]+((j-2)*rows[(l-1)%3][a+2] if j>2 else ZERO)) if j>1 else ZERO
        beta=(j-1)*x*V[l]
        u=j*V[l]*((ONE-beta)*selfpart+beta*cross)
        # u omits the Rayleigh-to-orthant factor 2^((j-3)/2), applied to the full coefficient below.
        moments[l]=u*(ONE+l*x).square()*comb(q,k)*comb(l,j)*factorial(j-1)/(factorial(d-1)*2**d)
    if leading:
        return sum((moments[l]*factorial(q-l)*comb(c,c-q+l) for l in moments),ZERO)/c
    # Complete symmetric polynomials of the nested suffixes (ell,...,q), and the reciprocal products.
    maxd=c-q+L
    hom=[ONE]+[ZERO]*maxd
    prod=ONE
    density=ZERO
    for l in range(q,min(moments)-1,-1):
        k=q-l
        prod=prod*V[l] if not k else (prod*k)*x*V[l]
        for e in range(1,maxd+1):
            hom[e]=hom[e]+V[l]*hom[e-1]
        if l in moments:
            d=c-k
            density+=moments[l]*prod*hom[d]*ipower(x,d-1)
    return density

def prepare_panels(q,c,s):
    tiny=Q(1,16*q*(q+1)); panels=[]
    a=Q(0); b=min(Q(1,s),tiny)
    while True:
        midpoint=(a+b)/2
        radius=3*tiny if a==0 else Q(3,4)*midpoint
        assert b-a<2*radius
        panels.append((a,b,radius))
        if b==Q(1,s):return panels
        a,b=b,min(2*b,Q(1,s))

def calculate(n,s,m,places=10):
    """Enclose the recovery probability using a Gaussian surface flux integral."""
    q,c=n-s,n-m
    L=min(q,2*(q-c)+1)
    panels=prepare_panels(q,c,s)
    pref=2**c
    base=[ipower((PI/2).sqrt(),l) for l in range(L+1)]
    vol=flux(q,c,ZERO,base,leading=True)
    dropped=Q(0)
    while len(panels)>1:
        stop=panels[0][1]
        test=Q(vol.hi,DEN)*stop**c
        if test>Q(1,10**(places+3)): break
        dropped=test
        panels.pop(0)
    count=8
    while True:
        error=Q(0)
        for a,b,R in panels:
            r=(b-a)/(2*R);p=2*count
            amplitude=pref if a==0 else Q(16,7)**((c+1)//2)
            error+=2*(b-a)*amplitude/R*r**p*((p+1)/(1-r)+r/(1-r)**2)
        if error<Q(1,10**(places+2)):break
        count+=2
    digits=30+(c//3)+places
    assert digits < 150
    rule=nodes(count,digits)
    tiny=Q(1,16*q*(q+1))
    # At any real integration point, the disk of radius tiny has |P|<=2^c using either
    # the Gaussian-Frobenius bound (center <=2*tiny) or the right-half-plane bound.
    shift= Q(2*pref,1)/tiny**2 * Q(1,10**digits)/s**2
    error+=shift+dropped
    prec=45+q//2+places
    result=ZERO
    current=Q(0)
    for i,(a,b,R) in enumerate(panels):
        mid,h=(b+a)/2,(b-a)/2
        for z,w in rule:
            target=mid+h*z
            while target-current>Q(1,3)*(current+Q(1,2*max(1,L))):
                nxt=current+(current+Q(1,2*max(1,L)))/3
                base=advance(base,current,nxt,prec);current=nxt
            base=advance(base,current,target,prec)
            current=target
            result+=F(h)*w*flux(q,c,F(target),base)
        if '--verbose' in argv:print('panel',i+1,len(panels),'N',count,'width',float((result.hi-result.lo)/DEN),flush=True)
    bound=F(error).hi
    return Interval(result.lo-bound,result.hi+bound),count,len(panels)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    args=[int(x) for x in argv[1:] if x!='--verbose']
    cases=[tuple(args)] if args else [(4,1,1),(8,1,2),(12,1,3),(12,2,3),(16,2,4),(32,3,8),(32,4,8)]
    for case in cases:
        if len(case)!=3:
            raise SystemExit("usage: verify.py [n s m] [--verbose]")
        n,s,m=case
        if not 1<=s<=m<n:
            raise SystemExit("the finite integral requires 1 <= s <= m < n")
        value,order,panels=calculate(n,s,m)
        print(case,text(value),order,panels,flush=True)
