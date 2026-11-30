"""Reduced Newtonian pencil, outward dyadic arithmetic and exact integer inertia."""
from fractions import Fraction
from math import isqrt

if not __debug__:
    raise RuntimeError("Run the certificate with Python assertions enabled")

SCALE = 1 << 112


class Interval:
    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    @staticmethod
    def use(value):
        if isinstance(value, Interval):
            return value
        x = Fraction(value) * SCALE
        return Interval(x.numerator // x.denominator, -(-x.numerator // x.denominator))

    def __add__(self, other):
        b = self.use(other)
        return Interval(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.use(other))

    def __rsub__(self, other):
        return self.use(other) + (-self)

    def __mul__(self, other):
        b = self.use(other)
        corners = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Interval(min(corners)//SCALE, -(-max(corners)//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = self.use(other)
        if b.hi < 0:
            return (-self)/(-b)
        assert b.lo > 0
        return self * Interval(SCALE*SCALE//b.hi, -(-SCALE*SCALE//b.lo))

    def __rtruediv__(self, other):
        return self.use(other) / self

    def sqrt(self):
        assert self.lo >= 0
        lower, upper = isqrt(self.lo*SCALE), isqrt(self.hi*SCALE)
        return Interval(lower, upper + (upper*upper < self.hi*SCALE))


I = Interval.use
zero, one = I(0), I(1)


def box(c, radius):
    return Interval(I(Fraction(c)-radius).lo, I(Fraction(c)+radius).hi)


def symmetric_witness(a, mu):
    r = I(2).sqrt()*a
    a2 = a*a
    sm, sp = (1-2*a+2*a2).sqrt(), (1+2*a+2*a2).sqrt()
    inv_m, inv_p = 1/(sm*sm*sm), 1/(sp*sp*sp)
    s = (1+2*I(2).sqrt())/4
    f = 2*(1-a)*inv_m+2*(1+a)*inv_p
    g = (2-1/a)*inv_m+(2+1/a)*inv_p
    inv_r = 1/(r*r*r)
    b = (g-s-mu*(1-inv_r))/(f-s*inv_r)
    lam = mu+s+b*f
    assert b.lo > 0 and lam.lo > 0
    pos = [(zero,zero), (one,zero), (zero,one), (-one,zero), (zero,-one),
           (a,a), (-a,a), (-a,-a), (a,-a)]
    masses = [mu,one,one,one,one,b,b,b,b]
    return pos,masses,lam


def reduced_matrices(pos,masses,lam):
    # Free displacements on bodies 2..8. The centre-of-mass equation eliminates
    # body 0, then the positional inner products against q and Jq fix body 1.
    x0,y0=pos[0]
    h,k=pos[1][0]-x0,pos[1][1]-y0
    factor=1/(masses[1]*(h*h+k*k))
    basis = []
    for n in range(2,9):
        x,y=pos[n][0]-x0,pos[n][1]-y0
        for dx,dy in [(one,zero),(zero,one)]:
            rad=-masses[n]*(x*dx+y*dy)
            rot=-masses[n]*(x*dy-y*dx)
            vx,vy=(h*rad-k*rot)*factor,(k*rad+h*rot)*factor
            col=[(zero,zero)]*9
            col[n]=(dx,dy)
            col[1]=(vx,vy)
            col[0]=(-(masses[n]*dx+masses[1]*vx)/masses[0],
                    -(masses[n]*dy+masses[1]*vy)/masses[0])
            basis.append(col)

    dim=len(basis)
    metric=[[zero]*dim for _ in basis]
    coriolis=[[zero]*dim for _ in basis]
    hessian=[[zero]*dim for _ in basis]
    for i in range(dim):
        for j in range(i+1):
            m=zero
            c=zero
            for mass,(u,v),(w,z) in zip(masses,basis[i],basis[j]):
                m+=mass*(u*w+v*z)
                c+=mass*(v*w-u*z)
            metric[i][j]=metric[j][i]=m
            if i!=j:
                coriolis[i][j],coriolis[j][i]=c,-c
    for h in range(9):
        for k in range(h):
            rx,ry=pos[h][0]-pos[k][0],pos[h][1]-pos[k][1]
            rr=rx*rx+ry*ry
            fac=masses[h]*masses[k]/(lam*rr*rr.sqrt())
            diff=[(v[h][0]-v[k][0],v[h][1]-v[k][1]) for v in basis]
            proj=[rx*dx+ry*dy for dx,dy in diff]
            for i,(dx,dy) in enumerate(diff):
                for j,(ex,ey) in enumerate(diff[:i+1]):
                    hessian[i][j]+=fac*(3*proj[i]*proj[j]/rr-dx*ex-dy*ey)
    for i in range(dim):
        for j in range(i+1):
            hessian[i][j]=hessian[j][i]=hessian[i][j]+metric[i][j]
    return metric,coriolis,hessian


def integer_inertia(a):
    # Signs of the signed Bareiss pivots give exact inertia by Sylvester.
    n = len(a)
    prev = 1
    negatives = 0
    for k in range(n):
        pivot = a[k][k]
        assert pivot != 0
        negatives += (pivot < 0) != (prev < 0)
        for i in range(k+1,n):
            aki = a[i][k]
            for j in range(k+1,i+1):
                num = pivot*a[i][j]-aki*a[j][k]
                a[i][j], rem = divmod(num,prev)
                assert rem == 0
        prev = pivot
    return negatives


def inertia_enclosure(matrix):
    # The absolute row-sum bound controls the spectral norm of all midpoint errors.
    mid=[[ (v.lo+v.hi)//2 for v in row] for row in matrix]
    err=max(sum(max(c-v.lo,v.hi-c) for c,v in zip(m,row)) for m,row in zip(mid,matrix))
    counts=[]
    for eps in {-err,err}:
        candidate=[row[:] for row in mid]
        for n in range(len(candidate)):
            candidate[n][n]+=eps
        counts.append(integer_inertia(candidate))
    if min(counts)!=max(counts):
        return None
    return counts[0]


def check(pos,masses,lam,verbose=False):
    metric,coriolis,k=reduced_matrices(pos,masses,lam)
    hneg=inertia_enclosure(k)
    if hneg!=2:
        return False,('shape negative count',hneg)
    times=[0,8,150,420,530,570,605,690,775,805,840,900,960,990,1010]
    counts=[]
    for num in times:
        t=I(Fraction(num,1000))
        re=[[k[i][j]+t*t*metric[i][j] for j in range(14)] for i in range(14)]
        im=[[2*t*coriolis[i][j] for j in range(14)] for i in range(14)]
        realified=[r+[-e for e in h] for r,h in zip(re,im)]+[h+r for r,h in zip(re,im)]
        neg=inertia_enclosure(realified)
        if neg is None or neg%2 or (counts and (neg//2-counts[-1])%2!=1):
            return False,('pencil',num,neg,counts)
        counts.append(neg//2)
    assert counts == [2,1,2,3,4,5,6,7,6,5,4,3,2,1,0]
    if verbose:
        print('reference mass-5 interval',masses[5].lo,masses[5].hi,'lambda interval',lam.lo,lam.hi,'dyadic scale',SCALE)
        print('essential Hessian and Hermitian-pencil negative counts:',hneg,counts)
    return True,counts


if __name__=='__main__':
    result=check(*symmetric_witness(I('177/250'),I(150)),verbose=True)
    assert result[0], result[1]
    print('Certified the symmetric nine-body witness.')
