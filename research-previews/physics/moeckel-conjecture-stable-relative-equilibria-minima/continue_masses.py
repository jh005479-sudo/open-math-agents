"""Existence of relative equilibria across independent intervals for all nine masses."""
from fractions import Fraction
from verify import I, SCALE, one, box, check

active = tuple(i for i in range(18) if i != 3)  # body 1 lies on the x-axis.


def forces(pos,mass,lam,derivative):
    # Equations per unit mass in the frame with squared frequency lambda.
    force=[[v for v in xy] for xy in pos]
    mtx=[[I(int(i==j)) for j in range(18)] for i in range(18)]
    for i in range(9):
        for j in range(i):
            delta=[pos[i][d]-pos[j][d] for d in range(2)]
            rr=sum(w*w for w in delta)
            scale=1/(lam*rr*rr.sqrt())
            for s in range(2):
                force[i][s]-=mass[j]*delta[s]*scale
                force[j][s]+=mass[i]*delta[s]*scale
                if derivative:
                    for t in range(2):
                        u=scale*(3*delta[s]*delta[t]/rr-int(s==t))
                        mtx[2*i+s][2*i+t]+=mass[j]*u
                        mtx[2*i+s][2*j+t]-=mass[j]*u
                        mtx[2*j+s][2*j+t]+=mass[i]*u
                        mtx[2*j+s][2*i+t]-=mass[i]*u
    if derivative:
        return [[mtx[i][j] for j in active] for i in active]
    return [force[i//2][i%2] for i in active]


def midpoint_inverse(a):
    n=len(a)
    rows=[[Fraction(v.lo+v.hi,2*SCALE) for v in row]+
          [Fraction(i==j) for j in range(n)] for i,row in enumerate(a)]
    for j in range(n):
        pivot=next(k for k in range(j,n) if rows[k][j])
        rows[j],rows[pivot]=rows[pivot],rows[j]
        pivot_value=rows[j][j]
        rows[j]=[v/pivot_value for v in rows[j]]
        for k in range(n):
            if k!=j:
                t=rows[k][j]
                if t: rows[k]=[v-t*w for v,w in zip(rows[k],rows[j])]
    return [[I(Fraction(v.numerator*SCALE//v.denominator,SCALE)) for v in row[n:]]
            for row in rows]


def maxabs(v):
    return max(-v.lo,v.hi)


def extend(mass_radius, position_radius, do_spectrum=True):
    start = [
        ('0.0003063832307709056296462', '0.0001877887291151955719203'),
        ('5.3326314444553340252219948', '0.0000000000000000000000000'),
        ('-0.0284247773142024240874903', '5.3324869812978164059287590'),
        ('-5.3322389252610138468931066', '-0.0213957871633302425467450'),
        ('-0.0065857842930801309841427', '-5.3323453773812661271941126'),
        ('3.7647656817320975360492557', '3.7862069341189444457742665'),
        ('-3.7956630942304032529161750', '3.7549271516447601939149515'),
        ('-3.7706755634428800400355744', '-3.7798341153653478794646370'),
        ('3.7703482296207933065220467', '-3.7804633965998577987316458'),
    ]
    centre_mass=['150.0', '0.999993', '1.000014', '0.999985', '1.000009', '0.365025', '0.364982', '0.365016', '0.364977']
    cm=[I(m) for m in centre_mass]
    mu=[box(m,mass_radius) for m in centre_mass]
    lam=one
    point=[tuple(map(I,p)) for p in start]
    around=[tuple(box(z,position_radius if 2*i+j in active else 0)
                  for j,z in enumerate(w)) for i,w in enumerate(start)]
    assert all(m.lo > 0 for m in mu)
    assert all(u.hi < v.lo or v.hi < u.lo for i,u in enumerate(mu) for v in mu[:i])
    assert around[1][0].lo > 0
    edge1 = [around[1][i]-around[0][i] for i in range(2)]
    edge2 = [around[2][i]-around[0][i] for i in range(2)]
    assert (edge1[0]*edge2[1]-edge1[1]*edge2[0]).lo > 0

    approx=midpoint_inverse(forces(point,cm,lam,True))
    force0=forces(point,mu,lam,False)
    deriv=forces(around,mu,lam,True)
    eta=max(maxabs(sum(u*v for u,v in zip(row,force0))) for row in approx)
    kappa=max(sum(maxabs(I(int(i==j))-sum(approx[i][k]*deriv[k][j] for k in range(17)))
                  for j in range(17)) for i in range(17))
    size=I(position_radius)
    print('centre residual and derivative norm bounds',float(Fraction(eta,SCALE)),float(Fraction(kappa,SCALE)))
    assert eta*10**11 < 1543*SCALE
    assert kappa*1000 < 138*SCALE
    if kappa>=SCALE or eta*SCALE+kappa*size.hi>=size.lo*SCALE:
        return False
    if do_spectrum:
        result=check(around,mu,lam,True)
        assert result[0], result[1]
        return True
    return True


if __name__=='__main__':
    assert extend(Fraction('1e-13'),Fraction('2e-8'))
    print('Certified all mass vectors within 1e-13, with coordinate radius 2e-8.')
