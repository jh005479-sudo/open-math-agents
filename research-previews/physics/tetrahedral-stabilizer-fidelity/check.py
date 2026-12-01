"""Exact tetrahedral Pauli controls and scalar endpoints. Python 3.10+ standard library."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

# Coefficients in Q(sqrt(3),i) in order 1, sqrt(3), i, i sqrt(3).
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def power4(x):
    y=mul(x,x)
    return mul(y,y)


def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e+3*b*f-c*g-3*d*h, a*f+b*e-c*h-d*g,
            a*g+3*b*h+c*e+3*d*f, a*h+b*g+c*f+d*e)


def iphase(x,k):
    a,b,c,d=x
    return ((a,b,c,d),(-c,-d,a,b),(-a,-b,-c,-d),(c,d,-a,-b))[k%4]


def pauli_mul(p,q):
    if p==0 or q==0:
        return p+q,0
    if p==q:
        return 0,0
    return 6-p-q,(1 if (p,q) in ((1,2),(2,3),(3,1)) else 3)


def exact_moment(coords, tetra_coords=False):
    """Evaluate (6D)^4 |Phi|² by all sixteen traces tr(rho_t P rho_w Q)^4."""
    X,Y,Z,D=coords
    # The test state's three input numerators are scaled by sqrt(3) in tetra_coords mode.
    numerator = [(D,0,0,0)]+[(0,b,0,0) if tetra_coords else (b,0,0,0) for b in (X,Y,Z)]
    out=(0,0,0,0)
    for p,q in product(range(4),repeat=2):
        trace=(0,0,0,0)
        for j,c in enumerate(numerator):
            pj,a=pauli_mul(p,j)
            label,b=pauli_mul(pj,q)
            scale=(3,0,0,0) if not label else (0,1,0,0)
            trace=add(trace,iphase(mul(c,scale),a+b))
        out=add(out,power4(trace))
    denom=(6*D)**4
    return tuple(F(x,denom) for x in out)


def invariants():
    # Rational points from integer stereographic coordinates with varying chart scale.
    points=set()
    for u,v,k in product(range(-5,6),range(-5,6),range(1,4)):
        n,k2=u*u+v*v,k*k
        coords=2*u*k,2*v*k,k2-n,k2+n
        points.add(coords)
    for X,Y,Z,D in points:
        assert X*X+Y*Y+Z*Z==D*D
        T=F(X**4+Y**4+Z**4,D**4)
        xyz=F(X*Y*Z,D**3)
        value=exact_moment((X,Y,Z,D))
        assert value==(F(2,3)*(1+T),F(8,3)*xyz,0,0)
        # Prove the unsquared loss via the stronger squared inequality numerically in Q(sqrt(3)).
        a,b = F(16,9)-F(2,3)*(T-F(1,3))-value[0],value[1]
        assert a>=0 and (b<=0 or a*a>=3*b*b)
    count=0
    for sign in product((-1,1),repeat=3):
        x,y,z=sign
        actual=exact_moment((x,y,z,3),True)
        assert actual==((F(16,9) if x*y*z==1 else 0),0,0,0)
        count+=int(x*y*z==1)
    print(f"{len(points)} exact rational Bloch tests and all eight tetrahedral signs passed. Precisely {count} tetrahedral Bloch directions saturate.")


def pauli_moment(v):
    """Unnormalized Pauli fourth moment for a Gaussian integer vector v."""
    d=len(v)
    total=0
    for a,b in product(range(d),repeat=2):
        re=im=0
        for j,(u,w) in enumerate(v):
            f,g=v[j^a]
            s=1-2*((b&j).bit_count()%2)
            re+=s*(u*f+w*g)
            im+=s*(u*g-w*f)
        total+=(re*re+im*im)**2
    return F(total,d)


def sqnorm(seq):
    return sum(x*x+y*y for x,y in seq)


def tail_bounds():
    rng=Random(844)
    regimes={'less':0,'equal':0,'greater':0,'near':0}
    for d in (2,4,8):
        for j in range(32):
            states=[[(rng.randrange(-3,4),rng.randrange(-3,4)) for _ in range(2)] for _ in range(d)]
            weights=[sqnorm(v) for v in states]
            e=sum(weights)
            if not e:continue
            spare=e*e-sum(x*x for x in weights)
            dispersion=sum(F(pauli_moment(v)-F(2,3)*w**4,w*w)
                           for v,w in zip(states,weights) if w)
            full=pauli_moment([a for row in states for a in row])
            assert full<=F(2,3)*e**4+e*e*dispersion+8*e*e*spare
            regimes['less' if 2*max(weights)<e else 'greater' if 2*max(weights)>e else 'equal']+=1
    # Change the larger block by one unit of probability, next to exact half, at increasing size.
    for t in (3,7,17,41,93):
        for extra in (0,1):
            states=[[(t,0),(0,extra)],[(0,0),(0,t)]]
            weights=[sqnorm(v) for v in states]
            e=sum(weights);m=max(weights)
            assert 2*m-e==extra
            if extra:regimes["near"]+=1
            else:regimes["equal"]+=1
            Ftail=pauli_moment([a for row in states for a in row])
            b=e-m
            vmax=states[weights.index(m)]
            bound=pauli_moment(vmax)+14*m*m*b*b+b**4
            assert Ftail<=bound
            spare=e*e-sum(w*w for w in weights)
            assert 14*m*m*b*b+b**4<=8*e*e*spare
    assert all(regimes.values())
    print("Exact unnormalized tail estimates across the half-mass transition:",regimes)


def endpoints():
    # Choose rational bounds for the radicals 1/sqrt(3) and 1/sqrt(7).
    zl,zu=F(5773,10000),F(5774,10000)
    assert 3*zl*zl<1<3*zu*zu
    al,au=(1+zl)/2,(1+zu)/2
    pl=F(157,200)
    assert 1-pl/au<=F(1,200)
    assert (1-au)/au>=F(267,1000) and (1-pl)/pl<=F(28,100)
    assert (3-F(17,100))**2>8 and F(28,100)<2*F(17,100)
    assert 64*F(28,100)/7 < F(25,9)
    r,y=F(267,1000),F(17,100)
    assert 38*y+14*r-30*r*y-8*r*r-8*y*y-8==F(8697,250000)
    assert 14-46*F(28,100)>0
    assert (F(48,200)+F(8,3))/(2*pl**2*F(1,5))<12
    assert au/F(47,50)<F(21,25)
    assert zu+F(21,25)*F(3,50)<F(63,100)
    assert 48*F(63,100)**2*F(21,25)**2<14
    assert 1-F(99,8)*F(3,50)>F(1,4)
    assert au*F(1,50)/F(49,50)<F(1,60)
    assert 1-2*(zu+F(2,60))**2>=F(1,4)
    assert 8*(zu+F(1,60))<5
    assert 48*(zu+F(1,60))**2<18
    assert F(18,60)+F(1008,2500)<1
    assert 4*F(49,50)**3-F(28,50)-4*F(1,50)**3>3
    assert F(14,3)+F(8,5)+2<F(28,3)
    print("The closed-interval localization, bootstrap, tetrahedral error and derivative margins all pass.")


def scalar(v,k):
    return tuple(k*x for x in v)


def conjugate(v):
    return (v[0],v[1],-v[2],-v[3])


def mix(u,v):
    """Quadratic field product on real pairs."""
    return (u[0]*v[0]+3*u[1]*v[1],u[0]*v[1]+u[1]*v[0])


def positive(v):
    a,b=v
    if not b:return a>0
    if a==0:return b>0
    if a*b>0:return a>0
    return a>0 and a*a>3*b*b or b>0 and 3*b*b>a*a


def max_quadratic(x,y):
    return x if positive((x[0]-y[0],x[1]-y[1])) else y


def stabilizers(d):
    spaces={frozenset({0}):()}
    for a in range(1,d):
        for sub,basis in list(spaces.items()):
            if a not in sub:
                spaces.setdefault(sub|{x^a for x in sub},basis+(a,))
    states=[]
    for sub,basis in spaces.items():
        m=len(basis)
        pairs=list(combinations(range(m),2))
        for j in range(d):
            if min(j^w for w in sub)!=j:continue
            labels=[j]
            for h in basis:labels.extend([x^h for x in labels])
            for linear in product(range(4),repeat=m):
                for cross in product(range(2),repeat=len(pairs)):
                    phases=[]
                    for x,label in enumerate(labels):
                        turns=sum(c*(x>>i&1) for i,c in enumerate(linear))
                        turns+=2*sum(c*(x>>i&1)*(x>>j&1) for (i,j),c in zip(pairs,cross))
                        phases.append((label,turns%4))
                    states.append(phases)
    assert len(states)=={4:60,8:1080}[d]
    return states


def action(p,i):
    """Word and phase exponent for a Hermitian one-qubit Pauli."""
    return i^(p in (1,2)), (p==2)+2*i*(p in (2,3))


def saturators():
    # rho_t = (I+(X+Y+Z)/sqrt(3))/2. All four coordinates below are exact.
    R=[[(F(1,2),F(1,6),0,0),(0,F(1,6),0,F(-1,6))],
       [(0,F(1,6),0,F(1,6)),(F(1,2),F(-1,6),0,0)]]
    net=stabilizers(4)
    good=bad=0
    for k,L,m,rot in product(range(4),(18,25,35),(1,),range(5)):
        norm=L*L+m*m
        h=F(L*L,norm)
        z=[iphase((1,0,0,0),j) for j in range(4)]+[(F(3,5),0,F(4,5),0)]
        phase_tail=z[rot]
        board=[[(0,0,0,0) for _ in range(4)] for _ in range(4)]
        for syndrome,other,i,j in product(range(2),repeat=4):
            row,a=action(k if syndrome else 0,i)
            col,b=action(k if other else 0,j)
            phase_i=phase_tail if syndrome else (1,0,0,0)
            phase_j=phase_tail if other else (1,0,0,0)
            C=mul(R[i][j], mul(phase_i,conjugate(phase_j)))
            weight=F((m if syndrome else L)*(m if other else L),norm)
            board[2*syndrome+row][2*other+col]=scalar(iphase(C,a-b),weight)
        best=(0,0)
        for labels in net:
            val=(0,0,0,0)
            for i,a in labels:
                for j,b in labels:
                    val=add(val,iphase(board[i][j],b-a))
            assert val[2:]==(0,0)
            best=max_quadratic(best,tuple(F(x,len(labels)) for x in val[:2]))
        assert best==(h/2,h/6)
        value=(0,0,0,0)
        for P,Q in product(range(4),repeat=2):
            entry=(0,0,0,0)
            for i,j in product(range(2),repeat=2):
                row,a=action(P,i)
                col,b=action(Q,j)
                entry=add(entry,iphase(board[2*i+j][2*row+col],a+b))
            assert entry[2:]==(0,0)
            value=add(value,power4(entry))
        val=scalar(value,F(1,4))
        exact=F(2,3)*(h**4+14*h*h*(1-h)**2+(1-h)**4)
        if rot==4:
            assert positive((exact-val[0],-val[1]))
            bad+=1
        else:
            assert val==(exact,0,0,0)
            good+=1
    print(f"{good} exact saturations over every conditional Pauli and allowed relative phase, plus {bad} strictly lower off-phase controls, each against all 60 two-qubit stabilizers.")


def frame_focus():
    rng=Random(125599)
    cases=0
    for d in (4,8):
        stabs=stabilizers(d)
        for sample in range(112):
            N=rng.randrange(500,1500)
            B=round(N*366/1000)+rng.randrange(-2,3)
            L=400
            m=rng.randrange(9,37)
            v=[(N*L,0),(B*L,B*L),(m*N,0),(B*m,B*m)]+[(0,0)]*(d-4)
            if sample%3:
                for j in range(2,d):
                    v[j]=(v[j][0]+rng.randrange(-N,N),v[j][1]+rng.randrange(-N,N))
            denom=sqnorm(v)
            best=F(0)
            for labels in stabs:
                re=im=0
                for i,t in labels:
                    a,b=v[i]
                    x,y=((a,b),(b,-a),(-a,-b),(-b,a))[t]
                    re+=x;im+=y
                best=max(best,F(re*re+im*im,denom*len(labels)))
            if best<F(157,200) or 3*(2*best-1)**2>1:continue
            M=(3*best,-best)  # p/a=(3-sqrt(3))*p
            E=(1-M[0],-M[1])
            m2,e2=mix(M,M),mix(E,E)
            m4,e4,me=mix(m2,m2),mix(e2,e2),mix(m2,e2)
            cap=tuple(F(2,3)*(x+y+14*z) for x,y,z in zip(m4,e4,me))
            moment=pauli_moment(v)/denom**4
            assert positive((cap[0]-moment,cap[1]))
            cases+=1
    assert cases>90
    print(f"{cases} genuine closest fidelities in the claimed band pass the exact Gaussian-integer test, using all 60/1,080 stabilizers.")


if __name__=="__main__":
    endpoints()
    invariants()
    tail_bounds()
    saturators()
    frame_focus()
