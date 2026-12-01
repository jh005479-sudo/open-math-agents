"""Exact checks for the two-outcome faces of the dual stabilizer polytope."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product


def parity(a):
    return bin(a).count("1") & 1


def rotate(z,k):
    a,b = z
    return ((a,b),(-b,a),(-a,-b),(b,-a))[k%4]


def plus(z,w):
    return z[0]+w[0],z[1]+w[1]


def mag(z):
    return z[0]**2+z[1]**2


def signatures(k):
    pairs = list(combinations(range(k),2))
    def signature(a,b,signa,signb):
        lo = sum(((signa*((a>>j)&1)+signb*((b>>j)&1))%4) << (2*j) for j in range(k))
        hi = sum(((((a>>i)&(a>>j)) ^ ((b>>i)&(b>>j)))&1) << t for t,(i,j) in enumerate(pairs))
        return lo + (hi << (2*k))
    seen = set()
    for a,b in combinations(range(1,1<<k),2):
        for sg,sh in product([-1,1],repeat=2):
            key = signature(a,b,sg,sh)
            assert key not in seen
            seen.add(key)
    for a in range(1<<k):
        assert signature(a,a,1,1) not in seen
    return len(seen)


def phases(k):
    pair_indices = list(combinations(range(k),2))
    for a in product(range(4),repeat=k):
        for c in range(1<<len(pair_indices)):
            yield [(sum(x for j,x in enumerate(a) if (b>>j)&1) +
                    2*sum((c>>t)&1 for t,(i,j) in enumerate(pair_indices) if (b>>i)&(b>>j)&1))%4
                   for b in range(1<<k)]


def moments():
    # g=2 Re sum b_j chi_j, with a dense Gaussian-integer row.
    b = [(0,0),(2,-1),(-1,3),(3,1),(0,-1),(4,1),(-3,-2),(1,2)]
    g = [2*sum(rotate(z,ph[i])[0] for i,z in enumerate(b)) for ph in phases(3)]
    assert len(g) == 512 and sum(g) == sum(x**3 for x in g) == 0
    assert sum(x*x for x in g) == len(g)*2*sum(map(mag,b))
    total = sum(signatures(k) for k in range(1,7))
    print("PASS exact cubic moments on 512 phases and", total, "unique signed pair characters")


def affine_bases(n):
    # One linear binary basis per coordinate subspace.
    seen = set()
    for k in range(n+1):
        for gens in combinations(range(1,1<<n),k):
            linear = [0]
            for v in gens:
                linear += [x^v for x in linear]
            key = tuple(sorted(linear))
            if len(set(key)) != 1<<k or key in seen:
                continue
            seen.add(key)
            for offset in range(1<<n):
                affine = tuple(x^offset for x in linear)
                if offset == min(affine):
                    yield k,affine


def stabilizers(n):
    for k,support in affine_bases(n):
        for ph in phases(k):
            yield dict(zip(support,ph))


def amplitude(A,ket,bra):
    z = (0,0)
    for (i,j),entry in A.items():
        if i in bra and j in ket:
            z = plus(z,rotate(entry,ket[j]-bra[i]))
    return z


def install(A,i,j,x,y):
    A[i,j] = plus(A.get((i,j),(0,0)),(x,y))
    if i != j:
        A[j,i] = plus(A.get((j,i),(0,0)),(x,-y))


def arrow(i,j,signs):
    A = {}
    install(A,i,i,2,0)
    install(A,i,j,*signs)
    return A


def combine(terms):
    A = {}
    for factor,B in terms:
        for k,(x,y) in B.items():
            A[k] = plus(A.get(k,(0,0)),(factor*x,factor*y))
    return A


def purity(A):
    trace = sum(v[0] for (i,j),v in A.items() if i==j)
    return Q(sum(map(mag,A.values())),trace**2)


def pauli(s,x,z):
    return {i^x:(a+2*z*i)%4 for i,a in s.items()}


def test_states():
    allstates = list(stabilizers(3))
    assert len(allstates) == 1080
    assert len({tuple(sorted(phi.items())) for phi in allstates}) == 1080
    pureface = arrow(0,4,(1,-1))
    # A mixed face with two active outcomes, a nondiagonal occupied logical
    # block and nonvanishing coherences into two other syndromes.
    mixed = combine([(2,arrow(0,4,(1,-1))), (1,arrow(1,6,(1,1))), (2,arrow(0,1,(1,1)))])
    assert purity(pureface) == 2 and purity(mixed) < 2
    for A in [pureface,mixed]:
        exp = [amplitude(A,psi,psi) for psi in allstates]
        assert all(im == 0 and re >= 0 for re,im in exp)
        assert min(re for re,im in exp) == 0
    logical = list(stabilizers(1))
    assert len(logical) == 6
    B = {(i,j):z for (i,j),z in mixed.items() if i<2 and j<2}
    Cs = [{(i,j%2):z for (i,j),z in mixed.items() if i<2 and j//2==b} for b in range(1,4)]
    for psi in logical:
        h = Q(amplitude(B,psi,psi)[0],len(psi))
        avg = 0
        for l,m in product(range(4),repeat=2):
            sumsq = 0
            for b,C in enumerate(Cs,1):
                other = pauli(psi,parity(b&l),parity(b&m))
                sumsq += Q(mag(amplitude(C,other,psi)),len(psi)**2)
            assert 2*sumsq <= h*h
            avg += 2*sumsq/16
        norm = sum(Q(mag(amplitude(C,{j:0},psi)),len(psi)) for j in range(2) for C in Cs)
        assert avg == norm <= h*h
    print("PASS 1080 three-qubit stabilizers for two witnesses; 96 controlled twirls; mixed purity",purity(mixed))


def full_phase_test():
    # Odd cardinality multisets are distinguishable by these finite characters.
    triples = 0
    for k in range(1,6):
        pairs = list(combinations(range(k),2))
        seen = set()
        for labels in combinations_with_replacement(range(1<<k),3):
            linear = sum(sum((x>>i)&1 for x in labels) << (2*i) for i in range(k))
            quadratic = sum((sum((x>>i)&(x>>j)&1 for x in labels)%2) << j0
                            for j0,(i,j) in enumerate(pairs))
            key = linear + (quadratic << (2*k))
            assert key not in seen
            seen.add(key)
        triples += len(seen)

    H = {}
    for i,j in combinations(range(8),2):
        install(H,i,j,(2*i+j)%5-2,(i+3*j)%7-3)
    def times(z,w):
        return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
    v = sum(map(mag,H.values()))
    cube = sum(times(times(H[i,j],H[j,k]),H[k,i])[0]
               for i,j,k in product(range(8),repeat=3) if i!=j and j!=k and k!=i)
    moments = [amplitude(H,dict(enumerate(phi)),dict(enumerate(phi))) for phi in phases(3)]
    assert all(b == 0 for a,b in moments)
    assert sum(a for a,b in moments) == 0 and sum(a*a for a,b in moments) == len(moments)*v
    assert sum(a**3 for a,b in moments) == 2*len(moments)*cube and cube != 0
    print("PASS",triples,"balanced triple signatures and dense-matrix moments",v,2*cube)


if __name__ == "__main__":
    moments()
    test_states()
    full_phase_test()
