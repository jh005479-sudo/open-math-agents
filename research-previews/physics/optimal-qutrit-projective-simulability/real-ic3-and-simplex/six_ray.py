"""Exact primal and dual certificates for the real IC3 qutrit POVM."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod

DELTA = F(1, 20)
V = F(144, 169)
AXES = range(3)
GROUP = list(product(permutations(AXES), product((1, -1), repeat=3)))
IDENTITY = tuple(tuple(F(i == j) for j in AXES) for i in AXES)


def canonical(x):
    sign = next(a for a in x if a)
    return tuple(sign*a for a in x)


def transform(g, x):
    perm, sign = g
    return tuple(sign[i]*x[perm[i]] for i in AXES)


def outer(x, denom=1):
    return tuple(tuple(F(a*b, denom) for b in x) for a in x)


def linear(*terms):
    return tuple(tuple(sum(c*A[i][j] for c,A in terms) for j in AXES) for i in AXES)


def trace(A):
    return sum(A[i][i] for i in AXES)


def conjugate(g, A):
    perm,sign = g
    return tuple(tuple(sign[i]*sign[j]*A[perm[i]][perm[j]] for j in AXES) for i in AXES)


def witness(ray):
    normal = tuple(int(a == 0) for a in ray)
    return linear((1,outer(ray,2)), (DELTA,outer(normal)))


def check_psd(A):
    assert all(A[i][j]==A[j][i] for i in AXES for j in AXES)
    for size in (1,2,3):
        for idx in combinations(AXES,size):
            determinant = 0
            for order in permutations(idx):
                inversions = sum(i>j for i,j in combinations(order,2))
                determinant += (-1)**inversions*prod(A[i][j] for i,j in zip(idx,order))
            assert determinant >= 0


def main():
    e12, e12m, e13, e23, e23m = (1,1,0),(1,-1,0),(1,0,1),(0,1,1),(0,1,-1)
    rays = sorted({canonical(transform(g,e12)) for g in GROUP})
    assert len(rays)==6
    mixed = [((12,13,-5),338,e12),((12,-13,-5),338,e12m),((5,0,12),169,e13)]
    tally = {r:linear((0,IDENTITY)) for r in rays}
    for g in GROUP:
        basis = [outer(transform(g,w),d) for w,d,_ in mixed]
        assert linear(*[(1,P) for P in basis])==IDENTITY
        for P,(_,_,r) in zip(basis,mixed):
            output = canonical(transform(g,r))
            tally[output] = linear((1,tally[output]),(F(1,len(GROUP)),P))
    for ray,effect in tally.items():
        assert effect == linear((V,outer(ray,4)),((1-V)/6,IDENTITY))

    # Each Y bounds the three score matrices assigned to this basis.
    Y_mixed = ((F(385,338),0,F(79,338)),(0,F(25,26),0),(F(79,338),0,F(413,676)))
    Y_positive = tuple(tuple(F(161,180) if i==j else F(19,90) for j in AXES) for i in AXES)
    # The rays e12,e13,e23m are orthogonal to (1,-1,-1).
    Y_negative = linear((1+DELTA,IDENTITY),(-1,outer((1,-1,-1),3)))
    certificates = {}
    for seed,Y,size,cap in [
        ((e12,e12m,e13), Y_mixed,12,F(141,52)),
        ((e12,e13,e23), Y_positive,4,F(161,60)),
        ((e12,e13,e23m), Y_negative,4,F(43,20))
    ]:
        orbit = {}
        for g in GROUP:
            key = frozenset(canonical(transform(g,r)) for r in seed)
            orbit[key] = conjugate(g,Y)
        assert len(orbit)==size and not certificates.keys() & orbit.keys()
        for triple,S in orbit.items():
            assert trace(S)==cap<=F(141,52)
            for r in triple:
                check_psd(linear((1,S),(-1,witness(r))))
        certificates.update(orbit)
    assert len(certificates)==20
    assert all(trace(witness(r))==1+DELTA for r in rays)
    assignments = 0
    for labels in product(rays,repeat=3):
        distinct = frozenset(labels)
        if len(distinct)<3:
            assert len(distinct)*(1+DELTA)<F(141,52)
        else:
            assert distinct in certificates
        assignments += 1
    assert assignments==216
    assert 1+2*V+DELTA*(1-V)==F(141,52)
    print('48 real projective bases, all six target effects at visibility',V)
    print('216 deterministic assignments, 20 distinct triples, 420 principal minors, maximum score 141/52')


if __name__=='__main__':
    main()
