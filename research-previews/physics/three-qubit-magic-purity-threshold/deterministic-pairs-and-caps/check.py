"""Exact controls for the three-qubit deterministic-Pauli proof. Python 3.8+."""
from itertools import combinations, product
from random import Random


EDGES = list(combinations(range(6), 2))
EDGE_INDEX = {e: k for k, e in enumerate(EDGES)}
WEDGES = [[(EDGE_INDEX[tuple(sorted((i, j)))], EDGE_INDEX[tuple(sorted((i, k)))])
           for i in range(6) if i not in (j, k)] for j, k in EDGES]


def maxima(weights):
    return [max(weights[a]+weights[b] for a, b in wedges) for wedges in WEDGES]


def graph():
    # At half-integral weights all weights 1 form a matching. Enumerate the
    # matching, then all subsets of eligible remaining edges of weight 1/2.
    counts = [0]*4
    sharp = 0
    for size in range(4):
        for matching in combinations(range(15), size):
            vertices = set(v for e in matching for v in EDGES[e])
            if len(vertices) != 2*size:
                continue
            free = [e for e, (i, j) in enumerate(EDGES) if i not in vertices and j not in vertices]
            for mask in range(1 << len(free)):
                x = [0]*15
                for e in matching:
                    x[e] = 2
                for bit, e in enumerate(free):
                    x[e] = (mask >> bit) & 1
                ds = maxima(x)
                y = [2-v for v in ds]
                assert min(y) >= 0
                u, v = sum(t*t for t in x), sum(t*t for t in y)
                assert 2*u <= sum(ds) and 4*u+v <= 60
                if 4*u+v == 60 and 8 <= u <= 12:
                    sharp += 1
                    assert matching
                counts[size] += 1
    rng = Random(339288)
    for _ in range(2000):
        x = [rng.randrange(101) for _ in EDGES]
        den = max(100, max(maxima(x)))
        ds = maxima(x)
        y = [den-v for v in ds]
        assert 4*sum(v*v for v in x) <= den*sum(ds)
        assert 4*sum(v*v for v in x)+sum(v*v for v in y) <= 15*den*den
    print("PASS half-integral edge assignments by heavy matching size", counts,
          "potential equality assignments", sharp, "and 2000 rational edge arrays")


# A Pauli is a tuple of local labels I, X, Y, Z = 0,1,2,3.
# i^phase times the returned Hermitian label is the ordered product.
def multiply(p, q):
    phase = 0
    for u,v in zip(p,q):
        if u and v and u != v:
            phase += 1 if (u,v) in ((1,2),(2,3),(3,1)) else -1
    return tuple(u ^ v for u,v in zip(p,q)), phase % 4


def bases(n):
    ident = (0,)*n
    groups = {frozenset((ident,)): {ident: 1}}
    labels = list(product(range(4), repeat=n))
    for _ in range(n):
        larger = {}
        for subgroup, signed in groups.items():
            for p in labels:
                if p in subgroup:
                    continue
                new = {multiply(r,p): sign for r,sign in signed.items()}
                if any(phase % 2 for _,phase in new):
                    continue
                h = signed.copy()
                h.update({r: sign*((-1)**(phase//2)) for (r,phase),sign in new.items()})
                enlarged = frozenset(h)
                if enlarged not in larger:
                    larger[enlarged] = h
        groups = larger
    # Conjugating by all Paulis gives each character of each commuting group.
    result = []
    for signed in groups.values():
        basis = set()
        for w in labels:
            basis.add(tuple(sorted((r, value*(-1 if multiply(r,w)[1] % 2 else 1))
                                   for r,value in signed.items())))
        assert len(basis) == 2**n
        result.append([dict(s) for s in basis])
    assert len(result) == {2: 15, 3: 135}[n]
    return result


def pauli_duads():
    gammas = [(1,0),(2,0),(3,1),(3,2),(3,3)]
    paulis = [gammas[i] if j == 5 else multiply(gammas[i],gammas[j])[0] for i,j in EDGES]
    assert len(set(paulis)) == 15
    checked = 0
    for a,b in combinations(range(15),2):
        p, phase = multiply(paulis[a],paulis[b])
        meet = set(EDGES[a]) & set(EDGES[b])
        assert bool(phase % 2) == bool(meet)
        if meet:
            third = tuple(sorted(set(EDGES[a]) ^ set(EDGES[b])))
            assert paulis[EDGE_INDEX[third]] == p
            r,s = paulis[a],paulis[b]
            first, sf = multiply((1,)+r, (3,)+s)
            other, so = multiply((3,)+r, (1,)+s)
            assert first == other == (2,)+p and sf % 2 == 0 and so == (sf+2) % 4
            checked += 1
    assert checked == 60
    print("PASS signed physical Pauli products on all", checked, "incident pairs")
    return paulis


def physical():
    paulis = pauli_duads()
    logical = [s for basis in bases(2) for s in basis]
    physical_bases = bases(3)
    # Verify the full two-qubit design moment matrix, including mixed terms.
    for r,s in product([(0,0)]+paulis,repeat=2):
        moment = sum(v.get(r,0)*v.get(s,0) for v in logical)
        assert moment == (60 if r == s == (0,0) else 12 if r == s else 0)
    rng = Random(514237)
    examples = [[(1, 1, logical[0])],
                [(1, sign, v) for v in logical for sign in (-1,1)]]
    for _ in range(22):
        examples.append([(rng.randrange(1,8), rng.choice((-1,1)), rng.choice(logical))
                         for _ in range(rng.randrange(3,30))])
    labels = list(product(range(4),repeat=3))
    for idx, mixture in enumerate(examples):
        den = sum(w for w,sign,s in mixture)
        a = {p:sum(w*(sign if p[0]==2 else 1)*s.get(p[1:],0) for w,sign,s in mixture)
             for p in labels}
        occupied = 8
        for basis in physical_bases:
            vals = [sum(a[p]*sg for p,sg in state.items()) for state in basis]
            assert min(vals) >= 0 and sum(vals) == 8*den
            occupied = min(occupied, sum(v>0 for v in vals))
        x = [abs(a[(0,)+p]) for p in paulis]
        y = [abs(a[(2,)+p]) for p in paulis]
        u,v,w = sum(z*z for z in x), sum(z*z for z in y), a[2,0,0]**2
        assert all(d+t <= den for d,t in zip(maxima(x),y))
        assert 4*u+v <= 15*den**2 and v+5*w <= 5*den**2+u
        assert sum(t*t for t in a.values()) == 3*den**2+3*u+v+w <= 16*den**2
        if idx == 0:
            assert 3*den**2+3*u+v+w == 16*den**2
        if idx == 1:
            assert sum(abs(t)==den for p,t in a.items() if any(p)) == 2
            assert occupied == 4
    print("PASS 256 second moments, 24 exact three-qubit witnesses, 1080 stabilizer tests each")


if __name__ == "__main__":
    graph()
    physical()
