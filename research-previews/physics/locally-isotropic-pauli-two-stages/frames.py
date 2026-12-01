"""Exact three-qubit frame and dephasing certificates, using only Python 3.10+."""
from itertools import combinations

# (primitive raw Bell weights, common denominator, (plane generator pair, translate, coefficient)).
PLANE_CERTIFICATES = [
    ((0, 0, 0, 0, 0, 0, 0, 1), 4, ((1, 2, 28, 27),)),
    ((0, 0, 0, 0, 0, 0, 3, 1), 2, ((1, 2, 20, 27),)),
    ((0, 0, 0, 0, 0, 3, 0, 1), 2, ((1, 2, 12, 27),)),
    ((0, 0, 0, 0, 3, 0, 0, 1), 2, ((1, 2, 28, 9), (3, 4, 32, 9))),
    ((0, 0, 0, 0, 9, 3, 3, 1), 1, ((1, 2, 4, 27),)),
    ((0, 0, 0, 3, 0, 0, 0, 1), 4, ((1, 2, 24, 27), (1, 2, 28, 27))),
    ((0, 0, 3, 0, 0, 0, 0, 1), 2, ((1, 2, 28, 9), (2, 5, 16, 9))),
    ((0, 0, 9, 3, 0, 0, 3, 1), 2, ((1, 2, 16, 27), (1, 2, 20, 27))),
    ((0, 3, 0, 0, 0, 0, 0, 1), 2, ((1, 2, 28, 9), (1, 6, 8, 9))),
    ((0, 9, 0, 3, 0, 3, 0, 1), 2, ((1, 2, 8, 27), (1, 2, 12, 27))),
    ((0, 9, 9, 0, 9, 0, 0, 5), 1, ((1, 2, 28, 27), (3, 5, 1, 27))),
    ((0, 9, 27, 0, 27, 0, 6, 11), 1, ((1, 2, 28, 54), (2, 4, 32, 27), (2, 5, 16, 27), (3, 5, 1, 27))),
    ((0, 27, 9, 0, 27, 6, 0, 11), 1, ((1, 2, 28, 54), (1, 4, 32, 27), (1, 6, 8, 27), (3, 5, 1, 27))),
    ((0, 27, 27, 6, 9, 0, 0, 11), 1, ((1, 2, 16, 27), (1, 2, 28, 54), (1, 6, 8, 27), (3, 5, 1, 27))),
    ((9, 0, 0, 3, 3, 0, 0, 1), 2, ((1, 2, 24, 9), (1, 2, 28, 9), (3, 4, 0, 18))),
    ((9, 0, 3, 0, 0, 3, 0, 1), 1, ((1, 2, 12, 9), (2, 5, 0, 9))),
    ((9, 3, 0, 0, 0, 0, 3, 1), 1, ((1, 2, 20, 9), (1, 6, 0, 9))),
    ((27, 0, 0, 0, 0, 6, 6, 5), 2, ((1, 2, 20, 27), (1, 2, 28, 54), (5, 40, 0, 36), (6, 48, 0, 18))),
    ((27, 0, 0, 3, 0, 3, 3, 4), 1, ((1, 2, 28, 27), (3, 5, 0, 27))),
    ((27, 0, 0, 6, 0, 0, 6, 5), 2, ((1, 2, 20, 27), (1, 2, 28, 54), (3, 24, 0, 36), (6, 48, 0, 18))),
    ((27, 0, 0, 6, 0, 6, 0, 5), 2, ((1, 2, 12, 27), (1, 2, 28, 54), (3, 24, 0, 36), (5, 40, 0, 18))),
    ((27, 9, 9, 3, 9, 3, 3, 1), 1, ((1, 2, 0, 27), (1, 2, 4, 27))),
]


def support(x):
    return (x | (x >> 3)) & 7


def sp(x, y):
    return (((x >> 3) & y) ^ ((y >> 3) & x)).bit_count() % 2


def rank_mod_prime(rows, prime=101):
    a = [row.copy() for row in rows]
    rank = 0
    for col in range(8):
        pivot = next((j for j in range(rank,len(a)) if a[j][col] % prime), None)
        if pivot is None:
            continue
        a[pivot], a[rank] = a[rank], a[pivot]
        inv = pow(a[rank][col], -1, prime)
        for j in range(rank+1, len(a)):
            factor = (a[j][col] * inv) % prime
            a[j] = [(x-factor*y) % prime for x,y in zip(a[j],a[rank])]
        rank += 1
    return rank


def vertices():
    exceptions = [(3,0,0,0,0,0,0,1), (6,3,3,0,3,0,0,1)]
    rays = [*exceptions]
    for raw, den, terms in PLANE_CERTIFICATES:
        totals = [0]*8
        for u,v,y,c in terms:
            assert 0 < u < v < 64 and 0 <= y < 64 and c > 0 and not sp(u,v)
            for p in (y,y^u,y^v,y^u^v):
                totals[support(p)] += c
        assert totals == [den*(3**j.bit_count())*raw[j] for j in range(8)]
        rays.append(raw)
    assert len(set(rays)) == len(rays) == 24
    inequalities = [[int(i==j) for j in range(8)] for i in range(8)]
    inequalities += [[(-1)**(s&~t).bit_count()*3**(s&t).bit_count() for t in range(8)]
                     for s in range(8)]
    for raw in rays:
        vals = [sum(x*y for x,y in zip(row,raw)) for row in inequalities]
        assert min(vals) >= 0
        assert rank_mod_prime([row for row,v in zip(inequalities,vals) if v==0]) == 7
    # The raw exceptional rays have opposite signs on the odd Pauli weights.
    for idx,raw in enumerate(exceptions):
        law = [raw[support(x)] for x in range(64)]
        for a in range(64):
            w = support(a).bit_count()
            lam = sum(v*(-1)**sp(a,x) for x,v in enumerate(law))
            assert 15*lam == sum(law)*(15,-3,3,1)[w]*(-1)**(idx*w)
    print("All 24 three-qubit vertices pass fresh facet-rank checks; 22 commuting-plane mixtures passed.")


def decompositions():
    # An unordered orthogonal decomposition into three nondegenerate symplectic planes.
    planes = sorted({tuple(sorted((u,v,u^v))) for u,v in combinations(range(1,64),2) if sp(u,v)})
    frames = []
    for p,q in combinations(planes,2):
        generators = p[:2] + q[:2]
        if any(sp(x,y) for x in p[:2] for y in q[:2]):
            continue
        r = tuple(x for x in range(1,64) if all(not sp(x,v) for v in generators))
        assert len(r)==3 and sp(r[0],r[1]) and (r[0]^r[1])==r[2]
        if q < r:
            frames.append((p,q,r))
    assert len(set(frames)) == len(frames) == 1120
    return frames


def stabilizer_bases():
    subspaces = {(0,)}
    for _ in range(3):
        subspaces = {tuple(sorted((*s, *(v^x for v in s)))) for s in subspaces
                     for x in range(1,64) if x not in s and all(not sp(x,v) for v in s)}
    assert len(subspaces)==135
    assert all(sum(x in s for s in subspaces)==15 for x in range(1,64))
    result = []
    for subspace in sorted(subspaces):
        nonzero = subspace[1:]
        chars = {tuple((-1)**sp(x,y) for x in nonzero) for y in range(64)}
        assert len(chars)==8
        result.append((nonzero,chars))
    return result


def mixed_frames():
    bases = stabilizer_bases()
    old = [(15,-3,3,1)[support(x).bit_count()] for x in range(64)]
    costs = {}
    for frame in decompositions():
        weight = [sum(any(sp(x,v) for v in p[:2]) for p in frame) for x in range(64)]
        numer = [e*(15,-3,3,1)[w] for e,w in zip(old,weight)]
        cost = 0
        for nonzero, characters in bases:
            vals = [numer[x] for x in nonzero]
            cost -= min(sum(i*j for i,j in zip(row,vals)) for row in characters)
        assert 0 <= cost <= 3375
        costs[cost] = costs.get(cost,0) + 1
    assert max(costs)==2631
    print("All 1120 relative frames passed; maximum allocation =", str(max(costs))+"/3375.")
    print("Allocation numerator multiplicities:", sorted(costs.items()))


if __name__ == "__main__":
    vertices()
    mixed_frames()
