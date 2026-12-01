"""Exact finite controls for the cube and rank-seven manuscripts, Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random


def norm(v):
    return sum(a*a+b*b for a,b in v)


def purity(v):
    """Fourth moment for a vector of Gaussian integers, without normalizing its norm."""
    d = len(v)
    total = 0
    for a in range(d):
        re, im = [], []
        for x,(u,w) in enumerate(v):
            y,z = v[x^a]
            re.append(u*y+w*z)
            im.append(u*z-w*y)
        size = 1
        while size < d:
            for k in range(0,d,2*size):
                for i in range(k,k+size):
                    for arr in (re,im):
                        j = i+size
                        arr[i],arr[j] = arr[i]+arr[j],arr[i]-arr[j]
            size *= 2
        total += sum((r*r+i*i)**2 for r,i in zip(re,im))
    return F(total,d)


def code_test(v,k):
    p, s = norm(v[:k]), norm(v[k:])
    assert p >= s
    a = purity(v)
    b = purity(v[:k])+14*p*p*s*s+s**4
    assert a <= b
    return a == b


def check_states():
    count, exact = 0, 0
    for d in (2,4,8,16):
        for j in range(1,d):
            for a,b in ((1,0),(2,0),(0,2),(-2,0),(0,-2),(1,1),(2,1),(-1,2)):
                v = [(0,0)]*d
                v[0],v[j] = (3,0),(a,b)
                equality = code_test(v,1)
                assert equality == (a*b == 0)
                exact += equality
                count += 1
    rng = Random(31977)
    for d in (4,8,16,32):
        for k in (1,2,4,8,16):
            if k >= d:
                continue
            for seed in range(12):
                vals = [(rng.randrange(-3,4),rng.randrange(-3,4)) for _ in range(d)]
                # Product internal/syndrome states, and correlated complex blocks.
                if seed%3 == 0:
                    internal = vals[:k]
                    shifts = [rng.randrange(1,4) for _ in range(d//k)]
                    shifts[0] = 4*(d//k)
                    vals = [(w*a,w*b) for w in shifts for a,b in internal]
                else:
                    vals[0] = (5*d,2*seed)
                assert norm(vals) and 2*norm(vals[:k]) >= norm(vals)
                code_test(vals,k)
                count += 1
    print(f"{count} Gaussian-integer state/code tests passed, including {exact} scalar two-word saturations.")


def cube(x,a,b,c):
    return (x,x^a,x^b,x^a^b,x^c,x^a^c,x^b^c,x^a^b^c)


def check_cubes():
    amps = [19,2,1,3,1,3,4,1]
    p = [z*z for z in amps]
    fibers, contributions = {},Counter()
    for x,a,b,c in product(range(8),repeat=4):
        words = cube(x,a,b,c)
        fiber = tuple(i for i,y in enumerate(words) if y == 0)
        fibers.setdefault(len(fiber),set()).add(fiber)
        contributions[len(fiber)] += prod(amps[y] for y in words)
    assert {n:len(v) for n,v in fibers.items()} == {8:1,4:14,2:28,1:8,0:1}
    assert sum(contributions.values()) == purity([(x,0) for x in amps])
    q,s = p[0],sum(p[1:])
    spare = s*s-sum(x*x for x in p[1:])
    assert contributions[4] == 14*q*q*(s*s-spare)
    assert 3*contributions[2] <= 28*q*s*spare
    assert 7*contributions[1]**2 <= 64*q*s**3*spare**2
    assert contributions[0] <= s**4
    assert 8**2*9 < 7*(42-28)**2
    print("4,096 affine cubes agree with the independent fourth Pauli moment and each fiber bound.")


def check_labels():
    def rank(words):
        pivots = {}
        for x in words:
            while x:
                k = x.bit_length()-1
                if k not in pivots:
                    pivots[k] = x
                    break
                x ^= pivots[k]
        return len(pivots)

    def planes(words):
        return [q for q in combinations(words,4) if not q[0]^q[1]^q[2]^q[3]]
    small = planes(range(6))
    large = planes(range(7))
    assert len(small)==3 and all(sum(i in t for t in small)==2 for i in range(6))
    assert len(large)==7 and sum(6 in t for t in large)==4
    counts = Counter()
    for labels in combinations(range(16),6):
        affine = rank([x^labels[0] for x in labels[1:]])
        p = len(planes(labels))
        assert affine <= 3 or p <= 1
        counts[affine,p] += 1
    assert sum(counts.values()) == 8008
    assert F(1,4*6**8) < F(1,294) and F(7,9) < F(9,10)**2
    assert F(9,10)+F(1,5376*6) < 1
    assert F(2,5376)+9 < F(60,7)*6
    print(f"All 8,008 six-label placements in four bits and the collar endpoint constants passed: {dict(counts)}.")


def check_commutators():
    # Three placements of the seventh eigenmode among labels 6 and 14.
    # Integer C is 25 times a density times its common eigenvalue denominator.
    d = 16
    for co,si in ((5,0),(3,4),(0,5)):
        matrix = [[0]*d for _ in range(d)]
        weights = [13,13,11,7,5,2,1]
        for i,t in enumerate(weights[:6]):
            matrix[i][i] = 25*t
        matrix[6][6],matrix[14][14] = co*co,si*si
        matrix[6][14] = matrix[14][6] = co*si
        masses, comms = [], []
        for a,b in product(range(d),repeat=2):
            sign = [1-2*((b&x).bit_count()%2) for x in range(d)]
            coeff = sum(sign[x]*matrix[x][x^a] for x in range(d))
            masses.append(coeff*coeff)  # Real XZ gives the same modulus as Hermitian Pauli.
            comms.append(sum((matrix[i][j^a]*sign[j]-sign[i^a]*matrix[i^a][j])**2
                             for i,j in product(range(d),repeat=2)))
        weight = [0]*len(masses)
        for i,(a,b) in enumerate(product(range(d),repeat=2)):
            for j,(x,z) in enumerate(product(range(d),repeat=2)):
                if ((a&z)^(b&x)).bit_count()%2:
                    weight[i] += masses[j]
            assert comms[i]*d == 4*weight[i]
        anticomm_twice = sum(m*w for m,w in zip(masses,weight))
        assert sum(m*h for m,h in zip(masses,comms))*d == 4*anticomm_twice
        phase_mass = sum(masses[:d])
        assert (sum(masses)-phase_mass) == d*sum(matrix[i][j]**2 for i,j in product(range(d),repeat=2) if i!=j)
    print("All 768 individual Pauli commutators and all three dephasing masses match exact matrix calculations.")


if __name__ == "__main__":
    check_cubes()
    check_states()
    check_labels()
    check_commutators()
