"""Exact checks of oriented affine planes and nested determinantal measures."""
from fractions import Fraction
from itertools import combinations


def det(rows):
    """Integer Bareiss determinant, including row exchanges."""
    a = [list(row) for row in rows]
    n, sign, divisor = len(a), 1, 1
    for k in range(n-1):
        pivot = next((i for i in range(k,n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            sign = -sign
            a[k], a[pivot] = a[pivot], a[k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                val = a[k][k]*a[i][j] - a[i][k]*a[k][j]
                assert val % divisor == 0
                a[i][j] = val//divisor
        divisor = a[k][k]
    return sign*a[-1][-1]


def minor(columns, rows):
    return det([[col[i] for col in columns] for i in rows])


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def unit(i, scale):
    return [scale*int(i == j) for j in range(16)]


def frame_away(forbidden):
    """Two integer-scaled reflections on the complement of a coordinate set."""
    labels = [i for i in range(16) if i not in forbidden]
    a = [int(i in labels) * (-1 if i%3 else 1) for i in range(16)]
    b = [int(i in labels) * (-1 if i%5 < 2 else 1) for i in range(16)]

    def reflect(x,r):
        return [dot(r,r)*t - 2*dot(r,x)*u for t,u in zip(x,r)]

    columns = [reflect(reflect(unit(i,1),a),b) for i in labels]
    scale = len(labels)**2
    for i,j in combinations(range(len(columns)),2):
        assert dot(columns[i],columns[j]) == 0
    assert all(dot(c,c) == scale**2 for c in columns)
    return columns, scale


def affine_planes():
    by_direction = {}
    for a,b,c,d in combinations(range(16),4):
        if a^b^c^d == 0:
            direction = tuple(sorted([0,a^b,a^c,a^d]))
            by_direction.setdefault(direction,[]).append((a,b,c,d))
    assert len(by_direction) == 35
    assert all(len(cosets) == 4 for cosets in by_direction.values())
    return list(by_direction.values())


PLANES = affine_planes()


def four_form(u,v,ws,scale):
    total = 0
    for a,b in combinations(ws,2):
        cols = [u,v,a,b]
        total += sum(sum(minor(cols,rows) for rows in cosets)**2 for cosets in PLANES)
    return Fraction(total, scale**8)


def line_count(rows):
    indices = set(rows)
    return sum((i^j) in indices for i,j in combinations(rows,2))//3


def expectation(columns,scale):
    k = len(columns)
    weights = {}
    norm = scale**(2*k)
    for rows in combinations(range(1,16),k):
        mass = minor(columns,rows)**2
        count = line_count(rows)
        weights[count] = weights.get(count,0)+mass
    assert sum(weights.values()) == norm
    return {n: Fraction(w,norm) for n,w in weights.items()}


def mean(weights):
    return sum(n*w for n,w in weights.items())


def no_common_pauli(columns):
    # For real vectors, disregard the overall phase of a Pauli X^a Z^b.
    # Any eigenscalar on a real vector is +/-1 for the real signed permutation.
    for a in range(16):
        for b in range(16):
            if a == b == 0:
                continue
            images = [[(-1 if bin((i^a)&b).count("1")%2 else 1)*v[i^a] for i in range(16)]
                      for v in columns]
            if any(all(w == [sgn*t for t in v] for w,v in zip(images,columns)) for sgn in [-1,1]):
                return False
    return True


def nested_case():
    cols,sc = frame_away({0})
    e0 = unit(0,sc)
    v,ws = cols[0],cols[1:6]
    assert no_common_pauli([e0,v]) and no_common_pauli(ws)
    five = expectation(ws,sc)
    six = expectation([v]+ws,sc)
    for j in range(1,1+max(six)):
        assert sum(w for n,w in six.items() if n >= j+2) <= sum(w for n,w in five.items() if n >= j)
    direct = four_form(e0,v,ws,sc)
    assert direct == mean(six)-mean(five) and 0 < direct < 2
    # Rotate the displayed pair in its plane. Neither vector is the anchor.
    u1 = [3*a+4*b for a,b in zip(e0,v)]
    v1 = [-4*a+3*b for a,b in zip(e0,v)]
    assert four_form(u1,v1,[[5*x for x in w] for w in ws],5*sc) == direct
    print("PASS nested five/six determinantal laws, dense pair rotation and direct link", direct)


def coordinate_case():
    B = [0,1,2,4,8]
    cols,sc = frame_away(B)
    u,v = cols[:2]
    ws = [unit(i,sc) for i in B]
    assert no_common_pauli([u,v]) and no_common_pauli(ws)
    direct = four_form(u,v,ws,sc)
    counts = [sum((a^b)==h for a,b in combinations(B,2)) for h in range(16)]
    separate = sum(minor([u,v],[i,j])**2*counts[i^j] for i,j in combinations(range(16),2))
    assert direct == Fraction(separate, sc**4) and 0 < direct <= 2
    print("PASS coordinate five-plane on four independent binary directions", direct)

    # Sharpness in a coordinate three-qubit register embedded in four qubits.
    assert four_form(unit(0,1),unit(1,1),[unit(i,1) for i in [2,3,4,5,6]],1) == 2


def hyperplane_case():
    # Six independent blocks, one low and one high label per occupied mode.
    cols = [[3*int(j==i)+4*int(j==i+8) for j in range(16)] for i in range(1,7)]
    gram = [[dot(u[8:],v[8:]) for v in cols] for u in cols]
    hyperplane_mass = Fraction(det(gram), 5**12)
    assert hyperplane_mass == Fraction(16,25)**6 > 0
    law = expectation(cols,5)
    low_lines = sum(max(2-n,0)*w for n,w in law.items())
    value = four_form(unit(0,5), cols[0],cols[1:],5)
    assert value == Fraction(15282,15625)
    assert 2-value >= low_lines >= 2*hyperplane_mass
    print("PASS strict link deficit, hyperplane mass", 2-value, hyperplane_mass)


def ensemble_case():
    # Direct one-body occupation matrix on each unnormalized direction sum.
    vec = [i-8 for i in range(16)]
    norm = dot(vec,vec)
    for cosets in PLANES:
        total = 0
        for A,B in ((A,B) for A in cosets for B in cosets):
            if A == B:
                total += sum(vec[i]**2 for i in A)
            elif len(set(A)&set(B)) == 3:
                raise AssertionError("A one-body transition between distinct cosets would contribute")
        assert total == norm
    m = len(PLANES)
    from math import comb
    assert Fraction(m,comb(15,3)) == Fraction(1,13)
    assert Fraction(3*m,comb(15,4)) == Fraction(1,13)
    spectrum = [11,10,8,7,5,2,1]
    weights = [spectrum[i]*spectrum[j]*spectrum[k]*spectrum[l]
               for i,j,k,l in combinations(range(7),4)]
    masks = [i^j^k^l == 0 for i,j,k,l in combinations(range(7),4)]
    assert sum(masks) == 7 and len(masks) == 35
    assert sum(w for w,yes in zip(weights,masks) if yes) >= Fraction(sum(weights),5)
    print("PASS arbitrary-anchor occupation trace, both Haar fractions and coordinate comparator")


if __name__ == "__main__":
    nested_case()
    coordinate_case()
    hyperplane_case()
    ensemble_case()
