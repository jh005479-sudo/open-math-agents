"""Exact controls for the Bell-spectrum and closest-fidelity manuscripts, Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

F = Fraction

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


def h(t):
    return -t**4+8*t**3-14*t*t+8*t-1


def curve_controls():
    lo,hi = F(17,100),F(27,100)
    assert (3-lo)**2 > 8 and (2-hi)**2 < 3
    assert 64*hi/7 <= F(25,9)
    assert 14-46*hi > 0
    assert F(83,2)*lo+14*lo-46*lo*lo-8 == F(66,625)
    for y,r in product([F(i,100) for i in range(17,28)],repeat=2):
        upper = 8-14*(r+y)+8*(r*r+r*y+y*y)
        assert h(r)-h(y) == (r-y)*(upper-(r**3+r*r*y+r*y*y+y**3))
        assert upper <= 2*(14-11*r-F(1,4))*y
    # Parity imbalance on a rank-one affine map accounts for both phase-sensitive cubes.
    zeros = []
    for m in range(1,8):
        for offset in (0,1):
            indices = [x for x in range(8) if (m&x).bit_count()%2 != offset]
            zeros.append(sum((-1)**x.bit_count() for x in indices))
    assert sorted(zeros) == [-4]+[0]*12+[4]
    for i in range(58,100):
        z = F(i,100)
        p,s = (1+z)/2,(1-z)/2
        reference = p**4+14*p*p*s*s+s**4
        if 2*z*z<=1:
            upper = (1+2*z**4+(1-2*z*z)**2)/2
            assert reference-p**4*h(s/p)==upper
            assert 0<=1-2*z*z<=z*z
        else:
            upper = (1+z**4+(1-z*z)**2)/2
            assert reference==upper
    print("All divided differences and 42 rational Bloch examples pass, with 12 neutral and two phase-sensitive cubes.")


def affine_supports(d):
    spaces = {frozenset({0}): ()}
    for h in range(1, d):
        for space, basis in list(spaces.items()):
            if h not in space:
                larger = space | {x ^ h for x in space}
                spaces.setdefault(larger, basis + (h,))
    for space, basis in spaces.items():
        for origin in range(d):
            if min(origin ^ x for x in space) != origin:
                continue
            labels = [origin]
            for h in basis:
                labels.extend([x ^ h for x in labels])
            yield labels


def stabilizers(d):
    for support in affine_supports(d):
        m = len(support).bit_length() - 1
        pairs = list(combinations(range(m), 2))
        for linear in product(range(4), repeat=m):
            for quadratic in product(range(2), repeat=len(pairs)):
                coeff = [0j] * d
                for x, label in enumerate(support):
                    e = sum(t * (x >> i & 1) for i, t in enumerate(linear))
                    e += 2 * sum(t * (x >> i & 1) * (x >> j & 1)
                                 for t, (i, j) in zip(quadratic, pairs))
                    coeff[label] = (1, 1j, -1, -1j)[e % 4]
                yield tuple(coeff), len(support)


def square(z):
    # Every complex number here has small integer real and imaginary parts.
    assert z.real.is_integer() and z.imag.is_integer()
    return int(z.real) ** 2 + int(z.imag) ** 2


def projections(v, stabs):
    norm = sum(square(x) for x in v)
    best, phi, weight = Fraction(-1), None, None
    for u, size in stabs:
        val = Fraction(square(sum((a.conjugate() * b for a, b in zip(u, v)), 0j)),
                       size * norm)
        if val > best:
            best, phi, weight = val, u, size
    d = len(v)
    integer_weights = []
    for a, b in product(range(d), repeat=2):
        amp = sum((phi[i ^ a].conjugate() * v[i] * (-1) ** ((b & i).bit_count() % 2)
                   for i in range(d)), 0j)
        integer_weights.append(square(amp))
    scale = norm * weight
    assert sum(integer_weights) == d * scale
    T = Fraction(sum(w * w for w in integer_weights), d * scale * scale) - best * best
    return best, T


def clifford(v):
    """An integral multiple of H on bit one, S on bit zero, then a CNOT."""
    d = len(v)
    evolved = [v[x ^ 2] + (1 if not x & 2 else -1) * v[x] for x in range(d)]
    return [evolved[x ^ ((x & 1) << 1)] * (1j if x & 1 else 1) for x in range(d)]


def controls(d):
    stabs = list(stabilizers(d))
    assert len(stabs) == len({v for v, _ in stabs}) == {4: 60, 8: 1080}[d]
    rng = Random(903 + d)
    branches = Counter()
    vectors = []
    for _ in range(80):
        phi, _ = rng.choice(stabs)
        noise = [complex(rng.randrange(-3, 4), rng.randrange(-3, 4)) for _ in range(d)]
        amplitude = rng.randrange(0, 16)
        vectors.append([a * amplitude + b for a, b in zip(phi, noise)])
    for a, b, c in product((7, 9, 13), range(1, 8), range(0, 6)):
        v = [complex(a, 0), complex(b, c)] + [0j] * (d - 2)
        vectors.append(clifford(v))
    for v in vectors:
        if not any(v):
            continue
        p, T = projections(v, stabs)
        z = 2*p - 1
        if z < 0 or 3*z*z < 1:
            branches["outside"] += 1
            continue
        if 2*z*z <= 1:
            label = "complex"
            cap = (1 + 2*z**4 + (1-2*z*z)**2)/2
        else:
            label = "real"
            cap = (1 + z**4 + (1-z*z)**2)/2
        norm = sum(square(x) for x in v)
        moment = purity([(int(t.real), int(t.imag)) for t in v]) / norm**4
        assert cap - moment >= p*p*((1-p)**2 - T)/4
        branches[label] += 1
        if cap == moment:
            branches[label + "_equal"] += 1
    assert branches["complex"] > 10 and branches["real"] > 10
    assert branches["complex_equal"] and branches["real_equal"]
    return branches



def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def sub(x, y):
    return (x[0]-y[0], x[1]-y[1])


def scale(x, a):
    return (a*x[0], a*x[1])


def phase(x, turns):
    return (x, (-x[1], x[0]), (-x[0], -x[1]), (x[1], -x[0]))[turns % 4]


def rows_rotate(matrix, i, j, u, w, turns):
    """Multiply an exact integer matrix by (u²+w²) times a Gaussian rational unitary."""
    c, h, den = u*u-w*w, 2*u*w, u*u+w*w
    new = [[scale(x, den) for x in row] for row in matrix]
    for k, (x, y) in enumerate(zip(matrix[i], matrix[j])):
        new[i][k] = add(scale(x, c), scale(phase(y, turns), h))
        new[j][k] = sub(scale(y, c), scale(phase(x, -turns), h))
    return new


def rotate(matrix, i, j, u, w, turns, side):
    if side:
        return list(zip(*rows_rotate(list(zip(*matrix)), i, j, u, w, turns)))
    return rows_rotate(matrix, i, j, u, w, turns)


def partition(matrix):
    """Four squared Bell coefficients per two-by-two block with a common denominator."""
    blocks = {}
    for i in range(0, len(matrix), 2):
        for j in range(0, len(matrix[0]), 2):
            a, b, c, d = matrix[i][j], matrix[i][j+1], matrix[i+1][j], matrix[i+1][j+1]
            amps = [add(a,d), sub(a,d), add(b,c), sub(b,c)]
            blocks[i,j] = [x*x+y*y for x,y in amps]
    return blocks


def pairing(weights):
    return sum(x*x for x in weights)/2 + 3*sum(x*y for x,y in zip(weights[0::2], weights[1::2]))


def multiply(x, y):
    return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])


def skew_control(matrix, t, weight, all_signs):
    nr, nc = len(matrix), len(matrix[0])
    def minors(i,j):
        return [sub(multiply(matrix[i][k],matrix[j][k+1]),
                    multiply(matrix[i][k+1],matrix[j][k])) for k in range(0,nc,2)]
    bound = weight**2*sum(a*b for a,b in zip(t[0::2],t[1::2]))
    matching = sum(norm(minors(i,i+1)) for i in range(0,nr,2))
    assert matching <= bound
    if all_signs:
        terms = [(i,j,minors(i,j)) for i,j in combinations(range(nr),2)]
        average_numerator = 0
        for signs in product((-1,1),repeat=nc//2):
            observed = full = 0
            for i,j,c in terms:
                re = sum(s*x for s,(x,y) in zip(signs,c))
                im = sum(s*y for s,(x,y) in zip(signs,c))
                mass = re*re+im*im
                full += mass
                if i%2 == 0 and j == i+1:
                    observed += mass
            assert observed <= full <= bound
            average_numerator += observed
        assert average_numerator == matching*(2**(nc//2))


def matrix_control(values, nr, nc, moves, near):
    m = [[(values[i] if i==j and i<len(values) else 0, 0)
          for j in range(nc)] for i in range(nr)]
    for i, j, u, w, turn, side in moves:
        m = rotate(m, i, j, u, w, turn, side)
    flat = [x for row in m for x in row]
    den = 2*norm(flat)
    blocks = partition(m)
    assert sum(sum(a) for a in blocks.values()) == den
    norm0 = sum(x*x for x in values)
    t = [F(x*x,norm0) for x in values]
    total = F(sum(x*x for a in blocks.values() for x in a),den*den)
    assert total <= pairing(t)
    skew_control(m, t, den//2, bool(moves) and moves[0][2] == 3 and len(values) == 3)
    if not moves:
        assert total == pairing(t)
    if not near:
        return 0
    q = F((values[0] + values[1])**2,2*norm0)
    r = F((values[0] - values[1])**2,2*norm0)
    s = 1-q
    assert s <= F(1,256)
    C = r*r+pairing(t[2:]) if len(t)>2 else r*r
    p = F(blocks[0,0][0],den)
    delta = q-p
    T = total-p*p
    assert delta >= 0
    if p >= 1-8*s:
        assert T <= C+48*s*delta
    full = purity(flat) / norm(flat)**4
    leading = q**4 + 14*q*q*C
    if not moves:
        assert full >= leading
    rest = full-leading-F(28,3)*q*s*(s*s-C)-s**4
    if rest>0:
        assert 7*rest**2 <= 64*q*s**3*(s*s-C)**2
    return int(0<delta<=7*s)


def check_matrices():
    rng = Random(49611)
    total, positive_delta, total_near = 0, 0, 0
    for nr, nc in ((2,2),(2,8),(4,4),(4,8),(8,4),(8,8),(8,16)):
        for seed in range(10):
            rank = 2+seed%(min(nr,nc)-1)
            near = seed%3 != 2
            if near:
                vals = [310+rng.randrange(16),310]+sorted((rng.randrange(1,9) for _ in range(rank-2)),reverse=True)
            else:
                vals = sorted((rng.randrange(1,17) for _ in range(rank)),reverse=True)
            for sample in range(4):
                moves = []
                if sample:
                    for k in range(3):
                        side = (seed+k+sample)%2
                        dim = nc if side else nr
                        i,j = rng.sample(range(dim),2)
                        u = (3, 36, 141)[sample-1]
                        moves.append((i,j,u,1,rng.randrange(4),side))
                positive_delta += matrix_control(vals,nr,nc,moves,near)
                total += 1
                total_near += int(near)
    assert positive_delta>=40
    print(f"{total} exact rectangular Bell collision controls; {total_near} near-Bell physical fourth moments; {positive_delta} positive overlap defects eligible for (5).")


def equal_tail_control():
    for a in (26,29,38,67,109):
        den = 2*a*a+5
        s,q = F(5,den), F(2*a*a,den)
        flat = [(a if i==j and i<2 else int(i==j and i<7),0)
                for i,j in product(range(8),repeat=2)]
        assert purity(flat)/den**4 == (q**4+F(119,25)*q*q*s*s
                                        +F(336,125)*q*s**3+F(313,625)*s**4)
    print("Five exact full seven-mode moments match the sorted equal-tail formula.")


def check_constants():
    s = F(1,256)
    assert F(255,256) > F(399,400)**2 and 1-8*s > F(31,32)**2
    assert (F(399,400)-F(1,16))**2 > 2*F(13,20)**2
    assert F(399,400)+F(31,32)>F(31,16)
    assert (F(3,2)*(F(13,20)-F(2,16))*F(31,16))**2 > 2
    assert (1+F(1,16))**2 < 2*F(19,25)**2
    assert F(19,25)+F(1,16) < F(5,6)
    assert 2*F(19,25)*F(3,2) < F(7,3)
    assert 4*F(97,48)**3*F(7,3)/16 < 5
    assert 9+F(100,3)+5 < 48
    assert 4*(1-8*s)**3 > F(7,2)
    assert F(-7,2)+672*s+950*s*s+2048*s**3 < 0
    assert F(28,3)+F(8,16)*F(2,5)+s < 10
    print("All rational endpoint, projection, collision and absorption controls pass.")


if __name__ == "__main__":
    check_constants()
    check_matrices()
    equal_tail_control()
    curve_controls()
    for d in (4, 8):
        print(f"dimension {d} exhaustive stabilizer-frame tests: {dict(controls(d))}")
