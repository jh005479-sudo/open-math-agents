"""Exact qubit–qutrit controls. Python 3.8+, no third-party dependencies."""
from itertools import permutations, product
from math import isqrt

POINTS = list(product(range(3), repeat=2))
LABELS = list(product(range(4), POINTS))
ZERO = (0, 0)
ONE = (1, 0)
W = [ONE, (0, 1), (-1, -1)]  # 1, omega, omega^2 in Z[omega]


def add(v, w):
    return (v[0] + w[0], v[1] + w[1])


def mul(v, w):
    a, b = v
    c, d = w
    return (a*c - b*d, a*d + b*c - b*d)


def scale(s, v):
    return (s*v[0], s*v[1])


def conj(v):
    return (v[0] - v[1], -v[1])


def total(values):
    a = b = 0
    for x, y in values:
        a, b = a+x, b+y
    return a, b


def minus(a, b):
    return ((a[0]-b[0]) % 3, (a[1]-b[1]) % 3)


def plus(a, b):
    return ((a[0]+b[0]) % 3, (a[1]+b[1]) % 3)


def shape(law, stage):
    """Local Clifford permutations/Pauli translations keep PPT and entanglement."""
    points = {}
    for (b, z), v in law.items():
        a, f = z
        for _ in range(stage % 3):
            b = ((b & 1) << 1) ^ (b >> 1) ^ ((b >> 1) << 1)
        if stage % 2:
            a, f = -f, a
        u = (a + stage) % 3
        points[b ^ (stage % 4), (u, (f + stage*a - stage) % 3)] = v
    assert len(points) == 36
    return points


def example():
    # A heavier product of qubit dephasing and Horodecki's alpha=4 qutrit
    # channel, plus the full uniform background and a correlated single spike.
    p = {}
    for b, (a, f) in LABELS:
        h = (6 if not f else 0) if not a else (4 if a == 1 else 1)
        p[b, (a, f)] = 1 + 20 * (b in (0, 2)) * h + 5 * (b == 1 and (a, f) == (0, 1))
    assert sum(p.values()) == 881
    assert 2 * p[1, (0, 1)] > sum(p[b, (0, 1)] for b in range(4))
    assert 3 * p[1, (0, 1)] > sum(p[1, z] for z in POINTS)
    return p


def realignment(p):
    raw = 0
    for v, (a, f) in LABELS:
        coeff = total(scale(w * (-1)**(((v & 1)*(b >> 1)+(v >> 1)*(b & 1)) % 2),
                            W[(f*u-a*j) % 3]) for (b, (u, j)), w in p.items())
        x, y = coeff
        raw += isqrt(x*x - x*y + y*y)
    assert raw > 6 * sum(p.values())
    return raw


def pt_sign(b):
    return -1 if b == 3 else 1


def hermitian_psd(m):
    assert all(m[i, j] == conj(m[j, i]) for i, j in product(range(3), repeat=2))
    for mask in range(1, 8):
        indices = [i for i in range(3) if mask & (1 << i)]
        det = ZERO
        for perm in permutations(indices):
            inv = sum(a>b for k, a in enumerate(perm) for b in perm[k+1:])
            term = scale((-1)**inv, ONE)
            for i, j in zip(indices, perm):
                term = mul(term, m[i,j])
            det = add(det, term)
        assert det[1] == 0 and det[0] >= 0


def block_seeds(p):
    """Each raw subnormalized R_s has denominator 2*total stage weight."""
    seeds = []
    for s in range(4):
        m = {(i,j): total(scale(pt_sign(s ^ b)*p[b, ((i+j) % 3, f)], W[(f*(i-j)) % 3])
                          for b in range(4) for f in range(3))
             for i, j in product(range(3), repeat=2)}
        hermitian_psd(m)
        seeds.append(m)
    trace = total(m[i,i] for m in seeds for i in range(3))
    assert trace == (2*sum(p.values()), 0)
    return seeds


def odd_effect(r):
    return {(i,j): conj(v) for (i,j),v in r.items()}


def odd_state(r):
    return {(i,j): conj(r[-i % 3, -j % 3]) for i,j in r}


def overlap(a, b, z):
    """Tr(a Ad(W_z)(b)), an ordinary integer here since it is real in Z[omega]."""
    u,f = z
    v = total(mul(mul(a[j,i], b[(i-u)%3, (j-u)%3]), W[((i-j)*f)%3])
              for i, j in product(range(3), repeat=2))
    assert v[1] == 0 and v[0] >= 0
    return v[0]


def convolve(p,q):
    return {(b,z):sum(w * q[b ^ i, minus(z,y)] for (i,y),w in p.items()) for b,z in LABELS}


def odd_block(left, right, p, q):
    emp = convolve(p, q)
    for b,z in LABELS:
        count = sum(overlap(odd_state(right[b ^ a]), odd_effect(left[a]), z) for a in range(4))
        assert count == 12 * emp[b,z]
    return emp


def five_stages(laws, seeds):
    # Stage order: an odd EB block (1,2), a full PPT stage (3), another
    # odd EB block (4,5). Separate normalized probabilities cancel exactly.
    sig1, tau1, sig2, tau2 = ([f(r) for r in seeds[k]] for k,f in
                               ((0,odd_effect),(1,odd_state),(3,odd_effect),(4,odd_state)))
    cond = {}
    successes = []
    for t, k, delta in product(range(4),range(4),POINTS):
        # The first odd outcome is set to zero by joint Weyl covariance,
        # leaving the difference of the two odd outcomes delta.
        ws = [sum(laws[2][i,z] * overlap(sig2[k], tau1[t], minus(z,delta)) for z in POINTS)
              for i in range(4)]
        for j in range(4):
            assert sum(pt_sign(j ^ i)*w for i,w in enumerate(ws)) >= 0
        assert max(ws)*2 <= sum(ws)
        for i,w in enumerate(ws):
            cond[t,k,i,delta] = w
        successes.append(sum(ws))
    # Bell weights of the effective endpoint measure/prepare maps, before
    # the odd displacement delta and integer normalization 3^2 * 2^4.
    end = {(s,l,z):overlap(tau2[l],sig1[s],z) for s,l,z in product(range(4),range(4),POINTS)}
    direct = laws[0]
    for p in laws[1:]:
        direct = convolve(direct,p)
    for b,y in LABELS:
        mass = sum(cond[t,k,b ^ s ^ t ^ k ^ l,delta] * end[s,l,minus(y,delta)]
                   for s,t,k,l,delta in product(range(4),range(4),range(4),range(4),POINTS))
        assert mass == 144 * direct[b,y]
    assert min(successes) > 0 and len(set(successes)) > 1
    return len(successes)


def zero_weight_control():
    # A product of sharp qubit and qutrit dephasing supplies actual zero
    # branches when orthogonal odd preparation and postselection are chosen.
    p = {(b,z):int(b in (0,2) and z[0] == 0) for b,z in LABELS}
    zero_branches = 0
    for initial, final in product(range(3),repeat=2):
        ws = [sum(p[b,(u,f)] * (int((initial+u)%3 == final)) for u,f in POINTS) for b in range(4)]
        assert max(ws)*2 <= sum(ws)
        zero_branches += sum(ws) == 0
    assert zero_branches == 6


def main():
    p = example()
    laws = [shape(p,k) for k in range(5)]
    assert len({tuple(q[label] for label in LABELS) for q in laws}) == 5
    witness = [realignment(q) for q in laws]
    assert len(set(witness)) == 1
    seeds = [block_seeds(q) for q in laws]
    for i,j in ((0,1),(3,4)):
        odd_block(seeds[i],seeds[j],laws[i],laws[j])
    count = five_stages(laws,seeds)
    zero_weight_control()
    print("All five distinct dimension-six stages are PPT and entangled.",
          "Realignment sum is at least %d/881 > 6." % witness[0])
    print("Two block reconstructions, %d conditional binary PPT branches," % count,
          "all 36 final Bell weights and six zero-weight controls passed.")


if __name__ == "__main__":
    main()
