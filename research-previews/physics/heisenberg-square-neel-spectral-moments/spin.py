"""Exact finite-volume moment controls for the isotropic 4 by 4 square torus."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt

SIDE = 4
COUNT = SIDE * SIDE
ALL = (1 << COUNT) - 1
SCALE = 1 << 200


def integer_sqrt_bounds(value):
    assert value >= 0
    low = isqrt(value.numerator * SCALE**2 // value.denominator)
    return Q(low, SCALE), Q(low + 1, SCALE)


def perms():
    for shift_x, shift_y, exchange, sx, sy in product(range(4), range(4), (0, 1), (-1, 1), (-1, 1)):
        perm = []
        for i in range(COUNT):
            x, y = i % 4, i // 4
            if exchange:
                x, y = y, x
            perm.append(((sx * x + shift_x) % 4) + 4 * ((sy * y + shift_y) % 4))
        yield perm


def lattice(up=8):
    states = sorted(sum(1 << x for x in coords) for coords in combinations(range(COUNT), up))
    index = {state: i for i, state in enumerate(states)}
    changes = list(perms())
    orbit_id = {}
    reps = []
    for state in states:
        if state in orbit_id:
            continue
        orb = len(reps)
        reps.append(index[state])
        positions = [i for i in range(COUNT) if state >> i & 1]
        for p in changes:
            target = sum(1 << p[i] for i in positions)
            orbit_id[target] = orb
            if up == COUNT//2:
                orbit_id[target ^ ALL] = orb
    orbs = [orbit_id[t] for t in states]
    bonds = [(i, i // 4 * 4 + (i+1) % 4) for i in range(16)] + [(i,(i+4)%16) for i in range(16)]
    assert len(set(tuple(sorted(b)) for b in bonds)) == 32
    if up == 8:
        assert len(reps) == 107 and len(states) == 12870
    if up == 9:
        assert len(states) == 11440
    rows = []
    for t in states:
        rows.append(tuple(index[t ^ (1 << i) ^ (1 << j)] for i,j in bonds if ((t >> i) ^ (t >> j)) & 1))
    reduced = []
    for i in reps:
        row = Counter(orbs[j] for j in rows[i])
        pairs = [(j,2*v) for j,v in row.items()]
        pairs.append((orbs[i],64+2*len(rows[i])))
        reduced.append(tuple(pairs))
    return states, orbs, rows, reduced


def apply(rows, vector):
    return [sum(w * vector[j] for j,w in row) for row in rows]


def perron(rows):
    """Enclose the true vector relatively from approximate Collatz ratios and one common column."""
    v = [SCALE]*len(rows)
    for it in range(5000):
        z = apply(rows, v)
        if it % 32 == 0:
            ratios = [Q(zi,vi) for zi,vi in zip(z,v)]
            lo, hi = min(ratios), max(ratios)
            if hi/lo - 1 < Q(1,10**37):
                break
        largest = max(z)
        v = [max(1,zi*SCALE//largest) for zi in z]
    else:
        raise AssertionError('convergence check failed')
    j = max(range(len(rows)), key=v.__getitem__)
    col = [int(i==j) for i in range(len(rows))]
    m = 48
    for _ in range(m):
        col=apply(rows,col)
    assert min(col)>0
    coarse_hi=(hi.numerator+hi.denominator-1)//hi.denominator
    delta = min(Q(t*v[j],coarse_hi**m*vi) for t,vi in zip(col,v))
    rel = 2*m*(hi/lo-1)/delta
    assert rel < Q(3,10**35)
    print('Perron power steps',it,'orbit count',len(rows),'column floor',float(delta),'component relative error',float(rel))
    return v, lo, hi, rel


def moment_vector(states, weights, qx, qy, imaginary):
    table = (0,1,0,-1) if imaginary else (1,0,-1,0)
    phase = [table[(qx*(i%4)+qy*(i//4))%4] for i in range(16)]
    return [v * sum(a*(2*((t>>i)&1)-1) for i,a in enumerate(phase)) for t,v in zip(states,weights)]


def moment_intervals(states, rows, weights, energy, eerr, rel, qx, qy):
    # Measurement amplitudes are divided by 8. The integer shifted matrix below
    # equals 4*denominator*(H_M-energy) after the Marshall sign transform.
    norm = sum(t*t for t in weights)
    den = energy.denominator
    diagonals = [den*(32-2*len(row))-4*energy.numerator for row in rows]
    out = {k:Q(0) for k in (0,1,3,5)}
    for imaginary in (False,True):
        start = moment_vector(states, weights, qx, qy, imaginary)
        if not any(start):
            continue
        vec = start
        for k in range(6):
            if k in out:
                out[k] += Q(sum(a*b for a,b in zip(start,vec)), 64*norm*(4*den)**k)
            if k < 5:
                vec=[diag*t-2*den*sum(vec[j] for j in row) for diag,t,row in zip(diagonals,vec,rows)]
    bounds={}
    for k,val in out.items():
        # ||J_q|| <= 2, normalized vector difference <= 2*rel/(1-rel).
        err = 16*49**k * rel/(1-rel)
        if k:
            err += 4*k*49**(k-1)*eerr
        bounds[k]=(val-err,val+err)
    return bounds


def cap_parameters(h, a, b, c):
    d=h*b-a*a
    p2=(a*c-b*b)/d
    t=(h*c-a*b)/d
    assert d>0 and p2>0
    pl, _ = integer_sqrt_bounds(p2)
    sl,_=integer_sqrt_bounds(t+2*pl)
    # Any strictly positive rational parameters give a valid dual certificate.
    return sl,pl


def upper(h, intervals, s, p):
    c0=p*(s*s+p)/(2*s**3)
    factor=2*p*s**3
    coeff={1:(s**4-s*s*p+3*p*p)/factor,3:(3*p-2*s*s)/factor,5:1/factor}
    return h*c0+sum(a*intervals[k][int(a>=0)] for k,a in coeff.items())


