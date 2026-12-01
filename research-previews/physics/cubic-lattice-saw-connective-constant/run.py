"""Cubic SAW certificate. All decisions and endpoints use integer arithmetic."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, isqrt
import json

if not __debug__:
    raise RuntimeError("Run this certificate without Python optimization flags.")

# Interval endpoints are integer multiples of 1/SCALE.
SCALE = 10**31
ZERO = (0, 0)
ONE = (SCALE, SCALE)
ORIGIN = (0, 0, 0)
DIGITS = 10**9

def box(n, d=1):
    return n*SCALE//d, -((-n*SCALE)//d)

def add(a, b):
    return a[0]+b[0], a[1]+b[1]

def sub(a, b):
    return a[0]-b[1], a[1]-b[0]

def mul(a, b):
    products = (a[0]*b[0], a[1]*b[0], a[0]*b[1], a[1]*b[1])
    return min(products)//SCALE, -((-max(products))//SCALE)

def div(a, b):
    assert b[0]*b[1] > 0
    inv = (SCALE**2//b[1], -((-SCALE**2)//b[0]))
    return mul(a, inv)

def sqrt_integer(n):
    lo = isqrt(n*SCALE**2)
    return lo, lo+1

def atan_inv(n):
    terms = [Fraction((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(25)]
    hi = sum(terms)
    lo = hi+Fraction(-1,51*n**51)
    return box(lo.numerator,lo.denominator)[0], box(hi.numerator,hi.denominator)[1]

def watson():
    """Glasser--Boersma (2): K/(pi/2) has a positive hypergeometric series."""
    r2, r3, r6 = map(sqrt_integer, (2,3,6))
    k = mul(sub(box(2),r3),sub(r3,r2))
    k2 = mul(k,k)
    assert 0 < k2[0] <= k2[1] < SCALE//100
    value, power = ZERO, ONE
    for n in range(20):
        value = add(value,mul(box(comb(2*n,n)**2,16**n),power))
        power = mul(power,k2)
    value = add(value,(0,div(power,sub(ONE,k2))[1]))
    pref = sub(sub(add(box(18),mul(box(12),r2)),mul(box(10),r3)),mul(box(7),r6))
    g0 = mul(pref,mul(value,value))
    pi = sub(mul(box(16),atan_inv(5)),mul(box(4),atan_inv(239)))
    return g0, div(ONE,mul(mul(pi,pi),g0))

# For sorted l >= m >= n and l-m <= 1, the entries needed in this
# certificate come from Table 1 of Glasser and Boersma, J. Phys. A (2000).
TABLE = """
000 1 0 0
100 1 0 -1/3
110 5/12 -1/2 0
111 -1/8 3/4 0
210 3/8 -9/4 1/3
211 -2/3 2 0
220 73/36 -29/6 0
221 -15/16 21/8 0
222 5/8 -27/20 0
320 319/48 -119/8 -1/3
321 -125/36 269/30 0
322 35/16 -213/40 0
330 50/3 -1046/25 0
331 -35/3 148/5 0
332 35/9 -1012/105 0
333 -35/16 1587/280 0
430 2641/48 -28049/200 1/3
431 -1505/36 110851/1050 0
432 525/32 -4617/112 0
440 6025/36 -620161/1470 0
441 -4165/32 919353/2800 0
540 18471/32 -28493109/19600 -1/3
433 -595/72 8809/420 0
442 2975/48 -31231/200 0
541 -1390/3 286274/245 0
550 197045/108 -101441689/22050 0
"""
SEED = {}
for line in TABLE.strip().splitlines():
    key, *v = line.split()
    SEED[tuple(map(int,key))] = tuple(map(Fraction,v))
G0, GINV = watson()

def order(pos):
    return tuple(sorted(map(abs,pos),reverse=True))

@cache
def coefficients(pos):
    if pos in SEED:
        return SEED[pos]
    l, m, n = pos
    assert l-m >= 2
    # Solve the discrete harmonic equation at (l-1,m,n) for (l,m,n).
    others = ((l-2,m,n),(l-1,m-1,n),(l-1,m+1,n),(l-1,m,n-1),(l-1,m,n+1))
    center = coefficients((l-1,m,n))
    neighbors = [coefficients(order(v)) for v in others]
    return tuple(6*center[j]-sum(v[j] for v in neighbors) for j in range(3))

@cache
def green(pos):
    a,b,c = [box(v.numerator,v.denominator) for v in coefficients(pos)]
    value = mul(box(3),add(c,add(mul(a,G0),mul(b,GINV))))
    assert value[0] > 0 and value[1]-value[0] < SCALE//10**12
    return value

def lookup(x,y):
    return green(order(tuple(a-b for a,b in zip(x,y))))

def step(x, direction):
    v = list(x)
    v[direction//2] += 1 if direction%2 == 0 else -1
    return tuple(v)

def canonical(word):
    axes, result = {}, []
    for direction in word:
        axis, sign = divmod(direction,2)
        if axis not in axes:
            axes[axis] = (len(axes), sign)
        name, flip = axes[axis]
        result.append(2*name+(sign^flip))
    return tuple(result)

def past_sites(word):
    pos, sites = ORIGIN, []
    for direction in reversed(word):
        pos = step(pos,direction^1)
        sites.append(pos)
    return sites

def histories(length):
    layer = {()}
    for _ in range(length):
        new = set()
        for w in layer:
            past = set(past_sites(w))
            for d in range(6):
                if step(ORIGIN,d) not in past:
                    new.add(canonical(w+(d,)))
        layer = new
    return sorted(layer)

def eliminate(matrix):
    """Interval Gaussian elimination, with nonzero pivots checked."""
    n = len(matrix)
    for k in range(n):
        pivot = matrix[k][k]
        assert pivot[0]*pivot[1]>0
        for i in range(k+1,n):
            row, upper = matrix[i], matrix[k]
            f = div(row[k],pivot)
            for j in range(k+1,n+1):
                row[j] = sub(row[j],mul(f,upper[j]))
    solve = [ZERO]*n
    for i in reversed(range(n)):
        residual = matrix[i][-1]
        for j in range(i+1,n):
            residual = sub(residual,mul(matrix[i][j],solve[j]))
        solve[i] = div(residual,matrix[i][i])
    return solve

def local_weights(word):
    past = past_sites(word)
    taboo = set(past)
    degree = Counter(step(a,d) for a in past for d in range(6) if step(a,d) not in taboo)
    boundary = sorted(degree)
    sites = past+boundary
    # Unknowns for a in A are minus the Dirichlet charges. Unknowns
    # for b in B are h(b); their restoring source is degree[b]*h(b)/30.
    matrix = []
    for x in sites:
        row = [lookup(x,a) for a in past]
        row += [sub(ONE if x==b else ZERO,mul(lookup(x,b),box(degree[b],30))) for b in boundary]
        matrix.append(row+[lookup(x,ORIGIN)])
    solution = eliminate(matrix)
    index = {v:i for i,v in enumerate(sites)}
    def potential(x):
        if x in boundary:
            return solution[index[x]]
        h = lookup(x,ORIGIN)
        for j,a in enumerate(past):
            h = sub(h,mul(lookup(x,a),solution[j]))
        for b in boundary:
            h = add(h,mul(mul(lookup(x,b),box(degree[b],30)),solution[index[b]]))
        return h
    h0 = potential(ORIGIN)
    result = {}
    for d in range(6):
        e = step(ORIGIN,d)
        if e in taboo:
            continue
        w = div(sub(mul(box(5),h0),potential(e)),box(6))
        assert SCALE <= w[0] <= w[1] < 11*SCALE//10
        assert w[1]-w[0] < SCALE//10**8
        result[canonical(word+(d,))] = -((-w[1]*DIGITS)//SCALE)
    return result

def power_weights(weights, exponent, precision):
    # Scale T by (109/100)^s. Every stored entry is an upper bound.
    divisor = (109*DIGITS//100)**exponent
    return {w:-((-v**exponent*precision)//divisor) for w,v in weights.items()}

def transfer(states, weights, depth):
    from array import array
    index = {w:i for i,w in enumerate(states)}
    stops, targets, costs = array('I',[0]), array('I'), array('Q')
    for w in states:
        taboo = set(past_sites(w))
        for d in range(6):
            if step(ORIGIN,d) in taboo:
                continue
            targets.append(index[canonical(w[1:]+(d,))])
            costs.append(weights[canonical(w[-depth:]+(d,))])
        stops.append(len(costs))
    return stops, targets, costs

def supervector(stops, targets, costs, precision):
    n = len(stops)-1
    v = [precision]*n
    def apply(v):
        u = []
        for i in range(n):
            total = 0
            for j in range(stops[i],stops[i+1]):
                total += costs[j]*v[targets[j]]
            u.append(total)
        return u
    for _ in range(40):
        u = apply(v)
        high = max(u)
        v = [max(1,a*precision//high) for a in u]
    bound = max(-((-x)//a) for x,a in zip(apply(v),v))
    return bound

def checks():
    # The 1995 corrected HSS random-walk data, rounded to ten places.
    samples = {"000":15163860592,"110":3311486021,"221":1569524128,"500":966064520}
    for key,target in samples.items():
        a,b = green(tuple(map(int,key)))
        assert abs(a*10**10-target*SCALE)*2 < SCALE
        assert abs(b*10**10-target*SCALE)*2 < SCALE
    # Reproduce all six HSS Table 7 d=3 two-site, final-edge weights.
    two = {}
    for word in histories(2):
        two.update(local_weights(word))
    assert sorted(two.values()) == [1086889332,1090659492,1091431926,1093963233,1094439294,1098305469]

def verify(depth, memory, exponent, floor, floor_scale):
    checks()
    weights = {}
    for word in histories(depth):
        weights.update(local_weights(word))
    count = len(weights)
    precision = 10**11
    powered = power_weights(weights,exponent,precision)
    del weights
    states = histories(memory-1)
    stops, targets, costs = transfer(states,powered,depth)
    bound = supervector(stops,targets,costs,precision)
    # mu^(s-1) >= 5^s / ( (109/100)^s * bound / precision ).
    lhs = floor**(exponent-1)*109**exponent*bound
    rhs = 500**exponent*precision*floor_scale**(exponent-1)
    assert lhs < rhs
    return {"classes":len(states),"weights":count,"transitions":len(costs),
            "transfer_numerator":bound,"transfer_denominator":precision}

if __name__ == "__main__":
    result = verify(8,10,16,46310999,10**7)
    assert result == {"classes":39640,"weights":39640,"transitions":188332,
                      "transfer_numerator":397588460957,
                      "transfer_denominator":10**11}
    print(json.dumps(result,sort_keys=True))
    # The proposal requests the trivial upper endpoint for one-sided progress.
    print(json.dumps({"interval":["46310999/10000000","5"]}))
