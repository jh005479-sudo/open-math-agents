"""Check multi-copy swap and environment formulas with exact integer arithmetic."""
from itertools import combinations, product
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def tensor_entry(factors, x, y):
    return prod(factors[i][a][b] for i, (a, b) in enumerate(zip(x, y)))


def test_swap_witness(d, n):
    words = list(product(range(d), repeat=n))
    # P_i = I + v_i v_i^T makes every sender effect positive and nondiagonal.
    ps = []
    for i in range(n):
        v = [j + 1 - i for j in range(d)]
        ps.append([[int(a == b) + v[a]*v[b] for b in range(d)] for a in range(d)])
    ds = [[[int(a == b)*sum(p[k][k] for k in range(d)) - p[a][b]
            for b in range(d)] for a in range(d)] for p in ps]
    v = {x: 1 + sum(x) + 2*x[0]*x[-1] for x in words}

    def q(x, y):
        return int(x == y) + v[x]*v[y]

    norm = sum(tensor_entry(ds, x, y)*q(y, x) for x in words for y in words)
    swap_sum = 0
    swap_norm = 0
    for x in words:
        for y in words:
            for bits in product((0, 1), repeat=n):
                xp = tuple(y[j] if k else x[j] for j, k in enumerate(bits))
                yp = tuple(x[j] if k else y[j] for j, k in enumerate(bits))
                value = tensor_entry(ps, x, xp)*q(y, yp)
                sign = (-1) ** sum(bits)
                swap_norm += sign * value
                swap_sum -= sum(bits) * sign * value
    terms = []
    for i in range(n):
        factors = [ps[j] if i == j else ds[j] for j in range(n)]
        terms.append(sum(tensor_entry(factors,x,y)*q(y,x) for x in words for y in words))
    require(min(terms) >= 0 and sum(terms) == swap_sum and norm == swap_norm,
            "inconsistent input effect or witness expansion")
    print(f"d={d}, n={n}, mass numerator {norm}, witness terms {terms}")


def test_environment():
    # Three qutrit pairs. P_i is positive diagonal, Q=I+vv* is a complex,
    # collectively acting receiver effect. No effects need normalization for
    # these homogeneous identities. Represent Gaussian integers as pairs.
    d, n = 3, 3
    words = list(product(range(d), repeat=n))
    pairs = list(combinations(range(d), 2))
    envs = list(product(pairs, repeat=n))
    a = [[1,2,3],[3,1,4],[2,4,1]]
    h = [[sum(p)-u for u in p] for p in a]
    v = {x: (1+sum(x)+x[0]*x[1], x[0]-2*x[2]+3*x[0]*x[2]) for x in words}

    def q(x,y):
        u,w=v[x]; s,t=v[y]
        return (u*s+w*t+int(x==y), w*s-u*t)

    # Direct contraction of the three signed purifications.
    direct = {(e,f): [0,0] for e in envs for f in envs}
    for x in words:
        alternatives = []
        for y in words:
            if all(i!=j for i,j in zip(x,y)):
                e = tuple((min(i,j),max(i,j)) for i,j in zip(x,y))
                sign = prod(1 if j>i else -1 for i,j in zip(x,y))
                alternatives.append((y,e,sign))
        weight=prod(a[i][letter] for i,letter in enumerate(x))
        for y,e,se in alternatives:
            for z,f,sf in alternatives:
                re,im=q(z,y)
                direct[e,f][0]+=weight*se*sf*re
                direct[e,f][1]+=weight*se*sf*im

    # Build each local channel entry separately, then tensor them. The D^{-1/2}
    # terms cancel against the corresponding factors of R.
    maps={}
    for i in range(n):
        for e in pairs:
            for f in pairs:
                rows=[]
                for p in set(e).intersection(f):
                    y=sum(e)-p
                    z=sum(f)-p
                    sign=(1 if y>p else -1)*(1 if z>p else -1)
                    rows.append((y,z,a[i][p]*sign))
                maps[i,e,f]=rows
    for e in envs:
        for f in envs:
            total=[0,0]
            for terms in product(*(maps[i,e[i],f[i]] for i in range(n))):
                y,z,weight=zip(*terms)
                real,imag=q(z,y)
                total[0]+=prod(weight)*real
                total[1]+=prod(weight)*imag
            require(total==direct[e,f], "environment marginal mismatch")
    mass=sum(q(y,y)[0]*prod(h[i][j] for i,j in enumerate(y)) for y in words)
    require(sum(direct[e,e][0] for e in envs)==mass,"environment trace mismatch")
    require(any(z[1] for z in direct.values()), "complex test is degenerate")
    print(f"d=3, n=3, all {len(envs)**2} complex environment entries agree; trace {mass}")


if __name__ == "__main__":
    test_swap_witness(3,2)
    test_swap_witness(3,3)
    test_swap_witness(4,2)
    test_environment()
