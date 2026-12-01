"""Exact independent path, Pauli-marginal, and cube-neighborhood checks."""
from collections import Counter
from itertools import combinations, product
from random import Random

from check import multiply


AXES = range(1,4)
ZLABELS = list(product((0,3),repeat=2))
LABELS = list(product(range(4),repeat=3))
IDENTITY = (0,0,0)
SUPPORT = [p for p in LABELS if p[1:] in ZLABELS]
OUTSIDE = [p for p in LABELS if p not in SUPPORT]


def commute(p,q):
    return multiply(p,q)[1] % 2 == 0


def signed_product(p,q):
    r, phase = multiply(p,q)
    assert phase in (0,2)
    return r, 1 if phase == 0 else -1


def paths():
    total = 0
    for axes in combinations(AXES,2):
        j,k = axes
        for shift in ((0,1),(1,0),(1,1)):
            outside = [p for p in OUTSIDE if tuple(int(a in (1,2)) for a in p[1:]) == shift]
            for t in [(0,)+s for s in ZLABELS if not commute((0,)+s,outside[0])]:
                image, domain = set(), set()
                h_n, h_nt, n_ht = Counter(), Counter(), Counter()
                for r in outside:
                    hs = [(j,)+s for s in ZLABELS if commute(r,(j,)+s)]
                    ns = [(k,)+s for s in ZLABELS if commute(r,(k,)+s)]
                    for h,n in product(hs,ns):
                        ht, sht = signed_product(h,t)
                        nt, snt = signed_product(n,t)
                        assert sht == snt == 1
                        rh, s1 = signed_product(r,h)
                        rn, s2 = signed_product(r,n)
                        end1, s3 = signed_product(rh,nt)
                        end2, s4 = signed_product(rn,ht)
                        assert end1==end2 and s1*s3 == -s2*s4
                        domain.add((r,h,n))
                        image.add((end1,ht,nt))
                        h_n[h[1:],n[1:]] += 1
                        h_nt[h[1:],nt[1:]] += 1
                        n_ht[n[1:],ht[1:]] += 1
                        total += 1
                assert image==domain and len(image)==64
                assert all(len(tab)==16 and set(tab.values())=={4} for tab in (h_n,h_nt,n_ht))
    print("PASS all",total,"signed path pairs, their reverse bijections and complete pair frequencies")


def cubes():
    # Enumerate two-check stabilizer codes, all syndrome signs, and all eight
    # logical cube corners. Signs are computed by multiplying tensor Paulis.
    seen = set()
    for h,n in combinations(LABELS[1:],2):
        if not commute(h,n):
            continue
        hn, phase = signed_product(h,n)
        group = frozenset([IDENTITY,h,n,hn])
        if group in seen:
            continue
        seen.add(group)
        central = [p for p in LABELS if commute(p,h) and commute(p,n)]
        logical = [next(p for p in central if p not in group)]
        logical.append(next(p for p in central if not commute(logical[0],p)))
        logical.append(multiply(*logical)[0])
        for sh,sn in product((-1,1),repeat=2):
            synd = {IDENTITY:1,h:sh,n:sn,hn:phase*sh*sn}
            for signs in product((-1,1),repeat=3):
                a = dict(synd)
                for p,sp in zip(logical,signs):
                    for z,sz in synd.items():
                        label, ph = signed_product(p,z)
                        a[label] = sp*sz*ph
                assert len(a)==16
                yield a
    assert len(seen)==315


def verify(a,den):
    v = lambda p: a.get(p,0)
    assert v(IDENTITY)==den and all(abs(t)<=den for t in a.values())
    deficit = {p:den-v(p) for p in SUPPORT}
    s = [sum(deficit[(j,)+z] for z in ZLABELS) for j in range(4)]
    d = [sum(deficit[(j,)+z]**2 for z in ZLABELS) for j in range(4)]
    outside = sum(v(p)**2 for p in OUTSIDE)
    for j,k in combinations(AXES,2):
        assert outside <= 6*(d[j]+d[k])+3*s[j]*s[k]
    for j in AXES:
        assert 4*d[j] <= s[j]**2+2*d[0]
        for z in ZLABELS[1:]:
            assert 2*deficit[(0,)+z] <= s[j]
    assert 6*d[0] <= sum(s[1:])*s[0]
    assert 4*(sum(d)+outside) <= 3*sum(s)**2
    qnum = sum(t*t for t in a.values())
    if 3*sum(s) <= 8*den:
        assert qnum <= 16*den**2
    return sum(s)


def pure_state(amps):
    out = {}
    for p in LABELS:
        value = 0j
        for b,a in enumerate(amps):
            k = b
            phase = 1
            for j,axis in enumerate(p):
                bit = (b >> j)&1
                if axis in (1,2):
                    k ^= 1 << j
                if axis == 2:
                    phase *= 1j
                if bit and axis in (2,3):
                    phase *= -1
            value += amps[k].conjugate()*a*phase
        assert value.imag==0 and int(value.real)==value.real
        out[p] = int(value.real)  # Gaussian-integer inputs are tiny and exact in binary64.
    return out,out[IDENTITY]


def witnesses():
    count=0
    subset=[]
    for a in cubes():
        verify(a,1)
        if count % 71 == 0:
            subset.append(a)
        count+=1
    assert count==10080
    rng = Random(8727)
    uniform = {IDENTITY:1}
    reference = {p:1 for p in SUPPORT}
    for i in range(150):
        a,b = rng.choice(subset), rng.choice(subset)
        # Touch the open cap along a direction with syndrome coherences. Uniform
        # noise makes every nonidentity Pauli expectation strictly below one.
        mix = {p:60*reference.get(p,0)+3*a.get(p,0)+2*b.get(p,0)+uniform.get(p,0)
               for p in LABELS}
        assert verify(mix,66)*3 < 8*66 and all(abs(v)<66 for p,v in mix.items() if any(p))
    for _ in range(60):
        amps = [complex(rng.randrange(-4,5),rng.randrange(-4,5)) for _ in range(8)]
        a,den = pure_state(amps)
        verify(a,den)
    print("PASS", count, "embedded cube witnesses, 150 strict-cap mixtures with zero deterministic",
          "Paulis, and 60 Gaussian-integer pure-state controls")


if __name__ == "__main__":
    paths()
    witnesses()
