"""Exact finite controls for the analytic results; uses the Python 3.10+ standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import gcd, prod


def reflection(c, d, r):
    while True:
        c, d = sorted((c, d))
        if d > r*c:
            return False
        if d == r*c or d <= (r-1)*c:
            return True
        c, d = r*c-d, c


def check_ranks():
    cases = 0
    for c in range(1,121):
        for d in range(c,201):
            base = (d+c-1)//c
            exact = (c*c+d*d-gcd(c,d)**2+c*d-1)//(c*d)
            assert exact in (base,base+1)
            assert reflection(c,d,exact)
            assert not reflection(c,d,exact-1)
            cases += 1
    assert reflection(3,5,3) and not reflection(3,5,2)
    # Explicit rank-three Gram-factor construction for uniform 3-by-5 margins.
    # A term (i,j,w) represents sqrt(w/15) in that matching matrix.
    colors = [[(0,0,3),(1,1,1),(2,3,2)], [(0,1,2),(1,2,3),(2,4,3)], [(1,3,1)]]
    rows, cols = [0]*3,[0]*5
    for color in colors:
        assert len({i for i,j,w in color})==len({j for i,j,w in color})==len(color)
        for i,j,w in color:
            rows[i]+=w
            cols[j]+=w
    assert rows==[5]*3 and cols==[3]*5
    norm_sq = sum(F(sum(w for _,_,w in color),15)**2 for color in colors)
    assert 1/(15*norm_sq) >= F(1,17)
    print(cases, "dimension pairs agree with reflection, including the explicit (3,5) example.")


def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def rank(matrix):
    a = [[F(x) for x in row] for row in matrix]
    r = 0
    for col in range(len(a[0])):
        pivot = next((j for j in range(r,len(a)) if a[j][col]),None)
        if pivot is None:
            continue
        a[pivot],a[r] = a[r],a[pivot]
        for j in range(r+1,len(a)):
            if a[j][col]:
                v = a[j][col]/a[r][col]
                a[j] = [x-v*y for x,y in zip(a[j],a[r])]
        r += 1
    return r


def check_qubit_projections():
    for n in range(2,7):
        d = 2**n
        even = n%2==0
        denom = 4 if even else 2
        # Multiply the manuscript's projection by denom to work over integers.
        p = [[(int(i==j)+int(i==j^(d-1))) *
              ((1+(-1)**j.bit_count()) if even else 1) for j in range(d)] for i in range(d)]
        assert matmul(p,p) == [[denom*x for x in row] for row in p]
        trace = sum(p[i][i] for i in range(d))
        assert rank(p)==d//denom and trace==d
        assert F(trace**2,d*sum(x*x for row in p for x in row))==F(1,denom)
        for k in range(n):
            ins = lambda j, b: (j % (1 << k)) + (b << k) + ((j >> k) << (k+1))
            assert all(sum(p[ins(i,b)][ins(j,b)] for b in (0,1))==2*int(i==j)
                       for i,j in product(range(d//2),repeat=2))
    print("Qubit upper-bound projectors of sizes 4, 8, 16, 32 and 64 pass rank and marginal checks.")


def check_homogeneous():
    for d in (3, 5):
        words = [(x, y, (x+y)%d, (x+2*y)%d) for x, y in product(range(d), repeat=2)]
        for i, j in combinations(range(4), 2):
            assert len({(w[i], w[j]) for w in words}) == d*d

        # Each block gives the equal-amplitude unit vector on its entries.
        blocks = [[w[:3] for w in words if w[3] == k] for k in range(d)]
        extended = []
        for block in blocks:
            for p, q in product(range(d), repeat=2):
                rows = []
                for j, b, c in block:
                    x = (j-p+q)%d
                    rows.append((x, (x+p)%d, (x+q)%d, b, c))
                extended.append(rows)
        for n, vectors in ((3, blocks), (5, extended)):
            assert len(vectors) == d**(n-2)
            assert all(len(v) == d for v in vectors)
            assert len({w for v in vectors for w in v}) == d*len(vectors)
            # The disjoint normalized vectors are orthonormal. Compute the
            # integer entries of each partial trace of d times their projector.
            for i in range(n):
                reduced = Counter()
                for v in vectors:
                    for a, b in product(v, repeat=2):
                        if a[i] == b[i]:
                            reduced[a[:i]+a[i+1:], b[:i]+b[i+1:]] += 1
                assert len(reduced) == d**(n-1)
                assert all(a == b and val == 1 for (a, b), val in reduced.items())
            assert F(len(vectors), d**n) == F(1, d*d)
    print("All pair marginals of the four-site seeds and all single-site traces of the three- and five-site projectors pass at d=3,5.")


def check_filter():
    regs = [ds for n in range(1,6) for ds in combinations_with_replacement((2,3,4,5),n)]
    for ds in regs:
        h = prod(d+1 for d in ds)
        mx = max(ds)
        odds = F(mx+1,(mx-1)*h)
        minimum = min(prod(F(1,d-1 if b else d+1) for b,d in zip(bits,ds))
                      for bits in product((0,1),repeat=len(ds)) if sum(bits)%2)
        assert minimum==odds
        for es in regs:
            if len(es)>1:
                first = F(max(es)+1,(max(es)-1)*prod(d+1 for d in es))
                assert first*odds <= F(1,h)
    print(len(regs),"register shapes pass exact transpose endpoints and cross-register filtering inequalities.")


def realignment(ds, odds):
    return sum(abs(odds*prod(d*d-1 for d,b in zip(ds,bits) if b)+(-1)**sum(bits))
               for bits in product((0,1),repeat=len(ds))) / (prod(ds)*(1+odds))


def check_realignment():
    coefficients = ((312,628,216,20),(3444,4894,2352,512,52,2),
                    (8088,13066,7785,2304,366,30,1))
    for ell,cs in enumerate(coefficients,1):
        assert min(cs)>0
        # Both polynomials have degree at most seven. Eight evaluations suffice.
        for x in range(8):
            m = 5+x
            ds = (m,)*ell+(2,)*(3-ell)
            dimension, h = prod(ds),prod(d+1 for d in ds)
            cleared = (m-1)*h*(dimension-8)-(m+1)*dimension*(dimension-1)
            assert cleared==sum(v*x**j for j,v in enumerate(cs))
    for m,n,count,answer in ((3,5,5,F(155,162)), (4,4,10,F(143,162))):
        vals = []
        for ds in combinations_with_replacement(range(2,m+1),n):
            if ds[-1]==m:
                odds = F(m+1,(m-1)*prod(d+1 for d in ds))
                vals.append(F(2**n,prod(ds))+odds*(prod(ds)-1))
        assert len(vals)==count and max(vals)==answer < 1
    for m,ns,count,answer in ((3,(3,4),7,F(56,57)),(4,(3,),6,F(557,608))):
        vals = []
        for n in ns:
            for ds in combinations_with_replacement(range(2,m+1),n):
                if ds[-1]==m:
                    odds = F(m+1,(m-1)*prod(d+1 for d in ds))
                    vals.append(realignment(ds,odds))
        assert len(vals)==count and max(vals)==answer < 1
    for n in range(2,11):
        threshold = F(1,3**n-2**n)
        max_odds = F(1,3**(n-1))
        for t in (F(0),threshold/2,threshold,(threshold+max_odds)/2,max_odds):
            value = realignment((2,)*n,t)
            assert (value>1)==(n%2==1 and t>threshold)
            if n%2==0:
                assert value==1
    for c in range(2,13):
        for d in range(c,15):
            odds = F(1,(c+1)*(d-1))
            gap = F((d-c)*(c*d-2*c-2),c*d*(c*d+d-c))
            assert realignment((c,d),odds)==1-gap and gap>=0
    print("Realignment: three polynomial identities, 28 small tuples and qubit threshold controls passed.")


if __name__=="__main__":
    check_ranks()
    check_qubit_projections()
    check_filter()
    check_homogeneous()
    check_realignment()
