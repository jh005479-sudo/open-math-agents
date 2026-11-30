"""Integer enclosures for a two-codeword Gaussian channel with finite amplifier cutoff."""
import csv
from fractions import Fraction as F
from math import comb, isqrt
from spectral import S, BITS, xlog, matrix_entropy


def scaled_sqrt(value):
    return isqrt((value.numerator*S*S)//value.denominator)


def hexadecimal_fraction(value):
    significand, exponent = value.split('p')
    whole, digits = significand.split('.')
    numerator = int(whole + digits, 16)
    return F(numerator) * F(2)**(int(exponent)-4*len(digits))


def input_words(path):
    with open(path,newline='') as stream:
        rows = list(csv.DictReader(stream))
    K = len(rows)-1
    raw = [[hexadecimal_fraction(row[f'psi{a}_raw_binary64_hex']) for row in rows]
           for a in (0,1)]
    assert all(int(row['n'])==i for i,row in enumerate(rows))
    assert all(v == 0 or n%3 == a for a,word in enumerate(raw) for n,v in enumerate(word))
    return raw, K


def kraus_sqrt(K, cutoff, T, G):
    loss = [[scaled_sqrt(F(comb(n,l))*T**(n-l)*(1-T)**l)
             for n in range(l,K+1)] for l in range(K+1)]
    gain = [[scaled_sqrt(F(comb(n+j,j))*((G-1)/G)**j/G**(n+1))
             for n in range(K+1)] for j in range(cutoff+1)]
    return loss,gain


def sector(D):
    return [[(a,n) for a in (0,1) for n in range(D) if (n-a)%3==r] for r in range(3)]


def build(raw,prior,eta,cutoff):
    K = len(raw[0])-1
    A = []
    for a,word in enumerate(raw):
        norm = sum(u*u for u in word)
        mass = (1-prior) if a else prior
        A.append([(1 if v>=0 else -1)*scaled_sqrt(mass*v*v/norm) for v in word])
    T = 2*eta**2/(1+eta)
    G = (1+eta)/(2*eta)
    ls,gs = kraus_sqrt(K,cutoff,T,G)
    small = sector(K+1)
    maps = [{pair:i for i,pair in enumerate(items)} for items in small]
    loss = [[[0]*len(v) for _ in v] for v in small]
    for ell,coeff in enumerate(ls):
        r=(-ell)%3
        values = [(maps[r][(a,n-ell)], (A[a][n]*coeff[n-ell]) >> BITS)
                  for a in (0,1) for n in range(ell,K+1) if A[a][n]]
        for i,(u,x) in enumerate(values):
            row = loss[r][u]
            for v,y in values[:i+1]:
                row[v] += x*y
    for block in loss:
        for i,row in enumerate(block):
            for j in range(i+1):
                row[j] >>= BITS
    D = K+1+cutoff
    large = sector(D)
    bigmaps = [{pair:i for i,pair in enumerate(items)} for items in large]
    RB = [[[0]*len(v) for _ in v] for v in large]
    for j,coeff in enumerate(gs):
        for r,indices in enumerate(small):
            target = (r+j)%3
            dest = [bigmaps[target][(a,n+j)] for a,n in indices]
            weights = [coeff[n] for a,n in indices]
            for i,row in enumerate(loss[r]):
                goal=RB[target][dest[i]]
                w=weights[i]
                for k in range(i+1):
                    goal[dest[k]] += row[k]*w*weights[k]
    for block in RB:
        for i,row in enumerate(block):
            for j in range(i+1):
                row[j] >>= 2*BITS
                block[j][i]=row[j]
    B=[]
    for r in range(3):
        focks=list(range(r,D,3))
        block=[[0]*len(focks) for _ in focks]
        for a in (0,1):
            index=bigmaps[(r-a)%3]
            source=RB[(r-a)%3]
            indices=[index[(a,n)] for n in focks]
            for i,j in enumerate(indices):
                for k,h in enumerate(indices):
                    block[i][k]+=source[j][h]
        B.append(block)
    return B,RB,(cutoff+1)*(7*(K+1)+3)+1


def bound(raw,prior,eta,cutoff):
    B,RB,err = build(raw,prior,eta,cutoff)
    trace = sum(m[i][i] for m in RB for i in range(len(m)))
    dimension = sum(map(len,RB))
    delta = max(0,S-trace+dimension*err)
    assert delta < S//4
    sB=[0,0]
    sRB=[0,0]
    for name,blocks,entry,acc in [('B',B,2*err,sB),('RB',RB,err,sRB)]:
        for i,m in enumerate(blocks):
            e=matrix_entropy(m,entry)
            print(f'{name}{i} dimension {len(m)} passed',flush=True)
            acc[0]+=e[0]; acc[1]+=e[1]
    # h2(delta/S) <= -delta/S*log2(delta/S) + 2*delta/S.
    lower=sB[0]-sRB[1]-3*delta-xlog(delta)[1]
    upper=sB[1]-sRB[0]+delta
    return F(lower,S),F(upper,S)
