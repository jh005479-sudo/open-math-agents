"""Counterexample search on one qubit with unequal odd sites Z3 x Z5 = Z15."""
from itertools import product
N=15
Z=(0,)*8
I=(1,)+(0,)*7
def red(v):
    a=list(v)+[0]*max(0,15-len(v))
    # Phi_15=X^8-X^7+X^5-X^4+X^3-X+1
    for k in range(len(a)-1,7,-1):
        c=a[k]
        if c:
            j=k-8
            for t,s in ((0,-1),(1,1),(3,-1),(4,1),(5,-1),(7,1)):
                a[j+t]+=s*c
    return tuple(a[:8])
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(c,x):return tuple(c*a for a in x)
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def accum(terms):
    out=[0]*8
    for v in terms:
        for i,c in enumerate(v):out[i]+=c
    return tuple(out)
def mul(x,y):
    coeff=[0]*15
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y):
                if b:coeff[i+j]+=a*b
    return red(coeff)
roots=[red([0]*k+[1]) for k in range(15)]
rotate_table=[[roots[(i+k)%15] for i in range(8)] for k in range(15)]
def rot(x,k):
    return accum(scale(c,v) for c,v in zip(x,rotate_table[k%15]) if c)
def conj(x):return accum(scale(c,roots[-i%15]) for i,c in enumerate(x) if c)
def lower(x):assert x==conj(x);return x[0]-sum(map(abs,x[1:]))
def norm_bound(x):return sum(map(abs,x))
def pt_sign(b):return -1 if b==3 else 1
def angle(a,b):return -1 if ((a&1)*(b>>1)+(a>>1)*(b&1))%2 else 1
G=list(product(range(15),repeat=2)); B=list(range(4))
def ex(g,z):return (z[1]*g[0]-z[0]*g[1])%15
def labels(j):
    return [((j%4,(j%15,(2*j+1)%15)),22),(((j+1)%4,((3*j+4)%15,(j+8)%15)),3),
            (((j+3)%4,((j+7)%15,(j+3)%15)),2)]
def law(j):
    p={(b,z):1 for b in B for z in G}
    for x,v in labels(j):p[x]+=v
    assert sum(p.values())==927
    # In CRT coordinates z has local (u mod 3,f mod 3) and (u mod 5,f mod 5).
    joint=[[0]*25 for _ in range(9)]
    for (b,(u,f)),v in p.items():joint[(u%3)*3+f%3][(u%5)*5+f%5]+=v
    assert any(joint[i][a]*joint[0][0]!=joint[i][0]*joint[0][a] for i in range(9) for a in range(25))
    (b,z),_=labels(j)[0]
    assert 2*p[b,z]>sum(p[s,z] for s in B)
    assert 15*p[b,z]>sum(p[b,t] for t in G)
    # The full PT of the uniform raw weights is I; extra Bell PT norm <=27/30.
    assert sum(v for _,v in labels(j))<30
    return p
def single_seed(j,s):
    # Direct transpose of physical Bell projectors; common denominator 2*T.
    extra=labels(j)
    return [[accum([scale(30 if x==y else 0,I)]+
                   [scale(c*pt_sign(s^b),roots[(v*(x-y))%15]) for (b,(u,v)),c in extra if (x+y)%15==u])
             for y in range(15)] for x in range(15)]
def trace_w(m,g,adj):
    # Tr(m W_g^*) if adj, otherwise Tr(m W_g), W_g|x>=omega^{f(x+u/2)}|x+u>.
    u,f=g
    if adj:u,f=-u,-f
    return accum(rot(m[x][(x+u)%15],f*(x+8*u)) for x in range(15))
def agg(js,matrices):
    first=True
    for j in js:
        # Evaluate Tr(R_s W_(u,chi^2)^*) from the sparse probabilities. Six
        # samples are checked again against the actual physical 15x15 matrix.
        ph={(s,g):accum([scale(450 if g==(0,0) else 0,I)]+
                         [scale(pt_sign(s^b)*c,roots[ex(g,z)]) for (b,z),c in labels(j)])
            for s in B for g in G}
        for s in B:
            for u,f in [(0,0),(1,2),(3,5),(5,3),(7,0),(14,13)]:
                assert trace_w(matrices[j][s],(u,2*f),True)==ph[s,(u,f)]
        if first: acc=ph; first=False
        else:
            acc={(b,g):accum(mul(acc[t,g],ph[t^b,g]) for t in B) for b in B for g in G}
    return acc
def recover(h,for_effect):
    # 15 times the seed by Weyl inversion, avoiding explicit tuples of seven
    # binary labels. Effect coefficients are Tr(sigma W_g); state coefficients
    # are Tr(tau W_g^*). The aggregate of positive seeds is positive.
    out=[]
    for s in B:
        m=[[Z for _ in range(15)] for _ in range(15)]
        for u,f in G:
            a,c=(-u,-f) if for_effect else (u,f)
            for x in range(15):
                y=(x+a)%15
                m[y][x]=add(m[y][x],rot(h[s,(u,f)],c*(x+8*a)))
        assert all(m[i][j]==conj(m[j][i]) for i,j in product(range(15),repeat=2))
        assert all(lower(m[i][i])>sum(norm_bound(m[i][j]) for j in range(15) if i!=j) for i in range(15))
        out.append(m)
    return out
def weight_transform(p):
    # Separable DFT along displacement then frequency, independent of sparse product.
    partial={(b,u,a):accum(scale(p[b,(u,v)],roots[(a*v)%15]) for v in range(15))
             for b in B for u,a in product(range(15),repeat=2)}
    odd={(b,(a,c)):accum(rot(partial[b,u,a],-c*u) for u in range(15)) for b in B for a,c in G}
    return {(s,g):accum(scale(angle(s,b),odd[b,g]) for b in B) for s in B for g in G}
def convolve_sparse(p,j):
    val=sum(p.values())
    return {(a,(x,y)):val+sum(c*p[a^b,((x-u)%15,(y-v)%15)] for (b,(u,v)),c in labels(j))
            for a in B for x,y in G}
def overlap(m,q,z):
    u,v=z
    result=accum(rot(mul(m[y][x],q[(x-u)%15][(y-u)%15]),v*(x-y))
                 for x in range(15) for y in range(15))
    assert lower(result)>0
    return result
def main():
    laws=[law(j) for j in range(15)]
    assert len({tuple(p.values()) for p in laws})==15
    initial=[[single_seed(j,s) for s in B] for j in range(14)]
    def commute(a,b):
        return all(accum(sub(mul(a[i][k],b[k][j]),mul(b[i][k],a[k][j])) for k in range(15))==Z
                   for i in range(15) for j in range(15))
    assert all(any(not commute(rs[0],rs[i]) for i in range(1,4)) for rs in initial)
    left=agg(range(7),initial);right=agg(range(7,14),initial)
    eff=recover(left,True);out=recover(right,False)
    et={(s,g):trace_w(eff[s],g,False) for s in B for g in G}
    ot={(s,g):trace_w(out[s],g,True) for s in B for g in G}
    assert all(et[q]==scale(15,left[q]) and ot[q]==scale(15,right[q]) for q in et)
    p=laws[0]
    for j in range(1,14):p=convolve_sparse(p,j)
    xf=weight_transform(p)
    for a,g in xf:
        lv=accum(scale(angle(a,s),et[s,g]) for s in B)
        rv=accum(scale(angle(a,s),ot[s,g]) for s in B)
        assert mul(lv,rv)==scale(225*2**14,xf[a,g])
    # Conditioning a fifteenth hybrid stage between the two odd preparation
    # and effect seeds. Its uniform part accumulates by Weyl twirling.
    checked=0
    for t,k in product(B,repeat=2):
        tr1=trace_w(out[t],(0,0),False)
        tr2=trace_w(eff[k],(0,0),False)
        for dx,dy in ((0,0),(3,5),(7,11)):
            ws=[scale(15,mul(tr1,tr2)) for _ in B]
            for (b,(u,v)),c in labels(14):
                ws[b]=add(ws[b],scale(c,overlap(eff[k],out[t],((u-dx)%15,(v-dy)%15))))
            for b in B:
                assert lower(accum(scale(pt_sign(b^s),ws[s]) for s in B))>0
            checked+=1
    print('14 different PPT stages on dimensions 2 x 3 x 5, all non-product classical odd laws.')
    print('Each stage had a noncommuting pair of 15x15 odd matrix weights; all eight aggregate seeds are strictly positive.')
    print('All 900 Fourier multipliers of the odd measure/prepare block matched direct 14-stage convolution.')
    print(checked,'unequal-site conditioned maps passed exact order-15 cyclotomic PPT checks.')
if __name__=='__main__':main()
