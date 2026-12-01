"""Independent counterexample search on one qubit and two differently prepared qutrits."""
from pathlib import Path
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import add, mul, conj, scale, total, W, pt_sign

from itertools import product

A = list(product(range(3), repeat=2))
G = list(product(A, A))
RANGE = range(9)
D = 9
def plus(x,y): return tuple((u+v)%3 for u,v in zip(x,y))
def minus(x,y): return tuple((u-v)%3 for u,v in zip(x,y))
def gsub(x,y): return (minus(x[0],y[0]),minus(x[1],y[1]))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def neg(x): return tuple(-u%3 for u in x)
decs = [[G.index(gsub(x,y)) for y in G] for x in G]
places = [[A.index(minus(x,u)) for x in A] for u in A]
def hor(z,a):
    u,f=z
    return (6 if f==0 else 0) if u==0 else (a if u==1 else 5-a)
def law(stage):
    p=[[0]*81 for _ in range(4)]
    for b,(u,v) in product(range(4),G):
        i,j=u
        f,g=v
        h=hor((i,f),4)*hor((j,g),3)
        w=1+11*(b in (0,2))*h+17*(b==1 and i==j==0 and f==1 and g==2)
        # Apply a non-product odd Clifford, as well as local odd Fourier orientations.
        if stage%2: i,f=-f,i
        if stage%3: j,g=-g,j
        k=1 if stage%2 else -1
        z=(((i+stage)%3,(j+k*i+1)%3),((f-k*g-stage)%3,(g+stage)%3))
        b1=b
        for _ in range(stage%3): b1=((b1&1)<<1)^(b1>>1)^((b1>>1)<<1)
        p[b1^(stage%4)][G.index(z)]=w
    assert all(min(row)>0 for row in p)
    # A rank-one distribution would have no nonzero 2 by 2 minor under this flattening.
    joint=[[sum(p[b][G.index(((u,j),(f,g)))] for b in range(4))
            for j,g in product(range(3),repeat=2)] for u,f in product(range(3),repeat=2)]
    assert any(joint[a][x]*joint[b][y]!=joint[a][y]*joint[b][x]
               for a,b,x,y in product(RANGE,repeat=4))
    return p

def psd(data):
    # Fraction-free elimination over Z[omega]. Each pivot is a real integer.
    m=[row[:] for row in data]
    assert all(m[i][j]==conj(m[j][i]) for i,j in product(RANGE,repeat=2))
    prev=1
    for k in RANGE:
        piv,im=m[k][k]; assert im==0
        if piv<0: return False
        if piv==0:
            if any(m[k][i]!=(0,0) for i in range(k+1,9)): return False
            continue
        for i in range(k+1,9):
            for j in range(i,9):
                v=add(scale(piv,m[i][j]),scale(-1,mul(m[i][k],m[k][j])))
                val=tuple(x//prev for x in v)
                assert all(y*prev==x for x,y in zip(v,val))
                m[i][j]=val; m[j][i]=conj(val)
        prev=piv
    return True

def pt_second(m):
    return [[m[A.index((x[0],y[1]))][A.index((y[0],x[1]))] for y in A] for x in A]
def seeds(p):
    r=[[[total(scale(pt_sign(s^b)*p[b][G.index((plus(x,y),f))], W[dot(f,minus(x,y))%3])
                 for b,f in product(range(4),A)) for y in A] for x in A] for s in range(4)]
    assert all(psd(m) for m in r)
    return r
def effect(r): return [[conj(v) for v in row] for row in r]
def state(r): return [[conj(r[A.index(neg(x))][A.index(neg(y))]) for y in A] for x in A]
def overlap(a,b,z):
    u,f=G[z]
    where=places[A.index(u)]
    v=total(mul(mul(a[j][i],b[where[i]][where[j]]),W[dot(f,minus(A[i],A[j]))%3])
            for i,j in product(RANGE,repeat=2))
    assert v[1]==0 and v[0]>=0
    return v[0]
def convolve(p,q):
    return [[sum(p[i][x]*q[b^i][decs[y][x]] for i in range(4) for x in range(81))
             for y in range(81)] for b in range(4)]
def tables(left,right):
    return [[[overlap(right[t],left[s],z) for z in range(81)] for t in range(4)] for s in range(4)]
def check():
    laws=[law(i) for i in range(5)]
    assert len({tuple(v for w in p for v in w) for p in laws})==5
    rs=list(map(seeds,laws))
    # If an odd-stage map were a product of two separate systems, no such
    # conditional odd seed could have negative partial transpose between them.
    npt=[sum(not psd(pt_second(m)) for m in stage) for stage in rs]
    assert min(npt)>0
    sig1,tau1,sig2,tau2=([f(r) for r in rs[k]] for k,f in
                          ((0,effect),(1,state),(3,effect),(4,state)))
    for s,t,i,j in ((sig1,tau1,0,1),(sig2,tau2,3,4)):
        o=tables(s,t); direct=convolve(laws[i],laws[j])
        assert all(sum(o[k][b^k][z] for k in range(4))==4*D*direct[b][z]
                   for b,z in product(range(4),range(81)))
    # The middle odd overlap is Tr(sigma_2 W_(z-delta) tau_1 W^*).
    mid=tables(tau1,sig2); end=tables(sig1,tau2)
    cond={}
    for t,k,y in product(range(4),range(4),range(81)):
        ws=[sum(laws[2][i][z]*mid[t][k][decs[z][y]] for z in range(81)) for i in range(4)]
        assert 2*max(ws)<=sum(ws) and min(ws)>0
        for i,w in enumerate(ws): cond[t,k,i,y]=w
    direct=laws[0]
    for p in laws[1:]: direct=convolve(direct,p)
    for b,z in product(range(4),range(81)):
        got=sum(cond[t,k,b^s^t^k^l,y]*end[s][l][decs[z][y]] for s,t,k,l in product(range(4),repeat=4)
                for y in range(81))
        assert got==D*D*16*direct[b][z]
    print('5 nonidentical correlated stages on dimensions 2 x 3 x 3; NPT odd seeds by stage',npt)
    print('Both 324-weight odd-block replays, 1296 binary conditional laws, and 324 five-stage weights matched.')

if __name__=='__main__': check()
