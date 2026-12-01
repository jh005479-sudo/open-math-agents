"""Finite exact full-trace controls for the random-field spin-chain infrared bound."""
from fractions import Fraction as Q
from itertools import product


def add(*terms):
    out={}
    for a,op in terms:
        for (i,j),x in op.items():
            key=(i,j)
            out[key]=out.get(key,0)+a*x
    return {p:x for p,x in out.items() if x}


def times(x,y):
    out={}
    byrow={}
    for (j,k),q in y.items():
        byrow.setdefault(j,[]).append((k,q))
    for (i,j),p in x.items():
        for k,q in byrow.get(j,()):
            out[i,k]=out.get((i,k),0)+p*q
    return {p:v for p,v in out.items() if v}


def bracket(x,y):
    return add((1,times(x,y)),(-1,times(y,x)))


def inner(x,y,dim):
    return sum(Q(a*y.get(k,0),dim) for k,a in x.items())


def same(a,b):
    if a!=b: raise ValueError((a,b))


def main():
    n=7
    dim=1<<n
    z=[]
    for i in range(n):
        z.append({(s,s):1-2*((s>>i)&1) for s in range(dim)})
    x=[]; current=[]; bonds=[]
    for i in range(n):
        j=(i+1)%n
        t={}
        adj={}
        for state in range(dim):
            if ((state>>i)&1) and not ((state>>j)&1):
                other=state^(1<<i)^(1<<j)
                t[other,state]=1
                adj[state,other]=1
        x.append(add((1,t),(1,adj)))
        current.append(add((1,t),(-1,adj)))
        bonds.append(add((Q(1,4),times(z[i],z[j])),(Q(1,2),x[-1])))
    exchange=add(*[(1,b) for b in bonds])
    y=[bracket(exchange,t) for t in x]
    for i,j in product(range(n),repeat=2):
        same(inner(x[i],x[j],dim), Q(i==j,2))
        same(inner(current[i],current[j],dim),Q(i==j,2))
        same(inner(current[i],y[j],dim),0)
        fac=Q(1,2) if i==j else -Q(1,8) if (i-j)%n in (1,n-1) else Q(0)
        same(inner(y[i],y[j],dim),fac)
    h=[Q(2*i*i-5*i+7,13) for i in range(n)]
    f=[Q((-1)**i*(3*i+1),11) for i in range(n)]
    c=[Q(i*i-2,8) for i in range(n)]
    H=add((1,exchange),*[(q/2,m) for q,m in zip(h,z)])
    trial=add(*list(zip(f,z)),*list(zip(c,x)))
    chaos=bracket(H,trial)
    d=[f[(j+1)%n]-f[j] for j in range(n)]
    delta=[h[j]-h[(j+1)%n] for j in range(n)]
    exact=sum((d[j]+delta[j]*c[j])**2/2+c[j]**2/2-c[j]*c[(j+1)%n]/4 for j in range(n))
    same(inner(chaos,chaos,dim),exact)
    print("PASS: 7-site exact spin trace; 196 bond Gram entries and the full disordered commutator form")


if __name__=="__main__":
    main()
