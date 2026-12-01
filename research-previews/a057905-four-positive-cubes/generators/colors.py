"""Construct two small Boolean tables separating complementary cube pair sums.
All table values are independently rechecked against the target by the Lean proof.
"""
import argparse
import json
from pathlib import Path
from random import Random
from time import monotonic

M=6561
COUNT=6488
TARGET=819241142202
B=8192
P=2147483647
values=[x*(x*(3*x+6)+4) for x in range(M)]
inv=[-1]*M
for x,f in enumerate(values):
    assert inv[f%M]<0
    inv[f%M]=x

def pairs(r):
    out=set()
    for x in range(COUNT):
        y=inv[(r-values[x])%M]
        if x<=y<COUNT and values[x]+values[y]<=TARGET:
            out.add(values[x]+values[y])
    return out

def build(r):
    left={s//M for s in pairs(r)}
    right={(TARGET-s)//M for s in pairs((TARGET-r)%M)}
    assert not left & right
    data=[(k,1) for k in sorted(left)]+[(k,0) for k in sorted(right)]
    rng=Random(r)
    for attempt in range(100):
        a,b,c,d=[rng.randrange(1,P) for _ in range(4)]
        graph={}
        for k,v in data:
            i=((a*k+b)%P)%B
            j=B+((c*k+d)%P)%B
            graph.setdefault(i,[]).append((j,v))
            graph.setdefault(j,[]).append((i,v))
        flags={}
        ok=True
        for u in graph:
            if u in flags: continue
            flags[u]=0
            stack=[u]
            while stack and ok:
                x=stack.pop()
                for y,label in graph[x]:
                    out=label^flags[x]
                    if y not in flags:
                        flags[y]=out
                        stack.append(y)
                    elif flags[y]!=out:
                        ok=False
                        break
            if not ok:break
        if ok:break
    else: raise ValueError(('map construction failed',r))
    low=sum(1<<i for i,v in flags.items() if v and i<B)
    high=sum(1<<(i-B) for i,v in flags.items() if v and i>=B)
    for k,value in data:
        assert (((low>>((a*k+b)%P%B))^(high>>((c*k+d)%P%B)))&1)==value
    return dict(r=r,a=a,b=b,c=c,d=d,low=hex(low),high=hex(high),left=len(left),right=len(right),tries=attempt+1)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('out',type=Path);parser.add_argument('--limit',type=int,default=3281)
    args=parser.parse_args()
    reps=[r for r in range(M) if r<=(TARGET-r)%M][:args.limit]
    assert all((r<=378 or 757<=r<=3658) for r in reps)
    start=monotonic()
    with args.out.open('w') as f:
        for i,r in enumerate(reps):
            print(json.dumps(build(r),separators=(',',':')),file=f)
            if i%256==0:f.flush()
    print(len(reps),'verified Boolean maps',round(monotonic()-start,2),'seconds')
