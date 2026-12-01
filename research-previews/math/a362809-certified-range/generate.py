"""Partition a rough-divisor search into closed Lean propositions. Lean rechecks every cut."""
from dataclasses import dataclass
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
import argparse
import json
import sys

parser = argparse.ArgumentParser()
parser.add_argument('digits',type=int)
parser.add_argument('directory',type=Path)
parser.add_argument('--size',type=int,default=550)
parser.add_argument('--trial',action='store_true')
parser.add_argument('--height',type=int,default=22)
parser.add_argument('--per-module',type=int,default=50)
args=parser.parse_args()
assert 3<=args.digits<=30 and args.size>=32 and args.per_module>0
bound=10**args.digits-1
prefix=('A362809QCert' if args.trial else 'A362809Cert')+str(args.digits)
namespace=prefix
args.directory.mkdir(parents=True,exist_ok=True)
sys.setrecursionlimit(30000)

@lru_cache(maxsize=None)
def prime(p):
    return p>=2 and all(p%i for i in range(2,min(isqrt(p)+1,130) if args.trial else isqrt(p)+1))

@lru_cache(maxsize=None)
def advance(p):
    d = p+1
    for _ in range(14):
        if gcd(d,2310)==1:break
        d+=1
    return d

def enough(l,room,a,b):
    for _ in range(24):
        if a>b:return True
        if room<l:return False
        a*=l;b*=l-1;room//=l;l=advance(l)
    return True

def children(u,s,l):
    room=bound//u
    if 2*s==3*(u+1):raise ValueError(('possible solution',u))
    if 3*u<=2*s or gcd(u,s)!=1 or not enough(l,room,2*s,3*u):return
    if room<l*l:
        p=3*(u-1)//(3*u-2*s)-1
        if l<=p<=room and 2*s*(p+1)==3*(u*p+1) and gcd(p,2310)==1 and prime(p):
            raise ValueError(('possible terminal solution',u,p))
        return
    new=advance(l)
    if prime(l):
        x=l;g=1+l
        for _ in range(32):
            if x>room:break
            yield (u*x,s*g,new)
            x*=l;g=g*l+1
        else:raise ValueError('power limit')
    yield (u,s,new)

@dataclass
class Piece:
    node:tuple
    size:int
    height:int
    cuts:list

records=[]
instances=0

def close(piece):
    idx=len(records)
    records.append((piece.node,piece.height+2,piece.cuts,piece.size))
    return Piece(piece.node,1,1,[idx])

def partition(node):
    global instances
    instances+=1
    parts=[partition(c) for c in children(*node)]
    parts=[close(p) if p.height>=args.height else p for p in parts]
    size=1+sum(p.size for p in parts)
    for i in sorted(range(len(parts)),key=lambda i:-parts[i].size):
        if size<=args.size:break
        size-=parts[i].size-1
        parts[i]=close(parts[i])
    # Keep each list membership calculation short in the enclosing kernel reduction.
    for i in sorted(range(len(parts)),key=lambda i:-len(parts[i].cuts)):
        if sum(len(p.cuts) for p in parts)<=16:break
        if len(parts[i].cuts)>1:parts[i]=close(parts[i])
    return Piece(node,1+sum(p.size for p in parts),1+max((p.height for p in parts),default=0),
                 [r for p in parts for r in p.cuts])

root=partition((1,1,13));close(root)
def lean_node(node):return '⟨'+','.join(map(str,node))+'⟩'
def name(i):return 'piece'+str(i)
def module(i):return prefix+'M'+str(i)
modules=[]
for start in range(0,len(records),args.per_module):
    imod=start//args.per_module
    previous=module(imod-1) if imod else ('A362809FastCertificate' if args.trial else 'A362809CutCertificate')
    out=['import '+previous,'','namespace '+namespace,'open A362809FactorSearch','',
         'set_option maxHeartbeats 18000000','set_option maxRecDepth 64000','']
    for i,(node,height,cut,_) in enumerate(records[start:start+args.per_module],start=start):
        nodes='['+','.join(lean_node(records[j][0]) for j in cut)+']'
        chain='(allClosedNil _)'
        for j in reversed(cut):chain='(allClosedCons '+name(j)+' '+chain+')'
        out.extend(['theorem '+name(i)+' : Closed '+str(bound)+' '+lean_node(node)+' := by',
              '  apply '+('A362809Fast.closePiece' if args.trial else 'closePiece')+' _ '+str(height)+' _ (by decide +kernel) '+nodes+' '+chain,
              '  decide +kernel',''])
    out.append('end '+namespace)
    m=module(imod);(args.directory/(m+'.lean')).write_text('\n'.join(out)+'\n');modules.append(m)
detail={'digits':args.digits,'bound_inclusive':str(bound),'visits':instances,'pieces':len(records),
        'max_piece':max(r[3] for r in records),'max_cuts':max(len(r[2]) for r in records),
        'modules':modules,'final':namespace+'.'+name(len(records)-1)}
(args.directory/'manifest.json').write_text(json.dumps(detail,indent=2)+'\n')
print({k:v for k,v in detail.items() if k!='modules'},'modules',len(modules))
