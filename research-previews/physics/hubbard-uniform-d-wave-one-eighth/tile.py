"""Exact Rayleigh quotient on an open 4x4 Hubbard tile with 7+7 electrons."""
import json
from fractions import Fraction
from pathlib import Path

def local_ops():
    out = {'I': [], 'P': [], 'd': [(3,3,8)]}
    for state in range(4):
        out['I'].append((state,state,1))
        out['P'].append((state,state,(-1)**state.bit_count()))
    for spin in range(2):
        key = str(spin)
        destroy = [(v^(1<<spin),v,(-1)**((v&1)*spin)) for v in range(4) if (v>>spin)&1]
        out['R'+key] = destroy
        out['L'+key] = [(v,u,-s*(-1)**u.bit_count()) for u,v,s in destroy]
        for h in ('R','L'):
            out[h+key+'t'] = [(v,u,s) for u,v,s in out[h+key]]
    return out

def products():
    n=16
    ops = []
    for p in range(n):
        row = ['I']*n
        row[p] = 'd'
        ops.append(row)
    def site(i,j):
        return 4*i+(j if i%2==0 else 3-j)
    edges = ([(site(i,j),site(i,j+1)) for i in range(4) for j in range(3)] +
             [(site(i,j),site(i+1,j)) for i in range(3) for j in range(4)])
    for first,second in edges:
        u,v=sorted((first,second))
        for spin in ('0','1'):
            for transpose in ('','t'):
                row=['I']*n
                row[u],row[v]='L'+spin+transpose,'R'+spin+transpose
                row[u+1:v]=['P']*(v-u-1)
                ops.append(row)
    return ops

def certify():
    data=json.loads(Path(__file__).with_name('tile.json').read_text())
    levels=data['sectors']
    assert levels[0]==[[0,0]] and levels[-1]==[[7,7]] and len(levels)==17
    tensors=[]
    for k,entries in enumerate(data['tensors']):
        block=[[[] for _ in levels[k]] for _ in range(4)]
        for a,s,b,v in entries:
            x,y=levels[k][a]
            assert [x+(s&1),y+(s>>1)]==levels[k+1][b]
            block[s][a].append((b,v))
        tensors.append(block)
    assert len(tensors)==16
    local=local_ops()
    def apply(env,block,key):
        new={}
        for s,t,sign in local[key]:
            for (i,j),c in env.items():
                for a,u in block[s][i]:
                    cu=c*sign*u
                    for b,v in block[t][j]:
                        new[a,b]=new.get((a,b),0)+cu*v
        return {p:c for p,c in new.items() if c}
    # Factor shared prefixes so no exponentially long state vector is needed.
    h=products()
    words=[['I']*16]+h
    def evaluate(env,k,rows):
        if k==16:
            return {r:env.get((0,0),0) for r in rows}
        groups={}
        for r in rows:
            groups.setdefault(words[r][k],[]).append(r)
        result={}
        for key,rr in groups.items():
            result.update(evaluate(apply(env,tensors[k],key),k+1,rr))
        return result
    vals=evaluate({(0,0):1},0,list(range(len(words))))
    norm=vals.pop(0)
    assert norm>0
    energy=Fraction(sum(vals.values()),16*norm)
    print('Exact trial energy per site is below -0.57226:',energy < Fraction(-57226,100000))
    assert energy < Fraction(-57226,100000)
    return energy
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions')
    certify()
