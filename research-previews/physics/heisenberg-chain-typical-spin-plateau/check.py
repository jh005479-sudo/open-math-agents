"""Exact rational controls for the site-resolved perturbative plateau calculation."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache

def sparse(entries):
    values=defaultdict(Q)
    for i,j,x in entries:
        values[i,j]+=x
    return {key:x for key,x in values.items() if x}

def add(*terms):
    return sparse((i,j,c*x) for c,A in terms for (i,j),x in A.items())

def multiply(a,b):
    rows=defaultdict(list)
    for (i,j),v in b.items():
        rows[i].append((j,v))
    return sparse((i,k,x*y) for (i,j),x in a.items() for k,y in rows[j])

def comm(a,b):
    return add((1,multiply(a,b)),(-1,multiply(b,a)))

def chain(v,x):
    n=len(v);size=1<<n
    signs=[1-2*((i>>x)&1) for i in range(size)]
    energy=[sum((Q(1,2)*h*(1-2*((i>>j)&1)) for j,h in enumerate(v)),Q()) for i in range(size)]
    assert len(set(energy))==size
    def bonds():
        for i in range(size):
            for j in range(n-1):
                different=((i>>j)^(i>>(j+1)))&1
                yield i,i,Q(1-2*different,4)
                if different:
                    yield i^(3<<j),i,Q(1,2)
    return energy,signs,sparse(bonds())

def coefficients(v,x,order):
    e,z,V=chain(v,x)
    length=len(z)
    D={(i,i):val for i,val in enumerate(e)}
    coeff=[{(i,i):Q(a) for i,a in enumerate(z)}]
    for k in range(1,order+1):
        right=comm(V,coeff[k-1])
        assert all(i!=j for i,j in right)
        cross=add(*[(1,multiply(coeff[a],coeff[k-a])) for a in range(1,k)])
        off=((i,j,-value/(e[i]-e[j])) for (i,j),value in right.items())
        diag=((i,i,-z[i]*cross.get((i,i),0)/Q(2)) for i in range(length))
        coeff.append(add((1,sparse(off)),(1,sparse(diag))))
        assert not add((1,comm(D,coeff[k])),(1,right))
        assert not add(*[(1,multiply(coeff[i],coeff[k-i])) for i in range(k+1)])
    left,right=v[x-1]-v[x],v[x]-v[x+1]
    expected=sparse((i^(3<<j),i,sign/gap) for i in range(length)
                    for j,gap,sign in ((x,right,1),(x-1,left,-1))
                    if ((i>>j)^(i>>(j+1)))&1)
    assert coeff[1]==expected
    norm=sum(v*v for v in coeff[1].values())/length
    assert norm==(1/left**2+1/right**2)/2
    four=[]
    for gap in (left,-left,right,-right):
        weight=sum((val**2 for (i,j),val in coeff[1].items() if e[i]-e[j]==gap),Q())/length
        assert weight==Q(1,4)/gap**2
        four.append(weight)
    return coeff,four

def resolvent(v,x,order):
    """Independent expansion of the contour integral using Hermite divided differences."""
    e,z,V=chain(v,x);n=len(e)
    rows=defaultdict(list)
    for (i,j),w in V.items():
        rows[i].append((j,w))
    @lru_cache(maxsize=None)
    def divided(sorted_indices):
        first,last=sorted_indices[0],sorted_indices[-1]
        if len(sorted_indices)==1:return Q(z[first])
        if first==last:return Q()
        return (divided(sorted_indices[1:])-divided(sorted_indices[:-1]))/(e[last]-e[first])
    output=[defaultdict(Q) for _ in range(order+1)]
    def paths(initial,current,seq,prod):
        indices=tuple(sorted(seq,key=lambda i:e[i]))
        output[len(seq)-1][initial,current]+=prod*divided(indices)
        if len(seq)<=order:
            for nxt,w in rows[current]:
                paths(initial,nxt,seq+(nxt,),prod*w)
    for i in range(n):paths(i,i,(i,),Q(1))
    return [{ij:a for ij,a in mat.items() if a} for mat in output]

def embed(a,n,offset,width):
    return {(i<<offset|external,j<<offset|external):val
            for high in range(1<<(n-width-offset)) for low in range(1<<offset)
            for external in ((high<<(width+offset))+low,)
            for (i,j),val in a.items()}

def line_controls(v):
    n=len(v)
    dim=1<<n
    e,_,V=chain(v,n//2)
    D={(i,i):z for i,z in enumerate(e)}
    Vz={(i,j):a for (i,j),a in V.items() if i==j}
    exchanges=[]
    for l in range(n-1):
        T={(i^(3<<l),i):Q(1) for i in range(dim) if i>>l&1 and not (i>>(l+1)&1)}
        exchanges.append((T,{(j,i):z for (i,j),z in T.items()}))
    count=0
    for j in (n//2-1,n//2):
        for orientation in (0,1):
            T=exchanges[j][orientation]
            gap=(1-2*orientation)*(v[j]-v[j+1])
            for left in (1,-1):
                for right in (1,-1):
                    A={(i,k):z for (i,k),z in T.items()
                       if 1-2*((k>>(j-1))&1)==left and 1-2*((k>>(j+2))&1)==right}
                    shift=Q((1-2*orientation)*(left-right),2)
                    assert sum(val*val for val in A.values())/dim==Q(1,16)
                    assert not add((1,comm(D,A)),(-gap,A))
                    assert not add((1,comm(Vz,A)),(-shift,A))
                    terms=[]
                    for l,pair in enumerate(exchanges):
                        for which,E in enumerate(pair):
                            offset=(1-2*which)*(v[l]-v[l+1])
                            C=comm(E,A)
                            assert not add((1,comm(D,C)),(-gap-offset,C))
                            terms.append((-1/(2*offset),C))
                    B=add(*terms)
                    assert not add((1,comm(D,B)),(-gap,B),(1,comm(V,A)),(-shift,A))
                    count+=1
    print(count,'signed line correctors with exact tracial line weight 1/16 passed.')

def main():
    if not __debug__:raise RuntimeError('assertions must be enabled')
    fields=list(map(Q,[1,8,2,16,4,32,64]))
    fields=[v/64 for v in fields]
    w,_=coefficients(fields[:5],2,4)
    d=resolvent(fields[:5],2,4)
    assert w==d
    print('Five-spin resolvent path and commutator expansions agree in all',5*32**2,'matrix positions through order four.')
    seven,weights=coefficients(fields,3,3)
    five,_=coefficients(fields[1:6],2,2)
    for k in range(3):
        assert embed(five[k],7,1,5)==seven[k]
    print('Embedded five- and seven-spin coefficients agree through order two,',3*128**2,'positions.')
    print('Seven-spin commutator and unit-square identities through order three; four leading band weights',*(str(w) for w in weights))
    # Each gap vector may have many pairs of generating levels. Verify the three-symbol bound concretely.
    line_controls(fields)
    energy=chain(fields,3)[0]
    sums={a-b for a in energy for b in energy}
    assert all(not val or abs(val)>=Q(1,64) for val in sums)
    print('Nontrivial test-field product gaps have magnitude at least 1/64.')

if __name__=='__main__':
    main()
