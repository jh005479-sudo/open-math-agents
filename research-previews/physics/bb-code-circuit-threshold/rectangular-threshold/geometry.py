"""Exact polynomial and finite-matrix checks on the untwisted Gross lattices."""
from itertools import product

ONE={(0,0)}
A={(3,0),(0,1),(0,2)}
B={(0,3),(1,0),(2,0)}
H={(1,1),(1,0),(0,1)}


def mul(a,b):
    c=set()
    for x,y in a:
        for xx,yy in b:
            c.symmetric_difference_update([(x+xx,y+yy)])
    return c


D=ONE|{(0,1)}
E=mul(ONE|{(1,0)},D)


def mask(points,dx,dy,n,m):
    val=0
    for x,y in points:
        val ^= 1<<(((x+dx)%n)*m+(y+dy)%m)
    return val


def reduce_word(word,pivots):
    while word and word.bit_length() in pivots:
        word ^= pivots[word.bit_length()]
    return word


def insert(word,pivots):
    word=reduce_word(word,pivots)
    if word:
        pivots[word.bit_length()]=word


def expected(n,m):
    if n%3 or m%3:
        return 0
    if n%2 or m%2:
        return 8
    if n%4 or m%4:
        return 12
    return 16


def check_rectangle(n,m):
    space=n*m
    stabilizers={}
    quotient={}
    for x,y in product(range(n),range(m)):
        ma=mask(A,x,y,n,m)
        mb=mask(B,x,y,n,m)
        insert(mb|(ma<<space),stabilizers)
        insert(ma,quotient)
        insert(mb,quotient)
    assert len(quotient)==len(stabilizers)
    k=2*(space-len(quotient))
    assert k==expected(n,m)
    if k==0:
        return
    repeat={(0,j) for j in range(0,m,3)}
    u,v=mul(D,repeat),mul(E,repeat)
    assert mask(mul(A,u)^mul(B,v),0,0,n,m)==0
    for x in range(0,n-1,2):
        word=mask(u,x,0,n,m)|(mask(v,x,0,n,m)<<space)
        assert word.bit_count()==2*m
        assert reduce_word(word,stabilizers)
    # In the code's two data registers these translated Pauli supports
    # have disjoint cells even when the long circumferential period is three.
    assert all(0<=x<=1 for x,_ in u|v)


def main():
    assert A^mul(ONE|{(1,0)},B)==mul(ONE|{(0,1),(0,2)},H)
    assert mul(A,D)^mul(B,E)==mul(H,{(0,0),(0,3)})
    U={(3,0),(0,0)}
    V={(3,0),(2,0),(1,0)}
    yh=mul(U,{(0,1)})^V
    assert yh==B^mul({(0,0),(0,1)},A)
    assert mul(mul(U,U),A)^mul(yh,yh^U)=={(9,0),(5,0),(1,0)}
    sizes=list(range(3,19))+[21,24,27,30,36]
    for n,m in product(sizes,repeat=2):
        check_rectangle(n,m)
    print('Exact Laurent identities, both CSS ranks and dimensions on',len(sizes)**2,'rectangles.')
    print('All admissible translated width-two logicals are independent of stabilizers, with weight 2m.')


if __name__=='__main__':
    main()
