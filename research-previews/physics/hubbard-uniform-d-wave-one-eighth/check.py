"""Exact local Hubbard pairing bound on a row of three neighboring sites."""
from fractions import Fraction
from math import isqrt
from tile import certify as certify_tile

SCALE = 1 << 72
A = Fraction(9, 20)
B = Fraction(-28, 25)
THRESHOLD = Fraction(18414, 10000)

def interval(value):
    scaled = value * SCALE
    return scaled.numerator // scaled.denominator, -(-scaled.numerator // scaled.denominator)

def root_interval(value):
    scaled = value * SCALE**2
    floor = isqrt(scaled.numerator // scaled.denominator)
    return floor, floor + (floor**2 * scaled.denominator < scaled.numerator)

def action(word, operators):
    sign = 1
    for orbital, create in reversed(operators):
        if ((word >> orbital) & 1) == create:
            return None, 0
        sign *= (-1)**((word & ((1 << orbital)-1)).bit_count())
        word ^= 1 << orbital
    return word, sign

def interactions():
    terms = []
    def include(coefficient, operators):
        terms.append((coefficient, operators))
        adjoint = tuple((orbital, 1-create) for orbital,create in reversed(operators))
        terms.append((coefficient, adjoint))
    for i,j in [(0,1), (1,2)]:
        for spin in (0,1):
            include(interval(A/3), ((2*i+spin,1), (2*j+spin,0)))
            include(interval(Fraction((-1)**spin,6)), ((2*i+spin,0), (2*j+1-spin,0)))
    for i,exterior_count in enumerate([3,2,3]):
        hopping = root_interval(exterior_count*(A*A/4+Fraction(1,16))/9)
        for spin in (0,1):
            include(hopping, ((2*i+spin,1),(2*(3+i)+spin,0)))
    return terms

def lower_matrix(spin_difference):
    up_mask = sum(1 << (2*i) for i in range(6))
    down_mask = up_mask << 1
    words = [x for x in range(4096)
             if (x & up_mask).bit_count() - (x & down_mask).bit_count() == spin_difference]
    index = {x:i for i,x in enumerate(words)}
    terms = interactions()
    off = [{} for _ in words]
    diag = []
    for i,word in enumerate(words):
        occ = [(word >> (2*j)) & 3 for j in range(3)]
        exact_diag = THRESHOLD + sum(B*x.bit_count()+8*A*(x==3) for x in occ)/3
        lower = interval(exact_diag)[0]
        for (lo,hi),monomial in terms:
            target,sign = action(word,monomial)
            if sign:
                j = index[target]
                mid = (lo+hi)//2
                off[i][j] = off[i].get(j,0) - sign*mid
                lower -= max(hi-mid,mid-lo)
        diag.append(lower)
    assert all(off[j].get(i)==value for i,row in enumerate(off) for j,value in row.items())
    return off,diag

def positive(off,diag):
    # Each update replaces the exact Schur complement by an integer lower
    # matrix. The diagonal allowance dominates all rounding errors in its row.
    work = set(range(len(off)))
    while work:
        pivot = min(work, key=lambda i:(len(off[i]),i))
        work.remove(pivot)
        d = diag[pivot]
        assert d > 0
        links = list(off[pivot].items())
        for k,(i,u) in enumerate(links):
            del off[i][pivot]
            diag[i] += (-u*u)//d - (len(links)-1)
            for j,v in links[:k]:
                updated = off[i].get(j,0) - (u*v//d)
                if updated:
                    off[i][j] = off[j][i] = updated
                else:
                    off[i].pop(j,None)
                    off[j].pop(i,None)
        off[pivot].clear()

def main():
    energy = certify_tile()
    for spin in range(7):
        off,diag = lower_matrix(spin)
        positive(off,diag)
        print('Positive local bound in spin-difference sector',spin,'dimension',len(diag))
    q = THRESHOLD + A*Fraction(-57226,100000) + B*Fraction(7,8)
    assert THRESHOLD+A*energy+B*Fraction(7,8) < q == Fraction(603883,1000000)
    assert q*q/2 == Fraction(364674677689,2000000000000)
    print('Thermodynamic limsup of P_L is at most',q*q/2)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run the certificate with Python assertions enabled')
    main()
