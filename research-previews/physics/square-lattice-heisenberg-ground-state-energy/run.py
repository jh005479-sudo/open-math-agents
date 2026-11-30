"""Exact Collatz bounds on the periodic 4-by-6 square Heisenberg antiferromagnet."""
from array import array
from collections import Counter
from fractions import Fraction
from math import comb

W = 4
H = 6
N = W*H
DEN = 200
WX, WY = 191, 209
HALF = N//2
FULL = (1 << N)-1
COUNTS = [i.bit_count() for i in range(256)]


def rank_table(offset):
    ans = []
    for lower in range(HALF+1):
        row = []
        for byte in range(256):
            ones = lower
            value = 0
            for bit in range(8):
                if byte & (1 << bit):
                    ones += 1
                    value += comb(offset+bit,ones) if offset+bit >= ones else 0
            row.append(value)
        ans.append(row)
    return ans


R0, R1, R2 = (rank_table(i) for i in (0,8,16))


def rank(s):
    lo, mi, hi = s & 255, (s>>8)&255, s>>16
    return R0[0][lo] + R1[COUNTS[lo]][mi] + R2[COUNTS[lo]+COUNTS[mi]][hi]


def permutation_tables():
    result = []
    for dx in range(W):
        for dy in range(H):
            for sx in (-1,1):
                for sy in (-1,1):
                    perm = [1 << (((sx*x+dx)%W)+W*((sy*y+dy)%H))
                            for y in range(H) for x in range(W)]
                    tables = []
                    for offset in (0,8,16):
                        t = [0]*256
                        for b in range(1,256):
                            low = b & -b
                            t[b] = t[b-low] | perm[offset+low.bit_length()-1]
                        tables.append(t)
                    result.append(tables)
    return result


def orbit_table():
    transforms = permutation_tables()
    dim = comb(N,HALF)
    labels = array('H',[65535])*dim
    reps = []
    s = (1 << HALF)-1
    for i in range(dim):
        if labels[i] == 65535:
            index = len(reps)
            assert index < 65535 and rank(s) == i
            reps.append(s)
            lo, mi, hi = s & 255, (s>>8)&255, s>>16
            for a,b,c in transforms:
                u = a[lo] | b[mi] | c[hi]
                labels[rank(u)] = index
                labels[rank(u^FULL)] = index
        low = s & -s
        up = s+low
        s = up | ((s^up)//low >> 2)
    return reps,labels


def operator():
    reps,labels = orbit_table()
    bonds = []
    for y in range(H):
        for x in range(W):
            i = x+W*y
            for j,weight in (((x+1)%W+W*y,WX), (x+W*((y+1)%H),WY)):
                bonds.append((1<<i,1<<j,weight))
    rows = []
    for i,s in enumerate(reps):
        row = Counter()
        for a,b,weight in bonds:
            if bool(s&a) != bool(s&b):
                row[i] += weight
                row[labels[rank(s^a^b)]] += weight
        # A 16-bit orbit ID and a positive integral coefficient fit in one word.
        rows.append(array('I', ((weight << 16) | index for index,weight in row.items())))
    return rows


def multiply(rows, values):
    return [sum((entry >> 16)*values[entry & 65535] for entry in row) for row in rows]


def main():
    if not __debug__:
        raise RuntimeError('Run without -O to execute verification assertions.')
    rows = operator()
    v = [1 << 100]*len(rows)
    for step in range(500):
        w = multiply(rows,v)
        shift = max(w).bit_length()-100
        v = [max(1,x>>shift) for x in w]
        if step%50 == 49:
            # In fixed integer units, this test bounds every row ratio, even after rounding.
            w = multiply(rows,v)
            d = 10**10
            low = min(d*y//x for x,y in zip(v,w))
            high = max(-(-d*y//x) for x,y in zip(v,w))
            if high-low < 10000:
                break
    assert high-low < 10000
    lo = Fraction(1,2)-Fraction(high,2*N*d*DEN)
    hi = Fraction(1,2)-Fraction(low,2*N*d*DEN)
    assert len(rows) == 15578
    assert WX+WY == 2*DEN
    assert Fraction('-0.68911223531') < lo < hi < Fraction('-0.68911223525')
    print('rigorous thermodynamic interval', lo, Fraction(-1,2))
    print('half-filled states',comb(N,HALF),'symmetry orbits',len(rows),'steps',step+1)
    print('anisotropic 4-by-6 periodic energy per site',lo,hi)
    print('decimal guide',float(lo),float(hi))


if __name__ == '__main__':
    main()
