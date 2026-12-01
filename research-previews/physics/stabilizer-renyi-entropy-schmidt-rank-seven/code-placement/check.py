"""Verify all incidence tensor coefficients and two explicit frames. Python 3.8+."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product


def parity(bits):
    return bin(bits).count("1") % 2


def planes(d):
    for a, b, c in combinations(range(d), 3):
        e = a ^ b ^ c
        if c < e:
            yield (a, b, c, e)


def direction(face):
    return tuple(sorted(face[0] ^ x for x in face[1:]))


def incidence(d):
    # A directed pairing entry records the coefficient of
    # (interior edge) wedge (output edge) in the ordered plane.
    entries = defaultdict(list)
    for face in planes(d):
        for i, j in combinations(range(4), 2):
            if face[j] >= 8:
                continue
            inside = face[i], face[j]
            outside = tuple(x for x in face if x not in inside)
            entries[direction(face)].append((outside, inside, (-1)**(i+j-1)))
    terms = Counter()
    for block in entries.values():
        for (e, x, a), (f, y, b) in product(block, repeat=2):
            terms[e, f, x, y] += a*b
    return terms


def external_walsh(d):
    terms = Counter()
    for b in range(8, d, 8):
        for h in range(1, 8):
            pivot = 1 << (h.bit_length()-1)
            low = [x for x in range(8) if not (x & pivot)]
            inside = {x: (x, x^h) for x in low}
            outside = {x: (b+x, b+(x^h)) for x in low}
            # These four masks give all characters of the pivot-zero group.
            signs = {x: [(-1)**parity(mask & x) for mask in low] for x in low}
            for a, c, x, y in product(low, repeat=4):
                coefficient = sum(sa*sc*sx*sy for sa, sc, sx, sy in
                                  zip(signs[a], signs[c], signs[x], signs[y]))
                assert coefficient in (0, 4)
                if coefficient:
                    terms[outside[a],outside[c],inside[x],inside[y]] += coefficient//4
    return terms


GAUSS_PHASES = ((1,0),(0,1),(-1,0),(0,-1))
PERMS = [(p, (-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2)))
         for p in permutations(range(4))]


def gmul(z, w):
    a,b = z
    c,e = w
    return a*c-b*e, a*e+b*c


def det4(frame, rows, cols):
    real = imag = 0
    for perm, sign in PERMS:
        z = sign, 0
        for row,col in zip(rows,perm):
            z = gmul(z,frame[row][cols[col]])
            if z == (0,0):
                break
        real += z[0]
        imag += z[1]
    return real,imag


def check_frame(pair_inside):
    # Use two different rational rotations of a code and its other coset.
    d = 16
    den, inner, outer = (5,3,4) if pair_inside else (13,12,5)
    norm = 8*den*den
    frame = []
    for j in range(d):
        b, x = divmod(j, 8)
        row = []
        for c in range(7):
            local = c < 2 if pair_inside else c >= 2
            weight = (den if b == 0 else 0) if local else (inner if b == 0 else outer)
            phase = (2*parity(x & c) + int(x in (1,3,7))
                     + b*(int(x in (0,3,5))+c))%4
            z = GAUSS_PHASES[phase]
            row.append((weight*z[0], weight*z[1]))
        frame.append(row)
    for i,j in product(range(7),repeat=2):
        terms = [gmul((row[i][0],-row[i][1]),row[j]) for row in frame]
        assert tuple(map(sum,zip(*terms))) == ((norm if i==j else 0),0)
    total = 0
    for a,b in combinations(range(2,7),2):
        amplitudes = defaultdict(lambda: [0,0])
        for face in planes(d):
            re,im = det4(frame,face,(0,1,a,b))
            pair = amplitudes[direction(face)]
            pair[0] += re
            pair[1] += im
        total += sum(re*re+im*im for re,im in amplitudes.values())
    value = Fraction(total,norm**4)
    assert 0 < value < 2
    return value


def main():
    local = incidence(8)
    for d in (8,16,32,64):
        got = incidence(d)
        want = local.copy()
        want.update(external_walsh(d))
        assert got == want
        print('Dimension',d,'nonzero quadratic tensor coefficients',len(got))
    for pair_inside in (True,False):
        print('Pair in code' if pair_inside else 'Five-plane in code',
              'normalized link',check_frame(pair_inside))


if __name__ == '__main__':
    main()
