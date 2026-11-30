"""Integer transfer bounds for the honeycomb monomer-dimer entropy at activity one."""
import json
from fractions import Fraction
from tempfile import TemporaryFile

import numpy as np


UNIT = 2**60
TILE = 2**15


def gates(work, n, parity):
    for pos in range(parity, 2*n, 2):
        if pos+1 == 2*n:
            parts = work.reshape(2, -1, 2)
            yield tuple(parts[i, :, j].reshape(-1, 1) for i in range(2) for j in range(2))
        else:
            stride = 1 << pos
            parts = work.reshape(-1, 4, stride)
            yield tuple(parts[:, i, :] for i in range(4))


def column(work, n, parity, up):
    if work.dtype != np.uint64 or len(work) != 4**n:
        raise ValueError("input outside the proven integer range")
    scale = 0
    for parts in gates(work, n, parity):
        maxval = int(work.max())
        if 13*maxval+15 >= 2**64:
            raise ArithmeticError("local sum exceeds 64-bit range")
        power = 1 if maxval <= 2**57 else 2
        scale += power
        if up is None:
            offset_a, offset_b = 1 << (power+1), 1 << (power-1)
        elif up:
            offset_a, offset_b = (1 << (power+2))-1, (1 << power)-1
        else:
            offset_a, offset_b = 0, 0
        rows, cols = parts[0].shape
        step = max(1, TILE//cols)
        for row in range(0, rows, step):
            for start in range(0, cols, TILE):
                a, b, c, d = (x[row:row+step, start:start+TILE] for x in parts)
                old_a, old_b = a.copy(), b.copy()
                a <<= 3
                a += b
                a += b
                a += c
                a += c
                a += d
                a += offset_a
                a >>= power+2
                np.left_shift(old_a, 1, out=b)
                b += c
                np.left_shift(old_a, 1, out=c)
                c += old_b
                b += offset_b
                c += offset_b
                b >>= power
                c >>= power
                np.left_shift(old_a, 2-power, out=d)
    return scale


def ratios(num, den, up):
    q, r = np.divmod(num, den)
    if int(q.max()) >= 8 or int(den.max()) > 2**58:
        raise ArithmeticError("ratio outside 64-bit computation range")
    for _ in range(12):
        q <<= 5
        digit, r = np.divmod(r << 5, den)
        q += digit
    if up:
        q += r != 0
    return q


def spectral(storage, n, iterations):
    w = storage[:4**n]
    w.fill(2**57)
    for _ in range(iterations):
        for parity in (0, 1):
            column(w, n, parity, None)
            shift = 58-int(w.max()).bit_length()
            if shift >= 0:
                w <<= shift
            else:
                w >>= -shift
    if int(w.min()) < 1 or int(w.max()) > 2**58:
        raise ArithmeticError("invalid positive integer witness")
    result = []
    with TemporaryFile() as scratch:
        w.tofile(scratch)
        for up in (False, True):
            scratch.seek(0)
            if scratch.readinto(w) != w.nbytes:
                raise ArithmeticError("incomplete local witness")
            scale = column(w, n, 0, up) + column(w, n, 1, up)
            scratch.seek(0)
            best = None
            for pos in range(0, len(w), TILE):
                num = w[pos:pos+TILE]
                den = np.fromfile(scratch, dtype=np.uint64, count=len(num))
                if len(den) != len(num):
                    raise ArithmeticError("incomplete witness block")
                r = ratios(num, den, up)
                value = int(r.max() if up else r.min())
                if best is None:
                    best = value
                else:
                    best = max(best, value) if up else min(best, value)
            result.append(Fraction(best << scale, UNIT))
    return tuple(result)


def log_small(x):
    if not 1 <= x <= 2:
        raise ArithmeticError("reduced logarithm argument outside [1,2]")
    t = (x-1)/(x+1)
    square = t*t
    term = t
    total = Fraction(0)
    for j in range(32):
        total += 2*term/(2*j+1)
        term *= square
    return total, total+2*term/(65*(1-square))


def log_bounds(x):
    if x < 1:
        raise ArithmeticError("unexpected logarithm argument below one")
    k = x.numerator.bit_length()-x.denominator.bit_length()
    if x < 1 << k:
        k -= 1
    lo, hi = log_small(x/(1 << k))
    l2, h2 = log_small(Fraction(2))
    return lo+k*l2, hi+k*h2


if __name__ == "__main__":
    storage = np.empty(4**11, dtype=np.uint64)
    lower11, upper11 = spectral(storage, 11, 26)
    _, upper10 = spectral(storage, 10, 26)
    left, right = "0.58170036637956912", "0.58170036637956959"
    if Fraction(left) > log_bounds(lower11/upper10)[0]/4:
        raise ArithmeticError("lower endpoint fails its rational comparison")
    if Fraction(right) < log_bounds(upper11)[1]/44:
        raise ArithmeticError("upper endpoint fails its rational comparison")
    print(json.dumps({"interval": [left, right]}))
