"""Certified hard-core pressure at unit activity on the honeycomb lattice."""
import json
from fractions import Fraction

import numpy as np


UNIT = 2**48
TILE = 2**15
LIMIT = 2**64


def tensor(work, n, upward):
    for pos in range(n):
        if 2*int(work.max())+1 >= LIMIT:
            raise ArithmeticError("tensor sweep exceeds the word size")
        stride = 1 << pos
        blocks = work.reshape(-1, 2, stride)
        step = max(1, TILE//stride)
        for row in range(0, len(blocks), step):
            for start in range(0, stride, TILE):
                tile = blocks[row:row+step, :, start:start+TILE]
                low, high = tile[:, 0, :], tile[:, 1, :]
                old_low = low.copy()
                low += high
                if upward:
                    low += 1
                    high += 1
                low >>= 1
                high >>= 1
                high += old_low


def selected(size, n):
    mask = size-1
    for first in range(0, size, TILE):
        sl = slice(first, min(first+TILE, size))
        b = np.arange(sl.start, sl.stop, dtype=np.int32)
        neighbor = (b >> 1) | ((b & 1) << (n-1))
        yield sl, (mask ^ (b | neighbor))


def scaled_ratio(numerator, denominator, upward):
    q, r = np.divmod(numerator, denominator)
    if int(q.max()) >= 2**15 or int(denominator.max()) > 2**56:
        raise ArithmeticError("ratio outside exact fixed-point range")
    for _ in range(6):
        q <<= 8
        digit, r = np.divmod(r << 8, denominator)
        q += digit
    if upward:
        q += r != 0
    return q


def spectral(n, iterations, vector_storage, work_storage):
    size = 1 << n
    v = vector_storage[:size]
    work = work_storage[:size]
    v.fill(2**49)
    for step in range(iterations):
        np.copyto(work, v)
        tensor(work, n, False)
        for sl, ix in selected(size, n):
            v[sl] = work[ix]
        bits = min(56, 50+step)
        shift = int(v.max()).bit_length()-bits
        if shift > 0:
            v >>= shift
        elif shift < 0:
            v <<= -shift
    if int(v.min()) < 1 or int(v.max()) > 2**56:
        raise ArithmeticError("invalid positive integer witness")
    bounds = []
    for upper in (False, True):
        np.copyto(work, v)
        tensor(work, n, upper)
        extremum = None
        for sl, ix in selected(size, n):
            ratios = scaled_ratio(work[ix], v[sl], upper)
            value = int(ratios.max() if upper else ratios.min())
            if extremum is None:
                extremum = value
            else:
                extremum = max(extremum, value) if upper else min(extremum, value)
        bounds.append(extremum << n)
    return tuple(bounds)


if __name__ == "__main__":
    v = np.empty(1 << 21, dtype=np.uint64)
    w = np.empty_like(v)
    lower21, upper21 = spectral(21, 44, v, w)
    _, upper20 = spectral(20, 44, v, w)
    left, right = "1.546440708787171", "1.546440708787601"
    if Fraction(left)**2 > Fraction(lower21, upper20):
        raise ArithmeticError("lower endpoint fails its exact comparison")
    if Fraction(right)**42 < Fraction(upper21, UNIT):
        raise ArithmeticError("upper endpoint fails its exact comparison")
    print(json.dumps({"interval": [left, right]}))
