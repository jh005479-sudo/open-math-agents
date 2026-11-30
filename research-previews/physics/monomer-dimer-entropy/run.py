"""Certify the unit-activity monomer-dimer entropy on the square lattice."""
import json
from fractions import Fraction
from math import ceil, floor
from tempfile import TemporaryFile

import numpy as np


TILE = 1 << 15
MAX_WORD = (1 << 64) - 1


def tiles(first, second):
    rows, cols = first.shape
    if cols <= TILE:
        step = TILE // cols
        for i in range(0, rows, step):
            yield first[i:i+step], second[i:i+step]
    else:
        for i in range(rows):
            for j in range(0, cols, TILE):
                yield first[i, j:j+TILE], second[i, j:j+TILE]


def horizontal_pairs(work, width):
    for k in range(width-1):
        blocks = work.reshape(-1, 4, 1 << k)
        yield blocks[:, 0, :], blocks[:, 3, :]
    blocks = work.reshape(2, -1, 2)
    yield blocks[0, :, 0].reshape(-1, 1), blocks[1, :, 1].reshape(-1, 1)


def transfer(work, width, upward):
    """Round 2^(-width) D T D^(-1) componentwise, D[S,S]=2^|S|."""
    bound = int(work.max())
    if work.dtype != np.uint64 or work.size != 1 << width:
        raise ValueError("unexpected transfer vector")
    if bound < 1 or 3*bound+3 > MAX_WORD:
        raise ArithmeticError("input out of the proven unsigned range")
    # Each of the first width updates preserves the same maximum bound.
    # A horizontal update adds at most ceil(current maximum / 4).
    for _ in range(width):
        if bound+3 > MAX_WORD:
            raise ArithmeticError("horizontal rounding would overflow")
        bound += (bound+3)//4
        if bound > MAX_WORD:
            raise ArithmeticError("horizontal addition would overflow")

    for k in range(width):
        blocks = work.reshape(-1, 2, 1 << k)
        for low, high in tiles(blocks[:, 0, :], blocks[:, 1, :]):
            old_low = low.copy()
            np.left_shift(low, 1, out=low)
            low += high
            if upward:
                low += 3
            np.right_shift(low, 2, out=low)
            high[...] = old_low

    for first, second in horizontal_pairs(work, width):
        for low, high in tiles(first, second):
            addend = high.copy()
            if upward:
                addend += 3
            np.right_shift(addend, 2, out=addend)
            low += addend


def spectral_interval(width):
    work = np.full(1 << width, 1 << 55, dtype=np.uint64)
    # Any positive integer vector works. These sweeps improve its tightness.
    for _ in range(36):
        transfer(work, width, False)
        shift = 56-int(work.max()).bit_length()
        if shift >= 0:
            np.left_shift(work, shift, out=work)
        else:
            np.right_shift(work, -shift, out=work)
    if int(work.min()) == 0:
        raise ArithmeticError("the Perron test vector must be strictly positive")

    ratios = []
    with TemporaryFile() as witness:
        work.tofile(witness)
        for upward in (False, True):
            if upward:
                witness.seek(0)
                if witness.readinto(work) != work.nbytes:
                    raise IOError("incomplete witness reload")
            transfer(work, width, upward)
            witness.seek(0)
            best_num = best_den = None
            for offset in range(0, len(work), TILE):
                y = work[offset:offset+TILE]
                reference = np.frombuffer(witness.read(8*len(y)), dtype=np.uint64)
                if len(reference) != len(y):
                    raise IOError("incomplete witness block")
                for a, b in zip(map(int,y), map(int,reference)):
                    if best_num is None:
                        best_num, best_den = a, b
                        continue
                    difference = a * best_den - best_num * b
                    if (upward and difference > 0) or (not upward and difference < 0):
                        best_num, best_den = a, b
            ratios.append(Fraction((1 << width)*best_num, best_den))
    return ratios


def log_between_one_and_two(x):
    if not 1 <= x <= 2:
        raise ValueError("argument outside the log-series interval")
    r = (x-1)/(x+1)
    square = r*r
    power = r
    truncated = Fraction(0)
    for j in range(32):
        truncated += 2*power/(2*j+1)
        power *= square
    return truncated, truncated + 2*power/(65*(1-square))


def log_bounds(x):
    if x < 1:
        raise ValueError("expected a positive strip radius at least one")
    k = x.numerator.bit_length()-x.denominator.bit_length()
    if x < (1 << k):
        k -= 1
    lo, hi = log_between_one_and_two(x/(1 << k))
    lo2, hi2 = log_between_one_and_two(Fraction(2))
    return lo+k*lo2, hi+k*hi2


def main():
    low_width, high_width = 20, 22
    _, smaller_upper = spectral_interval(low_width)
    larger_lower, larger_upper = spectral_interval(high_width)
    lo = log_bounds(larger_lower/smaller_upper)[0]/(high_width-low_width)
    hi = log_bounds(larger_upper)[1]/high_width
    digits = 15
    scale = 10**digits
    def decimal(n):
        return f"{n//scale}.{n%scale:0{digits}d}"
    left = floor(lo*scale)
    right = ceil(hi*scale)
    print(json.dumps({"interval": [decimal(left), decimal(right)]}))


if __name__ == "__main__":
    main()
