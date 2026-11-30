"""Enclose the per-site growth rate for proper three-colourings of the honeycomb lattice."""
import json
from fractions import Fraction
from itertools import product
from math import prod

import numpy as np


UNIT = 2**28
TILE = 2**15


def relabel_indices(length, anchor):
    raw = np.arange(3**length, dtype=np.int32)
    labels = np.zeros_like(raw)
    stride = 1
    for _ in range(length):
        labels += ((raw//stride)%3 - anchor)%3 * stride
        stride *= 3
    return labels


def orbit_index(n):
    size = 3**(n-1)
    swap = np.zeros(size, dtype=np.int32)
    rank = np.zeros(size, dtype=np.int32)
    pieces = [(0, 1, 0)]
    offset = 1
    width = 1
    for _ in range(n-1):
        for first in range(0, width, TILE):
            stop = min(first+TILE, width)
            prior = swap[first:stop]
            swap[width+first:width+stop] = 2*width+prior
            swap[2*width+first:2*width+stop] = width+prior
            rank[width+first:width+stop] = offset+np.arange(first, stop, dtype=np.int32)
            rank[2*width+first:2*width+stop] = offset+prior
        pieces.append((width, 2*width, offset))
        offset += width
        width *= 3
    return rank, pieces, offset


def eliminate(block, neighbor):
    """Replace one old colour by the new colour given its new-row neighbour."""
    stride = block.shape[-1]
    step = max(1, TILE//stride)
    for row in range(0, len(block), step):
        for col in range(0, stride, TILE):
            tile = block[row:row+step, :, col:col+TILE]
            same = tile[:, neighbor, :]
            left = tile[:, (neighbor+1)%3, :]
            right = tile[:, (neighbor+2)%3, :]
            left += same
            right += same
            np.add(left, right, out=same)


def apply(vector, output, work, n, permutations, rank, pieces):
    maximum = int(vector.max())
    if vector.dtype != np.uint64 or len(work) != 3**(n-1):
        raise ValueError("unexpected transfer input")
    if maximum*4**n >= 2**64:
        raise ArithmeticError("integer transfer would exceed its word size")
    output.fill(0)
    for anchor, (high, low) in enumerate(permutations):
        for group, image in enumerate(high):
            first = group*len(low)
            work[first:first+len(low)] = vector[rank[int(image)*len(low)+low]]
        for pos in range(n-1, 0, -1):
            stride = 3**(pos-1)
            if pos == n-1:
                eliminate(work.reshape(-1, 3, stride), 0)
            else:
                blocks = work.reshape(-1, 3, 3, stride)
                for neighbor in range(3):
                    eliminate(blocks[:, neighbor, :, :], neighbor)
        for start, stop, offset in pieces:
            for neighbor in range(3):
                step = (neighbor-start)%3
                src = work[start+step:stop:3]
                dst = output[offset+step:offset+stop-start:3]
                for _ in range(3-len({anchor, 0, neighbor})):
                    dst += src


def spectral(n, iterations):
    low_len = (n-1)//2
    high_len = n-1-low_len
    permutations = [(relabel_indices(high_len, a), relabel_indices(low_len, a))
                    for a in range(3)]
    bits = 62-2*n
    rank, pieces, size = orbit_index(n)
    vector = np.full(size, 2**(bits-1), dtype=np.uint64)
    output = np.empty_like(vector)
    work = np.empty(3**(n-1), dtype=np.uint64)
    for _ in range(iterations):
        apply(vector, output, work, n, permutations, rank, pieces)
        maximum = int(output.max())
        shift = max(0, maximum.bit_length()-bits)
        if shift:
            if maximum+(1 << (shift-1)) >= 2**64:
                raise ArithmeticError("rescaling would overflow")
            output += 1 << (shift-1)
            output >>= shift
        vector, output = output, vector
    if int(vector.min()) < 1 or int(vector.max()) > 2**bits:
        raise ArithmeticError("invalid integer witness")
    apply(vector, output, work, n, permutations, rank, pieces)
    lo, hi = None, 0
    for first in range(0, len(vector), TILE):
        sl = slice(first, first+TILE)
        q, r = np.divmod(output[sl], vector[sl])
        if int(q.max()) >= 2**35:
            raise ArithmeticError("unrepresentable component ratio")
        if int(r.max())*UNIT + int(vector[sl].max()) >= 2**64:
            raise ArithmeticError("remainder exceeds the ratio word size")
        base = q*UNIT + (r*UNIT)//vector[sl]
        tops = q*UNIT + (r*UNIT+vector[sl]-1)//vector[sl]
        minimum = int(base.min())
        lo = minimum if lo is None else min(lo, minimum)
        hi = max(hi, int(tops.max()))
    return lo, hi


def bracelet(word):
    """Representative under colour permutations, reflection and rotation."""
    options = []
    for order in (word, word[::-1]):
        for start in range(len(word)):
            names = {}
            cycle = order[start:] + order[:start]
            options.append(tuple(names.setdefault(c, len(names)) for c in cycle))
    return min(options)


def ten_site_check():
    """Verify a short independent strict upper bound below 5/3."""
    words = list(product(range(3), repeat=5))
    representatives = [bracelet(word) for word in words]
    witness = [54242, 14557, 13212, 4731, 4442, 3400, 4999, 2784, 1276]
    weights = dict(zip(sorted(set(representatives)), witness, strict=True))
    values = [weights[rep] for rep in representatives]
    upper = Fraction(0)
    for new, value in zip(words, values):
        pairs = list(zip(new, new[1:]+new[:1]))
        total = sum(old_value * prod(3-len({x, y, z}) for x, (y, z) in zip(old, pairs))
                    for old, old_value in zip(words, values))
        upper = max(upper, Fraction(total, value))
    if upper != Fraction(725647, 4442) or upper >= Fraction(5,3)**10:
        raise ArithmeticError("ten-site witness failed")


if __name__ == "__main__":
    ten_site_check()
    lower14, upper14 = spectral(14, 40)
    _, upper13 = spectral(13, 40)
    left, right = "1.66003086", "1.66009301"
    if Fraction(left)**2 > Fraction(lower14, upper13):
        raise ArithmeticError("proposed lower endpoint fails")
    if Fraction(right)**28 < Fraction(upper14, UNIT):
        raise ArithmeticError("proposed upper endpoint fails")
    print(json.dumps({"interval": [left, right]}))
