"""Rational upper bound for the residual configuration constant of cubic ice."""

import json
import sys
from array import array
from itertools import product
from math import comb


# Four first-queue bits and one second-queue bit make the short register.
# The 20-bit third queue is held in two ten-bit halves.
HALF_BITS = 10
HALF_SIZE = 1 << HALF_BITS
SHORT_SIZE = 32
WIDTH = 25
GROUP = [[word for word in range(HALF_SIZE) if word.bit_count() == occupied]
         for occupied in range(HALF_BITS + 1)]
RANK = [0] * HALF_SIZE
for group in GROUP:
    for index, word in enumerate(group):
        RANK[word] = index

# Each machine-independent packed integer holds a row of unsigned 24-bit digits.
UNIT = [((1 << (24 * len(group))) - 1) // ((1 << 24) - 1) for group in GROUP]


def generators():
    moves = {}
    for short in range(SHORT_SIZE):
        x = 1 - (short & 1)
        y = short >> 4
        for z in (0, 1):
            row = []
            for internal, new_x, new_y, new_z in product(range(2), repeat=4):
                if x + internal + new_y + new_z != 2:
                    continue
                if y + z + internal + new_x != 2:
                    continue
                next_short = (short & 15) // 2 + 8 * (1 - new_x) + 16 * new_y
                row.append(2 * next_short + new_z)
            moves[short, z] = row
    return moves


def exchange_halves(rows, flux):
    """Transpose the tables indexed by the fixed-weight words of the two halves."""
    for short in range(SHORT_SIZE):
        base = short * HALF_SIZE
        updated = [0] * HALF_SIZE
        for count, coarse in enumerate(GROUP):
            occupied = flux - short.bit_count() - count
            if not 0 <= occupied <= HALF_BITS:
                continue
            fine = GROUP[occupied]
            stride = 3 * len(fine)
            records = b''.join(rows[base + h].to_bytes(stride, 'little') for h in coarse)
            output = bytearray(3 * len(coarse))
            for column, f in enumerate(fine):
                for byte in range(3):
                    output[byte::3] = records[3 * column + byte::stride]
                updated[f] = int.from_bytes(output, 'little')
        rows[base:base + HALF_SIZE] = updated


def make_vector(flux, moves):
    """Generate a candidate; the final verifier uses ordinary scalar integers."""
    weights = [0] * (SHORT_SIZE * HALF_SIZE)
    active = []
    for short in range(SHORT_SIZE):
        for count, coarse in enumerate(GROUP):
            occupied = flux - short.bit_count() - count
            if 0 <= occupied <= HALF_BITS:
                active.append((short, coarse, occupied))
                for h in coarse:
                    weights[short * HALF_SIZE + h] = 2_000_000 * UNIT[occupied]

    rules = []
    for other_count in range(HALF_BITS):
        at_count = []
        for short in range(SHORT_SIZE):
            for z in (0, 1):
                occupied = flux - short.bit_count() - other_count - z
                if 0 <= occupied <= HALF_BITS:
                    unit = UNIT[occupied]
                    at_count.append((short * HALF_SIZE, z, moves[short, z],
                                     ((1 << 20) - 1) * unit, 15 * unit, 7 * unit, 2 * unit))
        rules.append(at_count)

    # The moving cut of the long queue visits ten bits before exchanging halves.
    # Each complete period restores the ordinary FIFO addressing.
    periods = 10 if flux == 12 else 8
    for _ in range(2 * periods):
        for bit_index in reversed(range(HALF_BITS)):
            bit = 1 << bit_index
            for low in range(HALF_SIZE):
                if low & bit:
                    continue
                applicable = rules[low.bit_count()]
                if not applicable:
                    continue
                high = low + bit
                old = [weight for start in range(0, len(weights), HALF_SIZE)
                       for weight in (weights[start + low], weights[start + high])]
                for base, z, sources, high_mask, low_mask, tail_mask, bias in applicable:
                    total = old[sources[0]]
                    if len(sources) >= 2:
                        total += old[sources[1]]
                    if len(sources) == 3:
                        total += old[sources[2]]
                    # Per digit this is 2 + floor(7 * total / 16).
                    quotient = (total >> 4) & high_mask
                    remainder = total & low_mask
                    correction = ((7 * remainder) >> 4) & tail_mask
                    weights[base + (high if z else low)] = 7 * quotient + correction + bias
        exchange_halves(weights, flux)

    for short, coarse, occupied in active:
        for h in coarse:
            index = short * HALF_SIZE + h
            length = len(GROUP[occupied])
            packed = weights[index].to_bytes(3 * length, 'little')
            plain = bytearray(4 * length)
            for byte in range(3):
                plain[byte::4] = packed[byte::3]
            row = array('I')
            if row.itemsize != 4:
                raise RuntimeError('This row format requires 32-bit unsigned array elements.')
            row.frombytes(plain)
            if sys.byteorder != 'little':
                row.byteswap()
            weights[index] = row
    return weights


def check(flux, moves):
    weights = make_vector(flux, moves)
    upper_n, upper_d = 0, 1
    lower_n, lower_d = 3, 1
    visited = 0
    for short in range(SHORT_SIZE):
        x = 1 - (short & 1)
        y = short >> 4
        for h in range(HALF_SIZE):
            occupied = flux - short.bit_count() - h.bit_count()
            if not 0 <= occupied <= HALF_BITS:
                continue
            current = weights[short * HALF_SIZE + h]
            outputs = []
            for z in (0, 1):
                destinations = []
                for internal, new_y in product(range(2), repeat=2):
                    new_x = 2 - y - z - internal
                    new_z = 2 - x - internal - new_y
                    if new_x in (0, 1) and new_z in (0, 1):
                        next_short = (short & 15) // 2 + 8 * (1 - new_x) + 16 * new_y
                        next_h = h // 2 + (new_z << (HALF_BITS - 1))
                        destinations.append(weights[next_short * HALF_SIZE + next_h])
                assert 1 <= len(destinations) <= 3
                outputs.append(destinations)
            incoming = (h & 1) << (HALF_BITS - 1)
            for f, denominator in zip(GROUP[occupied], current, strict=True):
                assert denominator > 0
                rows = outputs[f & 1]
                rank = RANK[(f >> 1) | incoming]
                numerator = rows[0][rank]
                if len(rows) >= 2:
                    numerator += rows[1][rank]
                if len(rows) == 3:
                    numerator += rows[2][rank]
                if numerator * upper_d > upper_n * denominator:
                    upper_n, upper_d = numerator, denominator
                if flux == 12 and numerator * lower_d < lower_n * denominator:
                    lower_n, lower_d = numerator, denominator
                visited += 1
    assert visited == comb(WIDTH, flux)
    return visited, upper_n, upper_d, lower_n, lower_d


def main():
    moves = generators()
    total = 0
    for flux in reversed(range(13)):
        count, n, d, lower_n, lower_d = check(flux, moves)
        total += count
        if flux == 12:
            assert n * 100000**2 < 151171**2 * d
            assert lower_n * 1000**2 > 1511**2 * lower_d
            print(f'central lower ratio {lower_n}/{lower_d}')
        else:
            assert n * 1000**2 < 1508**2 * d
        print(f'flux {flux}, states {count}, upper ratio {n}/{d}', flush=True)
    assert 2 * total == 1 << WIDTH
    print(json.dumps({'interval': ['1.5053744189', '1.51171']}))


if __name__ == '__main__':
    main()
