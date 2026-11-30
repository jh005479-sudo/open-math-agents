#!/usr/bin/env python3
"""Exact finite distance search with the two translation anchors of Rowshan–Devitt."""

from check import a, b, mask, times


def distance(width):
    cells = 6 * width
    checks = [[] for _ in range(cells)]
    columns = []
    stabilizers = {}
    for block, poly in enumerate((a, b)):
        for i in range(width):
            for j in range(6):
                column = 0
                bit = 1 << (block * cells + 6*i + j)
                for dx, dy in sorted(poly):
                    check = 6*((i+dx) % width) + (j+dy) % 6
                    column ^= 1 << check
                    checks[check].append(bit)
                columns.append(column)
    for i in range(width):
        for j in range(6):
            word = mask(times({(i, j)}, (b, a)), width)
            while word:
                pivot = word.bit_length() - 1
                if pivot not in stabilizers:
                    stabilizers[pivot] = word
                    break
                word ^= stabilizers[pivot]

    best = 12  # Constructive weight-12 logical in check.py and manuscript.
    nodes = 0
    def grow(word, syndrome, size, right_only):
        nonlocal best, nodes
        nodes += 1
        if not syndrome:
            reduced = word
            while reduced:
                row = stabilizers.get(reduced.bit_length() - 1)
                if row is None:
                    best = min(best, size)
                    break
                reduced ^= row
            return
        # All zero-syndrome words have even weight. Adding one qubit changes
        # three checks, so the residual syndrome needs at least ceil(s/3) qubits.
        if size + (syndrome.bit_count()+2)//3 > best-2:
            return
        check = (syndrome & -syndrome).bit_length() - 1
        for bit in checks[check]:
            if word & bit:
                continue
            index = bit.bit_length() - 1
            if right_only and index < cells:
                continue
            grow(word ^ bit, syndrome ^ columns[index], size + 1, right_only)

    grow(1, columns[0], 1, False)
    grow(1 << cells, columns[cells], 1, True)
    return best, nodes


if __name__ == "__main__":
    for width, expected in zip(range(3, 33, 3), (4, 6, 10, 12, 12, 12, 12, 12, 12, 12)):
        d, nodes = distance(width)
        assert d == expected
        print(f"l={width}, d={d}, nodes={nodes}")
