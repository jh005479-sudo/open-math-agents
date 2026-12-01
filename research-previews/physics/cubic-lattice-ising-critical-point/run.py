"""Finite-graph and allocation certificate for the cubic Ising critical point."""

from fractions import Fraction
from itertools import combinations, product
from math import factorial

import numpy as np

REFERENCE = Fraction(29, 136)
GRID = 128
SCALE = 10**12


def canonical_masks(a, b):
    """Signed transverse symmetries and exchange of the two bond endpoints."""
    def permute(mask, offset, sign):
        return (mask & 16) | sum(((mask >> i) & 1) << ((offset + sign * i) % 4)
                                 for i in range(4))

    return min(tuple(sorted((permute(a, r, s), permute(b, r, s))))
               for r, s in product(range(4), (-1, 1)))


ORBITS = sorted({canonical_masks(a, b) for a, b in product(range(32), repeat=2)})


def local_graph():
    sites = set(product(range(-1, 2), range(-1, 2), range(-3, 5)))
    for sign in (-1, 1):
        for r, t, z in product(range(2, 5), range(-1, 2), range(2)):
            sites.add((sign * r, t, z))
            sites.add((t, sign * r, z))
    points = sorted(sites)
    hubs = tuple(points.index((0, 0, z)) for z in (0, 1))
    edges = [(i, j) for j, y in enumerate(points) for i, x in enumerate(points[:j])
             if (i, j) != hubs and sum(abs(a - b) for a, b in zip(x, y)) == 1]
    marks = {}
    for z, opposite in ((0, -1), (1, 2)):
        neighbors = ((1, 0, z), (0, 1, z), (-1, 0, z), (0, -1, z), (0, 0, opposite))
        for k, point in enumerate(neighbors):
            marks[points.index(point)] = 1 << (5 * z + k)
    dependencies = [marks.get(i, 0) | marks.get(j, 0) for i, j in edges]
    assert (len(points), len(edges), len(marks), len(ORBITS)) == (144, 314, 10, 123)
    return len(points), edges, hubs, dependencies


def removal_order(size, edges, hubs):
    neighbors = [set() for _ in range(size)]
    for x, y in edges:
        if hubs[0] not in (x, y):
            neighbors[x].add(y)
            neighbors[y].add(x)
    remaining = set(range(size)) - set(hubs)
    order = []
    width = 0
    while remaining:
        def fill_cost(x):
            row = neighbors[x]
            missing = sum(len(row - neighbors[y] - {y}) for y in row)
            return missing, len(row), x

        x = min(remaining, key=fill_cost)
        remaining.remove(x)
        order.append(x)
        row = neighbors[x]
        width = max(width, len(row))
        for y in row:
            neighbors[y].update(row - {y})
            neighbors[y].remove(x)
    assert width == 11
    return order


def contraction_plan(size, edges, hubs, edge_dependencies):
    dims = [tuple(v for v in edge if v != hubs[0]) for edge in edges]
    deps = edge_dependencies.copy()
    active = list(range(len(edges)))
    plan = []
    for x in [*removal_order(size, edges, hubs), None]:
        used = [h for h in active if x is None or x in dims[h]]
        active = [h for h in active if h not in used]
        axes = sorted(set().union(*(set(dims[h]) for h in used)))
        dependency = 0
        shapes = []
        for h in used:
            dependency |= deps[h]
            shapes.append((h, tuple(2 if v in dims[h] else 1 for v in axes)))
        axis = None if x is None else axes.index(x)
        if x is not None:
            axes.remove(x)
        cache_small = len(axes) <= 4 or dependency.bit_count() <= 3
        plan.append((shapes, axis, dependency, cache_small))
        active.append(len(dims))
        dims.append(tuple(axes))
        deps.append(dependency)
    assert dims[-1] == (hubs[1],)
    return plan


def partition_values(s, edges, edge_dependencies, plan, fixed_hub):
    # dtype=object stores unbounded Python integers throughout.
    def interaction(t):
        same = t.denominator + t.numerator
        opposite = t.denominator - t.numerator
        return np.array([[same, opposite], [opposite, same]], dtype=object)

    varying, fixed = interaction(s), interaction(REFERENCE)
    cache = [{} for _ in plan]
    result = []
    for a, b in ORBITS:
        mask = a | (b << 5)
        use_s = [(mask & d) == d for d in edge_dependencies]
        values = []
        for edge, take in zip(edges, use_s):
            pair = varying if take else fixed
            values.append(pair[0] if fixed_hub in edge else pair)
        for slot, (inputs, axis, dependency, cache_small) in enumerate(plan):
            key = mask & dependency
            tensor = cache[slot].get(key)
            if tensor is None:
                tensor = 1
                for h, shape in inputs:
                    tensor = tensor * values[h].reshape(shape)
                if axis is not None:
                    tensor = tensor.sum(axis=axis)
                if cache_small:
                    cache[slot][key] = tensor
            values.append(tensor)
        same, opposite = values[-1]
        denominator = s.denominator ** sum(use_s)
        # The omitted constant for this mask is independent of s.
        num = Fraction(same - opposite, denominator)
        even = Fraction(same + opposite, denominator)
        result.append((num, even + s * num))
    return result


def integrals():
    size, edges, hubs, dependencies = local_graph()
    plan = contraction_plan(size, edges, hubs, dependencies)
    endpoints = [Fraction(i, GRID) for i in range(int(REFERENCE * GRID) + 1)] + [REFERENCE]
    left = partition_values(Fraction(0), edges, dependencies, plan, hubs[0])
    table = [0] * len(ORBITS)
    for a, b in zip(endpoints, endpoints[1:]):
        width = b - a
        mid = partition_values((a + b) / 2, edges, dependencies, plan, hubs[0])
        right = partition_values(b, edges, dependencies, plan, hubs[0])
        for j, ((na, da), (nm, _), (nb, db)) in enumerate(zip(left, mid, right)):
            assert db >= da > 0 and nb >= na >= 0
            avg = (da + db) / 2
            lower = width * (nm / avg - (db - da) * (nb - na) / (8 * avg**2))
            units = SCALE * lower
            table[j] += max(0, units.numerator // units.denominator)
        left = right
    return dict(zip(ORBITS, table))


PATH = (0, 4550215818, 2958656077, 1497455372, 228058688,
        4563300082, 3424387081, 2259267350, 911835566, 130572585)
CHORD = (0, 0, 3526182068, 2846379156, 2184213221,
         0, 3895601748, 3448988137, 2844936575, 2209821643)
GAMMA = 9100431500
THETA = 1326537150
SHAPES = (1127558275, 544046375, 544046375, 94806903, 0)  # Qiu's Table 3
LOWER = Fraction(21658791, 10**8)


def shape_charge(i, j):
    if i == j == 4:
        return SHAPES[0]
    if i == 4 or j == 4:
        return SHAPES[1]
    if i == j:
        return SHAPES[2]
    if (i - j) % 4 == 2:
        return SHAPES[4]
    return SHAPES[3]


def verify_allocation(table):
    count_path = count_chord = count_vertex = 0
    for a, b in product(range(32), repeat=2):
        cost = table[canonical_masks(a, b)]
        t = (a & 15).bit_count() + 5 * (a >> 4)
        u = (b & 15).bit_count() + 5 * (b >> 4)
        left = [j for j in range(5) if (a >> j) & 1]
        right = [j for j in range(5) if (b >> j) & 1]
        for i, j in product(left, right):
            assert PATH[t] + PATH[u] + shape_charge(i, j) <= cost
            count_path += 1
        if len(left) >= 2 and len(right) >= 2:
            assert CHORD[t] + CHORD[u] <= cost + THETA
            count_chord += 1
    for mask in range(64):
        incident = [i for i in range(6) if (mask >> i) & 1]
        for path in combinations(incident, 2):
            charge = 0
            for i in incident:
                opposite = int((i ^ 1) in incident)
                t = len(incident) - 1 + 4 * opposite
                charge += (PATH if i in path else CHORD)[t]
            assert charge >= GAMMA
            count_vertex += 1
    assert (count_path, count_chord, count_vertex) == (6400, 676, 240)


def check_endpoint():
    growth = Fraction(1182583, 250000)
    assert (5 / growth)**4 < Fraction(5, 4)
    assert 0 < Fraction(THETA, SCALE) < Fraction(1, 5)
    g = Fraction(4 * GAMMA - THETA, 4 * SCALE)
    assert g > 0
    exp_lower = sum(g**j / factorial(j) for j in range(5))
    u = exp_lower / growth
    assert REFERENCE < u < 1
    assert sum(u**(2*j + 1) / (2*j + 1) for j in range(8)) > LOWER


if __name__ == '__main__':
    verify_allocation(integrals())
    check_endpoint()
    print('{"interval":["21658791/100000000","2293910295/10000000000"]}')
