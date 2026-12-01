"""Exact binary-register examples and syndrome checks. Python 3.8+, stdlib."""
from collections import Counter, defaultdict
from fractions import Fraction


def form(x, y, n):
    low = (1 << n) - 1
    return bin(((x & (y >> n)) ^ ((x >> n) & y)) & low).count("1") % 2


def partial_transpose(q, n):
    # The transpose of |Omega><Omega| is swap / d. On Bell state y
    # its sign is (-1) to the number of factors Y in the Pauli label y.
    d = 1 << n
    signs = [(-1) ** (bin((a >> n) & a & (d - 1)).count("1"))
             for a in range(d * d)]
    spectrum = [sum(weight * signs[x ^ j] for x, weight in q.items())
                for j in range(d * d)]
    assert min(spectrum) >= 0 and sum(spectrum) == d * sum(q.values())


def pauli(labels):
    n = len(labels)
    return sum(((j & 1) << i) + ((j >> 1) << (n + i))
               for i, j in enumerate(labels))


def noise(n, stage):
    cross = [(0, 0), (1, 1), (2, 2), (3, 0), (3, 1), (3, 2)]
    # The rank-six two-qubit cross of Mueller-Hermes, tensored with
    # complete dephasing on a third qubit, followed by Clifford relabeling.
    errors = [pauli((a, b)) for a, b in cross] if n == 2 else [
        pauli((a, b, c)) for a, b in cross for c in (0, 2)]
    rotations = ([9, 6, 3], [11, 13, 1]) if n == 2 else (
        [19, 45, 36], [58, 11, 51], [38, 31, 54])
    result = Counter()
    for v in errors:
        for axis in rotations[stage]:
            if form(v, axis, n):
                v ^= axis
        result[v ^ (stage + 1)] += 1
    partial_transpose(result, n)
    return result


def combine_pairs(weights):
    """Pair opposite half-circle points, using integer interval lengths."""
    total = sum(weights.values())
    assert total > 0 and 2 * max(weights.values()) <= total
    ends = []
    cuts = {0, total}
    running = 0
    for key, weight in sorted(weights.items()):
        assert weight > 0
        running += 2 * weight
        ends.append((running, key))
        cuts.add(running % total)
    cuts = sorted(cuts)
    a = b = 0
    result = []
    recovered = Counter()
    for left, right in zip(cuts, cuts[1:]):
        while ends[a][0] <= left:
            a += 1
        while ends[b][0] <= left + total:
            b += 1
        i, j = ends[a][1], ends[b][1]
        assert i != j
        length = right - left
        recovered[i] += length
        recovered[j] += length
        result.append((i, j, length))
    assert recovered == Counter({key: 2 * w for key, w in weights.items()})
    return result


def logical_blocks(weights, subspace, n):
    by_syndrome = defaultdict(Counter)
    for v, weight in weights.items():
        signature = tuple(form(v, l, n) for l in subspace)
        rep = min(v ^ l for l in subspace)
        by_syndrome[signature][rep] += weight
    return by_syndrome


def logical_frame(subspace, n):
    rest = [x for x in range(4 ** n) if all(form(x, l, n) == 0 for l in subspace)]
    pairs = []
    while len(rest) > len(subspace):
        x = next(i for i in rest if i not in subspace)
        z = next(i for i in rest if form(i, x, n))
        pairs.append((x, z))
        rest = [i for i in rest if not form(i, x, n) and not form(i, z, n)]
    return pairs


def all_subspaces(n):
    spaces = {(0,)}
    register = range(4 ** n)
    for t in range(n):
        yield t, spaces
        next_spaces = set()
        for space in spaces:
            for v in register:
                if v not in space and all(not form(v, l, n) for l in space):
                    next_spaces.add(tuple(sorted((*space, *(v ^ l for l in space)))))
        spaces = next_spaces
    yield n, spaces


def audit_syndromes(noises, n):
    totals = [0, 0]
    for t, spaces in all_subspaces(n):
        for space in spaces:
            frame = logical_frame(space, n)
            k = n - t
            assert len(frame) == k
            for weights in noises:
                blocks = logical_blocks(weights, space, n)
                totals[0] += len(blocks)
                totals[1] += 2 ** t - len(blocks)
                for w in blocks.values():
                    assert max(w.values()) * 2 ** k <= sum(w.values())
                    s = min(w)
                    logical = Counter()
                    for rep, mult in w.items():
                        u = s ^ rep
                        coord = sum((form(u, z, n) << j) + (form(u, x, n) << (k + j))
                                    for j, (x, z) in enumerate(frame))
                        assert coord not in logical
                        logical[coord] = mult
                    partial_transpose(logical, k)
    return tuple(totals)


def check_stages(noises, n):
    mixture = {(0,): Fraction(1)}
    direct = {0: Fraction(1)}
    counts = []
    for t, noise_weights in enumerate(noises, start=1):
        new = defaultdict(Fraction)
        total = sum(noise_weights.values())
        for affine, amplitude in mixture.items():
            anchor = affine[0]
            space = tuple(i ^ anchor for i in affine)
            for w in logical_blocks(noise_weights, space, n).values():
                for u, v, length in combine_pairs(w):
                    direction = u ^ v
                    assert direction not in space and all(not form(direction, l, n)
                                                          for l in space)
                    extended = tuple(sorted([anchor ^ u ^ l for l in space] +
                                            [anchor ^ v ^ l for l in space]))
                    assert len(set(extended)) == 2 ** t
                    new[extended] += amplitude * Fraction(length, total)
        mixture = new
        assert sum(mixture.values()) == 1
        unrolled = defaultdict(Fraction)
        for affine, coefficient in mixture.items():
            for point in affine:
                unrolled[point] += coefficient / len(affine)
        independently = defaultdict(Fraction)
        for x, amplitude in direct.items():
            for y, weight in noise_weights.items():
                independently[x ^ y] += amplitude * Fraction(weight, total)
        assert unrolled == independently
        direct = independently
        counts.append(len(mixture))
    return counts


if __name__ == "__main__":
    for n in (2, 3):
        noises = [noise(n, t) for t in range(n)]
        good, empty = audit_syndromes(noises, n)
        print(n, "qubits:", good, "nonempty logical branches;", empty,
              "zero-weight branches;", check_stages(noises, n), "cosets by stage")
