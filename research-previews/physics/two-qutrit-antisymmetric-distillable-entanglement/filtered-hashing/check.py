"""Check integer witnesses for two-copy qutrit coordinate filtering and hashing."""
from array import array
from itertools import permutations, product
from math import prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


FULL = (1 << 9) - 1
WORDS = tuple(product(range(3), repeat=2))
BITS = [tuple(j for j in range(9) if mask & (1 << j)) for mask in range(FULL + 1)]
# Eve holds the missing trit in each coordinate of the purification.
EDGE = [[-1] * 9 for _ in WORDS]
for x, (a, b) in enumerate(WORDS):
    for y, (c, d) in enumerate(WORDS):
        if a != c and b != d:
            EDGE[x][y] = WORDS.index((3 - a - c, 3 - b - d))


def make_symmetries():
    maps = []
    for p, q, transpose in product(permutations(range(3)), permutations(range(3)), (False, True)):
        perm = [WORDS.index((q[j], p[i]) if transpose else (p[i], q[j])) for i, j in WORDS]
        maps.append(tuple(sum(1 << perm[j] for j in bits) for bits in BITS))
    return maps


def entropy_product(counts):
    return prod(n ** n for n in counts if n)


def check_hashing(s, t, upper):
    ca, cb, ce = ([0] * 9 for _ in range(3))
    for x in BITS[s]:
        for y in BITS[t]:
            e = EDGE[x][y]
            if e >= 0:
                ca[x] += 1
                cb[y] += 1
                ce[e] += 1
    # Exponentiate mass times each directional coherent information (base 2).
    return entropy_product(ce) <= (1 << upper) * min(entropy_product(ca), entropy_product(cb))


def check_dual(s, t, upper, den, numerators, table):
    require(den > 0 and len(numerators) == len(BITS[s]) and min(numerators) >= 0,
            "invalid dual coefficients")
    require(sum(numerators) <= den * upper, "dual exceeds the node envelope")
    costs = {index: n for index, n in zip(BITS[s], numerators)}
    sub = (s - 1) & s
    while sub:
        child = table[sub * 512 + t]
        require(child >= 0, "missing strict subproblem")
        require(sum(costs[i] for i in BITS[sub]) >= den * child, "dual misses a child")
        sub = (sub - 1) & s


def main():
    table = array('h', [-1]) * (512 * 512)
    symmetries = make_symmetries()
    path = Path(__file__).with_name("cover-certificate.txt")
    reps = covered = 0
    for line in path.read_text(encoding="ascii").splitlines():
        s, t, upper, den_a, *rest = map(int, line.split())
        require(0 < s <= FULL and 0 < t <= FULL and 0 <= upper <= 100, "invalid node")
        require(table[s * 512 + t] == -1, "duplicate representative")
        require(len(rest) == len(BITS[s]) + len(BITS[t]) + 1, "invalid witness length")
        den_b = rest[len(BITS[s])]
        require(check_hashing(s, t, upper), "leaf entropy exceeds the node envelope")
        check_dual(s, t, upper, den_a, rest[:len(BITS[s])], table)
        check_dual(t, s, upper, den_b, rest[len(BITS[s]) + 1:], table)
        orbit = set()
        for transform in symmetries:
            x, y = transform[s], transform[t]
            orbit.update((x * 512 + y, y * 512 + x))
        for index in orbit:
            require(table[index] == -1, "overlapping orbits")
            table[index] = upper
        covered += len(orbit)
        reps += 1
    require(covered == FULL ** 2 and table[FULL * 512 + FULL] == 36, "incomplete target")
    print(f"{reps} orbit representatives, {covered} ordered nonempty rectangles")
    print("Root upper bound 36/36 = 1 ebit per two-copy block; 1/2 per original copy.")


if __name__ == "__main__":
    main()
