"""Exact finite-trail and cut-constant certificate. Pass the path to the compiled trails worker."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, lcm
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("run with assertions enabled")

D = lcm(5, 2883, 561)
REVISIT, STRAIGHT, TURN = D // 5, D // 2883 * 1000, D // 561 * 200
STEPS = (1, 1j, -1, -1j)  # Points have small integer real and imaginary coordinates.


def geometry(word):
    points = [0]
    bonds = set()
    for step in word:
        end = points[-1] + step
        bond = frozenset((points[-1], end))
        if bond in bonds:
            return None
        bonds.add(bond)
        points.append(end)
    return points, bonds


def extensions(word, points, bonds):
    endpoint = points[-1]
    for step in STEPS:
        if frozenset((endpoint, endpoint + step)) in bonds:
            continue
        weight = REVISIT if endpoint in points[:-1] else (
            STRAIGHT if step == word[-1] else TURN
        )
        yield step, weight


def actual_trails(limit):
    # Fix arrival along the positive real axis. Its bond is forbidden on the first
    # departure only. Thereafter the genuinely traversed bonds determine legality.
    total = [0] * (limit + 1)
    total[0] = 1

    def visit(word, points, bonds, weight):
        length = len(word)
        total[length] += weight
        if length == limit:
            return
        for step, factor in extensions(word, points, bonds):
            end = points[-1] + step
            bond = frozenset((points[-1], end))
            visit(word + (step,), points + [end], bonds | {bond}, weight * factor)

    for step, weight in ((1, STRAIGHT), (1j, TURN), (-1j, TURN)):
        visit((step,), [0, step], {frozenset((0, step))}, weight)
    return [F(value, D**n) for n, value in enumerate(total)]


def independent_six(rows, exponent):
    # Independently build all absolute four-letter words, including candidates with reversals;
    # use exact rational powers through their common denominator and no coordinate quotient.
    graph = {}
    prefix = {}
    for word in product(STEPS, repeat=6):
        data = geometry(word)
        if data is None:
            continue
        points, bonds = data
        graph[word] = [(word[1:] + (step,), factor)
                       for step, factor in extensions(word, points, bonds)]
        if word[0] == -1:
            continue
        weight = STRAIGHT if word[0] == 1 else TURN
        for i in range(1, 6):
            weight *= REVISIT if points[i] in points[:i] else (
                STRAIGHT if word[i] == word[i-1] else TURN
            )
        prefix[word] = weight
    assert len(graph) == 916 and sum(map(len, graph.values())) == 2628
    powers = {word: 1 for word in graph}
    for b in range(exponent + 1):
        exact = F(sum(mass * powers[word] for word, mass in prefix.items()), D**(6+b))
        assert 0 <= rows[6+b] - exact < F(1, 1000000)
        image = {word: sum(factor * powers[target] for target, factor in neighbors)
                 for word, neighbors in graph.items()}
        if b == exponent:
            assert all(2500 * image[word] <= 2499 * D * powers[word] for word in graph)
        powers = image


def read_certificate(worker, m, gamma, constant, shape, expected_b):
    lines = subprocess.check_output([str(worker), str(m)], text=True).splitlines()
    assert list(map(int, lines[0].split()[1:])) == [m, *shape] and lines[0].startswith("shape ")
    marker, b, slack = lines[-1].split()
    assert marker == "verified" and int(slack) >= 0 and int(b) == expected_b
    rows = []
    for line in lines[1:-1]:
        tag, n, numerator, denominator = line.split()
        assert tag == "bound" and int(n) == len(rows)
        rows.append(F(int(numerator), int(denominator)))
    assert len(rows) == m + expected_b + 1
    assert all(0 < value <= constant*gamma**n for n, value in enumerate(rows))
    n = max(range(len(rows)), key=lambda k: rows[k]/gamma**k)
    print(f"memory {m}: {shape[0]} rotation classes, {shape[1]} transitions, b={b}, "
          f"maximum scaled prefix at n={n}, strict upper numerator "
          f"{(rows[n]/gamma**n*10**12).__floor__()+1}/10^12")
    return rows


def geometric_tail(ratio, j):
    return ratio**(j+1)*((j+1)/(1-ratio) + ratio/(1-ratio)**2)


def response_constants():
    c, gamma, j = F(1707, 1000), F(9703, 10000), 393
    published = ((582353, 111332+118181+111332, F(1)),
                 (823644, 78222+114607+107712, F(5, 4)))
    for theta, prefactor in ((F(3999, 4000), 4200), (F(2499, 2500), 20000)):
        bounds = []
        excess = 2*c*(geometric_tail(gamma/theta, j)/theta -
                      geometric_tail(gamma, j)/theta**(j+1))
        assert excess > 0
        for small, large, type_weight in published:
            bounds.append((F(small, 10**6)/theta**21 +
                           F(large, 10**6)/theta**(j+1))/type_weight + excess)
        assert max(bounds) < 1
        assert F(5, 4)*max(2, 2*c/((1-gamma)*(1-max(bounds)))) < prefactor
        print(f"response theta={theta}: K bounds < "
              f"{[1+(v*10**9).__floor__() for v in bounds]}/10^9, A={prefactor}")
    # Concavity of t^(1/10) at t=1 and 10000 <= 3^10 give the interpolated pair.
    assert 10000 <= 3**10
    assert 1 - (1-F(2499, 2500))/10 == F(24999, 25000)
    assert 10 + 480*6*(7+25000) + 10*6 < 73_000_000
    assert 2*3072**768 < 2**8899 and 2*73_000_000+9000 < 147_000_000
    # M=ceil(exp(T)); each logarithmic comparison here leaves a generous margin.
    T = 2_000_000_000
    assert T > 8*24 and 256*25000 < 2**24
    assert T//8-147_000_000 == 103_000_000
    assert 2**40 > 8*(T+1) and 103_000_000 > 40
    assert 5_000_000_000-2*T > 20 and 2**20 > 74
    for j in range(9):
        for i in range(5):
            if 0 <= j-i <= 4:
                assert (70*comb(4, i)*comb(4, j-i)) % comb(8, j) == 0



def exact_short_control(points, center):
    # Independent reconstruction of (7.3),(7.4) from the completed vertex list.
    first = []
    for j, (site, successor) in enumerate(zip(points, points[1:])):
        if site in points[:j]:
            continue
        arrival = center if j == 0 else points[j-1]
        neighbors = [site+s for s in STEPS if site+s != arrival]
        kappa = F(0)
        for x, y in combinations(neighbors, 2):
            if center in (x, y) or any(points[:j].count(z) >= 2 for z in (x, y)):
                continue
            coefficient = F(9, 25) if successor in (x, y) else F(1, 6)
            kappa += coefficient * (1 if x+y == 2*site else F(5, 4))
        rho = F(1000, 961) if successor+arrival == 2*site else F(200, 187)
        first.append((rho, kappa))
    def unnormalized(order):
        partial = F(1)
        total = F(0)
        for rho, kappa in order:
            partial *= rho
            total += kappa*partial
        return total
    ordered = sorted(first, key=lambda pair: (pair[1] == 0,
                     (1-1/pair[0])/pair[1] if pair[1] else F(0)))
    value = unnormalized(ordered)
    if len(points) <= 7:
        assert value == min(unnormalized(s) for s in permutations(first))
    return value / (3**len(first)*5**(len(points)-1-len(first)))


def check_short_returns(worker):
    lines = subprocess.check_output([str(worker)], text=True).splitlines()
    totals, rows = {}, {}
    for line in lines:
        t, tag, *items = line.split()
        t = int(t)
        numbers = list(map(int, items))
        if tag == "total":
            assert t not in totals and len(numbers) == 4
            totals[t] = numbers
        else:
            assert tag == "length" and len(numbers) == 4 and (t, numbers[0]) not in rows
            rows[t, numbers[0]] = numbers[1:]
    for t, (expected_count, published) in enumerate(((4664344, 582353), (4051134, 823644))):
        count, low, high, scale = totals[t]
        assert count == expected_count and scale == 10**20
        assert 0 <= high-low <= 2*count and (published-1)*scale < 10**6*low <= 10**6*high <= published*scale
        expected_lengths = set(range(2 if t else 4, 21, 2))
        assert {n for typ, n in rows if typ == t} == expected_lengths
        assert [sum(rows[t,n][i] for n in expected_lengths) for i in range(3)] == [count, low, high]
        # Enumerate coordinate trajectories independently up to length eight. The DFS here
        # deliberately performs no Manhattan pruning and constructs bond sets from scratch.
        target = (1j if t else 1)
        exact = {n: [0, F(0)] for n in range(1, 9)}
        def visit(points):
            n = len(points)-1
            if points[-1] == target:
                exact[n][0] += 1
                exact[n][1] += exact_short_control(points, 0)
                return
            if n == 8:
                return
            old_bonds = {frozenset(pair) for pair in zip(points, points[1:])}
            for step in STEPS:
                end = points[-1]+step
                if end != 0 and frozenset((points[-1], end)) not in old_bonds:
                    visit(points+[end])
        visit([-1])
        for n, (number, term) in exact.items():
            num, lower, upper = rows.get((t,n), (0, 0, 0))
            assert number == num and lower <= scale*term <= upper
        print(f"short returns type {t}: {count:,} trails, mass in [{low},{high}]/10^20")


def main():
    if len(sys.argv) != 3:
        raise SystemExit("usage: python3 -I -S -B check.py ./trails ./returns")
    worker = Path(sys.argv[1]).resolve(strict=True)
    six = read_certificate(worker, 6, F(2499, 2500), 10, (229, 657), 11)
    fourteen = read_certificate(worker, 14, F(9703, 10000), F(1707, 1000),
                                (928811, 2589909), 25)
    for n, exact in enumerate(actual_trails(9)):
        assert 0 <= fourteen[n] - exact < F(1, 10**10)
        if n <= 6:
            assert 0 <= six[n] - exact < F(1, 10**10)
    independent_six(six, 11)
    check_short_returns(Path(sys.argv[2]).resolve(strict=True))
    response_constants()
    print("PASS: exact absolute six-step control, short trails, response and endpoint arithmetic")


if __name__ == "__main__":
    main()
