"""Exact checks of the two-energy trace formula and quantitative bounds."""
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial
from random import Random


def zero(d):
    return [[0] * d for _ in range(d)]


def diagonal(values):
    return [[v * int(i == j) for j in range(len(values))] for i, v in enumerate(values)]


def multiply(a, b):
    columns = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def add(a, b):
    return [[i+j for i, j in zip(x, y)] for x, y in zip(a, b)]


def power(a, n):
    result = diagonal([1] * len(a))
    while n:
        if n % 2:
            result = multiply(result, a)
        n //= 2
        if n:
            a = multiply(a, a)
    return result


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def word_table(a, b, n, m):
    """Sums of formal words by the first letter."""
    d = len(a)
    table = {(0, 0): diagonal([1] * d)}
    for i in range(n+1):
        for j in range(m+1):
            if i+j:
                left = multiply(a, table[i-1, j]) if i else zero(d)
                right = multiply(b, table[i, j-1]) if j else zero(d)
                table[i, j] = add(left, right)
    return table


def realified_gram(d, shift):
    """R is the Gaussian-integer signal matrix represented as a real block matrix."""
    rng = Random(29+d)
    re = [[rng.randrange(-2, 3) for _ in range(d)] for _ in range(d)]
    im = [[rng.randrange(-2, 3) for _ in range(d)] for _ in range(d)]
    r = [u+[-v for v in w] for u, w in zip(re, im)]
    r += [w+u for u, w in zip(re, im)]
    return add(multiply(list(zip(*r)), r), diagonal([shift] * (2*d)))


def composition_count(n, slots):
    if slots == 0:
        return int(n == 0)
    return comb(n+slots-1, slots-1)


def check_case(d, rank, n, m):
    # The real trace is twice the complex trace throughout the checks.
    shift = 2
    bmat = realified_gram(d, shift)
    p = [int(i % d < rank) for i in range(2*d)]
    a, b = 3**m, 2**m
    aval = [a if bit else b for bit in p]
    amat = diagonal(aval)
    mean = Fraction(trace(word_table(amat, bmat, n, m)[n, m]), comb(n+m, n))
    centered_a = diagonal([3**n if v else 2**n for v in p])
    equal = trace(power(multiply(centered_a, bmat), m))
    cluster = trace(multiply(power(amat, n), power(bmat, m)))
    p_b = multiply(diagonal(p), bmat)
    q_b = multiply(diagonal([1-v for v in p]), bmat)
    table = word_table(p_b, q_b, m, m)
    wk = [trace(table[k, m-k]) for k in range(m+1)]
    assert min(wk) >= 0 and sum(wk) == trace(power(bmat, m))
    count = composition_count(n, m)
    grouped = 0
    for k, weight in enumerate(wk):
        ways = [composition_count(s, k)*composition_count(n-s, m-k) for s in range(n+1)]
        assert sum(ways) == count
        ec = Fraction(n*k, m)
        variance = sum(w*(s-ec)**2 for s, w in enumerate(ways)) / count
        assert variance == Fraction(n*(n+m)*k*(m-k), m*m*(m+1))
        cap = Fraction(sum(w*s*(n-s) for s, w in enumerate(ways)), count)
        assert cap == Fraction(n*(n-1)*k*(m-k), m*(m+1))
        grouped += weight*sum(w*a**s*b**(n-s) for s, w in enumerate(ways))
    assert grouped == count*mean

    moments = sum(k*(m-k)*w for k, w in enumerate(wk))
    numerator = 0
    for r in range(1, m):
        br, bs = power(bmat, r), power(bmat, m-r)
        numerator += sum(br[i][j]*bs[j][i] for i in range(2*d) if p[i]
                         for j in range(2*d) if not p[j])
    assert moments == m*numerator

    norm_sq = sum((aval[i]-aval[j])**2*bmat[i][j]**2
                  for i in range(2*d) for j in range(2*d))
    assert norm_sq > 0
    # log(a/b)/(a-b) >= 2/(a+b). All comparisons below are rational.
    scale = Fraction(4*b**n*shift**(m-2)*norm_sq, (a+b)**2)
    assert mean-equal >= Fraction(n*(n+m)*(m-1), 24)*scale
    assert cluster-mean >= Fraction(n*(n-1)*m*(m-1), 24)*scale
    if m == 4:
        gaps = (0, 1, 2, 4)
        factors = {s: multiply(power(amat, s), bmat) for s in gaps}
        direct = 0
        for perm in permutations(gaps):
            result = diagonal([1]*(2*d))
            for s in perm:
                result = multiply(result, factors[s])
            direct += trace(result)
        grouped_gaps = sum(Fraction(wk[k], comb(m,k)) *
                           sum(a**sum(gaps[i] for i in ss)*b**(sum(gaps)-sum(gaps[i] for i in ss))
                               for ss in combinations(range(m), k))
                           for k in range(m+1))
        assert Fraction(direct, factorial(m)) == grouped_gaps


def main():
    tests = [(d, rank, n, m) for d, rank in [(3, 1), (4, 2), (5, 3)]
             for n, m in [(1, 2), (2, 2), (3, 4), (5, 3), (7, 6)]]
    for case in tests:
        check_case(*case)
    # In a three-sector frame the mixed coefficient can already be negative.
    witness = [[4, 1, 1], [1, 5, -1], [1, -1, 6]]
    coefficient = 0
    for order in permutations(range(3)):
        a, b, c = order
        coefficient += witness[a][b] * witness[b][c] * witness[c][a]
    assert coefficient == -6
    print(f'{len(tests)} exact noncommuting complex cases passed.')
    print('Checked word means, symmetrized gaps, both commutator estimates and composition moments.')


if __name__ == '__main__':
    main()
