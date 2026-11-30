"""Check the simultaneous quartic overlap bounds using integer arithmetic."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial, prod
from pathlib import Path
import json


SPACE = frozenset(range(7))
TRIPLES = tuple(combinations(sorted(SPACE), 3))
COMPLEMENTS = tuple(tuple(sorted(SPACE.difference(t))) for t in TRIPLES)
FANO = tuple(i for i, (a, b, c) in enumerate(TRIPLES) if a ^ b ^ c == 7)
CUTS = tuple(combinations_with_replacement(range(1, 8), 4))


def constraints():
    """Rows in the order used in dual.json. Store every term as a zero or one."""
    pairs = [[int(set(pair).issubset(t)) for t in TRIPLES]
             for pair in combinations(sorted(SPACE), 2)]
    rows = list(pairs)
    rhs = [1] * len(pairs)
    for r in sorted(SPACE):
        others = sorted(SPACE.difference({r}))
        for triangle in combinations(others, 3):
            allowed = {r, *triangle}
            rows.append([int(r in t and allowed.issuperset(t)) for t in TRIPLES])
            rhs.append(1)
        for excluded in others:
            rows.append([int(r in t and excluded not in t) for t in TRIPLES])
            rhs.append(2)
    for quartet in combinations(sorted(SPACE), 4):
        rows.append([int(set(quartet).issuperset(t)) for t in TRIPLES])
        rhs.append(1)
    return pairs, rows, rhs


def weights(cuts):
    return [sum(all(i < cut for i, cut in zip(order, cuts))
                for order in permutations(quartet)) for quartet in COMPLEMENTS]


def verify(w, target_twice, rows, rhs, certificate, nonnegative):
    den, dual = certificate
    assert type(den) is int and den > 0
    indices = set()
    domination = [0] * len(TRIPLES)
    bound = 0
    for i, multiplier in dual:
        assert type(i) is int and 0 <= i < len(rows) and i not in indices
        assert type(multiplier) is int and multiplier != 0
        if nonnegative:
            assert multiplier > 0
        indices.add(i)
        bound += multiplier * rhs[i]
        for j, a in enumerate(rows[i]):
            domination[j] += multiplier * a
    assert all(v >= den * coefficient for v, coefficient in zip(domination, w))
    assert 2 * bound == den * target_twice


def main():
    data = json.loads(Path(__file__).with_name('dual.json').read_text())
    pairs, rows, rhs = constraints()
    all_keys = {''.join(map(str, cuts)) for cuts in CUTS}
    assert set(data) == all_keys and len(CUTS) == 210 and len(FANO) == 7
    assert all(sum(row[i] for i in FANO) == 1 for row in pairs)
    assert all(sum(row[i] for i in FANO) <= bound for row, bound in zip(rows, rhs))
    excess_twice = {'1277': 2, '1367': 1, '1377': 2, '2277': 4, '2377': 2}
    extensions = [[int(set(pair).isdisjoint(t)) for t in TRIPLES]
                  for pair in combinations(sorted(SPACE), 2)]
    assert all(sum(row[i] for i in FANO) == 2 for row in extensions)
    for cuts in CUTS:
        key = ''.join(map(str, cuts))
        w = weights(cuts)
        target = sum(w[i] for i in FANO)
        eight, general, extra = data[key]
        verify(w, 2 * target, pairs, [1] * len(pairs), eight, False)
        verify(w, 2 * target + excess_twice.get(key, 0), rows, rhs, general, True)
        if key in excess_twice:
            used_pairs = [i - len(rows) for i, _ in extra[1] if i >= len(rows)]
            # The first two pairs in lexicographic order are {0,1} and {0,2}.
            assert used_pairs and set(used_pairs) <= {0, 1}
            verify(w, 2 * target, rows + extensions, rhs + [2] * len(extensions), extra, True)
        else:
            assert extra is None
    # Repeated cut positions multiply the coefficient by a factorial.
    for key, excess in excess_twice.items():
        assert excess == prod(factorial(m) for m in Counter(key).values())
    assert all('1' in key or '2' in key for key in excess_twice)
    assert all('2' in key or '3' in key for key in excess_twice)
    print('d=8: 210/210 sharp coefficient certificates verified.')
    print('All d=2^n >=8: 205/210 sharp coefficient certificates verified.')
    print('All five residuals close under the proposed two-mode trace inequality.')
    print('General spacing monomials with excess coefficient 1/2:', ', '.join(excess_twice))


if __name__ == '__main__':
    main()
