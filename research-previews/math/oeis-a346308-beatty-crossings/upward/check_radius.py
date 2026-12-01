"""Check all phase triples directly using sorted ranks, with exact integer arithmetic."""
from collections import Counter
from math import isqrt
import json

def floor_quotient(n, p):
    q = isqrt(n*n//p)
    return q if n >= 0 else -q - 1

def phase_words(p, radius):
    # At phase {-e/sqrt(p)}, the additive integer cancels in each difference.
    offsets = range(-radius, radius+1)
    words = []
    for e in range(-radius, radius+2):
        floors = [floor_quotient(j-e, p) for j in range(-radius, radius+2)]
        positions = frozenset(j for j, a, b in zip(offsets, floors, floors[1:]) if b > a)
        words.append(positions)
    assert len(words) == len(set(words)) == 2*radius+2
    return words

def split_ranks(word, pivot):
    return (sorted((x for x in word if x >= pivot)),
            sorted((x for x in word if x < pivot), reverse=True))

def audit(radius):
    events = set(range(5))
    two, three = ([w for w in phase_words(p, radius) if {0, 4} <= w] for p in (2, 3))
    common = Counter(a & b for a in two for b in three if a & b & events == {0, 4})
    comparison = [split_ranks(w, 1) for w in phase_words(6, radius) if w & events == {1, 3}]
    histogram = Counter()
    for word, multiplicity in common.items():
        common_ranks = split_ranks(word, 0)
        for comparison_ranks in comparison:
            smallest = min((abs(x) for xs, ys in zip(common_ranks, comparison_ranks)
                            for x, y in zip(xs, ys) if x == y), default=radius+1)
            histogram[smallest] += multiplicity
    return dict(radius=radius, compatible=sum(histogram.values()),
                missing=histogram[radius+1], farthest=max((k for k in histogram if k<=radius),default=None),
                at_farthest=histogram[max(k for k in histogram if k<=radius)])

def initial_crossings():
    # Directly construct A and B at positive indices, independently of the phase words.
    a = [0]
    x = y = 1
    while len(a) <= 240:
        u, v = isqrt(2*x*x), isqrt(3*y*y)
        if u == v:
            a.append(u)
        if u <= v:
            x += 1
        if v <= u:
            y += 1
    b = [isqrt(6*n*n) for n in range(len(a))]
    witnesses = []
    for n in range(1, 114):
        k = a[n] - b[n] + 1
        if a[n+1] - b[n+1] != k+1:
            continue
        distance, index = min((abs(a[t] - a[n]), t) for t in range(1, len(a))
                              if a[t] - b[t] == k)
        assert distance <= 112
        witnesses.append((n, index, distance))
    assert len(witnesses) == 17 and max(d for _, _, d in witnesses) == 45
    return witnesses


if __name__ == '__main__':
    reports = [audit(r) for r in (111, 112)]
    assert reports[0]['missing'] == 75 and reports[1]['missing'] == 0
    assert reports[1]['farthest'] == 112
    print(json.dumps(dict(phase_cases=reports, initial=initial_crossings()), indent=2))
