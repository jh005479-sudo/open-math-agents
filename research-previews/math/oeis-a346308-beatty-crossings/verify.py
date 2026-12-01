"""Exhaustive exact check of the local crossing in three Beatty words."""
from itertools import product
from math import isqrt

def floor_multiple(d, n):
    """The floor of n/sqrt(d), for d in {2,3,6} and n integral."""
    k = isqrt(n*n//d)
    return k if n >= 0 else -k-1

def mechanical_words(d, radius):
    """Every possible factor, obtained at each left endpoint on the phase circle."""
    offsets = range(-radius, radius+1)
    for e in range(-radius, radius+2):
        # Phase {-e/sqrt(d)}. Its integer part cancels from the floor difference.
        yield tuple(floor_multiple(d, t+1-e)-floor_multiple(d, t-e) for t in offsets)

def tagged_hits(word, radius):
    """Pairs of a physical position and its event rank relative to the rank at zero."""
    rank = -sum(word[:radius+1])
    hits = set()
    for i, bit in enumerate(word):
        rank += bit
        if bit:
            hits.add((i-radius, rank))
    return hits

def audit(radius):
    left, right = [
        [(e,w) for e,w in zip(range(-radius,radius+2), mechanical_words(d,radius))
         if w[radius:radius+2] == (1,1)] for d in (2,3)
    ]
    reference = [
        (e,tagged_hits(w,radius)) for e,w in zip(range(-radius,radius+2),mechanical_words(6,radius))
        if w[radius-1:radius+3] == (1,0,0,1)
    ]
    uncovered = []
    for (e,x),(f,y) in product(left,right):
        common = tagged_hits(tuple(a*b for a,b in zip(x,y)),radius)
        for g,z in reference:
            if common.isdisjoint(z):
                uncovered.append((e,f,g))
    return len(left)*len(right)*len(reference), uncovered

if __name__ == '__main__':
    for radius in (116,117):
        total, misses = audit(radius)
        print(f'Radius {radius}: {total} phase triples, {len(misses)} without any equal-rank match.')
        if misses:
            print('First uncovered triple of endpoint indices:', misses[0])
        assert (len(misses)>0) == (radius==116)
