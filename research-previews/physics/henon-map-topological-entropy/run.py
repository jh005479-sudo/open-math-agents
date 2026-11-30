"""Exact recurrence graph and three-Jacobian entropy bound for the classical Henon map."""
from array import array
from bisect import bisect_left
from fractions import Fraction
from itertools import product
import json


Q = 512
HALF = 3*Q//2
WIDTH = 2*HALF
LOG_SCALE = 1024
MATRIX_DENOMINATOR = 10*Q
TRACE_DENOMINATOR = 30*MATRIX_DENOMINATOR**6


def grid_graph():
    """Enclose (x,y) -> (1+.3y-1.4x^2,x) on grid squares of side 1/Q."""
    starts, ends = array('h'), array('h')
    for i in range(-HALF, HALF):
        for j in range(-HALF, HALF):
            a, b = i*i, (i+1)**2
            lo = 10*Q*Q + 3*j*Q - 14*max(a,b)
            hi = 10*Q*Q + 3*(j+1)*Q - 14*min(a,b)
            # Include boxes meeting the image only along a boundary or at a corner.
            starts.append(max(-((-lo)//(10*Q))-1,-HALF)+HALF)
            ends.append(min(hi//(10*Q)+1,HALF)+HALF)
    area = WIDTH**2
    active = range(area)
    live = bytearray([1])*area
    while True:
        incoming, outgoing = bytearray(area), bytearray(area)
        for v in active:
            i = v//WIDTH
            for k in range(starts[v],ends[v]):
                w = k*WIDTH+i
                if live[w]:
                    incoming[w] = outgoing[v] = 1
        updated = array('I',(v for v in active if incoming[v] and outgoing[v]))
        if len(updated) == len(active):
            break
        live = bytearray(area)
        for v in updated:
            live[v] = 1
        active = updated
    del incoming, outgoing, live
    index = {v:t for t,v in enumerate(active)}
    forward = [[index[k*WIDTH+v//WIDTH] for k in range(starts[v],ends[v]) if k*WIDTH+v//WIDTH in index]
               for v in active]
    del starts, ends, index
    coords = [(v//WIDTH-HALF,v%WIDTH-HALF) for v in active]
    return coords,forward


def recurrent_components(forward):
    """Iterative two-pass strongly connected component computation."""
    reverse = [[] for _ in forward]
    for v, neighbors in enumerate(forward):
        for w in neighbors:
            reverse[w].append(v)
    seen, post = set(), []
    for root in range(len(forward)):
        if root in seen:
            continue
        seen.add(root)
        stack = [(root,0)]
        while stack:
            v,k = stack[-1]
            if k == len(forward[v]):
                post.append(v)
                stack.pop()
                continue
            w = forward[v][k]
            stack[-1] = (v,k+1)
            if w not in seen:
                seen.add(w)
                stack.append((w,0))
    seen.clear()
    components = []
    for root in reversed(post):
        if root in seen:
            continue
        seen.add(root)
        component, stack = [], [root]
        while stack:
            v = stack.pop()
            component.append(v)
            for w in reverse[v]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        if len(component)>1 or root in forward[root]:
            components.append(component)
    return components


def logarithm_thresholds():
    """T[k] <= TRACE_DENOMINATOR * exp(6*k/LOG_SCALE) using exact rationals."""
    start, end = -750,1650
    thresholds = []
    for k in range(start,end+1):
        x = Fraction(6*k, LOG_SCALE)
        term = total = Fraction(1)
        for j in range(1,32):
            term = term*x/j
            total += term
        scaled = total*TRACE_DENOMINATOR
        thresholds.append(scaled.numerator//scaled.denominator)
    assert all(a<b for a,b in zip(thresholds,thresholds[1:]))
    return start,thresholds


def trace_bound(earliest, middle, latest):
    """Maximum of the squared adapted Frobenius norm at eight interval corners."""
    best = 0
    for da,db,dc in product((0,1),repeat=3):
        a,b,c,d = 1,0,0,1
        for index in (earliest+da,middle+db,latest+dc):
            t = -28*index
            a,b,c,d = t*a+3*Q*c,t*b+3*Q*d,MATRIX_DENOMINATOR*a,MATRIX_DENOMINATOR*b
        best = max(best,30*(a*a+d*d)+100*b*b+9*c*c)
    return best


def main():
    coords,forward = grid_graph()
    components = sorted(recurrent_components(forward),key=len,reverse=True)
    assert list(map(len,components)) == [22999,1,1]
    for tiny in components[1:]:
        # For all bounded full orbits in this square, x stays below -1.
        assert all(coords[v][0]+1<=-Q for v in tiny)
    main = sorted(components[0])
    compressed = {v:t for t,v in enumerate(main)}
    start,thresholds = logarithm_thresholds()
    edges = []
    for v in main:
        i,j = coords[v]
        row = []
        for u in forward[v]:
            if u not in compressed:
                continue
            k,prev = coords[u]
            assert prev == i
            location = bisect_left(thresholds,trace_bound(j,i,k))
            assert location < len(thresholds)
            row.append((compressed[u],start+location))
        assert row
        edges.append(row)
    # A potential gives an upper bound on every orbit's long-term average.
    # Each step has triple growth weight at most k/1024.
    numerator,denominator = 657,1000
    phi = [0]*len(edges)
    for steps in range(1,100):
        candidate = [max(0,max(denominator*k-numerator*LOG_SCALE+phi[w] for w,k in row)) for row in edges]
        if candidate == phi:
            break
        phi = candidate
    else:
        raise ValueError('potential did not stabilize')
    assert all(denominator*k+phi[w]-phi[v] <= numerator*LOG_SCALE
               for v,row in enumerate(edges) for w,k in row)
    print('recurrent boxes by component',list(map(len,components)),'main edges',sum(map(len,edges)),
          'potential iterations',steps,'maximum',max(phi))
    print(json.dumps({'interval':['0.46469',str(Fraction(numerator,denominator))]}))


if __name__=='__main__':
    main()
