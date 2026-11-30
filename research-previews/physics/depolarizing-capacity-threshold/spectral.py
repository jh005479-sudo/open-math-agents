"""Certified entropies of real positive subnormalized matrices in binary fixed point."""
from math import isqrt

BITS = 160
S = 1 << BITS
SMALL = S // 10**25
TOL = S // 10**24


def ceil_div(a, b):
    return -((-a)//b)


def nearest(a, b):
    return (2*a+b)//(2*b)


def tridiagonal(A, initial_error):
    """Householder transformations with exact rational reflectors and rounded matrix updates."""
    n = len(A)
    error = initial_error
    diagonal = []
    off = []
    for k in range(n-1):
        diagonal.append(A[k][k])
        x = [A[j][k] for j in range(k+1, n)]
        if not any(x[1:]):
            off.append(x[0])
            continue
        v = x.copy()
        r = isqrt(sum(y*y for y in x))
        v[0] += r if x[0] >= 0 else -r
        denom = sum(y*y for y in v)
        inner = sum(a*b for a,b in zip(x,v))
        new_col = [nearest(y*denom-2*u*inner, denom) for y,u in zip(x,v)]
        off.append(new_col[0])
        # Row-sum allowance for rounding the column and removing its tail.
        error += sum(abs(w) for w in new_col[1:]) + len(v)
        first = k+1
        z = [sum(A[j][first+h]*y for h,y in enumerate(v)) for j in range(first, n)]
        mixed = sum(a*b for a,b in zip(z,v))
        shift = max(abs(y) for y in v).bit_length()
        scale = 1 << shift
        # Rational update is A - v u^T - u v^T. Store u times scale.
        z = [nearest(2*scale*(denom*w-mixed*y), denom*denom) for w,y in zip(z,v)]
        half = scale//2
        for a in range(len(v)):
            row = A[first+a]
            va, za = v[a], z[a]
            for b in range(a+1):
                corrected = row[first+b]-((va*z[b]+za*v[b]+half) >> shift)
                row[first+b] = corrected
                A[first+b][first+a] = corrected
        error += 2*len(v)
    diagonal.append(A[-1][-1])
    return diagonal, off, error


def exact_count(d, off2, point):
    """Counts strictly smaller eigenvalues from signs of exact principal minors.
    A zero minor is handled blockwise by a limiting evaluation at point from below."""
    # Isolate zero off-diagonals, then consecutive minors cannot both vanish.
    total = 0
    start = 0
    for end in range(1, len(d)+1):
        if end < len(d) and off2[end-1]:
            continue
        prevprev, prev = 1, d[start]-point
        signs = [1]
        if prev:
            signs.append(1 if prev > 0 else -1)
        for k in range(start+1, end):
            prevprev, prev = prev, (d[k]-point)*prev-off2[k-1]*prevprev
            if prev:
                signs.append(1 if prev > 0 else -1)
        total += sum(a != b for a,b in zip(signs, signs[1:]))
        start = end
    return total


def sturm(d, off2, point):
    lo = hi = d[0]-point
    count = 0
    for i, b in enumerate(off2):
        if lo <= 0 <= hi:
            return exact_count(d, off2, point)
        count += hi < 0
        lo, hi = d[i+1]-point-ceil_div(b,lo), d[i+1]-point-b//hi
    if lo <= 0 <= hi:
        return exact_count(d, off2, point)
    return count + (hi < 0)


def ln_scaled(z, denominator):
    """Enclose S*ln(z/denominator) on [1,2] using 64 atanh terms."""
    assert denominator <= z <= 2*denominator
    lo = S*(z-denominator)//(z+denominator)
    hi = ceil_div(S*(z-denominator),z+denominator)
    tl, th = lo, hi
    lsum = hsum = 0
    for k in range(64):
        lsum += tl//(2*k+1)
        hsum += ceil_div(th,2*k+1)
        tl = tl*lo*lo//(S*S)
        th = ceil_div(th*hi*hi,S*S)
    # True tail <= (9/4)*(1/3)^129, less than one scaled unit.
    assert 9*S < 4*3**129
    return 2*lsum, 2*hsum+1


LN2 = ln_scaled(2,1)


def xlog(x):
    """Enclose S*(-x/S log2(x/S))."""
    if x == 0:
        return 0, 0
    assert 0 < x <= S
    j = BITS-(x.bit_length()-1)
    lo, hi = ln_scaled(x << j,S)
    return j*x-ceil_div(x*hi,LN2[0]), j*x-(x*lo//LN2[1])


def matrix_entropy(A, entry_error):
    n = len(A)
    d, off, error = tridiagonal(A,n*entry_error)
    assert error < SMALL//8
    b2 = [b*b for b in off]
    # All exact eigenvalues lie in [0,1], and these matrices are subnormalized.
    first = sturm(d,b2,SMALL)
    jobs = [(SMALL,S+2*error+1,first,n)]
    lower = 0
    upper = first*xlog(SMALL+error)[1]
    while jobs:
        left,right,below,above = jobs.pop()
        if below == above:
            continue
        if right-left <= TOL:
            l = max(0,left-error)
            h = min(S,right+error)
            assert l <= h
            if l < SMALL//2:
                assert h < S//4
                flo,fhi = 0,xlog(h)[1]
            else:
                fl,fu = xlog(l)
                # |(-x log2 x)'| < 100 for x >= SMALL/(2S).
                flo,fhi = max(0,fl-100*(h-l)),fu+100*(h-l)
            lower += (above-below)*flo
            upper += (above-below)*fhi
        else:
            mid = (left+right)//2
            count = sturm(d,b2,mid)
            assert below <= count <= above
            jobs.extend([(left,mid,below,count),(mid,right,count,above)])
    return lower, upper
