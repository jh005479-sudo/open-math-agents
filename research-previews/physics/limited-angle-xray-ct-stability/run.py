"""Exact spectral and dual certificate for the 120-degree Radon minimax error."""
import json
from fractions import Fraction as F
from math import isqrt, lcm

NOISE_SQUARED = F(1, 10**6)


def point(x):
    return (F(x), F(x))


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def minus(x, y):
    return x[0]-y[1], x[1]-y[0]


def times(x, y):
    vals = [a*b for a in x for b in y]
    return min(vals), max(vals)


def divided(x, y):
    assert y[0] > 0
    return times(x, (1/y[1], 1/y[0]))


def arctan_reciprocal(k):
    terms = 85
    partial = sum(F((-1)**i, (2*i+1)*k**(2*i+1)) for i in range(terms))
    next_sum = partial + F((-1)**terms, (2*terms+1)*k**(2*terms+1))
    return min(partial, next_sum), max(partial, next_sum)


def constants():
    pi = minus(times(point(16), arctan_reciprocal(5)),
               times(point(4), arctan_reciprocal(239)))
    scale = 1 << 175
    root = isqrt(3 * scale**2)
    return pi, (F(root,scale), F(root+1,scale))


def integer_matrix(d):
    scale = lcm(*range(1, max(2,d)))
    matrix = []
    for i in range(d):
        row = []
        for j in range(d):
            gap = abs(i-j)
            sign = (0, 1, -1)[gap % 3]
            row.append(sign * (scale // gap) if gap else 0)
        matrix.append(row)
    return matrix, scale


def above_shift(matrix, scale, shift):
    # Strict positive definiteness of the rational matrix minus shift times I.
    d = len(matrix)
    m = [[shift.denominator*a - (scale*shift.numerator if i==j else 0)
          for j,a in enumerate(row)] for i,row in enumerate(matrix)]
    previous = 1
    for k in range(d):
        pivot = m[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1,d):
            for j in range(i,d):
                num = pivot*m[i][j] - m[k][i]*m[k][j]
                updated, remainder = divmod(num, previous)
                assert remainder == 0
                m[i][j] = m[j][i] = updated
        previous = pivot
    return True


def least_eigenvalue(d):
    matrix, scale = integer_matrix(d)
    lo, hi = F(-d), F(d)
    assert above_shift(matrix,scale,lo) and not above_shift(matrix,scale,hi)
    for _ in range(150):
        mid = (lo+hi)/2
        if above_shift(matrix,scale,mid):
            lo = mid
        else:
            hi = mid
    return lo, hi


def certificate():
    pi, root_three = constants()
    rates = {}
    for d in range(1,12):
        gram = plus(times(point(F(4,3)),pi), times(root_three,least_eigenvalue(d)))
        rates[d] = divided(gram,point(d**3))
        assert rates[d][0] > 0
    r10, r11 = point(F(1,100)), point(F(1,121))
    b10, b11 = rates[10], rates[11]
    assert b11[1] < NOISE_SQUARED < b10[0]
    beta = divided(minus(r10,r11),minus(b10,b11))
    alpha = minus(r10,times(beta,b10))
    assert beta[0] > 0 and alpha[0] > F(1,144)
    for d in range(1,10):
        assert plus(alpha,times(beta,rates[d]))[0] > F(1,d**2)
    mix = divided(minus(point(NOISE_SQUARED),b11),minus(b10,b11))
    optimum = plus(r11,times(mix,minus(r10,r11)))
    assert F(680,10**6)**2 < b11[0] < b11[1] < F(681,10**6)**2
    assert F(1319,10**6)**2 < b10[0] < b10[1] < F(1320,10**6)**2
    assert F(76358,10**7) < alpha[0] <= alpha[1] < F(76359,10**7)
    assert F(135774,100) < beta[0] <= beta[1] < F(135775,100)
    full184 = divided(times(point(2),pi),point(184**3))
    full185 = divided(times(point(2),pi),point(185**3))
    assert full185[1] < NOISE_SQUARED < full184[0]
    full_mix = divided(minus(point(NOISE_SQUARED),full185),minus(full184,full185))
    full = plus(point(F(1,185**2)),times(full_mix,point(F(1,184**2)-F(1,185**2))))
    ratio = divided(optimum,full)
    assert F(1749960,100000)**2 < ratio[0] <= ratio[1] < F(1749961,100000)**2
    return optimum


def decimal_sqrt_bounds(interval, digits):
    scale = 10**digits
    def lower(value):
        return isqrt(value.numerator*scale**2 // value.denominator)
    lo, hi = lower(interval[0]), lower(interval[1])+1
    assert F(lo,scale)**2 <= interval[0] and F(hi,scale)**2 >= interval[1]
    return [f"{a//scale}.{a%scale:0{digits}d}" for a in (lo,hi)]


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps({"interval":decimal_sqrt_bounds(certificate(),27)}))


if __name__ == "__main__":
    main()
