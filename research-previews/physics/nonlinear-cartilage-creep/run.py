"""Certificate for the dimensionless nonlinear consolidation flux at alpha = 1."""
import json
from fractions import Fraction
from math import factorial

UNIT = 1 << 240
STEPS_PER_UNIT = 32
RADIUS = 8
ORDER = 30
LOWER = "0.831942066019119890404845"
UPPER = "0.831942066019119890404846"
ZERO = (0, 0)


def ceiling(numerator, denominator):
    return -((-numerator) // denominator)


def enclose(value):
    value = Fraction(value) * UNIT
    return value.numerator // value.denominator, ceiling(value.numerator, value.denominator)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def subtract(a, b):
    return a[0] - b[1], a[1] - b[0]


def integer_times(a, factor):
    ends = (a[0] * factor, a[1] * factor)
    return (ends[1], ends[0]) if factor < 0 else ends


def divide_integer(a, divisor):
    return a[0] // divisor, ceiling(a[1], divisor)


def product(a, b):
    vals = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return min(vals) // UNIT, ceiling(max(vals), UNIT)


def reciprocal(a):
    assert a[0] > 0
    return UNIT**2 // a[1], ceiling(UNIT**2, a[0])


def coefficients(a, y0, g0, order):
    y, g = [y0], [g0]
    inv_y0 = reciprocal(y0)
    for n in range(order):
        time_term = product(a, g[n])
        if n:
            time_term = add(time_term, divide_integer(g[n-1], STEPS_PER_UNIT))
        rhs = divide_integer(integer_times(time_term, -2), STEPS_PER_UNIT)
        for i in range(1, n+1):
            mixed = integer_times(product(y[i], g[n+1-i]), n+1-i)
            rhs = subtract(rhs, mixed)
        g.append(divide_integer(product(rhs, inv_y0), n+1))
        y.append(divide_integer(g[n], STEPS_PER_UNIT*(n+1)))
    return y, g


def one_step(cell, y0, g0):
    # Both initial values in this call are points on the fixed-point grid.
    assert y0 > 0 and g0 >= 0
    h = UNIT // STEPS_PER_UNIT
    a = cell*h
    y, g = coefficients((a,a), (y0,y0), (g0,g0), ORDER-1)
    last_y, last_g = coefficients(
        (a,a+h), (y0,y0+ceiling(g0, STEPS_PER_UNIT)), (0,g0), ORDER)
    y_end = add((sum(c[0] for c in y), sum(c[1] for c in y)), last_y[-1])
    g_end = add((sum(c[0] for c in g), sum(c[1] for c in g)), last_g[-1])
    return y_end, g_end


def terminal(seed, side):
    exp_sum = sum(Fraction((-1)**j, factorial(j)) for j in range(90))
    origin = (enclose(exp_sum)[0], enclose(exp_sum+Fraction(1, factorial(90)))[1])
    y, g = origin[side], enclose(Fraction(seed))[side]
    for cell in range(RADIUS*STEPS_PER_UNIT):
        y_end, g_end = one_step(cell, y, g)
        y = y_end[side]
        g = max(0, g_end[side])
    return y, g


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    y_upper, g_upper = terminal(LOWER, 1)
    assert 2*RADIUS*y_upper + g_upper < 2*RADIUS*UNIT
    y_lower, _ = terminal(UPPER, 0)
    assert y_lower > UNIT
    print(json.dumps({"interval":[LOWER, UPPER]}))


if __name__ == "__main__":
    main()
