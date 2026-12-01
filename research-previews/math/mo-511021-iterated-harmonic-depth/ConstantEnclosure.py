"""Reproduce a rigorous interval for Butterfly's first iterated harmonic constant."""

from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN

lower = Context(prec=42, rounding=ROUND_FLOOR)
upper = Context(prec=42, rounding=ROUND_CEILING)
nearest = Context(prec=42, rounding=ROUND_HALF_EVEN)
zero, one, two = map(Decimal, [0, 1, 2])
N = 1_000_000
count = Decimal(N)
mesh = 1024
step = one / Decimal(mesh)
last = 32 * mesh


def finite_sums():
    harmonic_l = harmonic_u = sum_l = sum_u = zero
    for k in range(1, N + 1):
        index = Decimal(k)
        harmonic_l = lower.add(harmonic_l, lower.divide(one, index))
        harmonic_u = upper.add(harmonic_u, upper.divide(one, index))
        sum_l = lower.add(sum_l, lower.divide(one, upper.multiply(index, harmonic_u)))
        sum_u = upper.add(sum_u, upper.divide(one, lower.multiply(index, harmonic_l)))
    return harmonic_l, harmonic_u, sum_l, sum_u


def integral(harmonic, bound):
    # Integral of exp(-v)/(harmonic+v)^2. Convexity gives a midpoint lower
    # sum and a trapezoidal upper sum. The final tail is at most exp(-32)/H^2.
    low = bound is lower
    reverse = upper if low else lower
    exponential = nearest.exp(-step)
    ratio = lower.next_minus(exponential) if low else upper.next_plus(exponential)
    v = step / two if low else zero
    power = lower.next_minus(nearest.exp(-v)) if low else one
    total = zero
    for i in range(last if low else last + 1):
        denom = reverse.add(harmonic, v)
        value = bound.divide(power, reverse.multiply(denom, denom))
        if not low and i in (0, last):
            value = upper.divide(value, two)
        total = bound.add(total, value)
        v += step
        power = bound.multiply(power, ratio)
    total = bound.multiply(step, total)
    if not low:
        exp_end = upper.next_plus(nearest.exp(Decimal(-32)))
        total = upper.add(total, upper.divide(exp_end, lower.multiply(harmonic, harmonic)))
    return bound.divide(total, two * count)


def enclose():
    h_l, h_u, sum_l, sum_u = finite_sums()
    # Decimal ln and exp are correctly rounded to nearest. One adjacent
    # representable number on each side gives outward bounds.
    raw_l = lower.subtract(sum_l, upper.next_plus(nearest.ln(h_u)))
    raw_u = upper.subtract(sum_u, lower.next_minus(nearest.ln(h_l)))
    inv_n = one / count
    u = upper.divide(one, lower.multiply(count, h_l))
    omitted_first = upper.divide(one, lower.multiply(two * count**2, lower.multiply(h_l, h_l)))
    tail_l = lower.subtract(integral(h_u, lower), omitted_first)
    tail_u = upper.divide(integral(lower.subtract(h_l, inv_n), upper), lower.subtract(one, u))
    return lower.subtract(raw_l, tail_u), upper.subtract(raw_u, tail_l)


if __name__ == "__main__":
    for value in enclose():
        print(value)
