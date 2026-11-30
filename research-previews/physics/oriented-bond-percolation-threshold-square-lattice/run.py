"""Integer upper enclosure for a finite strengthened-edge drift operator."""
from fractions import Fraction
import json

import numpy as np


SCALE = 10**6
WIDTH = 20
P = Fraction(3193, 5000)
DEN = P.denominator**2
ONE = P.numerator * P.denominator
TWO = DEN - (P.denominator - P.numerator)**2
WEIGHTS = (0, ONE, TWO)
CHUNK = 1 << 16


def mix(left, right, probability, *, upper=True):
    """Round a Bernoulli expectation of two integer vectors up or down."""
    if probability == 0:
        return left
    if np.size(left) > CHUNK:
        out = np.empty(np.shape(left), dtype=np.int32)
        axis = max(range(out.ndim), key=lambda d: out.shape[d])
        stride = max(1, CHUNK // (out.size // out.shape[axis]))
        for start in range(0, out.shape[axis], stride):
            section = (slice(None),) * axis + (slice(start, start + stride),)
            out[section] = mix(left[section], right[section], probability, upper=upper)
        return out
    change = np.subtract(right, left, dtype=np.int64)
    change *= probability
    if upper:
        change += DEN - 1
    change //= DEN
    change += left
    return change.astype(np.int32)


def integrate_right(values, width, success, first, boundary):
    """Convert child variables on the right to a table of parent variables."""
    if success == 0:
        table = np.stack((values, values), axis=1)
    else:
        child = values.reshape(-1, 2)
        table = np.stack(tuple(mix(child[:, 0], child[:, 1], w)
                               for w in (ONE, TWO)), axis=1)
    for j in range(width, first, -1):
        tail = 1 << (width - j)
        rows = table.reshape(-1, 2, 2, tail)
        out = np.empty_like(rows)
        for left in range(2):
            for right in range(2):
                out[:, left, right, :] = mix(rows[:, 0, right, :], rows[:, 1, right, :],
                                              WEIGHTS[left + right])
        table = out
    return table.reshape(2, -1)[boundary]


def after_success(reduced, width, success):
    """Upper bound G_s for every assignment to the remaining old bits."""
    values = reduced[max(0, success - 1)]
    remaining = width - success
    fixed = max(0, remaining - 18)
    roots = (1,) if success == 0 else (0, 1)
    result = np.empty((len(roots), 1 << fixed, 1 << (remaining - fixed)), dtype=np.int32)
    for root_index, root in enumerate(roots):
        for prefix in range(1 << fixed):
            h = values
            parent = root
            for pos in reversed(range(fixed)):
                child = (prefix >> pos) & 1
                rows = h.reshape(2, -1)
                h = mix(rows[0], rows[1], WEIGHTS[parent + child])
                parent = child
            result[root_index, prefix, :] = integrate_right(h, width, success,
                                                           success + fixed, parent)
    return result.reshape(-1)


def operator(h, width):
    """Compute a componentwise upper bound on SCALE * T(h / SCALE)."""
    assert h.dtype == np.int32 and h.size == 1 << width and 0 <= width <= WIDTH
    assert int(h.min()) >= -100 * SCALE and int(h.max()) <= 100 * SCALE

    reduced = [h]
    for _ in range(width):
        last = reduced[-1].reshape(-1, 2)
        reduced.append(mix(last[:, 0], last[:, 1], TWO))
    homogeneous = int(reduced[-1][0])
    far_tail = homogeneous + (-2*SCALE*(DEN-TWO) + TWO-1) // TWO
    rejected = far_tail - 2*SCALE
    value = np.array([mix(rejected, homogeneous, w) for w in (ONE, TWO)], dtype=np.int32)

    for s in range(width, 0, -1):
        success_value = after_success(reduced, width, s).reshape(2, -1)
        value -= 2*SCALE
        failure_value = value.reshape(2, -1)
        roots = (1,) if s == 1 else (0, 1)
        out = np.empty((len(roots), 2, success_value.shape[1]), dtype=np.int32)
        for index, left in enumerate(roots):
            for right in range(2):
                out[index, right, :] = mix(failure_value[right], success_value[right],
                                           WEIGHTS[left + right])
        value = out.reshape(-1)
        del success_value, failure_value, out
    del reduced[1:]
    if width == 0:
        value = value[1:]
    success_value = after_success(reduced, width, 0)
    value -= 2*SCALE
    result = mix(value, success_value, ONE)
    result += SCALE
    return result


def direct_lower(h, width, mask):
    """Check one predecessor by direct first-success probabilities and floor rounding."""
    old = [0, 1] + [(mask >> i) & 1 for i in reversed(range(width))] + [1] * (width + 3)
    weights = [WEIGHTS[a+b] for a, b in zip(old, old[1:])]

    def average(probs):
        values = h
        for w in probs:
            split = values.reshape(2, -1)
            values = mix(split[0], split[1], w, upper=False)
        return int(values[0])

    still_empty = Fraction(1)
    total = Fraction()
    for s in range(width + 2):
        p = Fraction(weights[s], DEN)
        mean = average(weights[s+1:s+1+width])
        total += still_empty*p*((1 - 2*s)*SCALE + mean)
        still_empty *= 1 - p
    excess = Fraction(DEN - TWO, TWO)
    return total + still_empty*(SCALE*(1 - 2*(width+2) - 2*excess) + average([TWO]*width))


def main():
    # A separate first-success enumeration checks every small-width row.
    for width in range(6):
        h = np.array([((17*i) % 37-18)*135427 for i in range(1 << width)], dtype=np.int32)
        up = operator(h, width)
        for mask, bound in enumerate(up):
            gap = int(bound) - direct_lower(h, width, mask)
            assert 0 <= gap <= 4*width + 10

    # Coarser windows supply only an initial potential. The final test is exhaustive.
    h = np.zeros(1 << 15, dtype=np.int32)
    for width in range(15, WIDTH + 1):
        if width > 15:
            h = np.repeat(h, 2)
        for _ in range(50 if width == 15 else 14):
            h = operator(h, width)
            h -= int(h[-1])
    for iteration in range(120):
        u = operator(h, WIDTH)
        delta = u - h
        worst = int(delta.max())
        worst_mask = int(delta.argmax())
        if worst < -50:
            break
        del delta
        h = u
        h -= int(h[-1])
        del u
    else:
        raise AssertionError("negative adjusted edge drift was not established")
    print("states", h.size, "final checks", iteration+1, "worst scaled drift", worst,
          "worst mask", worst_mask, "potential range", int(h.min()), int(h.max()))
    del delta
    for mask in sorted({0, 1, 0x55555, 0x31415, (1 << WIDTH)-1, worst_mask}):
        gap = int(u[mask]) - direct_lower(h, WIDTH, mask)
        assert 0 <= gap <= 4*WIDTH + 10
    print(json.dumps({"interval": [str(P), "2/3"]}))


if __name__ == "__main__":
    main()
