"""A finite-type extinction certificate for oriented bond percolation."""
import json
import sys
from fractions import Fraction

import numpy as np

P = Fraction(6389, 10000)
WIDTH = 23
CHUNK = 1 << 15
SCALE = 100_000_000
DEN = P.denominator**2
NUM = P.numerator * P.denominator
BOTH = DEN - (P.denominator-P.numerator)**2
RHO = Fraction(999997, 1000000)


def bernoulli_pair(left, right, a, b, *, exact):
    """Replace two values by expectations with success probabilities a and b.

    The integer path takes probability numerators over DEN and rounds upward.
    Values on entry are finite, and exact values stay between the two inputs.
    """
    if exact:
        diff = np.subtract(right, left, dtype=np.int64)
        right[:] = left + (diff*b + DEN-1)//DEN
        if a:
            left[:] = left + (diff*a + DEN-1)//DEN
    else:
        diff = np.subtract(right, left)
        np.multiply(diff, b, out=right)
        np.add(right, left, out=right)
        if a:
            np.multiply(diff, a, out=diff)
            np.add(left, diff, out=left)


def condition(vector, table, boundary, *, exact):
    """Integrate each child bit, moving left to right through its two parents."""
    np.copyto(table, vector)
    n = table.size.bit_length()-1
    p = float(P)
    q = (0, NUM, BOTH) if exact else (0., p, p*(2-p))
    for j in range(n):
        w = 1 << j
        rows = table.reshape(-1, 2, w)
        if j == 0:
            for i in range(0, len(rows), CHUNK):
                r = rows[i:i+CHUNK]
                bernoulli_pair(r[:, 0, 0], r[:, 1, 0],
                               q[boundary], q[boundary+1], exact=exact)
            continue
        row_step = max(1, CHUNK//w)
        span = min(w//2, CHUNK)
        for i in range(0, len(rows), row_step):
            r = rows[i:i+row_step]
            for prev in (0, 1):
                first = prev*(w//2)
                for col in range(first, first+w//2, span):
                    bernoulli_pair(r[:, 0, col:col+span], r[:, 1, col:col+span],
                                   q[prev], q[prev+1], exact=exact)
    return table


def children(vector, table, lower, *, exact, compare=False):
    """Apply the sum of the two child operators, optionally checking every row."""
    size = vector.size
    condition(vector, table, 0, exact=exact)
    np.copyto(lower, table[:size//2])
    upper = condition(vector, table, 1, exact=exact)
    p = float(P)
    max_slack = None
    for i in range(0, size//2, CHUNK):
        end = min(i+CHUNK, size//2)
        for bit, right in [(0, lower[i:end]), (1, upper[i:end])]:
            indexes = slice(2*i+bit, 2*end, 2)
            upright = upper[indexes]
            if exact:
                # p G_1(x) + p(1-p*x_0) G_{x_0}(floor(x/2)).
                a = upright.astype(np.int64) * NUM
                b = right.astype(np.int64) * (NUM - bit*P.numerator**2)
                updated = (a+b+DEN-1)//DEN
                if compare:
                    slack = updated*RHO.denominator - vector[indexes].astype(np.int64)*RHO.numerator
                    worst = int(slack.max())
                    max_slack = worst if max_slack is None else max(max_slack, worst)
            else:
                updated = p*(upright+(1-bit*p)*right)
            if not compare:
                vector[indexes] = updated
    return max_slack


def integer_witness():
    """Find a candidate; rigor rests only on the final integer inequalities."""
    vector = np.ones(8, dtype=np.float32)
    for n in range(4, WIDTH):
        old = vector
        vector = np.empty(1<<n, dtype=np.float32)
        half = old.size
        np.divide(old, old[0], out=vector[:half])
        vector[half:] = vector[:half]
        del old
        table = np.empty_like(vector)
        lower = np.empty(half, dtype=np.float32)
        for _ in range(360 if n == WIDTH-1 else 100):
            children(vector, table, lower, exact=False)
        if n != WIDTH-1:
            del table, lower
    # Convert in bounded chunks so both full-size arrays need not coexist.
    vector /= vector[0]
    integers = vector.view(np.int32)
    for start in range(0, vector.size, CHUNK):
        section = slice(start, start+CHUNK)
        assert np.isfinite(vector[section]).all()
        integers[section] = np.rint(vector[section]*SCALE).astype(np.int32)
    return integers, table.view(np.int32), lower.view(np.int32)


def direct_check():
    """Exact sum over every child mask for each parent of width five."""
    n = 4
    s = 1<<n
    probe = np.array([31+((i*517+7)**3 % 1009) for i in range(s)], dtype=np.int32)
    q2 = 1-(1-P)**2
    def expectation(left, mask):
        probabilities = []
        for i in range(n):
            new = (mask>>i)&1
            probabilities.append((0, P, q2)[left+new])
            left = new
        total = 0
        for y in range(s):
            mass = 1
            for i, q in enumerate(probabilities):
                mass *= q if (y>>i)&1 else 1-q
            total += mass*int(probe[y])
        return total
    # Enumerate actual random bonds on the entire segment, independently of
    # the conditional-success-product formula. Each pair of bits is up/right.
    d, a = P.denominator, P.numerator
    k = n + 1
    common_denominator = d**(2*k)
    mass_by_count = [a**i * (d-a)**(2*k-i) for i in range(2*k+1)]
    def enumerate_bonds(x):
        known = 1 + 2*x
        total = 0
        for edges in range(1 << (2*k)):
            occupied = 0
            for j in range(k):
                if (known>>j)&1:
                    if (edges>>(2*j))&1:
                        occupied |= 1<<j
                    if (edges>>(2*j+1))&1:
                        occupied |= 1<<(j+1)
            offspring = 0
            if edges&1:
                offspring += int(probe[(occupied>>1) % s])
            if edges&2 and not (x&1 and edges&4):
                offspring += int(probe[(occupied>>2) % s])
            total += mass_by_count[edges.bit_count()] * offspring
        return Fraction(total, common_denominator)
    bounded = probe.copy()
    children(bounded, np.empty_like(bounded), np.empty(s//2, dtype=np.int32), exact=True)
    for x in range(s):
        bit = x & 1
        direct = P*(expectation(1, x)+(1-P*bit)*expectation(bit, x//2))
        assert enumerate_bonds(x) == direct
        assert direct <= int(bounded[x]) < direct + 2*n+2


def main():
    direct_check()
    v, table, lower = integer_witness()
    assert 0 < int(v.min()) <= int(v.max()) <= 200_000_000
    assert int(v[0]) <= 20*int(v.min())
    slack = children(v, table, lower, exact=True, compare=True)
    assert slack is not None and slack <= 0, slack
    print(f"states={v.size} min={int(v.min())} root={int(v[0])} max={int(v.max())} worst_slack={slack}", file=sys.stderr)
    print(json.dumps({"interval":[str(P), "2/3"]}))


if __name__ == "__main__":
    main()
