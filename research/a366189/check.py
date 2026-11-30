"""Check A366189 against the OEIS table and an independent rational recurrence.

Uses only the Python standard library. Optionally pass Peter Luschny's OEIS
b-file as the sole argument to compare each of its 4,000 entries.
"""

from fractions import Fraction
from math import comb, isqrt
from pathlib import Path
import sys


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            for multiple in range(p * p, limit + 1, p):
                sieve[multiple] = 0
    return [p for p in range(2, limit + 1) if sieve[p]]


def index(n, primes):
    largest = 0
    for p in primes:
        if p > n:
            break
        q, units = divmod(n, p)
        digits = units
        while q:
            q, digit = divmod(q, p)
            digits += digit
        largest = max(largest, min(units, digits + 1 - p))
    return largest + 1


def rational_indices(limit):
    bernoulli = [Fraction(1)]
    for n in range(1, limit + 1):
        bernoulli.append(-sum(comb(n + 1, j) * bernoulli[j] for j in range(n)) / (n + 1))
        coeffs = [comb(n, j) * bernoulli[n - j] for j in range(n + 1)]
        order = 0
        while any(x.denominator != 1 for x in coeffs):
            coeffs = [i * coeffs[i] for i in range(1, len(coeffs))]
            order += 1
        yield n, order


def main():
    primes = primes_through(4000)
    prime_set = set(primes)
    data = {}
    if len(sys.argv) == 2:
        for raw in Path(sys.argv[1]).read_text().splitlines():
            if raw.strip() and not raw.startswith("#"):
                n, a = (int(v) for v in raw.split())
                data[n] = a
        if set(data) != set(range(1, 4001)):
            raise ValueError("Expected the complete published table at indices 1 through 4000")
    rational = dict(rational_indices(160))
    first = {}
    for n in range(1, 4001):
        a = index(n, primes)
        first.setdefault(a, n)
        h = isqrt(n)
        assert 1 <= a <= h + 1
        assert (a == h + 1) == ((h + 1)**2 == n + 1 and h + 1 in prime_set)
        if n in rational:
            assert rational[n] == a, (n, rational[n], a)
        if n in data:
            assert data[n] == a, (n, data[n], a)
    for k, n in first.items():
        assert n == k * next(p for p in primes if p >= k) - 1
    print("Every first occurrence in the table agrees with the record formula.")
    print("Prime-digit bound and equality checked at 4,000 indices.")
    print("Exact rational polynomial differentiation agrees through degree 160.")
    if data:
        print("All 4,000 entries of Peter Luschny’s published table agree.")


if __name__ == "__main__":
    main()
