"""Direct checks for least coordinates in three-square decompositions."""
from math import isqrt
from pathlib import Path
import sys


def heights(limit):
    two_squares = bytearray(limit + 1)
    for i in range(isqrt(limit) + 1):
        for j in range(i, isqrt(limit - i * i) + 1):
            two_squares[i * i + j * j] = 1
    result = []
    for n in range(limit + 1):
        value = next((x for x in range(isqrt(n // 3) + 1)
                      if two_squares[n - x*x]), -1)
        result.append(value)
    return result


def main():
    data = heights(100000)
    if len(sys.argv) == 2:
        table = {}
        for line in Path(sys.argv[1]).read_text().splitlines():
            if line.strip() and not line.startswith('#'):
                n, a = map(int, line.split())
                table[n] = a
        assert set(table) == set(range(10001))
        assert all(data[n] == a for n, a in table.items())
        print("All 10,001 entries of Robert Israel's published table agree.")
    high = -1
    records = []
    for n, a in enumerate(data):
        if a > high:
            records.append((n, a))
            high = a
        if n > 0:
            if n % 4 == 0:
                assert a == (-1 if data[n // 4] == -1 else 2 * data[n // 4])
            diagonal = n // 3
            is_power_of_four = diagonal and diagonal & (diagonal - 1) == 0 and (diagonal.bit_length() % 2 == 1)
            assert (3 * max(0, a)**2 == n) == bool(n % 3 == 0 and is_power_of_four)
    print("Scaling and all equality cases agree through 100,000.")
    print("The first twelve record locations and heights are", records[:12])


if __name__ == '__main__':
    main()
