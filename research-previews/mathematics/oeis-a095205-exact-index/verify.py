"""Independent enumeration of the decimal words used before the first pandigital."""
from itertools import permutations
from pathlib import Path
import sys


def eligible_words(phase, length):
    digits = sorted((phase + i) % 10 for i in range(length))
    for word in permutations(digits):
        if length == 1 or word[0] != 0:
            yield word


def main():
    streams = [[eligible_words(r, d) for d in range(1, 10)] for r in range(10)]
    lengths = [1] * 10
    visits = [0] * 10
    sample = []
    phase = 0
    index = 0
    while lengths[phase] < 10:
        length = lengths[phase]
        word = next(streams[phase][length - 1], None)
        if word is None:
            lengths[phase] += 1
            continue
        if index <= 1000:
            sample.append((index, int(''.join(map(str, word)))))
        visits[phase] += 1
        phase = (phase + length) % 10
        index += 1
    if (index, phase) != (3612424, 6):
        raise ValueError((index, phase))
    if len(sys.argv) > 1:
        rows = Path(sys.argv[1]).read_text().splitlines()
        table = [tuple(map(int, line.split())) for line in rows
                 if line.strip() and not line.lstrip().startswith('#')]
        if table[:len(sample)] != sample:
            raise ValueError('The reference table differs from the generated terms.')
        print(f'Matched all {len(sample)} reference terms.')
    print(f'First ten-digit term at index {index}, phase {phase}.')
    print('Departures by phase:', visits)


if __name__ == '__main__':
    main()
