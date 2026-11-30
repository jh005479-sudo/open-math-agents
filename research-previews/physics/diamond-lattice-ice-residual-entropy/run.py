"""An integer upper certificate for the configuration constant of cubic ice."""

from array import array
from itertools import product
import json
import sys


SHORT_BITS = 4
LONG_BITS = 17
SHORT_STATES = 1 << SHORT_BITS
LONG_STATES = 1 << LONG_BITS
WORD_BITS = 32


def layer_transitions():
    """The three queues have lengths 3, 1 and 17 in cell order."""
    transitions = {}
    for short in range(SHORT_STATES):
        x = short & 1
        y = (short >> 3) & 1
        for z in (0, 1):
            row = []
            for internal, next_x, next_y, next_z in product(range(2), repeat=4):
                if x + internal + next_y + next_z != 2:
                    continue
                if y + z + internal + next_x != 2:
                    continue
                next_short = ((short & 7) >> 1) | (next_x << 2) | (next_y << 3)
                row.append((next_short, next_z))
            transitions[short, z] = row
    return transitions


def make_witness(transitions):
    """Generate a candidate positive vector. The final check validates every entry."""
    # A packed integer has one 32-bit digit per long-queue state. At each
    # iteration the current long-queue bit moves one position around a ring.
    # After every 17 steps the bit order agrees with the ordinary FIFO again.
    unit = 1
    for bit in range(LONG_BITS):
        unit |= unit << (WORD_BITS << bit)
    low_24 = unit * ((1 << 24) - 1)
    offset = 16 * unit
    vector = [unit] * SHORT_STATES
    for step in range(14 * LONG_BITS):
        bit = (-step - 1) % LONG_BITS
        shift = WORD_BITS << bit
        zero_mask = (1 << shift) - 1
        for more in range(bit + 1, LONG_BITS):
            zero_mask |= zero_mask << (WORD_BITS << more)
        parts = [(group & zero_mask, (group >> shift) & zero_mask) for group in vector]
        updated = []
        for short in range(SHORT_STATES):
            values = []
            for z in (0, 1):
                value = sum(parts[new_short][tail] for new_short, tail in transitions[short, z])
                values.append(value)
            total = values[0] + (values[1] << shift)
            updated.append(offset + (((29 * total) >> 6) & low_24))
        del parts
        vector = updated

    # Decode to ordinary integers. The certificate check below uses no packing.
    rows = []
    for group in vector:
        row = array("I")
        if row.itemsize != 4:
            raise RuntimeError("The replay requires 32-bit unsigned array elements.")
        row.frombytes(group.to_bytes(4 * LONG_STATES, "little"))
        if sys.byteorder != "little":
            row.byteswap()
        rows.append(row)
    return rows


def check_witness(rows):
    # Express the two local equations a second way. The U equation determines
    # next_x and the V equation determines next_z once internal and next_y are set.
    worst = None
    count = 0
    for short, row in enumerate(rows):
        x = short & 1
        y = short >> 3
        base_short = (short & 7) >> 1
        continuations = []
        for z in (0, 1):
            terms = []
            for internal, next_y in product(range(2), repeat=2):
                next_x = 2 - y - z - internal
                next_z = 2 - x - internal - next_y
                if next_x in (0, 1) and next_z in (0, 1):
                    target = rows[base_short + 4 * next_x + 8 * next_y]
                    terms.append((target, next_z << (LONG_BITS - 1)))
            continuations.append(terms)

        for long, weight in enumerate(row):
            rest = long >> 1
            image = sum(target[rest + tail] for target, tail in continuations[long & 1])
            if weight <= 0 or 1_000_000 * image >= 2_289_169 * weight:
                raise ArithmeticError(f"failed inequality at state {(short, long)}")
            if worst is None or image * worst[1] > worst[0] * weight:
                worst = (image, weight, short, long)
            count += 1
    if count != 2**21:
        raise ArithmeticError("incomplete state space")
    print(f"Checked {count} states. Maximum ratio {worst[0]}/{worst[1]} at {worst[2:]}.")
    print(json.dumps({"interval": ["1.5053744189", "1.513"]}, separators=(",", ":")))


if __name__ == "__main__":
    check_witness(make_witness(layer_transitions()))
