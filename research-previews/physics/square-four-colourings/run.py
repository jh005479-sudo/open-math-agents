"""An integer upper bound for proper four-colourings of the square lattice."""
import json
from tempfile import TemporaryFile

import numpy as np


MODULUS = 2**24 - 1
UNIT = 2**28
TILE = 2**16


def canonical(word, length, mapping):
    """Name previously unseen nonzero colours in order of first appearance."""
    mapping = list(mapping)
    largest = max(mapping)
    result = 0
    for pos in reversed(range(length)):
        color = (word >> (2*pos)) & 3
        if mapping[color] == -1:
            largest += 1
            mapping[color] = largest
        result = 4*result + mapping[color]
    return result, tuple(mapping)


def permute(words, length, permutation):
    result = np.zeros_like(words)
    table = np.array(permutation, dtype=np.int32)
    for pos in range(length):
        result |= table[(words >> (2*pos)) & 3] << (2*pos)
    return result


class Index:
    """Ranks of anchored color words, split in half for small lookup tables."""

    def __init__(self, remaining):
        self.remaining = remaining
        low_len = remaining//2
        high_len = remaining - low_len
        self.width = 4**low_len
        raw = np.arange(self.width, dtype=np.int32)
        prefixes = [canonical(h, high_len, (0, -1, -1, -1))
                    for h in range(4**high_len)]

        # Suffixes for a fixed prefix compare in the ordinary integer order.
        # The low-digit XOR relabels the old anchor 1 to the stored anchor 0.
        ranks = {}
        valid = {}
        for mapping in {p[1] for p in prefixes}:
            labels = [canonical(j, low_len, mapping)[0] for j in raw]
            continuations = sorted(set(labels))
            ordinal = {rep: i for i, rep in enumerate(continuations)}
            rank = np.array([ordinal[x] for x in labels], dtype=np.int32)
            ranks[mapping] = rank[raw ^ ((self.width-1)//3)]
            valid[max(mapping)] = np.array(continuations, dtype=np.int32)

        rotations = [(0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2)]
        low_images = {(count, p): permute(lows, low_len, p)
                      for count, lows in valid.items() for p in rotations}
        offsets = {}
        self.destination = []
        self.size = 0
        for high, (rep, mapping) in enumerate(prefixes):
            if high != rep:
                continue
            count = max(mapping)
            offsets[high] = self.size
            target = slice(self.size, self.size + len(valid[count]))
            self.size = target.stop
            for p in rotations:
                h = int(permute(np.int32(high), high_len, p))
                top, inner = divmod(h, 4**(high_len-1))
                if top != 1:
                    self.destination.append((top, target, inner*self.width,
                                             low_images[count, p]))

        self.source = []
        high_xor = (4**high_len-1)//3
        for high in range(len(prefixes)):
            rep, mapping = prefixes[high ^ high_xor]
            self.source.append((offsets[rep], ranks[mapping]))


def apply(vector, output, work, index, modulus):
    """Multiply by the exact diagonal transfer, modulo 2^32 or MODULUS."""
    output.fill(0)
    groups = len(work)//index.width
    for last_old in range(4):
        # Old anchor 1, new anchor 0. The cyclic wrap fixes one old endpoint.
        for h in range(groups):
            base, ranks = index.source[last_old*groups+h]
            target = work[h*index.width:(h+1)*index.width]
            target[:] = vector[base+ranks]
            if modulus:
                target %= modulus
        work.reshape(-1, 4)[:, 0] = 0
        for i in range(index.remaining-1):
            stride = 4**i
            blocks = work.reshape(-1, 4, stride)
            row_step = max(1, TILE//stride)
            for row in range(0, len(blocks), row_step):
                rows = blocks[row:row+row_step]
                for start in range(0, stride, TILE):
                    tile = rows[:, :, start:start+TILE]
                    sums = tile.sum(axis=1, dtype=np.uint32)
                    for color in range(4):
                        dest = tile[:, color, :]
                        np.subtract(sums, dest, out=dest)
                        if modulus:
                            np.remainder(dest, modulus, out=dest)
            # Eliminate the new colour if it equals the next old colour.
            if i == index.remaining-2:
                blocks[:, last_old, :] = 0
            else:
                pairs = work.reshape(-1, 4, 4, stride)
                for color in range(4):
                    pairs[:, color, color, :] = 0

        # The three global relabellings supply the three old anchor colours.
        for last_new, dest, base, ranks in index.destination:
            if last_new != last_old:
                output[dest] += work[base+ranks]
    if modulus:
        output %= modulus


def decoded(scratch, residues, absolute_limit):
    """Reconstruct nonnegative integer entries from both coprime residues."""
    scratch.seek(0)
    inverse = pow(2**32, -1, MODULUS)
    for start in range(0, len(residues), TILE//4):
        stop = min(start+TILE//4, len(residues))
        sl = slice(start, stop)
        a = np.fromfile(scratch, dtype=np.uint32, count=stop-start).astype(np.uint64)
        if len(a) != stop-start:
            raise ValueError("incomplete local integer workspace")
        b = residues[sl].astype(np.uint64)
        t = ((b + MODULUS - a%MODULUS)*inverse)%MODULUS
        values = (t << 32) + a
        if int(values.max()) > absolute_limit:
            raise ArithmeticError("entry exceeds its exact row-sum bound")
        yield sl, values


def certificate(n, steps):
    index = Index(n-1)
    vector = np.full(index.size, 2**29, dtype=np.uint32)
    output = np.empty_like(vector)
    work = np.empty(4**(n-2), dtype=np.uint32)
    with TemporaryFile() as scratch:
        for step in range(steps+1):
            if int(vector.min()) == 0 or int(vector.max()) > 2**30:
                raise ArithmeticError("witness outside the positive integer range")
            absolute_limit = int(vector.max())*3**n
            if absolute_limit >= 2**32*MODULUS:
                raise ArithmeticError("product of moduli is too small")
            apply(vector, output, work, index, 0)
            scratch.seek(0)
            output.tofile(scratch)
            apply(vector, output, work, index, MODULUS)
            if step == steps:
                bound = 0
                for sl, values in decoded(scratch, output, absolute_limit):
                    q, r = np.divmod(values, vector[sl])
                    if int(q.max()) >= 2**35:
                        raise ArithmeticError("quotient exceeds the 64-bit range")
                    ratio = q*UNIT + (r*UNIT+vector[sl]-1)//vector[sl]
                    bound = max(bound, int(ratio.max()))
                return bound
            maximum = max(int(x.max()) for _, x in decoded(scratch, output, absolute_limit))
            shift = max(0, maximum.bit_length()-30)
            for sl, values in decoded(scratch, output, absolute_limit):
                if shift:
                    values = (values+(1 << (shift-1))) >> shift
                output[sl] = values
            vector, output = output, vector


if __name__ == "__main__":
    upper = certificate(13, 26)
    if upper * 10**(9*13) > UNIT * 2336059638**13:
        raise ArithmeticError("proposed rational endpoint fails the exact comparison")
    print(json.dumps({"interval": ["2", "2.336059638"]}))
