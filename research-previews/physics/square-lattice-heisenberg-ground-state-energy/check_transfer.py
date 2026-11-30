"""Cross-check the column contraction against direct integer spin gates at h=2."""
from itertools import product


def matmul(left, right):
    return [[sum(a*b for a,b in zip(row, column)) for column in zip(*right)]
            for row in left]


def trace(matrix):
    return sum(row[i] for i,row in enumerate(matrix))


def tensor(left, right):
    return [[left[i][j]*right[k][l] for j,l in product(range(2), repeat=2)]
            for i,k in product(range(2), repeat=2)]


def column_moments():
    # Choose exp(tJ)=3. The edge gate is I + 2P and the four B_ab are matrix units.
    factors = [[[1,0],[0,1]]]
    for a,b in product(range(2), repeat=2):
        factors.append([[int(i==a and j==b) for j in range(2)] for i in range(2)])
    blocks = [tensor(a,b) for a,b in product(factors, repeat=2)]
    gate = [[int(i==j)+int(i in (0,3) and j in (0,3)) for j in range(4)]
            for i in range(4)]
    # The two parallel vertical bonds on a period-two cycle act on the same pair.
    vertical = matmul(gate,gate)
    K = [[trace(matmul(matmul(vertical,u),v)) for v in blocks] for u in blocks]
    gram = matmul(list(zip(*K)),K)
    return trace(gram), trace(matmul(gram,gram))


def direct_trace(length):
    dimension = 1 << (2*length)
    bonds = [(2*x,2*x+1) for x in range(length) for _ in range(2)]
    for parity in (0,1):
        for x in range(parity,length,2):
            for y in (0,1):
                bonds.append((2*x+y,2*((x+1)%length)+y))
    total = 0
    for i in range(dimension):
        vector = [0]*dimension
        vector[i] = 1
        for a,b in reversed(bonds):
            gate_mask = (1<<a) | (1<<b)
            for state in range(dimension):
                if state & gate_mask == 0:
                    other = state | gate_mask
                    addition = vector[state]+vector[other]
                    vector[state] += addition
                    vector[other] += addition
        total += vector[i]
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to execute verification assertions.')
    column = column_moments()
    spins = (direct_trace(2),direct_trace(4))
    assert column == spins
    print('2-by-2 and 4-by-2 Trotter traces from both constructions:', *spins)
