"""Exact controls for the heralded depolarization and three-stage PPT arguments."""
from fractions import Fraction
from itertools import combinations, product
from math import prod


def transpose(a):
    return [list(col) for col in zip(*a)]


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def identity(dimension):
    return [[int(i == j) for j in range(dimension)] for i in range(dimension)]


def conjugate(k, x):
    return multiply(multiply(k, x), transpose(k))


def trace(x):
    return sum(row[i] for i, row in enumerate(x))


def scale(x, factor):
    return [[value * factor for value in row] for row in x]


def check_paths():
    dims = (3, 2, 4, 3)
    filters = (
        [[1, 0, -2], [2, 1, 1]],
        [[0, 2], [1, 1], [1, -2], [-1, 3]],
        [[1, 0, 2, -1], [1, 0, 2, -1], [0, 3, 1, 0]],
    )
    strengths = (Fraction(1, 8), Fraction(2, 3), Fraction(5, 7), Fraction(1, 5))
    subsets = [subset for k in range(1, 5) for subset in combinations(range(4), k)]
    allocation = sum(2**(len(s)-1) * prod(strengths[j] for j in s) for s in subsets)
    assert allocation == (prod(1+2*s for s in strengths)-1)/2

    def segment(a, b):
        out = identity(dims[a])
        for k in filters[a:b]:
            out = multiply(k, out)
        return out

    tests = 0
    for subset in subsets:
        boundaries = (0,) + subset + (3,)
        pieces = [segment(a, b) for a, b in zip(boundaries, boundaries[1:])]
        before, after = pieces[0], pieces[-1]
        coefficient = prod(sum(x*x for row in block for x in row) for block in pieces[1:-1])
        effect = multiply(transpose(before), before)
        prepared = multiply(after, transpose(after))
        for i, j in product(range(dims[0]), repeat=2):
            state = [[int(a == i and b == j) for b in range(dims[0])] for a in range(dims[0])]
            for t, dimension in enumerate(dims):
                if t in subset:
                    state = scale(identity(dimension), trace(state))
                if t < len(filters):
                    state = conjugate(filters[t], state)
            assert state == scale(prepared, coefficient * effect[j][i])
            tests += dims[-1]**2
    print(f"All {len(subsets)} replacement paths agree on {tests} matrix entries with rectangular filters.")


def check_survival():
    cases = 0
    for d in range(2, 13):
        for x, y in product(range(1, 13), repeat=2):
            a, b = Fraction(x, 12), Fraction(y, 12)
            s, t = (1-a)/(d*a), (1-b)/(d*b)
            assert ((1+2*s)*(1+2*t) >= 3) == ((d*d+2*d-2)*a*b <= 2+(d-2)*(a+b))
            cases += 1
    # Directly evolve the projected two-level Bell matrix blocks.  The series
    # has equal-strength, heterogeneous and exact-boundary instances.
    for dimensions, keep in (
        ((3, 3), (Fraction(1, 2),)*2),
        ((3, 3, 3), (Fraction(1, 2),)*3),
        ((3, 7, 2), (Fraction(3, 5), Fraction(2, 3), Fraction(4, 5))),
        ((5, 4), (Fraction(2, 7), Fraction(3, 5))),
        ((3, 7), (Fraction(4, 7), Fraction(2, 9))),
    ):
        expected = prod(1+2*(1-a)/(d*a) for d, a in zip(dimensions, keep))
        # Logical Bell state, unnormalized by a factor of two.
        state = [[Fraction(int(i in (0, 3) and j in (0, 3))) for j in range(4)] for i in range(4)]
        survival_probability = Fraction(1)
        for d, a in zip(dimensions, keep):
            ref = [[sum(state[2*i+b][2*j+b] for b in range(2)) for j in range(2)] for i in range(2)]
            state = [[a*state[i][j]+(1-a)/d*ref[i//2][j//2]*(i%2 == j%2) for j in range(4)] for i in range(4)]
            survival_probability *= a+2*(1-a)/d
        assert trace(state) == 2*survival_probability
        antisymmetric = (state[1][1]+state[2][2]-state[0][3]-state[3][0])/(2*trace(state))
        assert antisymmetric == (1-3/expected)/4
    assert (1+Fraction(2, 3))**2 < 3 < (1+Fraction(2, 3))**3
    assert (1+2*(1-Fraction(4,7))/(3*Fraction(4,7)))*(1+2*(1-Fraction(2,9))/(7*Fraction(2,9))) == 3
    print(f"Projected Bell branch, strict and equality endpoints, and {cases} two-stage prior-formula controls passed.")


def positive_semidefinite(matrix):
    """Symmetric Schur-complement elimination over exact rationals."""
    data = [[Fraction(x) for x in row] for row in matrix]
    while data:
        assert data == transpose(data)
        pivot = data[0][0]
        if pivot < 0:
            return False
        if not pivot and any(data[0][1:]):
            return False
        data = [[data[i][j] - (data[i][0]*data[0][j]/pivot if pivot else 0)
                 for j in range(1, len(data))] for i in range(1, len(data))]
    return True


def scaled_qubit_noise(state, n):
    for site in range(n):
        bit = 1 << site
        state = [[(2 * (state[i & ~bit][j & ~bit] + state[i | bit][j | bit])
                   if (i & bit) == (j & bit) else 0) - state[i][j]
                  for j in range(2**n)] for i in range(2**n)]
    return state


def check_qubit_reserve():
    for amplitudes in ([4, 0, 0, 2, 0, 1, 2, 0], [0, 1, 2, 0, -3, 0, 0, 4],
                       [1, 0, 0, -1, 0, 1, 1, 0], [1, 0, 0, 0, 0, 0, 0, 0]):
        weight = sum(x*x for x in amplitudes)
        state = [[Fraction(a*b, weight) for b in amplitudes] for a in amplitudes]
        output = scaled_qubit_noise(state, 3)
        assert trace(output) == 27
        dominant, deficits = 0, []
        for site in range(3):
            bit = 1 << site
            overlap = sum(state[i][i | bit] for i in range(8) if not i & bit)
            assert not overlap
            p = sum(state[i][i] for i in range(8) if i & bit)
            if p > Fraction(1, 2):
                dominant |= bit
            deficits.append(min(p, 1-p))
        assert all(2*x <= sum(deficits) for x in deficits)
        remainder = [[v - 2*(i == j) + (i == j == dominant) for j, v in enumerate(row)]
                     for i, row in enumerate(output)]
        assert positive_semidefinite(remainder)
    assert 2*(Fraction(1, 6)+Fraction(1, 6)+Fraction(1, 9))+Fraction(4, 18) > 1
    assert 2 > Fraction(4, 3)**2
    assert 6*Fraction(4, 3)/9+Fraction(4, 27) > 1
    print("Four exact qubit-register spectra lower bounds and both strict three-stage inequalities passed.")


def check_qudit_reserve():
    cases = 0
    for dims in ((2, 3), (3, 2, 4), (4, 5), (3, 3, 3)):
        words = list(product(*(range(d) for d in dims)))
        c = Fraction(1, max(dims)-1)
        for a, b in combinations(words, 2):
            # Nonuniform, rank-two positive inputs. Evaluate H*F directly on
            # their diagonal elements using the one-site kernel.
            masses = (2, 3)
            spectrum = []
            for w in words:
                entry = sum(mass * prod(Fraction(d-int(i == j), d-1)
                                        for d, i, j in zip(dims, u, w))
                            for u, mass in zip((a, b), masses))
                spectrum.append(entry)
            e1, e2 = sorted(spectrum)[:2]
            assert e1 >= 5+2*c and e1+e2 >= (2+c)*5
            assert e1*e2 >= (2+c)**2 * 6
            cases += 1
    for m in range(2, 16):
        for larger in range(m, 20):
            u, v = Fraction(m-1, m+1), Fraction(larger-1, larger+1)
            capacity = (2+Fraction(1, m-1))*u*v
            assert (capacity >= 1) == ((m-2)*(larger-3) >= 6)
            assert capacity >= Fraction(1, 3)
    print(f"The two smallest qudit eigenvalues and their product pass on {cases} rank-two inputs.")


if __name__ == "__main__":
    check_paths()
    check_survival()
    check_qubit_reserve()
    check_qudit_reserve()
