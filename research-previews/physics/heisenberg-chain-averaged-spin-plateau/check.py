"""Finite exact controls for the polynomial-time averaged spin-memory argument."""

from fractions import Fraction as F
from itertools import combinations, product
from math import factorial


def add(*matrices):
    result = {}
    for matrix in matrices:
        for entry, value in matrix.items():
            result[entry] = result.get(entry, 0) + value
    return {entry: value for entry, value in result.items() if value}


def scale(matrix, coefficient):
    return {entry: value * coefficient for entry, value in matrix.items() if coefficient}


def multiply(left, right):
    rows = {}
    for (i, j), value in right.items():
        rows.setdefault(i, []).append((j, value))
    output = {}
    for (i, k), value in left.items():
        for j, other in rows.get(k, ()):
            output[i, j] = output.get((i, j), 0) + value * other
    return {entry: value for entry, value in output.items() if value}


def commutator(left, right):
    return add(multiply(left, right), scale(multiply(right, left), -1))


def transpose(matrix):
    return {(j, i): value for (i, j), value in matrix.items()}


def spins(word, length):
    return tuple((word >> site) & 1 for site in range(length))


def field_energy(words, fields):
    return [sum((F(bit) - F(1, 2)) * field for bit, field in zip(word, fields))
            for word in words]


def exchange(words):
    result = {}
    for j, word in enumerate(words):
        signs = [2 * bit - 1 for bit in word]
        result[j, j] = F(sum(a * b for a, b in zip(signs, signs[1:])), 4)
        for site, (a, b) in enumerate(zip(word, word[1:])):
            if a != b:
                result[j ^ (3 << site), j] = F(1, 2)
    return {key: value for key, value in result.items() if value}


def small_vectors(fields):
    result = []
    for vector in product((-1, 0, 1), repeat=len(fields)):
        if next((v for v in vector if v), 0) != 1:
            continue
        if abs(sum(v * h for v, h in zip(vector, fields))) < 1:
            result.append(vector)
    return result


def retained(a, b, vector):
    if a == b:
        return True
    if vector is None:
        return False
    difference = tuple(i - j for i, j in zip(a, b))
    return difference == vector or tuple(-v for v in difference) == vector


def multiply_polynomial(left, right, degree):
    return [add(*(multiply(left[j], right[k - j]) for j in range(k + 1)))
            for k in range(degree + 1)]


def adjoint_polynomial(unitary, observable, degree):
    return multiply_polynomial(multiply_polynomial(unitary, observable, degree),
                               [transpose(c) for c in unitary], degree)


def basis_supports(matrix, n):
    """Unique expansion in the real signed Pauli basis X^f Z^s, via Walsh sums."""
    coefficients = {}
    for (a, b), value in matrix.items():
        flip = a ^ b
        for sign in range(1 << n):
            key = flip, sign
            phase = -1 if bin(b & sign).count('1') % 2 else 1
            coefficients[key] = coefficients.get(key, 0) + phase * value
    return [f | s for (f, s), value in coefficients.items() if value]


def interval_length(support):
    if support == 0:
        return 0
    return support.bit_length() - (support & -support).bit_length() + 1


def normal_form(fields, order):
    n = len(fields)
    dim = 1 << n
    words = [spins(b, n) for b in range(dim)]
    small = small_vectors(fields)
    assert len(small) <= 1
    vector = small[0] if small else None
    energies = field_energy(words, fields)
    field = {(j, j): h for j, h in enumerate(energies) if h}
    interaction = exchange(words)
    identity = {(j, j): F(1) for j in range(dim)}
    # Work with D+rV to avoid negative formal powers. Taylor coefficients
    # of successive conjugations are independently checked by multiplying UHU*.
    coefficients = [field, interaction] + [{} for _ in range(order - 1)]
    unitary = [identity] + [{} for _ in range(order)]
    block_checks = 0
    range_checks = 0
    retained_terms = []
    for k in range(1, order + 1):
        target = coefficients[k]
        projected = {entry: value for entry, value in target.items()
                     if retained(words[entry[0]], words[entry[1]], vector)}
        generator = {(a, b): value / (energies[a] - energies[b])
                     for (a, b), value in target.items() if (a, b) not in projected}
        assert transpose(generator) == scale(generator, -1)
        assert add(target, commutator(generator, field)) == projected
        retained_terms.append(projected)
        for matrix in (projected, generator):
            supports = basis_supports(matrix, n)
            assert all(interval_length(support) <= k + 1 for support in supports)
            range_checks += len(supports)
        transformed = [{} for _ in range(order + 1)]
        for initial, coefficient in enumerate(coefficients):
            term = coefficient
            for j in range((order - initial) // k + 1):
                place = initial + k * j
                transformed[place] = add(transformed[place], scale(term, F(1, factorial(j))))
                term = commutator(generator, term)
        coefficients = transformed
        assert coefficients[k] == projected
        assert all(transpose(c) == c for c in coefficients)
        exponential = [{} for _ in range(order + 1)]
        power = identity
        for j in range(order // k + 1):
            exponential[k * j] = scale(power, F(1, factorial(j)))
            power = multiply(generator, power)
        unitary = multiply_polynomial(exponential, unitary, order)
        actual = adjoint_polynomial(unitary, [field, interaction] + [{}] * (order - 1), order)
        assert actual == coefficients
        block_checks += (order + 1) * dim * dim
    # The truncated rotation of any outer bond is determined by how it
    # transforms X,Y,Z on its endpoint. XZ differs from Y by a scalar phase.
    endpoint_checks = 0
    for site in (0, n - 1):
        for flip, sign in ((0, 1), (1, 0), (1, 1)):
            op = {(j ^ (flip << site), j): F((-1) ** (sign * words[j][site]))
                  for j in range(dim)}
            image = adjoint_polynomial(unitary, [op] + [{}] * order, order)
            for k, coefficient in enumerate(image):
                allowed = sum(1 << t for t in range(n) if abs(t - site) <= k)
                supports = basis_supports(coefficient, n)
                assert all(support & ~allowed == 0 for support in supports)
                endpoint_checks += len(supports)
    if vector == (1, 0, -1, 0, 0):
        assert all(a == b for a, b in retained_terms[0])
        assert any(a != b for a, b in retained_terms[1])
    return block_checks, range_checks, endpoint_checks


def block_partition():
    pairs = vectors = minors = 0
    for n in (3, 4, 5):
        words = list(product((0, 1), repeat=n))
        representatives = [v for v in product((-1, 0, 1), repeat=n)
                           if next((c for c in v if c), 0) == 1]
        for v in representatives:
            vectors += 1
            partners = {w: {t for t in words if retained(w, t, v)} for w in words}
            for w, group in partners.items():
                assert 1 <= len(group) <= 2
                assert all(partners[t] == group for t in group)
                pairs += len(group)
        for a, b in combinations(representatives, 2):
            assert any(abs(a[i] * b[j] - a[j] * b[i]) >= 1
                       for i, j in combinations(range(n), 2))
            minors += 1
    return vectors, pairs, minors


def dimer_checks():
    # Build the physical open four-site Ising plus central-exchange matrix.
    # Pinch in each two-word Hamiltonian via its traceless direction, without
    # using the proposed scalar weight formula to construct the answer.
    words = [spins(i, 4) for i in range(16)]
    interaction = exchange(words)
    central = {e: value for e, value in interaction.items() if e[0] ^ e[1] in (0, 6)}
    cases = 0
    for d in (F(-47, 4), F(-1), F(-3, 8), F(0), F(1, 9), F(1), F(19)):
        fields = [F(13, 6), d / 2, -d / 2, F(-2, 11)]
        H = add(central, {(i, i): h for i, h in enumerate(field_energy(words, fields))})
        for site in (1, 2):
            Z = {(i, i): F(2 * s[site] - 1) for i, s in enumerate(words)}
            Q = {}
            for i, state in enumerate(words):
                if state[1] == state[2]:
                    Q[i, i] = Z[i, i]
                elif state[1] == 1:
                    j = i ^ 6
                    b = (H[i, i] - H[j, j]) / 2
                    z = H[i, j]
                    direction = {(i, i): b, (j, j): -b, (i, j): z, (j, i): z}
                    factor = Z[i, i] * b / (b ** 2 + z ** 2)
                    Q.update(scale(direction, factor))
            assert not commutator(H, Q)
            fast = add(Z, scale(Q, -1))
            assert not sum(value * Q.get(entry, 0) for entry, value in fast.items())
            weight = sum(value ** 2 for value in fast.values()) / 16
            expected = sum(F(w, 8) / (1 + (d + shift) ** 2)
                           for shift, w in ((-1, 1), (0, 2), (1, 1)))
            assert weight == expected
            cases += 1
    return cases


if __name__ == '__main__':
    totals = [0, 0, 0]
    for fields in ([2, 13, 98, 600, 4800], [2, 2, 23, 501, 1500],
                   [2, F(9, 4), 20, 100, 603], [2, 17, F(9, 4), 140, 911],
                   [3, 8, 50, F(221, 4), 311]):
        values = normal_form(fields, 3)
        totals = [a + b for a, b in zip(totals, values)]
    print('normal-form matrix entries, bulk Pauli supports, boundary supports:', *totals)
    print('flip vectors, block incidences, independent vector pairs:', *block_partition())
    print('exact four-site pinching checks:', dimer_checks())
    beta = F(2, 3)
    rho = 1 - beta
    assert 1 - 2 * beta == -rho                 # two small vectors
    assert 1 - 4 * rho == -rho                  # all-nonresonant squared remainder
    assert 1 - beta - 2 * rho == -rho           # a single small vector
    assert 1 - beta - 4 * rho == -3 * rho       # a direct neighbor, squared remainder
    assert F(-1, 2) < -rho                      # direct first-order L2 error
    for A in (F(1, 100), F(1, 2), F(3), F(27, 2), F(100)):
        order = (A + F(5, 6)) // rho + 1
        assert F(1, 2) + A - rho * order < -rho
    # The uniform direct gap bound squared, for every nominal Ising shift
    # at detunings on a rational grid. Other tests below include complex
    # off-diagonal errors in a nearly degenerate secondary pair.
    count = 0
    for d in (F(i, 7) for i in range(-350, 351)):
        for shift in (-1, 0, 1):
            assert 9 * (1 + (d + shift) ** 2) >= (1 + abs(d)) ** 2
            count += 1
    r = F(1, 9)
    for i in range(-60, 61):
        y = F(i, 17)
        envelope = 1 if y == 0 else min(1, 16 * r ** 2 / y ** 2)
        for h in (-r, 0, r):
            for z_real, z_imag in ((r, 0), (0, r), (r / 3, -r / 4)):
                z_squared = z_real ** 2 + z_imag ** 2
                leakage = 4 * z_squared / ((y + h) ** 2 + 4 * z_squared)
                assert 0 <= leakage <= envelope
                count += 1
    print('uniform detuning and secondary-resonance controls:', count)
    print('rate and order comparisons: PASS')
