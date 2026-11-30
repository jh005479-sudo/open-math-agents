"""Exact rational certificates for finite-copy qutrit Werner undistillability."""
from fractions import Fraction as F
from math import comb, factorial


# Each tuple lists group sizes. For degree seven, the marked row also has
# one additional site conditioned on I+3P. Other unused sites carry Q.
FIVE = (1, 1, 1, 1, 1)
FOUR = (1, 1, 1, 3)
GROUPS = {
    6: [(6,), FIVE, FOUR, (2, 2, 2), (3, 3)],
    7: [(7,), FIVE, FOUR, (1, 3, 3), (2, 5), (1, 1, 2, 2)],
    8: [(8,), FIVE, FOUR, (1, 2, 5), (2, 2, 2, 2), (2, 2, 4), (3, 5)],
    9: [FIVE, FOUR, (2, 2, 2, 2), (1, 1, 2, 5),
        (1, 8), (2, 2, 5), (3, 3, 3), (4, 5)],
}
ENDPOINTS = {6: 4458, 7: 4289, 8: 4165, 9: 4069, 10: 3993}
X = F(191, 100)


def multiply(left, right):
    out = [F(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] += a * b
    return out


def support_polynomial(degree, groups):
    if groups == FIVE:
        alpha = F(47, 100)  # qutrit five-copy bound, Tomar, Theorem 1.4
    elif len(groups) == 4:
        alpha = F(79, 160)  # dimension-uniform four-copy bound, Theorem 1.3
    else:
        assert 1 <= len(groups) <= 3
        alpha = F(1, 2)  # Bell overlap or dimension-uniform two/three-copy theorem
    poly = [F(1)]
    for h in groups:
        factor = [F(comb(h, j)) for j in range(h + 1)]
        factor[h] -= alpha * 3**h
        poly = multiply(poly, factor)
    if degree == 7 and groups == (1, 1, 2, 2):
        poly = multiply(poly, [1, 4])
    assert len(poly) <= degree + 1
    return poly + [F(0)] * (degree + 1 - len(poly))


def solve(matrix, target):
    """Rational elimination. Positivity and every polynomial coefficient are rechecked."""
    size = len(target)
    assert len(matrix) == size and all(len(row) == size for row in matrix)
    augmented = [row[:] + [v] for row, v in zip(matrix, target)]
    for j in range(size):
        p = next(i for i in range(j, size) if augmented[i][j])
        augmented[j], augmented[p] = augmented[p], augmented[j]
        pivot = augmented[j][j]
        augmented[j] = [u / pivot for u in augmented[j]]
        for i in range(size):
            if i != j:
                scale = augmented[i][j]
                augmented[i] = [u - scale*v for u, v in zip(augmented[i], augmented[j])]
    return [row[-1] for row in augmented]


def check_majorant(coefs, tail):
    """Prove coefs minus a positive combination of valid rows is componentwise >=0."""
    degree = len(coefs) - 1
    rows = [support_polynomial(degree, g) for g in GROUPS[degree]]
    tight = [s for s in range(1, degree + 1) if s != 2]
    matrix = [[row[s] for row in rows] for s in tight]
    weights = solve(matrix, [coefs[s] for s in tight])
    assert all(w >= 0 for w in weights)
    residual = [value - sum(w*row[s] for w, row in zip(weights, rows))
                for s, value in enumerate(coefs)]
    assert all(value >= 0 for value in residual[1:])
    gap = residual[0] - tail
    assert gap > 0
    return gap


def bernstein_controls(x, degree):
    """Degree-(degree-1) Bernstein coefficient vectors in t=degree/n."""
    columns = [[F(1)] * degree]
    for s in range(1, degree + 1):
        power = [(-x)**s / factorial(s)]
        for j in range(1, s):
            power = multiply(power, [1, -F(j, degree)])
        control = []
        for k in range(degree):
            control.append(sum(power[j] * F(comb(k, j), comb(degree-1, j))
                               for j in range(min(k+1, len(power)))))
        columns.append(control)
    return list(zip(*columns))


def main():
    for n, numerator in ENDPOINTS.items():
        alpha = F(numerator, 10000)
        degree = min(9, n)
        coefs = [comb(n, s) * (1-3*alpha)**s for s in range(degree + 1)]
        assert n == degree or n == 10  # only the nonnegative s=10 term is dropped
        gap = check_majorant(coefs, F(0))
        assert alpha >= F(1, 3) + X / (3*n)
        print(f"n={n}, alpha={alpha}, normalized margin > {int(gap*10**6)}/1000000")

    tail = 2 * X**11 / factorial(11) / (1 - X**2 / (12*13))
    margins = [check_majorant(control, tail) for control in bernstein_controls(X, 9)]
    assert min(margins) > F(3, 1000)
    for k, gap in enumerate(margins):
        print(f"Bernstein control {k}: margin > {int(gap*10**6)}/1000000")
    print("PASS: 5 fixed-copy and 9 uniform rational certificates")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks execute.")
    main()
