"""Arithmetic and independent finite-frequency diagnostics for the Kerr note."""
from fractions import Fraction as Q
from math import comb, sqrt


def add(*polynomials):
    result = [0] * max(map(len, polynomials))
    for polynomial in polynomials:
        for j, value in enumerate(polynomial):
            result[j] += value
    return result


def scale(poly, value):
    return [value * a for a in poly]


def product(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for j, value in enumerate(a):
        for k, other in enumerate(b):
            result[j + k] += value * other
    return result


def derivative(poly):
    return [j * value for j, value in enumerate(poly) if j]


def integral(poly):
    return sum(Q(value, j + 1) for j, value in enumerate(poly))


def reflected(poly):
    return [(-1)**k * sum(comb(j, k) * poly[j] for j in range(k, len(poly)))
            for k in range(len(poly))]


def jacobi_normalized(ell):
    # F(2-ell, ell+3; 3; x).
    coeff = [Q(1)]
    for j in range(ell - 2):
        coeff.append(coeff[-1] * Q((2 - ell + j) * (ell + 3 + j), (3 + j) * (1 + j)))
    return coeff


def exact_checks():
    g = [0, 1, -1]
    g2 = product(g, g)
    rows = 0
    for ell in range(2, 21):
        parity = (-1)**ell
        angular = ell * (ell + 1)
        C = angular * (angular - 2)
        J = jacobi_normalized(ell)
        P = product(g2, J)
        dP = derivative(P)
        assert reflected(P) == scale(P, parity)
        assert not any(add(product(g, derivative(dP)), product([-1, 2], dP),
                           scale(P, angular - 2)))
        assert integral(product(g, product(J, J))) == Q(4, C)
        for outer, inner in ((Q(8, 5), Q(2, 5)), (Q(14, 5), Q(6, 5)),
                             (Q(21, 20), Q(19, 20))):
            mass, gap = (outer + inner) / 2, outer - inner
            hm, hp = 4 * mass * inner / gap, 4 * mass * outer / gap
            K = [hm, 4 * inner, 2 * gap]
            S = [-6 * inner, -6 * gap]
            integral_raw = integral(add(product(product(J, K), dP),
                                        product(product(S, P), J)))
            b = -parity * integral_raw / 2    # d R_l/d(i omega)
            assert b == 4 * parity * mass / C
            cB, cA = -C / (2 * hm), C / (2 * hp)
            t = -parity * mass / outer
            tleft = parity * mass / inner
            residue = -parity * C * gap**2 / (16 * mass * outer * inner)  # (i omega) R_r
            assert parity == tleft + cB * b
            assert residue == parity * cA - cB * t
            assert t * tleft - residue * b == -1
            assert inner / outer == t*t - (2 * hm * residue / C)**2
            rows += 1
    print(f"Exact polynomial, variation, determinant and flux checks: {rows} mode/geometry cases")


def angular_eigenvalue(ell, c):
    # Galerkin approximation in the normalized order-two associated Legendre basis.
    modes = list(range(2, ell + 13))
    origin = ell - 2
    diagonal = [6 - l * (l + 1) for l in modes]
    off = [sqrt(((l+1)**2 - 4) / ((2*l+1) * (2*l+3))) for l in modes]

    def cos(theta):
        return [(off[k-1] * theta[k-1] if k else 0) +
                (off[k] * theta[k+1] if k+1 < len(theta) else 0)
                for k in range(len(theta))]

    vec = [float(k == origin) for k in range(len(modes))]
    for _ in range(9):
        first = cos(vec)
        second = cos(first)
        correction = [c*c*v - 4*c*w for v, w in zip(second, first)]
        eigen = diagonal[origin] + correction[origin]
        vec = [1.0 if k == origin else v/(eigen - diagonal[k])
               for k, v in enumerate(correction)]
    return eigen


def frobenius(parameters, large_root):
    alpha, beta, gamma, delta, eps = parameters
    sigma = 1 - gamma if large_root else 0
    previous, coeff = 0j, 1 + 0j
    value, deriv = 0j, 0j
    # Independent converging series at x=1/2 or y=1/2, with leading term 1.
    z = 0.5
    power = z**sigma
    for j in range(160):
        exponent = sigma + j
        value += coeff * power
        deriv += exponent * coeff * power / z
        numerator = (exponent*(exponent-1-beta)-eps)*coeff - (
            alpha*(exponent-1)+delta)*previous
        following = numerator / ((exponent+1)*(exponent+gamma))
        coeff, previous = following, coeff
        power *= z
    return value, deriv


def det(col, other):
    return col[0]*other[1] - col[1]*other[0]


def connection(ell, outer, inner, omega):
    M, gap = (outer+inner)/2, outer-inner
    c = sqrt(outer*inner) * omega
    u = 1j*omega
    alpha, beta = 2*gap*u, 2+4*inner*u
    gamma = -1+4*M*inner/gap*u
    delta, eps = -6*gap*u, -angular_eigenvalue(ell, c)+c*c+4-6*inner*u
    pars = (alpha, beta, gamma, delta, eps)
    tilde = (-alpha, beta+2*alpha, -(alpha+beta+gamma), -delta, eps+delta)
    Bl, Br = (frobenius(pars, large) for large in (False, True))
    def in_x(large):
        y, dy = frobenius(tilde, large)
        return y, -dy
    Ar, Al = in_x(False), in_x(True)
    W = det(Bl, Br)
    return (det(Ar, Br)/W, det(Bl, Ar)/W*u, det(Al, Br)/W/u, det(Bl, Al)/W)


def finite_frequency_checks():
    ran = 0
    for ell in (2, 3, 4):
        for outer, inner in ((1.6, 0.4), (1.3, 0.7)):
            p = (-1)**ell
            C = (ell-1)*ell*(ell+1)*(ell+2)
            M = (outer+inner)/2
            target = (-p*M/outer, -p*C*(outer-inner)**2/(16*M*outer*inner),
                      4*p*M/C, p*M/inner)
            # Re parts are even. Symmetric sampling suppresses the linear error.
            max_error = 0
            for w in (0.002, 0.001, 0.0005):
                with_pos = connection(ell, outer, inner, w)
                with_neg = connection(ell, outer, inner, -w)
                errors = []
                for c, neg, expected in zip(with_pos, with_neg, target):
                    assert abs(c - neg.conjugate()) < 1.e-10 * max(1, abs(c))
                    errors.append(abs((c+neg)/2-expected)/abs(expected))
                max_error = max(errors)
                ran += 1
            print(f"ell={ell}, radii=({outer},{inner}), final relative discrepancy {max_error:.3g}")
            assert max_error < 0.001
    print(f"Finite-frequency diagnostics: {ran} paired frequencies, four entries per pair")


if __name__ == "__main__":
    exact_checks()
    finite_frequency_checks()
