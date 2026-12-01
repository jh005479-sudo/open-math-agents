"""Exact checks of the example moments, energies, and threshold comparison."""
from fractions import Fraction as Q
from math import factorial


def integral(power, rate):
    """Integral of r**power * exp(-rate*r) for r >= 0."""
    return Q(factorial(power), 1) / rate ** (power + 1)


def check_slice(charge, cusp):
    a, c = charge, cusp
    rate = 2 * (a - c)
    inverse_radius = integral(1, rate) / integral(2, rate)
    assert inverse_radius == a - c
    laplace_ratio = 4 * c**2 + 4 * c * inverse_radius
    assert laplace_ratio == 4 * a * c
    scalar_inverse = a**2 / 2 + laplace_ratio / 4
    removal_energy = a**2 / 2
    inferred_correction = removal_energy + scalar_inverse
    ionic_shift = (a-c)**2 / 2 - a * inverse_radius + a**2 / 2
    assert ionic_shift == c**2 / 2
    bounded_pair = (a**2 + c**2 + (a-c)**2) / 2
    direct = ionic_shift + 2*c*inverse_radius + bounded_pair + c**2 / 2
    assert direct == inferred_correction == a*a + a*c


def main():
    trials = 0
    for m in range(1, 13):
        for n in range(1, 13):
            for j in range(1, 7):
                a = Q(m, n)
                check_slice(a, a*j/7)
                trials += 1
    print(f"{trials} rational interacting slice comparisons passed")
    for n in range(1, 15):
        for a in (Q(1, 3), Q(1), Q(7, 4), Q(13, 2)):
            energy = -n*a*a/2
            ion = -(n-1)*a*a/2
            assert energy - ion == -a*a/2
            assert (n-1)*(a*a/2 - a*integral(1,2*a)/integral(2,2*a)) == ion
    print("56 independent-particle energy and conditional-potential checks passed")
    charge = Q(4)
    rate = 2 * charge
    inverse_radius_squared = integral(0, rate) / integral(2, rate)
    assert inverse_radius_squared == 2 * charge**2
    positive_external_cost = 2 * Q(1, 16) * inverse_radius_squared / 4
    trial_bound = -charge**2 + charge + positive_external_cost
    threshold_lower_bound = -charge**2 / 2
    assert trial_bound == -11 < -8 == threshold_lower_bound
    print("Critical Kato example: two-electron trial bound -11, essential threshold at least -8")


if __name__ == "__main__":
    main()
