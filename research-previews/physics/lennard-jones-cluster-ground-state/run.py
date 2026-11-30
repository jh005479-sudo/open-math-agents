"""Exact polynomial stability certificates for free 3D Lennard-Jones clusters."""
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, product
from math import comb, gcd, lcm
import json


LENGTH = Fr(13, 10)
COEFFICIENT_SCALE = 10**6
# Each row holds a target size (0 for the uniform bound), an offset, and
# the degree-36 Bernstein coefficients in units of 1/10^6.
CERTIFICATES = (
    (0, Fr("0"), (
        -1501924, 9174792, -66034089, 333230743, -1307503076, 4003130376, -9656266962,
        18186351609, -25911130162, 25270626218, -9875515182, -17589104864, 44037782894,
        -57071443623, 57860814942, -58817730095, 67166144017, -76149170817, 75245735058,
        -64856736131, 56242614743, -58434155501, 68379293305, -75145278650, 70594033460,
        -55452749874, 36415512745, -20069209177, 9310122563, -3621047451, 1190470540,
        -311578904, 81940828, -427734, 15983687, 15917745, 18303501,
    )),
    (13, Fr("0.32428826"), (
        -265210239, 1590134748, -6400289844, 18268585162, -36524192893, 48474982483,
        -35222764042, -4479404436, 43230294237, -48006093196, 12814227377, 32227911645,
        -47433287772, 21049650714, 22542180475, -49551096974, 48508014096, -34671633715,
        28578089336, -35760538191, 46283437863, -48633400295, 40122792543, -26254812287,
        13729707334, -5771108316, 1978860608, -603918097, 207289833, -91928054, 46204530,
        -16016166, 8687196, 1601040, 3878786, 3870760, 4294494,
    )),
    (38, Fr("0.10306741"), (
        145561632, -954389324, 4533534218, -15040058752, 33731973627, -48449965098, 37327572084,
        3100850710, -43413207269, 48753440408, -15149017487, -28030650043, 49539454816,
        -44268893050, 30557926138, -26521348742, 34243234192, -44353757805, 49411053171,
        -49851197556, 49343880873, -48979189941, 46515173131, -40015448931, 30139747006,
        -19612812211, 10962242462, -5253562680, 2154451299, -749005166, 225245006, -50634428,
        16410806, 4116551, 7061679, 7553317, 8372148,
    )),
    (55, Fr("0.04203211"), (
        373727459, -524957431, -1575327674, 11268420998, -31082111748, 48548535818,
        -39934230976, -1464415138, 45415778480, -48239616587, 3173804052, 45127468626,
        -47350544232, 3520201786, 41075370758, -49551476075, 29268006214, -13056315468,
        18903611567, -37207550202, 49734030331, -49838566581, 42901731873, -35668725498,
        29728457091, -23659155719, 16807630404, -10240479892, 5256723343, -2249564099,
        806683314, -230045874, 63659208, -3017096, 10868577, 9869386, 11189127,
    )),
    (100, Fr("0.02199618"), (
        445287960, -2013443245, 6496422586, -13905801764, 18148316488, -9610206724,
        -13027785899, 35600363394, -38058379193, 14725576922, 18207130372, -38753416553,
        40480810199, -34553953590, 33388672137, -38047023406, 41779431630, -40983237574,
        39078226315, -40809536387, 45732359766, -48854703895, 45753475136, -36507182833,
        24657420849, -14135670257, 6891272924, -2866384264, 1023728086, -310223388, 88914930,
        -13944144, 11660078, 7779444, 10053375, 11198991, 12601810,
    )),
)


def primitive(poly):
    """Trim a polynomial and divide out a positive integer common factor."""
    while poly and poly[-1] == 0:
        poly.pop()
    if not poly:
        return []
    common = gcd(*poly)
    return [v//common for v in poly]


def integer_coefficients(poly):
    common = lcm(*(v.denominator for v in poly))
    return primitive([int(v*common) for v in poly])


def negative_remainder(a, b):
    """Negative Euclidean remainder, up to multiplication by a positive number."""
    work = a[:]
    while len(work) >= len(b):
        factor = work[-1] if b[-1] > 0 else -work[-1]
        work = [v*abs(b[-1]) for v in work]
        offset = len(work)-len(b)
        for j, value in enumerate(b):
            work[offset+j] -= factor*value
        work = primitive(work)
    return [-v for v in work]


def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(x != y for x, y in zip(signs, signs[1:]))


def positive_on_half_line(poly):
    """Sturm counts the positive roots, using zero and positive infinity."""
    a = integer_coefficients(poly)
    assert a[0] > 0 and a[-1] > 0
    b = primitive([i*a[i] for i in range(1, len(a))])
    zero, infinity = [a[0]], [a[-1]]
    while b:
        zero.append(b[0])
        infinity.append(b[-1])
        a, b = b, negative_remainder(a, b)
    roots = variations(zero)-variations(infinity)
    assert roots == 0
    return variations(zero), variations(infinity)


def certificate(c, b, offset):
    degree = len(b)-1
    # x=(r/c)^2. Clear the positive factor c^12*x^6*(1+x)^(degree+3).
    gap = [Fr(0)]*(degree+10)
    for j in range(degree+4):
        v = comb(degree+3, j)
        gap[j] += v
        gap[j+3] -= 2*c**6*v
        gap[j+6] += offset*c**12*v
    for j, val in enumerate(b):
        gap[degree-j+6] -= c**12*comb(degree, j)*val

    # Transform of (1+x)^(-ell), omitting pi^2*c^3*exp(-z), z=c|k|.
    factors = [None, None, [Fr(1)]]
    for ell in range(2, degree+3):
        q = factors[-1]
        next_q = [(2*ell-3-i)*v/(2*ell) for i, v in enumerate(q)] + [Fr(0)]
        for i, v in enumerate(q):
            next_q[i+1] += v/(2*ell)
        factors.append(next_q)

    fourier = [Fr(0)]*(degree+2)
    for j, val in enumerate(b):
        power = degree-j
        for k in range(power+1):
            # Expand x^power=((1+x)-1)^power in the rational numerator.
            coefficient = val*comb(degree, j)*comb(power, k)*(-1)**(power-k)
            for i, v in enumerate(factors[degree+3-k]):
                fourier[i] += coefficient*v
    return positive_on_half_line(gap), positive_on_half_line(fourier)


def energy_witness():
    # Coordinates have denominator 10^12 in pair-equilibrium length units.
    shell = (691275895509, 694010925587, 695693404421, 1394776548410)
    coordinates = []
    for census in product(range(-2, 3), repeat=3):
        norm = sum(v*v for v in census)
        if norm not in (1, 3, 5):
            continue
        point = []
        for v in census:
            if v == 0:
                point.append(0)
            else:
                index = {1: 0, 3: 1, 5: 2}[norm] + int(norm == 5 and abs(v) == 2)
                point.append(shell[index] if v > 0 else -shell[index])
        coordinates.append(tuple(point))
    assert len(set(coordinates)) == len(coordinates) == 38
    distances = Counter(sum((x-y)**2 for x, y in zip(a, b)) for a, b in combinations(coordinates, 2))
    assert 0 not in distances and sum(distances.values()) == 703
    energy = Fr(0)
    for sq, count in distances.items():
        inverse_sixth = Fr(10**24, sq)**3
        energy += count*(inverse_sixth**2-2*inverse_sixth)
    return energy


def main():
    simple = [-22, 46, -91, 35, 13, 27]
    print("six-coefficient check", certificate(Fr(1), simple, Fr(0)))
    bound38 = None
    for n, offset, raw in CERTIFICATES:
        b = [Fr(v, COEFFICIENT_SCALE) for v in raw]
        assert len(b) == 37 and offset >= 0
        counts = certificate(LENGTH, b, offset)
        if n == 0:
            assert offset == 0 and b[-1]/2 == Fr("9.1517505")
            print("uniform stability constant ceiling", str(b[-1]/2), "variations", counts)
        else:
            lower = -n*b[-1]/2-comb(n, 2)*offset
            print("size", n, "lower bound", str(lower), "variations", counts)
            if n == 38:
                bound38 = lower
    upper = Fr("-173.928426590628")
    assert energy_witness() < upper and bound38 == Fr("-231.52720123")
    print(json.dumps({"interval": [str(bound38), str(upper)]}))


if __name__ == "__main__":
    main()
