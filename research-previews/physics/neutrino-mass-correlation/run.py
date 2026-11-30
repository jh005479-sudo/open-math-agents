"""Offline copula sensitivity benchmark for the four-isotope Figure 1 dataset."""
import json
import math

import numpy as np
from numpy.polynomial.hermite import hermgauss
from numpy.polynomial.legendre import leggauss


# Figure 1 of Shickele, Jokiniemi, Belley & Holt, arXiv:2606.09288v1,
# CC BY 4.0. These vertices are clipped to the published axes and rescaled.
CURVES = (
    # Ge: rate in 10^-28 yr^-1 and published -2 log likelihood
    (
        (0.0000000, 0.0702969), (0.9897743, 0.0616976), (1.9795492, 0.0614297),
        (2.9860996, 0.0693578), (4.0262011, 0.0858773), (5.1166311, 0.1118895),
        (6.2573878, 0.1481890), (7.4652484, 0.1962554), (8.7402125, 0.2571769),
        (10.0990555, 0.3329711), (11.5417774, 0.4249666), (13.1019306, 0.5369194),
        (14.7795145, 0.6707054), (16.5745290, 0.8280156), (18.5205265, 1.0136424),
        (20.6342825, 1.2313260), (22.9493480, 1.4868435), (25.4825000, 1.7844258),
        (28.2840649, 2.1324309), (31.4043714, 2.5397421), (34.9440731, 3.0224508),
        (39.0038266, 3.5975348), (43.7513890, 4.2922458), (49.3712951, 5.1374114),
        (55.9138726, 6.1444886), (62.9093979, 7.2444155), (69.6029578, 8.3200586),
        (75.7429149, 9.3304225), (81.4299243, 10.2905727), (86.8317446, 11.2275698),
        (92.1161337, 12.1699302), (97.4676267, 13.1508403), (103.1546362, 14.2208161),
        (109.8985233, 15.5187575), (124.5102799, 18.3407681), (128.5532573, 19.0865414),
        (131.8413216, 19.6669372), (133.8287354, 20.0000000),
    ),
    # Mo: rate in 10^-28 yr^-1 and published -2 log likelihood
    (
        (0.0000000, 0.0813440), (68.9405271, 0.1303034), (142.8647062, 0.1911888),
        (222.6031469, 0.2652765), (308.9864578, 0.3538723), (405.3370738, 0.4610752),
        (500.0000000, 0.5732295),
    ),
    # Te: rate in 10^-28 yr^-1 and published -2 log likelihood
    (
        (0.0000000, 0.1084311), (19.5737768, 0.0583055), (28.7658821, 0.0437181),
        (36.7143499, 0.0391707), (44.0139628, 0.0431149), (50.8810057, 0.0549546),
        (57.4776929, 0.0745049), (63.8580958, 0.1016077), (70.0762844, 0.1362129),
        (76.1863310, 0.1784339), (82.2423058, 0.2285854), (88.2442100, 0.2866502),
        (94.1920429, 0.3525537), (100.1398758, 0.4268862), (106.0336375, 0.5089211),
        (111.9814697, 0.6001923), (117.9293026, 0.6999816), (123.9312068, 0.8092784),
        (129.9871822, 0.9282534), (136.0972282, 1.0570505), (142.2613462, 1.1957883),
        (148.4795347, 1.3445609), (154.8058657, 1.5048475), (161.2403398, 1.6769242),
        (167.7288846, 1.8594847), (174.3796431, 2.0558019), (181.1385441, 2.2646010),
        (188.0055870, 2.4860717), (195.0348443, 2.7222404), (202.1722434, 2.9715583),
        (209.4718562, 3.2361708), (216.9336828, 3.5164354), (224.5036520, 3.8105732),
        (232.2358348, 4.1209450), (240.0761595, 4.4456591), (248.0246274, 4.7849186),
        (256.0812371, 5.1389658), (264.2459893, 5.5080931), (272.4648127, 5.8901060),
        (280.6836362, 6.2826033), (288.9024596, 6.6856657), (297.1212831, 7.0994475),
        (305.2860353, 7.5213467), (313.3967163, 7.9514433), (321.3992554, 8.3868963),
        (329.2936513, 8.8276654), (337.0799054, 9.2737436), (344.7580164, 9.7251481),
        (352.2739142, 10.1786070), (359.6816696, 10.6372914), (366.9812825, 11.1012338),
        (374.1727535, 11.5704595), (381.2560813, 12.0449810), (388.2312673, 12.5247918),
        (395.0983102, 13.0098624), (401.8572112, 13.5001357), (408.5620410, 13.9996054),
        (415.1587282, 14.5042872), (421.7013443, 15.0183352), (428.1898890, 15.5419068),
        (434.6243625, 16.0751343), (441.0047654, 16.6181230), (447.3310965, 17.1709484),
        (453.6574275, 17.7385698), (459.9296879, 18.3163421), (466.2019477, 18.9094258),
        (472.4742081, 19.5181704), (477.3117672, 20.0000000),
    ),
    # Xe: rate in 10^-28 yr^-1 and published -2 log likelihood
    (
        (0.0000000, 0.0342707), (1.8254704, 0.2285872), (3.7202617, 0.4475473),
        (5.6843752, 0.6929332), (7.7178102, 0.9665573), (9.8205668, 1.2702578),
        (12.0157528, 1.6095826), (14.2802598, 1.9831989), (16.6140889, 2.3930026),
        (19.0403468, 2.8453249), (21.5590334, 3.3428317), (24.1470416, 3.8832481),
        (26.8274786, 4.4736830), (29.6003449, 5.1168080), (32.4656393, 5.8152829),
        (35.4233632, 6.5717461), (38.4966230, 7.3951363), (41.6623115, 8.2822601),
        (44.9435366, 9.2425494), (48.3171904, 10.2721472), (51.8063802, 11.3809521),
        (55.4111059, 12.5721840), (59.1313676, 13.8489954), (62.9902730, 15.2228397),
        (66.9647144, 16.6889409), (71.0777989, 18.2591970), (75.3064193, 19.9280890),
        (75.4828662, 20.0000000),
    ),
)


PHASE_SPACE = (2.363, 15.92, 14.22, 14.58)  # units of 10^-15 yr^-1
MATRIX_RANGES = ((2.09, 3.09), (1.80, 3.96), (1.52, 2.40), (1.08, 1.90))
ELECTRON_MASS_IN_MILLIELECTRONVOLTS = 510998950.69  # meV (millielectronvolts)


def profile(curve):
    rates, twice_nll = np.array(curve).T
    nll = (twice_nll - min(twice_nll)) / 2
    tail_slope = (nll[-1] - nll[-2]) / (rates[-1] - rates[-2])
    assert tail_slope > 0
    return rates, nll, tail_slope


def likelihood(rate, params, tail_multiplier):
    rates, nll, slope = params
    at_rate = np.interp(rate, rates, nll)
    at_rate += tail_multiplier * slope * np.maximum(0, rate - rates[-1])
    return np.exp(-at_rate)


def single_limit(params, tail_multiplier):
    """Integrate piecewise exponentials, including the unbounded final ray."""
    rates, nll, tail_slope = params
    lengths = np.diff(rates)
    slopes = np.diff(nll) / lengths
    areas = [math.exp(-y) * (-math.expm1(-s*d) / s if s else d)
             for y, s, d in zip(nll, slopes, lengths)]
    final_slope = tail_slope * tail_multiplier
    tail_area = math.exp(-nll[-1]) / final_slope
    total = math.fsum(areas) + tail_area
    remaining = 0.9 * total
    for x, y, s, area in zip(rates, nll, list(slopes) + [final_slope], areas + [tail_area]):
        if remaining <= area:
            local = remaining * math.exp(y)
            rate90 = x + (-math.log1p(-s * local) / s if s else local)
            return rate90, tail_area / total
        remaining -= area
    raise ArithmeticError("could not locate rate quantile")


def rates_per_mass_squared(uniform):
    for psf, (low, high) in zip(PHASE_SPACE, MATRIX_RANGES):
        matrix = low + (high - low) * uniform
        yield math.log(2) * 1.27**4 * psf * 1e13 * (matrix / ELECTRON_MASS_IN_MILLIELECTRONVOLTS)**2


def quadratures(order):
    nodes, weights = leggauss(order)
    uniform = (1 + nodes) / 2
    marginal_rates = list(rates_per_mass_squared(uniform))
    # hermgauss integrates e^(-x^2). The shared/private standard
    # normals are sqrt(2)*x and sqrt(2)*y. For rho=1/2 their normalized
    # sum is x+y. Phi(x+y) is the conditional uniform-quantile argument.
    nodes_h, weights_h = hermgauss(order)
    normal = np.fromiter((0.5 * math.erfc(-(x+y)/math.sqrt(2))
                         for x in nodes_h for y in nodes_h), dtype=float).reshape(order, order)
    return weights / 2, marginal_rates, weights_h / math.sqrt(math.pi), list(rates_per_mass_squared(normal))


def percentile(masses, values):
    areas = (values[:-1] + values[1:]) * np.diff(masses) / 2
    cumulative = np.concatenate(([0.0], np.cumsum(areas)))
    target = 0.9 * cumulative[-1]
    i = np.searchsorted(cumulative, target) - 1
    width = masses[i+1] - masses[i]
    # Invert the integral of the linear interpolant on the quantile cell.
    a = values[i]
    b = (values[i+1] - a) / width
    rest = target - cumulative[i]
    return masses[i] + 2 * rest / (a + math.sqrt(a*a + 2*b*rest))


def quantiles(order, step, tail_multiplier):
    uniform_w, marginal_rates, normal_w, half_rates = quadratures(order)
    profiles = [profile(curve) for curve in CURVES]
    masses = np.linspace(0.0, 700.0, round(700/step)+1)
    posterior = np.empty((3, len(masses)))
    for k, m in enumerate(masses):
        mass2 = m*m
        marginals = [likelihood(r*mass2, pars, tail_multiplier)
                     for r, pars in zip(marginal_rates, profiles)]
        posterior[0, k] = math.prod(np.dot(f, uniform_w) for f in marginals)
        posterior[2, k] = np.dot(np.prod(marginals, axis=0), uniform_w)
        conditional_product = np.ones(order)
        for rates, params in zip(half_rates, profiles):
            conditional_values = likelihood(rates*mass2, params, tail_multiplier)
            conditional_product *= np.einsum("ij,j->i", conditional_values, normal_w)
        posterior[1, k] = np.dot(conditional_product, normal_w)
    return [percentile(masses, row) for row in posterior]


def main():
    for multiplier in (1, 2):
        for label, curve, reference in zip(("Ge", "Mo", "Te", "Xe"), CURVES,
                                           (1.9e26, 1.8e24, 3.8e25, 3.0e26)):
            rate, tail_fraction = single_limit(profile(curve), multiplier)
            half_life = math.log(2)*1e28/rate
            if multiplier == 1:
                assert format(half_life, ".1e") == format(reference, ".1e")
            print(f"{label} tail={multiplier}: Gamma90={rate:.8f}, "
                  f"T90={half_life:.7e} yr, "
                  f"fraction beyond graph={tail_fraction:.8f}")
    result = {}
    fine_by_tail = []
    for multiplier in (1, 2):
        coarse = quantiles(64, 0.25, multiplier)
        fine = quantiles(128, 0.0625, multiplier)
        fine_by_tail.append(fine)
        print(f"tail={multiplier} coarse={[float(a) for a in coarse]} fine={[float(a) for a in fine]}")
        assert max(abs(a-b) for a,b in zip(coarse, fine)) < 0.0005
        result[f"tail_multiplier_{multiplier}"] = {
            "q90_meV": [round(float(v), 4) for v in fine],
            "q90_rho1_minus_rho0_meV": round(float(fine[2]-fine[0]), 4),
        }
    result["doubling_change_meV"] = [round(float(b-a), 7)
                                     for a,b in zip(*fine_by_tail)]
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
