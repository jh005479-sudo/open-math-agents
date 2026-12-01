"""Integer and rational controls for the marked-Rayleigh critical-window calculation."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, isqrt, prod

DEN = 1 << 384


class Interval:
    """Endpoints are integers in units of 2^-384; every operation rounds outward."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo = lo
        self.hi = hi

    @classmethod
    def number(cls, n, d=1):
        assert d > 0
        return cls(n*DEN//d, -((-n*DEN)//d))

    def __add__(self, other):
        if isinstance(other, int):
            return Interval(self.lo+other*DEN, self.hi+other*DEN)
        return Interval(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other,int):
            a,b = self.lo*other,self.hi*other
            return Interval(min(a,b),max(a,b))
        products = (self.lo*other.lo, self.lo*other.hi,
                    self.hi*other.lo, self.hi*other.hi)
        return Interval(min(products)//DEN,-((-max(products))//DEN))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other,int):
            assert other > 0
            return Interval(self.lo//other,-((-self.hi)//other))
        assert other.lo > 0
        inv = Interval(DEN**2//other.hi,-((-DEN**2)//other.lo))
        return self * inv

    def sqrt(self):
        assert self.lo >= 0
        upper = isqrt(self.hi*DEN)
        return Interval(isqrt(self.lo*DEN),upper+(upper*upper < self.hi*DEN))

    def square(self):
        a,b = self.lo**2,self.hi**2
        low = 0 if self.lo <= 0 <= self.hi else min(a,b)
        return Interval(low//DEN, -((-max(a,b))//DEN))


def with_remainder(value, term):
    radius = max(abs(term.lo), abs(term.hi))
    return value + Interval(-radius, radius)


def arctan_reciprocal(d):
    x = Interval.number(1, d)
    factor = -x.square()
    power = x
    total = x
    for k in range(1, 270):
        power = power * factor
        total += power / (2*k + 1)
    return with_remainder(total, power * factor / 541)


PI = 16*arctan_reciprocal(5) - 4*arctan_reciprocal(239)
ROOT_PI = PI.sqrt()
QUARTER = Interval.number(1, 4)
ONE = Interval.number(1)


def tails(a):
    """Gaussian and erfc tails E=exp(-a^2), H=sqrt(pi)*erfc(a)."""
    assert 0 <= a.lo <= a.hi <= 5*DEN//4
    factor = -a.square()
    term = ONE
    exponential = ONE
    integral = ONE
    for k in range(1, 66):
        term = term * factor / k
        exponential += term
        integral += term / (2*k+1)
    omitted = term * factor / 66
    exponential = with_remainder(exponential, omitted)
    integral = a * with_remainder(integral, omitted / 133)
    return exponential, ROOT_PI - 2*integral


def flux_identity():
    comparisons = 0
    for q in range(1, 10):
        for c in range(1, q + 1):
            for k in range(max(0, 2 * c - 1 - q), c):
                d = c - k
                ell = q - k
                j = 2 * d - 1
                assert 1 <= j <= ell
                assignment_count = comb(q, k) * comb(ell, j)
                old_factor = F(factorial(j - 1),
                               factorial(d - 1) * factorial(d) * 2 ** (j - 1))
                new_factor = F(comb(2 * d - 2, d - 1), d * 4 ** (d - 1))
                assert old_factor == new_factor
                radii = [F(2 * i + 3, i + ell + 2) for i in range(ell)]
                S = sum(radii)
                marked_squares = sum(r ** 2 for r in radii[:j])
                marked_sum = sum(radii[:j])
                for a, tau in ((F(1, 4), F(7, 3)), (F(4, 3), F(3, 5)), (F(11, 6), F(109))):
                    T = tau + ell
                    B = (1 - j / T) * marked_squares + marked_sum ** 2 / T
                    scale = assignment_count * (T / tau) ** 2 * S * B
                    old = scale * old_factor * 2 * a ** (2 * d + 1)
                    old *= prod(2 * r for r in radii) / prod(radii[:j])
                    marks = (2 * a) ** j * prod(2 * r for r in radii[j:])
                    new = scale * new_factor * 2 * a ** 2 * marks
                    assert old == new
                    old_exponent = -T * a * a - S * S / tau - sum(r * r for r in radii)
                    new_exponent = -(S - tau * a) ** 2 / tau - sum((a + r) ** 2 for r in radii)
                    assert old_exponent == new_exponent
                    comparisons += 1
    return comparisons


def endpoints():
    # At c=q only one J survives. Integrating its positive residual gives
    # int r^3 exp[-(1+1/tau)r^2] dr=1/[2(1+1/tau)^2].
    # The remaining positive integral is q int t exp[-(tau+1)t](1-exp(-t))^(q-1) dt.
    # Independently, m=s means E(1-exp(-G/tau))^q with G exponential(1).
    comparisons = 0
    for q in range(1, 19):
        for tau in (F(2, 7), F(1), F(13, 5), F(43), F(1001, 3)):
            p = factorial(q) / prod(tau + i for i in range(1, q + 1))
            derivative = p * sum(1 / (tau + i) for i in range(1, q + 1))
            marked = q * sum(F((-1) ** k * comb(q - 1, k)) / (tau + 1 + k) ** 2
                             for k in range(q))
            assert marked == derivative
            comparisons += 1
    # At c=1 the unique J can be any positive index. After integrating
    # 2*a^3 exp[-(q+tau)a^2] in a, its radius factor contributes R_j*S.
    for q in range(1, 19):
        radii = [F(i + 1, i + q) for i in range(q)]
        tau = F(q + 7, q + 3)
        T = tau + q
        S = sum(radii)
        marked = sum((T / tau) ** 2 * S * r / T ** 2 for r in radii)
        assert marked == S ** 2 / tau ** 2
        comparisons += 1
    return comparisons


def variance_and_normalization():
    comparisons = 0
    for a, u, E in product((F(1, 7), F(4, 5), F(11, 4), F(13)),
                           (F(1, 16), F(2, 7), F(5, 8)),
                           (F(1, 9), F(2, 7), F(13, 15))):
        t = u / a
        D = t + E
        kappa = 1 - E + a * u
        rho = t / (1 + t)
        mu_prime = 2 * (u + a * E)
        B_j = a * E - 2 * a * a * u
        A_j = a * u - a * B_j
        H = (1 - 2 * a * u / D) * A_j + B_j ** 2 / D
        assert H == u ** 2 / D
        # Squared value of C*sqrt(pi*t)/mu' for the limiting density.
        normalized = (2 * a ** 2 * (D / t) ** 2 * u * H) ** 2 * t
        normalized /= (a * u) ** 3 * mu_prime ** 2
        assert normalized == a * a
        mean_x = 2 * kappa
        second_x = 4 * (1 - E) + 2 * a * u
        second_r = E - 2 * a * u
        mean_xr = a * E - 2 * a ** 2 * u
        V = (second_r + mean_xr / a + second_x / (4 * a * a)
             - (u + mean_x / (2 * a)) ** 2 + t / 2)
        m4 = 2 * (1 + a * a) * E - 2 * a * (3 + 2 * a * a) * u
        psi = rho * (1 + a * a) + (1 - rho) * second_r
        v = rho * (1 + 2 * a * a) + (1 - rho) * (m4 - second_r ** 2)
        assert psi == 1 - (1 - rho) * kappa
        assert 1 + a * a - second_r == kappa + a * a * (1 + t)
        assert (1 - rho) * a * a * V == v - psi
        comparisons += 1
    return comparisons


def enclose_quarter_width():
    # Karimi's isolating interval for the positive critical level.
    numerator = 11054389530334209572717137406608927505390927
    denominator = 10 ** 43
    left = Interval.number(numerator, denominator)
    right = Interval.number(numerator + 1, denominator)
    for a, is_left in ((left, True), (right, False)):
        E, twice_u = tails(a)
        u = twice_u / 2
        t = u / a
        rho = t / (1 + t)
        kappa = 1 - E + a * u
        delta = 1 - (1 - rho) * kappa
        assert delta.lo > QUARTER.hi if is_left else delta.hi < QUARTER.lo
    a = Interval(left.lo, right.hi)
    E, twice_u = tails(a)
    u = twice_u / 2
    t = u / a
    rho = t / (1 + t)
    kappa = 1 - E + a * u
    # Directly compute Var[R+X/(2a)]+t/2 from the marked score moments.
    mean_x = 2 * kappa
    second_x = 4 * (1 - E) + 2 * a * u
    mean_xr = a * E - 2 * a.square() * u
    second_r = E - 2 * a * u
    V = (second_r + mean_xr / a + second_x / (4 * a.square())
         - (u + mean_x / (2 * a)).square() + t / 2)
    width = a * ((1 - rho) * V).sqrt() / (kappa + a.square() * (1 + t))
    scale = 10 ** 14
    lower = width.lo * scale // DEN
    upper = -((-width.hi * scale) // DEN)
    assert (lower, upper) == (13935746677796, 13935746677797)
    assert lower * DEN < width.lo * scale <= width.hi * scale < upper * DEN
    print('complex support width is strictly inside [%s, %s] / 10^14' % (lower, upper))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    print('exact grouped flux weights and exponent identities:', flux_identity())
    print('endpoint density comparisons:', endpoints())
    print('amplitude and real/complex variance comparisons:', variance_and_normalization())
    enclose_quarter_width()
