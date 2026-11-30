"""Certified modal enclosure for a three-layer Maxwell cylinder."""
from fractions import Fraction as F
from math import factorial, isqrt, pi

import numpy as np


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def sqrt_bound(x, upper=False):
    scale = 10**10
    numerator = isqrt(x.numerator * scale**2 // x.denominator)
    return F(numerator + int(upper), scale)


def exp_lower(x):
    # A positive Taylor sum, evaluated with a single rational denominator.
    a, b = x.numerator, x.denominator
    numerator = 1
    for j in range(1, 129):
        numerator = j * b * numerator + a**j
    return F(numerator, factorial(128) * b**128)


def pi_bounds():
    def atan_pair(n):
        x = F(1, n)
        lo = sum((-1)**k * x**(2*k+1)/(2*k+1) for k in range(10))
        return lo, lo + x**21/21

    low5, high5 = atan_pair(5)
    low239, high239 = atan_pair(239)
    return 16*low5-4*high239, 16*high5-4*low239


def material_scales():
    # K_j = pi^2 (a + i b), with rational a and b.
    params = [(20, F(1, 10)), (45, F(45, 100)), (64, F(72, 100))]
    scales = []
    for epsilon, sigma in params:
        a = F(2*128_000_000*6, 100*299_792_458)**2 * epsilon
        b = F(2*128_000_000*4, 10**7) * sigma * F(6, 100)**2
        scales.append((a, b, sigma/F(72, 100)))
    return scales


def tail_bounds(pi_lo, pi_hi, scales):
    ao, bo, _ = scales[-1]
    check(ao*pi_hi**2 < 2, "outer real wavenumber")
    for a, b, weight in scales:
        check((ao*a+bo*b)/(a*a+b*b) >= 1, "rotated magnetic coefficient")
        check(a*pi_hi**2 < 4*weight, "electric cutoff coefficient")
        check((a*a+b*b)*pi_hi**4 < 16, "squared-wavenumber modulus")

    a, b, _ = scales[1]
    radius = F(1, 30)
    u = sqrt_bound(a*a+b*b, True) * pi_hi**2 * radius**2
    check(u < 1, "spherical mean parameter")
    response = 1-u/(6*(1-u/20))
    evaluation = 1/(2*response**2*(4*pi_lo*radius**3/3))

    def transfer(p):
        # R=1-1/p, eta=3/p in the collective estimate.
        R, eta = 1-F(1, p), F(3, p)
        bnorm = sqrt_bound(F(4+p*p), True) + p
        s = sqrt_bound(F(p*p-2)) / (1+eta)
        return bnorm/(eta*(exp_lower(s*(R-F(17, 30)))-1))

    limits = {32:F(94,1000),40:F(24,10**5),48:F(51,10**8),
              64:F(17,10**13),80:F(4,10**18),96:F(8,10**24),
              128:F(24,10**36)}
    for p, limit in limits.items():
        check(evaluation*transfer(p)**2 < limit, f"collective tail {p}")

    # Each sector bound holds on the full closed unit q panel. Summing
    # gives an upper quadrature on the region between cutoffs 40 and 64.
    unit = 10**15
    sector = {}
    count = 0
    for m in range(-64, 65):
        for j in range(64):
            if abs(m) <= 40 and j < 40:
                continue
            p = isqrt(max(0,abs(m)-1)**2+j*j)
            if p not in sector:
                cap = p*transfer(p)**2/F(8, 15)
                sector[p] = -(-cap.numerator*unit//cap.denominator)
            count += sector[p]
    remainder = F(count, unit)/(2*pi_lo**2) + limits[64]
    check(remainder < F(28, 10**6), "total tail past 40")
    return remainder


U = 2.0 ** (-45)
TINY = 2.0 ** (-460)

def rawmag(z):
    if not np.iscomplexobj(z):
        return np.abs(z)
    return np.sqrt(z.real * z.real + z.imag * z.imag)

def mag(z):
    return up(rawmag(z))

def up(x):
    """Upper endpoint including roundoff and underflow margins."""
    return x + U * np.abs(x) + TINY

def down(x):
    """Lower endpoint including roundoff and underflow margins."""
    return x - U * np.abs(x) - TINY


class Affine:
    """Complex affine function of one real panel parameter, with a disk remainder."""
    __array_priority__ = 1001

    def __init__(self, c, e=0, d=0):
        (self.center, self.error, self.slope) = (c, e, d)

    def __neg__(self):
        return Affine(-self.center, self.error, -self.slope)

    def conj(self):
        return Affine(np.conj(self.center), self.error, np.conj(self.slope))

    def rad(self):
        return up(mag(self.slope) + self.error)

    def __add__(self, v):
        if not isinstance(v, Affine):
            v = Affine(v)
        return Affine(self.center + v.center, up(self.error + v.error + U * (mag(self.center) + mag(v.center) + mag(self.slope) + mag(v.slope))), self.slope + v.slope)
    __radd__ = __add__

    def __sub__(self, v):
        return self + -v

    def __rsub__(self, v):
        return -self + v

    def __mul__(self, v):
        if not isinstance(v, Affine):
            a = mag(v)
            return Affine(self.center * v, up(self.error * a + U * (mag(self.center) + mag(self.slope)) * a), self.slope * v)
        (ac, bc, ad, bd) = (mag(self.center), mag(v.center), mag(self.slope), mag(v.slope))
        err = (ac + ad + self.error) * v.error + (bc + bd) * self.error + ad * bd + U * (ac + ad) * (bc + bd)
        return Affine(self.center * v.center, up(err), self.slope * v.center + self.center * v.slope)
    __rmul__ = __mul__

    def inv(self):
        a = down(rawmag(self.center))
        rad = self.rad()
        lo = down(a - rad)
        if not np.all(a > 1e-60):
            raise FloatingPointError('scale of divisor')
        if not np.all(lo > 0):
            raise FloatingPointError('denominator intersects zero')
        c = np.conj(self.center) / (self.center.real * self.center.real + self.center.imag * self.center.imag)
        d = -self.slope * c * c
        return Affine(c, up((self.error + rad * rad / lo) / (a * a) + U * (1 / a + mag(d))), d)

    def __truediv__(self, v):
        if isinstance(v, Affine):
            return self * v.inv()
        return self * Affine(1 / v, U / np.abs(v))

    def __getitem__(self, k):
        return Affine(self.center[k], self.error[k], self.slope[k] if not np.isscalar(self.slope) else self.slope)

    def inflate(self, e):
        return Affine(self.center, up(self.error + e), self.slope)

    def hi(self):
        return up(mag(self.center) + self.rad())

    def real(self):
        return Affine(self.center.real, self.error, self.slope.real)

def stack(a, b):
    """Stack independent field entries without dropping their affine coefficients."""
    return Affine(np.stack([a.center, b.center]), np.stack([a.error, b.error]), np.stack([np.broadcast_to(a.slope, np.shape(a.center)), np.broadcast_to(b.slope, np.shape(b.center))]))

def rounded_constant(x):
    return Affine(x, up(U * np.abs(x)))
K = [rounded_constant(complex((2 * pi * 128000000.0 * 0.06 / 299792458) ** 2 * a, 2 * pi * 128000000.0 * 4 * pi * 1e-07 * b * 0.06 ** 2)) for (a, b) in [(20, 0.1), (45, 0.45), (64, 0.72)]]
S = [0.1 / 0.72, 0.45 / 0.72, 1.0]

def core_seeds(q, m):
    """Two regular axial columns at the first interface from the Bessel recurrence."""
    a = abs(m)
    d = (q * q - K[0]) / 16
    t = Affine(np.ones_like(m + q.center), np.zeros_like(m + q.center))
    s = t
    w = t * a
    for n in range(1, 57):
        t = t * d / (n * (n + a))
        s = s + t
        w = w + t * (a + 2 * n)
    if not np.all((q.hi() ** 2 + 4) / (16 * 57 ** 2) < 1 / 30):
        raise ValueError('core_seeds range')
    s = s.inflate(t.hi() / 20)
    w = w.inflate((a + 116) * t.hi() / 20)
    z = Affine(np.zeros_like(s.center), np.zeros_like(s.error))
    return (stack(s, z), stack(w, z), stack(z, s), stack(z, w))

def radial_step(r, dr, d, u, w, h, v, m, q, L, order):
    """Taylor transfer and panel averages, with a complex-disk Cauchy remainder."""
    (uc, wc) = (stack(u, h), stack(w, v) / L)
    s = dr / r
    aa = d * r * r
    c1 = (m * m + aa) / L
    c2 = 2 * s * aa / L
    c3 = s * s * aa / L
    f = up(4 * s.hi() / (1 - 4 * s.hi()) * np.maximum(L, (m * m + (q.hi() ** 2 + 4) * r.hi() ** 2 * (1 + 4 * s.hi()) ** 2) / L))
    if not (np.all(4 * s.hi() < 1) and np.all(f < 20)):
        raise ValueError('Cauchy range')
    # Bound exp(f) by a power of two since log(2) > 2/3.
    tail = up(np.ldexp(np.maximum(uc.hi(), wc.hi()), np.ceil(1.5 * f).astype(int)) / (3 * 4.0 ** order))
    (Uc, Vc) = (uc, wc)
    (au, av) = (uc, wc)
    atu = uc / 2
    pre = Affine(0)
    pp = Affine(0)
    for j in range(order):
        un = (L * wc - j * uc) * (s / (j + 1))
        wn = (c1 * uc + c2 * pre + c3 * pp - j * wc) * (s / (j + 1))
        (pp, pre) = (pre, uc)
        (uc, wc) = (un, wn)
        (Uc, Vc) = (Uc + uc, Vc + wc)
        (au, av, atu) = (au + uc / (j + 2), av + wc / (j + 2), atu + uc / (j + 3))
    (Uc, Vc) = (Uc.inflate(tail), Vc.inflate(tail) * L)
    (au, av, atu) = (au.inflate(tail), av.inflate(tail) * L, atu.inflate(tail))
    return ((Uc[0], Vc[0], Uc[1], Vc[1]), (au[0], av[0], au[1], av[1], r * au[0] + dr * atu[0]))

def finite_modes(mstart, mend, qlo, qhi, step, order=26):
    """Enclose each axial-panel mean, including the paired negative angular indices."""
    m = np.arange(mstart, mend + 1, dtype=float)[:, None]
    j = np.arange(qlo / step, qhi / step)
    q = Affine((j[None, :] + 0.5) * step, 0, step / 2)
    if not (step > 0 and qlo >= 0 and (qhi <= 40)):
        raise ValueError('q range')
    L = np.maximum(1, np.ceil(np.sqrt(m * m + q.center * q.center)))
    zshape = m + q.center
    gram = [[Affine(np.zeros_like(zshape, dtype=complex), np.zeros_like(zshape)) for _ in range(2)] for _ in range(2)]
    (u, w, h, v) = core_seeds(q, m)
    for (j, ranges) in [(1, [(k, 2) for k in range(60, 68, 2)]), (2, [(k, 4) for k in range(68, 120, 4)])]:
        (old, new) = (K[j - 1], K[j])
        gap = new - old
        d = q * q - new
        (w, v) = ((-d * old * w + 1j * q * m * gap * h) / new, -d * v - 1j * q * m * gap * u)
        (u, h) = ((old - q * q) * u, (old - q * q) * h)
        future = K[2] - q * q if j == 1 else Affine(1)
        for (k, st) in ranges:
            r = rounded_constant(k / 120)
            dr = rounded_constant(st / 120)
            ((u, w, h, v), (au, aw, ah, av, azu)) = radial_step(r, dr, d, u, w, h, v, m, q, L, order)
            # Jensen lower matrix from the three mean rows of r E.
            components = [(1j * q * aw - m * ah) * future, (-q * m * au - 1j * av) * future, -d * future * azu]
            mass = rounded_constant(S[j] * st / (k + st))
            for (i, l) in [(0, 0), (1, 1), (0, 1)]:
                gram[i][l] = gram[i][l] + sum((x[i].conj() * x[l] for x in components)) * mass
            if k + st == 64:
                den = future / (r + dr)
                b_r = (K[j] * m * u + 1j * q * v) * den
                b_phi = (-q * m * h + 1j * K[j] * w) * den
                signal = (b_r - 1j * b_phi) / 2
                opposite = (b_r + 1j * b_phi) / 2
    (e, b) = (-q * m * u - 1j * v, -q * m * h + 1j * K[2] * w)
    (u, h) = (-d * u, -d * h)
    surf = [[None for _ in range(2)] for _ in range(2)]
    for (i, l) in [(0, 0), (1, 1), (0, 1)]:
        flux = e[l] * h[i].conj() - u[l] * b[i].conj()
        rev = e[i] * h[l].conj() - u[i] * b[l].conj()
        surf[i][l] = -(flux + rev.conj()) / rounded_constant(2 * K[2].center.imag)

    def quotient(G, sign, signal):
        """Bound the average Rayleigh quotient, keeping the common first derivative."""
        (a, d) = (G[0][0], G[1][1])
        b = G[0][1]
        (a, d) = (a.real(), d.real())
        det = (a * d - b.conj() * b).real()
        (A, B) = (signal[0], signal[1])
        num = (d * A.conj() * A + a * B.conj() * B - 2 * (A * b * B.conj()).real()).real()
        lodet = down(det.center - det.rad())
        hidet = up(det.center + det.rad())
        lonum = np.maximum(0, down(num.center - num.rad()))
        hinum = up(num.center + num.rad())
        ok = (lodet > 0) & (down(a.center - a.rad()) > 0)
        d0 = np.where(ok, det.center, 1.0)
        (n0, n1, d1) = (np.where(ok, num.center, 0), np.where(ok, num.slope, 0), np.where(ok, det.slope, 0))
        g0 = n0 / d0
        g1 = (n1 - g0 * d1) / d0
        # Enclose the residual against g0 + g1*y. Its mean is g0.
        residual0 = mag(n0 - d0 * g0) + U * (mag(n0) + mag(d0 * g0))
        residual1 = mag(n1 - d0 * g1 - d1 * g0) + U * (mag(n1) + mag(d0 * g1) + mag(d1 * g0))
        r = up(residual0 + residual1 + mag(d1 * g1) + num.error + (mag(g0) + mag(g1)) * det.error)
        rem = up(r / np.where(ok, lodet, 1))
        if sign > 0:
            old = up(hinum / np.where(ok, lodet, 1))
            return np.where(ok, np.minimum(old, up(g0 + rem)), np.inf)
        old = np.where(hidet > 0, down(lonum / np.where(hidet > 0, hidet, 1)), 0)
        return np.where(ok, np.maximum(old, down(g0 - rem)), old)

    def enclosed(signal):
        return (quotient(surf, -1, signal), np.minimum(quotient(gram, 1, signal), quotient(surf, 1, signal)))
    (lo, hi) = enclosed(signal)
    (lop, hip) = enclosed(opposite)
    return (down(lo + np.where(m > 0, lop, 0)), up(hi + np.where(m > 0, hip, 0)))


def integer_quadrature(lower, upper):
    """Round every certified panel mean to an enclosing pair of integers."""
    check(np.all(np.isfinite(upper)), "unbounded finite-mode panel")
    check(np.all(np.isfinite(lower)), "invalid lower quadrature")
    scale = 2**44
    low = np.floor(np.maximum(0, lower) * scale)
    high = np.ceil(upper * scale)
    check(np.all((low <= high) & (low >= 0)), "invalid panel endpoints")
    check(upper.size * float(high.max()) < 2**62, "integer summation range")
    return int(low.astype(np.int64).sum()), int(high.astype(np.int64).sum())


def main():
    f = np.finfo(np.float64)
    check(f.nmant == 52 and f.maxexp == 1024, "binary64 required")
    np.seterr(over="raise", invalid="raise", divide="raise", under="ignore")
    plo, phi = pi_bounds()
    scales = material_scales()
    for (a, b, _), box in zip(scales, K):
        xc, yc = F.from_float(box.center.real), F.from_float(box.center.imag)
        xe = max(abs(xc - a*plo**2), abs(xc - a*phi**2))
        ye = max(abs(yc - b*plo**2), abs(yc - b*phi**2))
        check(xe+ye <= F.from_float(box.error), "material enclosure")
    outer_beta = rounded_constant(2*K[2].center.imag)
    center, radius = F.from_float(outer_beta.center), F.from_float(outer_beta.error)
    check(center-radius <= 2*scales[2][1]*plo**2 and
          2*scales[2][1]*phi**2 <= center+radius, "flux normalization")

    remainder = tail_bounds(plo, phi, scales)
    groups = [(0,9,0,12,1024), (0,9,12,24,128), (0,9,24,32,32),
              (10,19,0,4,256), (10,19,4,12,128), (10,19,12,32,32),
              (20,32,0,4,256), (20,32,4,12,128), (20,32,12,32,64),
              (33,40,0,4,512), (33,40,4,12,256), (33,40,12,40,32),
              (0,32,32,40,32)]
    seen = set()
    low_sum, high_sum = F(0), F(0)
    for m_min, m_max, q_min, q_max, subdivisions in groups:
        cover = {(m,q) for m in range(m_min,m_max+1) for q in range(q_min,q_max)}
        check(not (seen & cover), "overlapping modal panels")
        seen.update(cover)
        for m in range(m_min, m_max+1, 2):
            width = max(1, 1024//subdivisions)
            for q in range(q_min, q_max, width):
                end = min(q_max, q+width)
                lo, hi = finite_modes(m, min(m+1,m_max), q, end, 1/subdivisions)
                i, j = integer_quadrature(lo, hi)
                low_sum += F(i, (2**44)*subdivisions)
                high_sum += F(j, (2**44)*subdivisions)
    check(seen == {(m,q) for m in range(41) for q in range(40)}, "incomplete modal box")
    lower2, upper2 = low_sum/(2*phi**2), high_sum/(2*plo**2) + remainder
    million_lo = isqrt(lower2.numerator*10**12//lower2.denominator)
    million_hi = 1+isqrt(upper2.numerator*10**12//upper2.denominator)
    print("Outward bounds in millionths:", million_lo, million_hi)
    # The claimed endpoints are compared as exact rational numbers.
    check(lower2 > F(259666,100000)**2 and upper2 < F(259731,100000)**2,
          "final enclosure exceeds the claim")
    print('{"interval":["2.59666","2.59731"]}')


if __name__ == "__main__":
    main()
