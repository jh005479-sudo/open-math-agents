"""Exact parameter and static-path energy enclosures, using Python 3.12."""
from fractions import Fraction as F
from math import comb, factorial, prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fifth_root_bracket(n):
    scale = 1 << 48
    target = n * scale ** 5
    lo, hi = 0, (n + 1) * scale
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 5 <= target:
            lo = mid
        else:
            hi = mid
    return F(lo, scale), F(hi, scale)


def gamma_bounds():
    lo = hi = F(5, 4)
    for d in range(1, 12, 2):
        x = F(18575 * d + 16250, 100000)
        cosine = sum((-1) ** k * x ** (2*k) / factorial(2*k) for k in range(15))
        error = x ** 30 / factorial(30)  # degree-29 Taylor polynomial
        denom = [1 + v for v in fifth_root_bracket(d ** 9)]
        candidates = [2 * y / z for y in (cosine-error, cosine+error) for z in denom]
        lo -= max(candidates)
        hi -= min(candidates)
    return lo, hi


def moments(m, count):
    # J_m(s) = sum c_k s^k in the tanh(x) coordinate.
    c = 2 * F(prod(range(2, 2*m, 2)), prod(range(1, 2*m, 2)))
    out = [c]
    for k in range(count):
        c *= F((m+k)*(2*k+1), (k+1)*(2*k+2*m+1))
        out.append(c)
    return out


def bounding_polynomial(gamma, upper):
    count = 12
    poly = [F(0)] * (count+4)
    for m, scale in ((2, gamma/2), (4, F(-1, 4)), (6, F(1, 6))):
        cs = moments(m, count)
        for k in range(count):
            poly[m//2 + k] += scale * cs[k]
        if (scale > 0) == upper:
            poly[m//2 + count] += scale * F(4, 3) * cs[count]
    return poly


def bernstein(poly, a, b):
    # Compose s=a+(b-a)t and convert the power basis to Bernstein on [0,1].
    degree = len(poly)-1
    powers = [(b-a)**j * sum(poly[k]*comb(k,j)*a**(k-j) for k in range(j,degree+1))
              for j in range(degree+1)]
    return [sum(powers[j]*F(comb(i,j),comb(degree,j)) for j in range(i+1))
            for i in range(degree+1)]


def main():
    gl, gh = gamma_bounds()
    low, high = F(9802278,100000000), F(9802280,100000000)
    require(low < gl <= gh < high, "gamma enclosure")
    upper = bounding_polynomial(high, True)
    lower = bounding_polynomial(low, False)
    max_upper = max(max(bernstein(upper, F(i,128), F(i+1,128))) for i in range(32))
    s = F(17,100)
    point = sum(q*s**j for j,q in enumerate(lower))
    print("gamma in (0.09802278, 0.09802280)")
    print("point and uniform upper (display only):",float(point),float(max_upper))
    require(point > F(54467,10000000) and max_upper < F(54470,10000000), "barrier bounds")
    require(high/2 - F(1,16)+F(1,96)<0, "W(1/2)<0 after division by z^2")
    require(high/2 - F(1,12)<0, "W(1)<0")
    require(F(54470,10000000)<F(17,800), "initial energy margin")
    print("static-path excess maximum in (0.0054467, 0.0054470); initial excess at least 17/800")


if __name__ == "__main__":
    main()
