"""Sharp one-orbital Lieb-Thirring constants via validated radial NLS shooting."""
from fractions import Fraction
from arithmetic import Interval, SCALE, rat, power, PI, sqrt_interval, gamma_ratio

ORDER = 10
STEPS_PER_UNIT = 256


def polynomial(coefficients, x):
    value = coefficients[-1]
    for c in reversed(coefficients[:-1]):
        value = c + value*x
    return value


def next_power(q, p, k, num, den):
    """The kth Taylor coefficient of q^(num/den), using den*q*p'=num*q'*p."""
    if k == 0:
        return power(q[0], num, den)
    total = sum(((num+den)*j - den*k)*q[j]*p[k-j] for j in range(1, k+1))
    return total / (den*k*q[0])


def start(amplitude, num, den):
    """Even Taylor series from the regular origin, evaluated at r=1/16."""
    assert 4*SCALE <= amplitude.lo <= amplitude.hi <= rat(43, 10).lo
    assert 2*den <= num and 2*num <= 5*den
    r = rat(1, 16)
    s = r*r
    degree = 20
    q, p = [amplitude], []
    for k in range(degree):
        p.append(next_power(q, p, k, num, den))
        q.append((q[k]-p[k])/(2*(k+1)*(2*k+3)))
    # Uniform Cauchy bound on |r|=1/4, as derived in the manuscript.
    error = rat(128, 16**(degree+1)).hi
    remainder = Interval(-error, error)
    y = r*(polynomial(q, s) + remainder)
    velocity = polynomial([(2*k+1)*c for k, c in enumerate(q)], s) + remainder
    square = []
    for j in range(2*degree+1):
        square.append(sum(q[k]*q[j-k] for k in range(max(0,j-degree), min(j,degree)+1)))
    mass = r*s*polynomial([v/(2*j+3) for j, v in enumerate(square)], s) + remainder
    return y, velocity, mass


def taylor(r, y, velocity, order, num, den):
    """Coefficients of y=rQ on a point or on an enclosed real step."""
    y_coeff = [y, velocity]
    q, p = [], []
    for k in range(order-1):
        q.append((y_coeff[k] - (q[k-1] if k else 0))/r)
        p.append(next_power(q, p, k, num, den))
        rhs = (q[k]-p[k])*r
        if k:
            rhs += q[k-1] - p[k-1]
        y_coeff.append(rhs/((k+1)*(k+2)))
    return y_coeff


def mass_coefficient(y, k):
    return sum(y[j]*y[k-1-j] for j in range(k))/k


def trajectory(amplitude, stop, num, den):
    h = rat(1, STEPS_PER_UNIT)
    elapsed = Interval(0, h.hi)
    y, velocity, mass = start(amplitude, num, den)
    for i in range(STEPS_PER_UNIT//16, stop*STEPS_PER_UNIT):
        r = rat(i, STEPS_PER_UNIT)
        r_box = r + elapsed
        # Propose an enclosure, then verify it by direct strict inclusion.
        pad = max(abs(velocity.lo), abs(velocity.hi))//STEPS_PER_UNIT + 25*SCALE//STEPS_PER_UNIT**2
        y_box = Interval(y.lo-pad, y.hi+pad)
        q_box = y_box/r_box
        assert q_box.lo > 0
        acceleration = r_box*(q_box - power(q_box, num, den))
        velocity_box = velocity + elapsed*acceleration
        image = y + elapsed*velocity_box
        assert y_box.lo < image.lo <= image.hi < y_box.hi
        assert q_box.lo > SCALE or (r_box*velocity_box - y_box).hi < 0

        exact = taylor(r, y, velocity, ORDER, num, den)
        tube = taylor(r_box, y_box, velocity_box, ORDER+1, num, den)
        y = polynomial(exact[:ORDER]+[tube[ORDER]], h)
        velocity = polynomial([j*exact[j] for j in range(1, ORDER+1)]
                              + [(ORDER+1)*tube[ORDER+1]], h)
        mass += h*polynomial([mass_coefficient(exact, k) for k in range(1, ORDER)]
                             + [mass_coefficient(tube, ORDER)], h)
    return y, velocity, mass


def verify(gamma, lower, upper, digits, shoot_to, integrate_to):
    p = 1 + 2/(gamma + Fraction(1, 2))
    num, den = p.numerator, p.denominator
    a, b = rat(lower, 10**digits), rat(upper, 10**digits)
    y, vel, _ = trajectory(a, shoot_to, num, den)
    q = y/shoot_to
    c = 1 - power(q, num-den, den)
    assert q.hi < SCALE and vel.hi < 0 and (c*y*y-vel*vel).lo > 0
    y, vel, _ = trajectory(b, shoot_to, num, den)
    assert (vel+y).hi < 0

    y, _, mass = trajectory(Interval(a.lo, b.hi), integrate_to, num, den)
    q = y/integrate_to
    c = 1 - power(q, num-den, den)
    assert c.lo > 0
    tail_lo = y*y/2
    tail_hi = y*y/(2*sqrt_interval(c))
    mass = 4*PI*(mass + Interval(tail_lo.lo, tail_hi.hi))
    g = rat(gamma.numerator, gamma.denominator)
    ratio = 4*PI*sqrt_interval(4*PI)*gamma_ratio(g+rat(3, 2),g)/mass
    print(f"gamma={gamma}, mass={mass.decimal()}, L_one/L_cl={ratio.decimal()}", flush=True)
    return mass, ratio


def main():
    mass, ratio = verify(Fraction(1), 419172333, 419172334, 8, 8, 6)
    assert mass.lo > rat(6378307, 100000).hi and mass.hi < rat(6378318, 100000).lo
    assert ratio.lo > rat(928420, 1000000).hi and ratio.hi < rat(928423, 1000000).lo
    assert (mass-6*PI*PI).lo > 0
    for numerator, lo, hi, above in [
        (862688, 42045249357, 42045249365, True),
        (862692, 42045244030, 42045244037, False),
    ]:
        _, ratio = verify(Fraction(numerator, 10**6), lo, hi, 10, 9, 7)
        assert (ratio.lo>SCALE) if above else (ratio.hi<SCALE)
    print("PASS: all three shooting brackets, masses, and constant comparisons.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep all validations enabled.")
    main()
