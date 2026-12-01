"""Direct beta and polar-radial checks in the two complex-linear endpoint regimes."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from math import comb, factorial
from pathlib import Path

spec = spec_from_file_location("real_haar_check", Path(__file__).with_name("check.py"))
core = module_from_spec(spec)
spec.loader.exec_module(core)


def radial(s, q, cells):
    # The numerator and denominator increase separately on each box. All masses
    # refer to the q-1 independent ratios after the largest radius is integrated.
    dim = q-1
    scale = 10**18
    factor = factorial(q)*2**(q-1)*s**q*cells**2
    low = high = 0
    for point in product(range(cells), repeat=dim):
        far = tuple(x+1 for x in point)
        lower_product = upper_product = 1
        for u, v in zip(point, far):
            lower_product *= u
            upper_product *= v
        den_low = s*(cells*cells+sum(x*x for x in point))+(cells+sum(point))**2
        den_high = s*(cells*cells+sum(x*x for x in far))+(cells+sum(far))**2
        low += scale*factor*lower_product // den_high**q
        high -= (-scale*factor*upper_product) // den_low**q
    return Fraction(low,scale), Fraction(high,scale)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    beta_count = 0
    for n in range(2,31):
        for s in range(1,n):
            q = n-s
            value = sum((-1)**i*comb(q,i)*Fraction(s,s+i) for i in range(q+1))
            assert value == Fraction(1,comb(n,s))
            beta_count += 1
    print(f"{beta_count} exact minimal-sampling beta sums passed")
    for s,q in ((1,2),(2,2),(3,2),(8,2),(2,3),(5,3)):
        n = s+q
        r = 2*n-2
        real_fail = 1-core.probabilities(n,s,[r])[r]
        from_real = core.Interval.number(s,n).sqrt()*real_fail
        low, high = radial(s,q,2**16 if q == 2 else 512)
        assert low < Fraction(from_real.lo,core.DEN) <= Fraction(from_real.hi,core.DEN) < high
        tolerance = Fraction(1,100) if q == 3 else Fraction(1,10000)
        assert high-low < tolerance
        print(f"(n,s,m)=({n},{s},{n-1}): complex failure",core.text(from_real))


if __name__ == "__main__":
    main()
