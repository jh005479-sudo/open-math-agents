"""Exact discrete Fourier, spherical Taylor and moment controls. Python standard library."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial
from random import Random


def cmul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def odd_product(n):
    out = 1
    while n > 0:
        out *= n
        n -= 2
    return out


@lru_cache(None)
def moment(powers):
    if any(p % 2 for p in powers):
        return F(0)
    out = F(1, odd_product(sum(powers) + 1))
    for p in powers:
        out *= odd_product(p - 1)
    return out


@lru_cache(None)
def spherical_derivative(k, initial, m):
    # Direct integral of n^initial (k.n)^m by the multinomial theorem.
    out = F(0)
    for a in range(m + 1):
        for b in range(m - a + 1):
            powers = (a, b, m - a - b)
            factor = factorial(m)
            for p in powers:
                factor //= factorial(p)
            for p, coordinate in zip(powers, k):
                factor *= coordinate ** p
            out += factor * moment(tuple(p + q for p, q in zip(powers, initial)))
    return out


def test_field(seed, order):
    rng = Random(seed)
    w = {}
    for k in product(range(-2, 3), repeat=3):
        norm = sum(a*a for a in k)
        negative = tuple(-a for a in k)
        if not 1 <= norm <= order or k < negative:
            continue
        # Project two integer vectors transversely after multiplying by |k|^2.
        real = [rng.randrange(-2, 3) for _ in k]
        imag = [rng.randrange(-2, 3) for _ in k]
        dk = sum(a*b for a, b in zip(k, real))
        ik = sum(a*b for a, b in zip(k, imag))
        w[k] = [(norm*a - ki*dk, norm*b - ki*ik)
                for ki, a, b in zip(k, real, imag)]
        w[negative] = [(a, -b) for a, b in w[k]]
    signed_transfer = {}
    brute = [F(0) for _ in range(6)]
    for k, uk in w.items():
        stress = [[[0, 0] for _ in k] for _ in k]
        for p, up in w.items():
            other = tuple(a - b for a, b in zip(k, p))
            if other not in w:
                continue
            for i, j in product(range(3), repeat=2):
                re, im = cmul(up[i], w[other][j])
                stress[i][j][0] += re
                stress[i][j][1] += im

        # Twice the real part of -i*conj(u_k)·k_j D_ij.
        transfer = 0
        for i, j in product(range(3), repeat=2):
            a, b = uk[i]
            transfer += 2 * k[j] * cmul((a, -b), stress[i][j])[1]
        signed_transfer[k] = transfer

        for i, j, h in product(range(3), repeat=3):
            a, b = stress[i][j]
            imag = cmul((a, -b), uk[h])[1]
            if imag == 0:
                continue
            initial = tuple([i, j, h].count(p) for p in range(3))
            for l in range(len(brute)):
                m = 2*l + 1
                brute[l] += F(6*(-1)**(l+1)*imag, factorial(m)) * spherical_derivative(k, initial, m)
    assert sum(signed_transfer.values()) == 0
    assert any(signed_transfer.values())
    for l, direct in enumerate(brute):
        kernel = F((-1)**l, factorial(2*l+1)*(2*l+3)*(2*l+5))
        spectral = 6*kernel*sum(t * sum(a*a for a in k)**l for k, t in signed_transfer.items())
        assert direct == spectral
    assert any(brute[1:])


def other_checks():
    shell = [sum(j*j for j in k) for k in product(range(-2, 3), repeat=3)
             if 1 <= sum(j*j for j in k) <= 4]
    assert [shell.count(s) for s in range(1, 5)] == [6, 12, 8, 6]
    co = [12*F((-1)**l, factorial(2*l+1)*(2*l+3)*(2*l+5))*sum(s**l for s in shell)
          for l in range(3)]
    assert co == [F(128, 5), F(-156, 35), F(37, 105)]
    assert F(4,3)-F(2,6)-F(10,36)-F(10,216)>0 and sum(co[:2])>21
    # Relative sign, one-sided event, and Pearson identity on centered rational laws.
    tests = 0
    rng = Random(157708)
    for _ in range(150):
        xs = [F(rng.randrange(-8, 9)) for _ in range(8)]
        mean = sum(xs)/len(xs)
        xs = [x-mean for x in xs]
        v = sum(x*x for x in xs)/len(xs)
        a = -sum(x**3 for x in xs)/len(xs)
        if a < 0:
            xs, a = [-x for x in xs], -a
        if not a:
            continue
        for theta in (F(1,4), F(1,2), F(3,4)):
            tail = [x for x in xs if -x > theta*a/v]
            assert F(len(tail),len(xs)) <= v**3/(v**3+theta**2*a**2)
            assert -sum(x**3 for x in tail)/len(xs) >= (1-theta)*a
        assert sum(x**4 for x in xs)/len(xs) >= v**2+a*a/v
        tests += 1
    assert tests > 140
    # Independent endpoint-mass controls. For t=kr, the test functions
    # 1-(s/r)^p pair dH(ks) with p times the weighted integral of H.
    # Two integrations by parts give separate closed forms for p=2 and p=4.
    for l in range(1, 33):
        h = F(2*(-1)**(l+1), factorial(2*l)*(2*l+1)*(2*l+3))
        p2 = F(4*(-1)**(l+1), factorial(2*l+3))
        p4 = 8*(F((-1)**(l+1), factorial(2*l+3))
                + F(2*(-1)**(l+2), factorial(2*l+4)))
        assert 2*h/(2+2*l) == p2 and 4*h/(4+2*l) == p4
    assert F(34,15)*40 < 91
    return tests


if __name__ == '__main__':
    for seed, order in [(2,3),(7,4),(27,5),(42,6)]:
        test_field(seed, order)
    print("PASS 4 complex Fourier controls with 6 exact angular Taylor coefficients each")
    print("PASS 3 shell coefficients and", other_checks(), "one-sided moment controls; 64 boundary-layer coefficients")
