"""Conservative finite-block bound from Ahmed et al., arXiv:2609.39747v3."""
from fractions import Fraction as F
from math import isqrt


def sqrt_above(x):
    scale = 1 << 512
    return F(isqrt(x.numerator * scale**2 // x.denominator) + 1, scale)


def transfer(K, eta, bits):
    M = 1 << bits
    assert F(7,10) <= eta <= F(3,4) and K == 220
    # Both natural and binary logarithms are bounded above by bits here.
    d = 3*eta-1
    delta = sqrt_above(F(2*bits, M))
    assert 2*K*delta < 1 and delta < min(eta, 1-eta, F(1,2))
    # Typical N>=(3*eta-1)*M/2. Use log x <= x for auxiliary lower cutoffs.
    nmin = d*M/2
    mcut = 16/(1-eta)**2
    ncut = F(8,3)*((1+eta)/eta)**2*((2+2*eta)/eta)
    assert M > mcut**2 and nmin > max(ncut, (1+eta)*K/eta, 4)
    assert 4*(1-eta) < 1+eta  # c=exp(4*(1-eta)/(1+eta))<3.
    assert K*K < M and delta < (1-eta)/2
    cloning = 2*sqrt_above(2*(K+2)**2*(1+eta)/(M*d*eta)
            + (1+eta)*(3-eta)*(K+1)/(2*eta*(1-eta))
            * (sqrt_above(2*F(bits,1)/(d*M)) + (1-eta)/(1+eta)*2/(d*M)))
    loss = 2*sqrt_above(F(K**2, 2*(M-1)*(M-K+1))
            + (1+eta)*K/(2*eta*(1-eta))*F(bits,M))
    e1 = cloning + loss + 24*(1+eta)/(eta*d*M)
    e2 = 4*sqrt_above(K*delta)
    # For 0 < e <= 2^-b, b>=2, use (b+3)2^-b for the h2 term
    # and 16*2^-b for 2 e log2(K+1).
    assert K+1 < 2**8
    def penalty(e):
        b = e.denominator.bit_length() - e.numerator.bit_length() - 1
        while e <= F(1,1 << (b+1)):
            b += 1
        assert b >= 2 and e <= F(1,1 << b)
        print(f'epsilon < 2^-{b}',flush=True)
        return F(b+19, 1 << b)
    return penalty(e1)+penalty(e2)+32*(1+eta)/(eta*M)
