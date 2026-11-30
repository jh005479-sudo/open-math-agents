"""Symbolic order-four Newtonian Taylor test at the square in Q[sqrt(2), L, u, v]."""
from collections import defaultdict
from fractions import Fraction as F


class Poly:
    """Monomials are indexed by powers of sqrt(2), L, u, v in that order."""

    def __init__(self, terms):
        self.terms = {key: F(value) for key, value in terms.items() if value}

    def __add__(self, other):
        result = defaultdict(F, self.terms)
        for key, value in polynomial(other).terms.items():
            result[key] += value
        return Poly(result)

    __radd__ = __add__

    def __neg__(self):
        return Poly({key: -value for key, value in self.terms.items()})

    def __sub__(self, other):
        return self + (-polynomial(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        result = defaultdict(F)
        for a, x in self.terms.items():
            for b, y in polynomial(other).terms.items():
                e, l, u, v = (i+j for i, j in zip(a, b))
                result[(e % 2, l, u, v)] += 2**(e//2) * x*y
        return Poly(result)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return self * (F(1)/scalar)

    def __pow__(self, n):
        assert n >= 0
        result = polynomial(1)
        for _ in range(n):
            result = result*self
        return result

    def __eq__(self, other):
        return self.terms == polynomial(other).terms


def polynomial(value):
    if isinstance(value, Poly):
        return value
    return Poly({(0, 0, 0, 0): value})


ROOT = Poly({(1, 0, 0, 0): 1})
L = Poly({(0, 1, 0, 0): 1})
U = Poly({(0, 0, 1, 0): 1})
V = Poly({(0, 0, 0, 1): 1})


def product_coefficient(x, y, k):
    return sum((x[j]*y[k-j] for j in range(k+1)), polynomial(0))


def weight(x, i, j, k, exponent):
    """Taylor coefficients of (x_i^2+x_j^2)^exponent, about x=(0,1,1)."""
    g = [product_coefficient(x[i], x[i], h) + product_coefficient(x[j], x[j], h)
         for h in range(k+1)]
    constant = 1 if i == 0 or j == 0 else 2
    assert g[0] == constant
    if constant == 1:
        pol = [polynomial(1)]
    else:
        assert exponent in (F(-1, 2), F(-3, 2))
        pol = [ROOT/(2 if exponent == F(-1, 2) else 4)]
    for h in range(1, k+1):
        total = sum((((exponent+1)*b - h)*g[b]*pol[h-b] for b in range(1, h+1)),
                    polynomial(0))
        pol.append(total/(h*constant))
    return pol


def newton_jets():
    # Velocity is (u,v,-v) because the radius is constant at (0,1,1).
    x = [[polynomial(0), U], [polynomial(1), V], [polynomial(1), -V]]
    for k in range(3):
        for i in range(3):
            pair_terms = [product_coefficient(x[i], weight(x, i, j, k, F(-3, 2)), k)
                          for j in range(3) if j != i]
            acceleration = -sum(pair_terms) - L*x[i][k]
            x[i].append(acceleration/((k+1)*(k+2)))
    return [sum((weight(x, i, j, k, F(-1, 2))[k] for i in range(3) for j in range(i)),
                polynomial(0)) for k in range(5)]


def insert_squared_speeds(poly, a, b):
    result = polynomial(0)
    for (e, l, u, v), coefficient in poly.terms.items():
        assert u % 2 == 0 and v % 2 == 0
        result += coefficient * ROOT**e * L**l * a**(u//2) * b**(v//2)
    return result


def main():
    w = newton_jets()
    assert ROOT*ROOT == 2
    assert w[0] == 2+ROOT/2
    assert w[1] == 0 and w[3] == 0
    assert w[2] == F(9, 8)+ROOT/2+(1+ROOT/4)*L - U**2 + (2-ROOT/4)*V**2
    a = (198+60*ROOT+(192+12*ROOT)*L)/127
    b = (112+7*ROOT)/508 + (31-6*ROOT)*L/127
    assert a+2*b == w[0]+2*L
    assert insert_squared_speeds(w[2], a, b) == 0
    residual = insert_squared_speeds(w[4], a, b)
    expected = (-19973-110254*ROOT)/516128
    expected += (-108944-27891*ROOT)*L/129032
    expected += (-68617+18246*ROOT)*L**2/64516
    assert residual == expected
    assert -68617 + 2*18246 < 0  # sqrt(2)<2
    print("PASS: full symbolic Newtonian four-jet, two speed identities and strict sign for all L>=0.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so every check executes.")
    main()
