"""Exact supporting checks for the planar mass concentration estimate."""
from fractions import Fraction as F
from math import isqrt

K10 = F(5, 8)**10

def inertia_factor(h):
    return 1 + 1/(4*(1-h))

def excludes_stability(n, k):
    h = k/n
    if h >= 1:
        return False
    # Sixth powers clear h^(3/2) and (5/8)^(5/3) without radical rounding.
    return (8*(2*n-3)*inertia_factor(h))**6 * h**9 < K10

def check_examples():
    examples = [
        ([(0, 0), (0, 4), (3, 0), (3, 4)], [1, 2, 3, 4]),
        ([(0, 0), (0, 4), (3, 0), (3, 4)], [10**5, 1, 1, 1]),
        ([(-11, 0), (-7, 0), (-2, 0), (0, 0), (3, 0), (9, 0)], [1]*6),
        ([(2**i, 3) for i in range(12)], [2**i for i in range(12)]),
    ]
    for points, masses in examples:
        m = [F(a, sum(masses)) for a in masses]
        h = max(m)
        I = sum(w*(x*x+y*y) for (x,y), w in zip(points,m))
        xb = sum(w*x for (x,y),w in zip(points,m))
        yb = sum(w*y for (x,y),w in zip(points,m))
        I -= xb*xb+yb*yb
        d = [None]*len(m)
        U = S = F(0)
        for i, (x,y) in enumerate(points):
            for j in range(i):
                X, Y = points[j]
                r2 = (x-X)**2+(y-Y)**2
                r = isqrt(r2)
                assert r*r == r2 and r > 0
                for idx in (i,j):
                    d[idx] = r if d[idx] is None else min(d[idx],r)
                U += m[i]*m[j]/r
                S += (m[i]+m[j])/r**3
        spread = sum(w*dist**2 for dist,w in zip(d,m))/8
        assert I + spread <= I*inertia_factor(h)
        assert sum(w/dist**3 for dist,w in zip(d,m)) <= S
        assert (I*S/U*8*inertia_factor(h))**6 * h**9 >= K10
    print("Four exact configurations with varied positions and unequal masses passed.")

def main():
    # For the optimizer g=B(1-t)^a at R=1, pi*B=a+1.
    a = F(2, 3)
    power = F(5, 2)
    height_times_pi = F(5, 3)
    assert height_times_pi/(a+1) == 1
    J = height_times_pi * (1/(a+1)-1/(a+2))   # integral of t*(1-t)^a
    # Cube of pi*J*(int g^power)^(2/3), with all pi factors cancelling.
    assert J**3 * height_times_pi**5/(a*power+1)**2 == F(5,8)**5
    assert a*(power-1) == 1 and J == F(3,8)
    assert K10/24**6 > F(7129,100000)**9
    cases = [(F(1),1914), (F(101,100),1972), (F(11,10),2549),
             (F(3,2),6466), (F(2),15329), (F(4),122641)]
    for k, n in cases:
        assert not excludes_stability(n-1, k)
        assert excludes_stability(n, k)
        print("largest / mean <=", k, "excludes stability from n =", n)
    check_examples()

if __name__ == '__main__':
    main()
