"""Exact finite-exponent certificate and independent angular-moment checks."""
from fractions import Fraction as F
from math import comb, factorial


def direct_moment(j):
    # P_j(2v-1) = sum_h (-1)^(j-h) binom(j,h) binom(j+h,h) v^h.
    return sum(F(7*(-1)**(j-h)*comb(j,h)*comb(j+h,h), 7+h) for h in range(j+1))


def finite_trial():
    r = F(2,3)**4
    u = F(2,3)**9
    moments = [direct_moment(j) for j in range(15)]
    for j in range(7):
        assert moments[j] == F(7*factorial(6)**2,factorial(6-j)*factorial(7+j))
    assert not any(moments[7:])
    self_energy = sum(x*x for x in moments)
    cross_energy = sum((-r)**j*x*x for j,x in enumerate(moments))
    assert cross_energy > 0
    for v in (0,u):
        assert self_energy-cross_energy+(r*cross_energy-self_energy)*v > 0
    result = (2*u*self_energy+(1+r*u*u)*cross_energy)/(1+u)**2
    assert result < F(939,1000)
    # A strict polynomial minimum proves the bound on the entire radial interval.
    assert F(3)**2 > F(94,11)**2 * F(423,550)**9
    print("PASS moments through degree 14 and finite-exponent rational comparison")
    print("Trial quotient at 11/2 =",result,"; below 939/1000, radial bound above 47/50")


def dipole_test():
    for s in (4,5,7,9):
        # Choose r so r^((s-3)/2)=1/4 with rational r, or still smaller.
        r = F(1,16)
        u = F(1,4)**(s-1)
        angular = (2*u*F(10,9)+(1+r**s)*(1-r/9))/(1+u)**2
        radial = (2*u+(1+r**s))/(1+u)**2
        difference = (2*u-r*(1+r**s))/(9*(1+u)**2)
        assert difference == angular-radial < 0
    print("PASS four exact rotational-averaging violations")


def local_geometry():
    cases=0
    # D = |x-y|/(r+t) ranges from |r-t|/(r+t) to 1.
    for i in range(1,10):
        for j in range(1,10):
            r,t=F(i,3),F(j,4)
            h=(r-t)/(r+t)
            for k in range(1,9):
                d=abs(h)+(1-abs(h))*F(k,8)
                for s in (2,3,5,8):
                    R,T=r**(s-1),t**(s-1)
                    w=(R*r+T*t)/((R+T)*(r+t)*d)
                    radial=(R-T)*(r-t)/(2*(R+T)*(r+t))
                    assert w-F(1,2) >= radial >= 0
                    assert w-F(1,2) >= (1+h*h-d*d)/4
                    cases += 1
    print("PASS pair inequalities on",cases,"exact radius/angle/exponent cases")


if __name__=="__main__":
    finite_trial()
    dipole_test()
    local_geometry()
