"""Rational bounds for the two-candidate obstruction at 0 < C <= 1/5."""

from fractions import Fraction as F


c = F(1, 5)
r = F(15, 16)
u = 1 - r
j = u**2 / 2 - u**3 / 6
s_lower = F(9797, 10000)
root_lower = F(55677, 10000)
root_upper = F(55678, 10000)
assert s_lower**2 < 1 - c**2
assert root_lower**2 < 31 < root_upper**2

# Classical elementary bounds 3.14 < pi < 22/7.
pi_lower, pi_upper = F(314, 100), F(22, 7)
argument = 1 / root_lower
theta_upper = 2 * (argument - argument**3 / 3 + argument**5 / 5)
alpha_upper = 2 * theta_upper / pi_lower
h_upper = (theta_upper - r * root_lower / 16) / pi_lower
k_upper = r * root_upper / (16 * pi_lower)
k_lower = r * root_lower / (16 * pi_upper)
assert k_lower > c * (u - j)
assert 0 < h_upper and 2 * s_lower / pi_upper - c / 2 > 0

a_upper = u + c * k_upper - c**2 * (u - j) / 2 + 2 * alpha_upper * (1 - s_lower) / 3
b_upper = 2 * h_upper / (2 * s_lower / pi_upper - c / 2)
target_lower = s_lower * (1 - r**2)
assert a_upper < F(852, 10000) < 1
assert b_upper < F(356, 10000) < 1
assert target_lower > F(1186, 10000)
assert F(852, 10000) + F(356, 10000) - F(852, 10000) * F(356, 10000) < F(1186, 10000)
assert target_lower - (a_upper + b_upper - a_upper * b_upper) > F(1, 1000)
print("For 0 < C <= 1/5, the steering target exceeds the candidate hit bound by more than 1/1000.")
