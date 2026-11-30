"""Exact endpoint inequality for the arbitrary correlated-pair obstruction."""

from fractions import Fraction as F

c_max = F(1, 35)
s_min = F(99959, 100000)
r = F(1, 9)
t_max = F(2, 5)
assert 2 * c_max**2 < 1
assert s_min**2 < 1 - c_max**2
north_at_least = s_min*r - c_max - F(4, 3)*(1 - s_min)
southern_latitude_moment = t_max*(north_at_least - (1 + c_max)*r**2 / 2) - t_max**3 / 6
strip_upper = F(22, 7)*r**2 / 2
margin = southern_latitude_moment - strip_upper
assert margin > F(1, 6000)
print(f"Vertical-band lower bound minus strip upper bound is at least {margin} > 1/6000.")
