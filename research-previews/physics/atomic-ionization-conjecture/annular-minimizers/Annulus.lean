import Mathlib

namespace CoulombAnnulus

/-- Monotonicity in the squared Fourier frequency. -/
theorem frequency_ratio (a b x y : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 < x)
    (hxy : x ≤ y) : (a+x)/(b+x) ≤ (a+y)/(b+y) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy)]

/-- Comparison at the slowest mode as the mass parameter varies. -/
theorem mass_ratio (m M y : ℝ) (hm : 0 < m) (h : m ≤ M) (hy : 0 ≤ y)
    (hs : y ≤ m*M) : M/(M^2+y) ≤ m/(m^2+y) := by
  have hM : 0 < M := lt_of_lt_of_le hm h
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs)]

/-- The square comparison for Abel regularization of the Coulomb kernel. -/
theorem abel_square (q t w : ℝ) (hq' : q ≤ 1) (ht : 0 ≤ t)
    (ht' : t ≤ 1) : q*((1-t)^2+t*w) ≤ (1-q*t)^2+q*t*w := by
  have hsq : t^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1+t by linarith)]
  have hprod : q*t^2 ≤ 1 := by
    calc q*t^2 ≤ 1*t^2 := mul_le_mul_of_nonneg_right hq' (sq_nonneg t)
         _ ≤ 1 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hprod)]

end CoulombAnnulus

#print axioms CoulombAnnulus.frequency_ratio
#print axioms CoulombAnnulus.mass_ratio
#print axioms CoulombAnnulus.abel_square
