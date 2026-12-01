import Mathlib.Tactic

namespace StochasticDepth

theorem replacement_recurrence (total s : ℝ) :
    1 + 2 * (total + s + 2 * total * s) = (1 + 2 * total) * (1 + 2 * s) := by ring

theorem spectral_product_identity (a b c : ℝ) :
    (a + (1+c)*b) * ((1+c)*a + b) =
      (2+c)^2*a*b + (1+c)*(a-b)^2 := by ring

theorem three_stage_pair_bound (c : ℝ) (hc : 0 ≤ c) (hu : c ≤ 1) :
    (1+2*c)^2 ≤ 3*(2+c) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 4*c+5 by linarith)]

theorem two_stage_dimension_condition (m M : ℝ) :
    (2*m-1)*(M-1) ≥ (m+1)*(M+1) ↔ (m-2)*(M-3) ≥ 6 := by
  constructor <;> intro h <;> nlinarith

#print axioms replacement_recurrence
#print axioms spectral_product_identity
#print axioms three_stage_pair_bound
#print axioms two_stage_dimension_condition

end StochasticDepth
