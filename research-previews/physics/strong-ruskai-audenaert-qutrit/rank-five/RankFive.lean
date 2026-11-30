import Mathlib

namespace ThreeQutritBranches

/-- Real dimensions: the marginal on the full support has rank q and the
three summands have supports of dimension at least d+1. -/
theorem tangent_dimension_margin (d r q : ℤ) (hd : 3 ≤ d) (hr0 : 0 ≤ r)
    (hr : r ≤ d+2) (hq : q ≤ d^2) :
    5 ≤ 3*((d+1)^2-q) - (r^2-q) := by
  have hsq : r^2 ≤ (d+2)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ d+2+r by omega)]
  nlinarith

/-- On a connected domain, the integer in a lifted one-third turn is fixed.
Three successive copies of such a turn cannot have zero total lift. -/
theorem no_three_lifted_turns (a b c : ℝ) (k : ℤ)
    (h₁ : b-a = 1/3+(k:ℝ)) (h₂ : c-b = 1/3+(k:ℝ))
    (h₃ : a-c = 1/3+(k:ℝ)) : False := by
  have h : (3:ℝ)*(k:ℝ) = -1 := by linarith
  have h' : (3:ℤ)*k = -1 := by exact_mod_cast h
  omega

end ThreeQutritBranches

#print axioms ThreeQutritBranches.tangent_dimension_margin
#print axioms ThreeQutritBranches.no_three_lifted_turns
