import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FilteredRadialPPT

/-- Sufficient odds-product bound for the normalized depolarizing contribution. -/
theorem filtered_odds (x y h : ℝ) (hx : 0 ≤ x) (hx3 : 3*x ≤ 1)
    (hy : y*h ≤ 3) : x*y*h ≤ 1 := by
  calc x*y*h = x*(y*h) := by ring
       _ ≤ x*3 := mul_le_mul_of_nonneg_left hy hx
       _ ≤ 1 := by linarith

/-- The two rectangular dimensions after complementing the idempotent
    have this same quadratic expression. -/
theorem reflection_invariant (c d r : ℤ) :
    (r*c-d)^2+c^2-r*(r*c-d)*c = c^2+d^2-r*c*d := by ring

/-- The range handled by the matching construction satisfies the quadratic test. -/
theorem matching_range (c d r : ℝ) (hc : 0 ≤ c) (hcd : c ≤ d)
    (hupper : d ≤ (r-1)*c) : c^2+d^2-r*c*d ≤ 0 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hupper) (hc.trans hcd)
  have h2 := mul_nonneg (sub_nonneg.mpr hcd) hc
  nlinarith only [h1,h2]

/-- When the target dimension exceeds the column dimension, the gcd test fails. -/
theorem impossible_range (c d r g : ℝ) (hg : 0 ≤ g) (hgc : g ≤ c)
    (hd : 0 < d) (h : r*c < d) : g^2 < c^2+d^2-r*c*d := by
  have h1 := mul_pos (sub_pos.mpr h) hd
  have h2 := mul_nonneg (sub_nonneg.mpr hgc) (add_nonneg (hg.trans hgc) hg)
  nlinarith only [h1,h2]

end FilteredRadialPPT

#print axioms FilteredRadialPPT.filtered_odds
#print axioms FilteredRadialPPT.reflection_invariant
#print axioms FilteredRadialPPT.matching_range
#print axioms FilteredRadialPPT.impossible_range
