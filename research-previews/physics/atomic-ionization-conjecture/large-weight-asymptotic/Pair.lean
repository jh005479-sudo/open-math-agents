import Mathlib

namespace WeightedCoulomb

/-- Exact expression for the radial excess over one half. -/
theorem radial_gap (r t R T : ℝ) (h : (R+T)*(r+t) ≠ 0) :
    2*((R*r+T*t)/((R+T)*(r+t)))-1 = ((R-T)*(r-t))/((R+T)*(r+t)) := by
  apply (eq_div_iff h).2
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ h]
  ring

/-- The normalized geometric inequality giving antipodal localization. -/
theorem opposite_distance (h D w : ℝ) (hd : 0 < D) (hD : D ≤ 1)
    (hpair : 1+h^2 ≤ 2*D*w) : (1+h^2-D^2)/4 ≤ w-1/2 := by
  have hpos : 0 ≤ w := by
    by_contra! bad
    nlinarith [mul_neg_of_pos_of_neg hd bad, sq_nonneg h]
  have hw : 0 ≤ 2*w-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hD) hpos, sq_nonneg h]
  nlinarith [mul_nonneg (sub_nonneg.mpr hD) hw, sq_nonneg (1-D), sq_nonneg h]

/-- A lower bound for the excess on a same-side localized pair. -/
theorem same_side (η w : ℝ) (hη : 0 < η) (hs : η ≤ 1/32)
    (lower : (1-8*η) ≤ 16*η*w) : 1/(32*η) ≤ w-1/2 := by
  apply (div_le_iff₀ (by positivity : 0 < 32*η)).2
  nlinarith

end WeightedCoulomb

#print axioms WeightedCoulomb.radial_gap
#print axioms WeightedCoulomb.opposite_distance
#print axioms WeightedCoulomb.same_side
