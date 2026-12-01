import Mathlib

namespace StabilizerCube

/-- A four-factor monomial loses at least the average relative loss of its factors. -/
theorem product_loss (a b c d : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hc : c ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1) :
    4*(1-a*b*c*d) ≥ (1-a)+(1-b)+(1-c)+(1-d) := by
  have aux (w x y z : ℝ) (hw : 0 ≤ w) (hx : x ∈ Set.Icc 0 1)
      (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
      w*x*y*z ≤ w := by
    calc
      w*x*y*z ≤ w*x*y*1 := mul_le_mul_of_nonneg_left hz.2 (mul_nonneg (mul_nonneg hw hx.1) hy.1)
      _ ≤ w*x*1 := by simpa using mul_le_of_le_one_right (mul_nonneg hw hx.1) hy.2
      _ ≤ w := by simpa using mul_le_of_le_one_right hw hx.2
  nlinarith [aux a b c d ha.1 hb hc hd, aux b a c d hb.1 ha hc hd,
    aux c a b d hc.1 ha hb hd, aux d a b c hd.1 ha hb hc]

/-- The three weights on a nonzero binary plane pay for its pair mass. -/
theorem three_weights (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    9*a*b*c ≤ (a+b+c)*(a*b+b*c+c*a) := by
  nlinarith [mul_nonneg (sq_nonneg (a-b)) hc, mul_nonneg (sq_nonneg (b-c)) ha,
    mul_nonneg (sq_nonneg (c-a)) hb]

/-- The rank-two and rank-three zero fibers fit inside the spare rank-one budget. -/
theorem cube_absorb (p s t u : ℝ) (ht : t ≤ s^2) (hu : u ≤ 14*p^2) :
    14*p^2*t + u*(s^2-t) + s^4 ≤ 14*p^2*s^2 + s^4 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)]

#print axioms product_loss
#print axioms three_weights
#print axioms cube_absorb

end StabilizerCube
