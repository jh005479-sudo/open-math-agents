import Mathlib

namespace TwoCandidateObstruction

/-- The quadratic upper bound for the first candidate increases up to the endpoint. -/
theorem endpoint_quadratic {c C k h : ℝ} (hC : c ≤ C)
    (hh : 0 ≤ h) (hk : C * h ≤ k) :
    c * k - c ^ 2 * h / 2 ≤ C * k - C ^ 2 * h / 2 := by
  have ht : 0 ≤ k - (C + c) * h / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) hh]
  nlinarith [mul_nonneg (sub_nonneg.mpr hC) ht]

/-- An upper bound on either candidate's cap probability can be substituted separately. -/
theorem hit_bound {a b A B : ℝ} (ha : a ≤ A) (hb : b ≤ B)
    (hA : A ≤ 1) (hb' : b ≤ 1) :
    a + b - a * b ≤ A + B - A * B := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb'),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hA)]

/-- Necessary selection and the certified cap bounds cannot all hold. -/
theorem cap_contradiction {a b target : ℝ}
    (ha : a ≤ 852 / 10000) (hb : b ≤ 356 / 10000)
    (ht : 1186 / 10000 ≤ target) (hsel : target ≤ a + b - a * b) : False := by
  have hb' : b ≤ 1 := by linarith
  have h := hit_bound ha hb (by norm_num) hb'
  linarith

end TwoCandidateObstruction

#print axioms TwoCandidateObstruction.endpoint_quadratic
#print axioms TwoCandidateObstruction.hit_bound
#print axioms TwoCandidateObstruction.cap_contradiction
