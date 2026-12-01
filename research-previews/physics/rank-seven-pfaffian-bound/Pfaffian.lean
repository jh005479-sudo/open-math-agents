import Mathlib

namespace PfaffianLink

/-- Every skew complex matrix with an odd number of rows and columns is singular. -/
theorem odd_skew_det (n : ℕ) (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℂ)
    (h : A.transpose = -A) : A.det = 0 := by
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_transpose, Matrix.det_neg] at hdet
  simp only [Fintype.card_fin, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at hdet
  linear_combination (norm := ring_nf) (1/2 : ℂ) * hdet

/-- Summing the odd-compression estimate for a five-plane uses two pair cross rows. -/
theorem five_link_sum {ι : Type*} [Fintype ι] (p a t : ι → ℝ) (η d : ℝ)
    (hd : 0 < d) (h : ∀ i, 2*p i ≤ η*(4*a i+t i))
    (ha : ∑ i, a i = d/2) (ht : ∑ i, t i = 5*d) :
    (2/(3*d))*∑ i, p i ≤ (7/3)*η := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ha, ht] at hh
  field_simp [hd.ne']
  nlinarith

theorem physical_gap (x y z : ℝ) (hxy : 0 ≤ x*y) (hz : 0 ≤ z)
    (hs : x + y + z ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (56/49 : ℝ)*x*y*z^2 ≤ 1/56 := by
  have h1 : 4*x*y ≤ (x+y)^2 := by nlinarith [sq_nonneg (x-y)]
  have h2 : 4*(x+y)*z ≤ (x+y+z)^2 := by nlinarith [sq_nonneg (x+y-z)]
  have h3 : (x+y+z)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 1+(x+y+z) by linarith)]
  have h4 : (4*(x+y)*z)^2 ≤ 1 := by
    have := mul_nonneg (show 0 ≤ 1-4*(x+y)*z by linarith) (show 0 ≤ 1+4*(x+y)*z by positivity)
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg z)]

theorem beta_two_tail (z : ℝ) :
    (1-z)^6 + 6*z*(1-z)^5 = (1-z)^5*(1+5*z) := by ring

#print axioms odd_skew_det
#print axioms five_link_sum
#print axioms physical_gap
#print axioms beta_two_tail

end PfaffianLink
