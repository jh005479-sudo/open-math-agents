import Mathlib

namespace TetrahedralPurity

/-- The tetrahedral coherent moment has a squared deficit that controls the logical purity. -/
theorem coherent_deficit (x y z : ℝ) (hunit : x^2+y^2+z^2 = 1) :
    16/9 - ((2/3)*(1+x^4+y^4+z^4)+(8*Real.sqrt 3/3)*x*y*z) ≥
        (2/3)*(x^4+y^4+z^4-1/3) := by
  have hsq : (Real.sqrt 3*x*y*z)^2 ≤ (x^2*y^2+y^2*z^2+z^2*x^2)^2 := by
    calc
      _ = 3*(x^2*y^2*z^2)*(x^2+y^2+z^2) := by
        rw [hunit]
        simp only [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
        ring
      _ ≤ _ := by
        nlinarith [sq_nonneg (x^2*y^2-y^2*z^2), sq_nonneg (y^2*z^2-z^2*x^2),
          sq_nonneg (z^2*x^2-x^2*y^2)]
  have hbase : 0 ≤ x^2*y^2+y^2*z^2+z^2*x^2 := by positivity
  have hxyz : Real.sqrt 3*x*y*z ≤ x^2*y^2+y^2*z^2+z^2*x^2 := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0 < Real.sqrt 3*x*y*z+(x^2*y^2+y^2*z^2+z^2*x^2) by linarith)
    nlinarith
  have hu := congrArg (fun t : ℝ => t^2) hunit
  change (x^2+y^2+z^2)^2 = (1:ℝ)^2 at hu
  nlinarith

/-- The tail estimate is uniform through the boundary b = m. -/
theorem majority_tail (m b : ℝ) (hb : 0 ≤ b) (hm : b ≤ m) :
    14*m^2*b^2+b^4 ≤ 8*(m+b)^2*(2*m*b) := by
  have hM : 0 ≤ m := by linarith
  have residual : 0 ≤ (16*m-b)*b^3 := mul_nonneg (by linarith) (by positivity)
  nlinarith [mul_nonneg hb (pow_nonneg hM 3), mul_nonneg (sq_nonneg m) (sq_nonneg b)]

/-- The scalar tail estimate yields a linear bound on probability outside the code. -/
theorem code_bootstrap (e u : ℝ) (he : 0 ≤ e) (he' : e ≤ 3/50)
    (hcomp : e*(1-99*e/8) ≤ u) : e ≤ 4*u := by
  have h : (1/4:ℝ) ≤ 1-99*e/8 := by linarith
  nlinarith [mul_nonneg he (sub_nonneg.mpr h)]

#print axioms coherent_deficit
#print axioms majority_tail
#print axioms code_bootstrap

end TetrahedralPurity
