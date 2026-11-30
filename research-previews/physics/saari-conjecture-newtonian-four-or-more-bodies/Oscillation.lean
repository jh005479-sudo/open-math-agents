import Mathlib

open Set

namespace SaariOrthogonal

/-- A nowhere-zero scalar oscillator has less than a half-period between
    any two times in its domain if its restoring coefficient is at least w². -/
theorem scalar_interval {w a b : ℝ} (hw : 0 < w) (hab : a ≤ b)
    {y v k : ℝ → ℝ} (hy : ∀ t ∈ Icc a b, y t ≠ 0)
    (dy : ∀ t ∈ Icc a b, HasDerivAt y (v t) t)
    (dv : ∀ t ∈ Icc a b, HasDerivAt v (-k t * y t) t)
    (lower : ∀ t ∈ Icc a b, w^2 ≤ k t) : w * (b-a) < Real.pi := by
  let angle := fun t => Real.arctan (v t / (w*y t))
  let slope := fun t => -w * (k t * (y t)^2 + (v t)^2) /
    (w^2 * (y t)^2 + (v t)^2)
  have hder (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt angle (slope t) t := by
    have hn := mul_ne_zero hw.ne' (hy t ht)
    have h := ((dv t ht).div ((dy t ht).const_mul w) hn).arctan
    convert h using 1 <;> dsimp [slope, angle, Pi.div_apply]
    have hpos : 0 < w^2 * (y t)^2 + (v t)^2 :=
      add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hw) (sq_pos_of_ne_zero (hy t ht))) (sq_nonneg _)
    have hp : 0 < 1 + (v t / (w*y t))^2 := by positivity
    field_simp [hn, hpos.ne', hp.ne', hw.ne', hy t ht]
    ring
  have hbound (t : ℝ) (ht : t ∈ Icc a b) : slope t ≤ -w := by
    have hpos : 0 < w^2 * (y t)^2 + (v t)^2 :=
      add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hw) (sq_pos_of_ne_zero (hy t ht))) (sq_nonneg _)
    apply (div_le_iff₀ hpos).2
    nlinarith [mul_nonneg (mul_nonneg hw.le (sub_nonneg.mpr (lower t ht))) (sq_nonneg (y t))]
  have hdelta := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (f := angle) (C := -w)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (hder t (interior_subset ht)).deriv ▸ hbound t (interior_subset ht))
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  dsimp [angle] at hdelta
  linarith [Real.arctan_lt_pi_div_two (v a / (w*y a)),
    Real.neg_pi_div_two_lt_arctan (v b / (w*y b))]

/-- A three-vertex graph with no isolated vertex couples all frequencies. -/
theorem three_frequencies {a b c x y z : ℝ}
    (hxy : (a-b)*x=0) (hxz : (a-c)*y=0) (hyz : (b-c)*z=0)
    (ha : x≠0 ∨ y≠0) (hb : x≠0 ∨ z≠0) (hc : y≠0 ∨ z≠0) :
    a=b ∧ b=c := by
  have ab (h : x≠0) : a=b := sub_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_right h)
  have ac (h : y≠0) : a=c := sub_eq_zero.mp ((mul_eq_zero.mp hxz).resolve_right h)
  have bc (h : z≠0) : b=c := sub_eq_zero.mp ((mul_eq_zero.mp hyz).resolve_right h)
  rcases ha with h | h
  · rcases hc with j | j
    · exact ⟨ab h, (ab h).symm.trans (ac j)⟩
    · exact ⟨ab h, bc j⟩
  · rcases hb with j | j
    · exact ⟨ab j, (ab j).symm.trans (ac h)⟩
    · exact ⟨(ac h).trans (bc j).symm, bc j⟩

end SaariOrthogonal

#print axioms SaariOrthogonal.scalar_interval
#print axioms SaariOrthogonal.three_frequencies
