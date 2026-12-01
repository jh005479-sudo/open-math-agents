import Mathlib

open Set MeasureTheory

namespace GaussianLine

noncomputable def gaussian (x : ℝ) := Real.exp (-(x ^ 2) / 2)
noncomputable def kernel (rate x y : ℝ) := Real.exp (-rate * |x-y|)
noncomputable def density (rate y : ℝ) := (rate ^ 2 + 1 - y ^ 2) / (2*rate) * gaussian y
noncomputable def endpointMass (rate R : ℝ) := (rate-R) / (2*rate) * gaussian R
noncomputable def primitive (rate q c y : ℝ) :=
  ((q+y) * Real.exp (c+q*y-y^2/2)) / (2*rate)

theorem primitive_derivative (rate q c y : ℝ) :
    HasDerivAt (primitive rate q c) (((q^2+1-y^2) * Real.exp (c+q*y-y^2/2))/(2*rate)) y := by
  have h : HasDerivAt (fun t : ℝ => c+q*t-t^2/2) (q-y) y := by
    exact ((((hasDerivAt_id y).const_mul q).const_add c).sub
      (((hasDerivAt_id y).pow 2).div_const 2)).congr_deriv (by simp only [id_eq];ring)
  exact ((((hasDerivAt_id y).const_add q).mul h.exp).div_const (2*rate)).congr_deriv (by simp only [id_eq];ring)

theorem convolution {rate R x : ℝ} (hl : 0<rate) (hx : x∈Icc (-R) R) :
    (∫ y in (-R)..R, kernel rate x y * density rate y) +
      endpointMass rate R * (kernel rate x (-R) + kernel rate x R) = gaussian x := by
  let f (y : ℝ) := kernel rate x y * density rate y
  have cf : Continuous f := by unfold f kernel density gaussian;fun_prop
  have left (y : ℝ) (hy : y≤x) : HasDerivAt (primitive rate rate (-rate*x)) (f y) y := by
    apply (primitive_derivative rate rate (-rate*x) y).congr_deriv
    unfold f kernel density gaussian
    rw [abs_of_nonneg (sub_nonneg.mpr hy),show -rate*x+rate*y-y^2/2= -rate*(x-y)+(-(y^2)/2) by ring,Real.exp_add]
    ring
  have right (y : ℝ) (hy : x≤y) : HasDerivAt (primitive rate (-rate) (rate*x)) (f y) y := by
    apply (primitive_derivative rate (-rate) (rate*x) y).congr_deriv
    unfold f kernel density gaussian
    rw [abs_of_nonpos (sub_nonpos.mpr hy),show rate*x+ -rate*y-y^2/2= -rate*(-(x-y))+(-(y^2)/2) by ring,Real.exp_add]
    ring
  have l := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (show ContinuousOn (primitive rate rate (-rate*x)) _ by unfold primitive;fun_prop)
    (fun y hy => left y hy.2.le) (cf.intervalIntegrable ..)
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
    (show ContinuousOn (primitive rate (-rate) (rate*x)) _ by unfold primitive;fun_prop)
    (fun y hy => right y hy.1.le) (cf.intervalIntegrable ..)
  change (∫ y in (-R)..R, f y) + _ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable (-R) x) (cf.intervalIntegrable x R),l,r]
  unfold primitive endpointMass kernel gaussian
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1),abs_of_nonpos (sub_nonpos.mpr hx.2)]
  rw [show -rate*x+rate*x-x^2/2= -(x^2)/2 by ring,show rate*x+ -rate*x-x^2/2= -(x^2)/2 by ring]
  rw [show -rate*x+rate*(-R)-(-R)^2/2= -rate*(x-(-R))+(-(R^2)/2) by ring,Real.exp_add,
      show rate*x+ -rate*R-R^2/2= -rate*(-(x-R))+(-(R^2)/2) by ring,Real.exp_add]
  field_simp
  ring

theorem bulk_nonnegative_iff {rate R : ℝ} (hl : 0<rate) (hR : 0<R) :
    (∀ x∈Ioo (-R) R, 0≤density rate x) ↔ R^2≤rate^2+1 := by
  constructor
  · intro h
    have cf : Continuous (density rate) := by unfold density gaussian;fun_prop
    have hc : IsClosed {x : ℝ | 0≤density rate x} := isClosed_le continuous_const cf
    have hs : Icc (-R) R ⊆ {x : ℝ | 0≤density rate x} := by
      rw [← closure_Ioo (show -R≠R by linarith)]
      exact hc.closure_subset_iff.mpr (fun x hx => h x hx)
    have hh : 0≤density rate R := hs ⟨by linarith,le_rfl⟩
    have hnum := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp hh
    change 0 ≤ (rate^2+1-R^2)/(2*rate) at hnum
    rw [le_div_iff₀ (show 0<2*rate by positivity),zero_mul] at hnum
    linarith
  · intro h x hx
    have hsq : x^2≤R^2 := sq_le_sq' hx.1.le hx.2.le
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (Real.exp_pos _).le

theorem endpoint_nonnegative_iff {rate R : ℝ} (hl : 0<rate) :
    0≤endpointMass rate R ↔ R≤rate := by
  unfold endpointMass gaussian
  rw [mul_nonneg_iff_of_pos_right (Real.exp_pos _),le_div_iff₀ (show 0<2*rate by positivity),zero_mul,sub_nonneg]

end GaussianLine
