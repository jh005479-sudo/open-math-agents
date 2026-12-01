import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Interval

namespace HausdorffPositive

/-- Every finite derivative on the open interval is needed in the fundamental
theorem of calculus; only its numerical bound is almost everywhere. -/
theorem line_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a≤b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (bound : ∀ᵐ x ∂volume.restrict (Icc a b), ‖deriv f x‖≤M) :
    |f b-f a| ≤ M*(b-a) := by
  have int : IntegrableOn (deriv f) (Icc a b) :=
    Measure.integrableOn_of_bounded (by simp [Real.volume_Icc])
      (stronglyMeasurable_deriv f).aestronglyMeasurable bound
  have ft := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le_real hab hc
    (fun x hx => (hd x hx).hasDerivAt.hasDerivWithinAt) int
  have ae := (ae_restrict_iff' measurableSet_Icc).mp bound
  have norm := intervalIntegral.norm_integral_le_of_norm_le_const_ae (C:=M) (f:=deriv f)
    (a:=a) (b:=b) (by
      filter_upwards [ae] with x ok h
      exact ok (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hab] using h)))
  rw [ft,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at norm
  exact norm

/-- An almost-everywhere length bound holds pointwise for every derivative
when the function is differentiable at every point of the open set. -/
theorem pointwise_bound {f : ℝ → ℝ} {U : Set ℝ} (openU : IsOpen U)
    (diff : ∀ x ∈ U, DifferentiableAt ℝ f x) {M : ℝ} (nonneg : 0 ≤ M)
    (bound : ∀ᵐ x ∂volume.restrict U, ‖deriv f x‖ ≤ M) {z : ℝ} (hz : z ∈ U) :
    ‖deriv f z‖ ≤ M := by
  obtain ⟨a,b,⟨za,zb⟩,within⟩ := mem_nhds_iff_exists_Ioo_subset.mp (openU.mem_nhds hz)
  have segment {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (ord : u ≤ v) :
      |f v-f u| ≤ M*(v-u) := by
    have sub : Icc u v ⊆ U := fun w hw =>
      within ⟨hu.1.trans_le hw.1,hw.2.trans_lt hv.2⟩
    apply line_bound ord
    · exact fun w hw => (diff w (sub hw)).continuousAt.continuousWithinAt
    · exact fun w hw => diff w (sub ⟨hw.1.le,hw.2.le⟩)
    · exact bound.filter_mono (ae_mono (Measure.restrict_mono_set volume sub))
  apply norm_deriv_le_of_lip' nonneg
  filter_upwards [Ioo_mem_nhds za zb] with x hx
  rcases le_total z x with h|h
  · simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] using segment ⟨za,zb⟩ hx h
  · have val := segment hx ⟨za,zb⟩ h
    rw [abs_sub_comm] at val
    simpa only [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using val

/-- Every measure dominating length has the same essential derivative bound
on the open set if the derivative exists at every point there. -/
theorem same_essential_bound {f : ℝ → ℝ} {U : Set ℝ} (openU : IsOpen U)
    (diff : ∀ x ∈ U, DifferentiableAt ℝ f x) (ν : Measure ℝ) (dom : volume ≪ ν) :
    eLpNormEssSup (deriv f) (ν.restrict U)=eLpNormEssSup (deriv f) (volume.restrict U) := by
  let C := eLpNormEssSup (deriv f) (volume.restrict U)
  apply le_antisymm _ (eLpNormEssSup_mono_measure _ (dom.restrict U))
  change _ ≤ C
  by_cases top : C=⊤
  · rw [top]; exact le_top
  have ae : ∀ᵐ x ∂volume.restrict U, ‖deriv f x‖ ≤ C.toReal := by
    filter_upwards [enorm_ae_le_eLpNormEssSup (deriv f) (volume.restrict U)] with x hx
    simpa only [toReal_enorm] using (ENNReal.toReal_mono top hx)
  have all : ∀ᵐ x ∂ν.restrict U, ‖deriv f x‖ ≤ C.toReal :=
    (ae_restrict_mem openU.measurableSet).mono (fun x hx =>
      pointwise_bound openU diff ENNReal.toReal_nonneg ae hx)
  simpa only [ENNReal.ofReal_toReal top] using eLpNormEssSup_le_of_ae_bound all

/-- On the real line, the registered comparison holds for measuring dimension
zero. Zero-dimensional Hausdorff measure detects each point. -/
theorem zero_one {f : ℝ → ℝ} {U : Set ℝ} (openU : IsOpen U)
    (ae : ∀ᵐ x ∂(Measure.hausdorffMeasure 0).restrict U, DifferentiableAt ℝ f x) :
    eLpNormEssSup (deriv f) ((Measure.hausdorffMeasure 0).restrict U) =
    eLpNormEssSup (deriv f) ((Measure.hausdorffMeasure 1).restrict U) := by
  have null {s : Set ℝ} (zero : (Measure.hausdorffMeasure 0) s=0) : s=∅ := by
    by_contra h
    have non : s.Nonempty := Set.nonempty_iff_ne_empty.mpr h
    have one := Measure.one_le_hausdorffMeasure_zero_of_nonempty non
    rw [zero] at one
    norm_num at one
  have single := (ae_restrict_iff' openU.measurableSet).mp ae
  rw [ae_iff] at single
  have empty := null single
  have diff (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ f x := by
    by_contra no
    have elem : x ∈ {t | ¬(t ∈ U → DifferentiableAt ℝ f t)} := fun h => no (h hx)
    rw [empty] at elem
    exact elem
  have ac : volume ≪ (Measure.hausdorffMeasure 0 : Measure ℝ) := by
    intro s hs
    rw [null hs,measure_empty]
  rw [MeasureTheory.hausdorffMeasure_real]
  exact same_essential_bound openU diff _ ac

end HausdorffPositive
