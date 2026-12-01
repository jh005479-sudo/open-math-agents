import Mathlib

open Set MeasureTheory Real
namespace GaussianSmallDisk

noncomputable def abelWeight (a b v : ℝ) := 1 / Real.sqrt ((v-a)*(b-v))
noncomputable def coordinate (a b v : ℝ) := (2*v-a-b)/(b-a)

theorem abel_primitive {a b v : ℝ} (h : v∈Ioo a b) :
    HasDerivAt (fun w => Real.arcsin (coordinate a b w)) (abelWeight a b v) v := by
  have hd : 0<b-a := sub_pos.mpr (h.1.trans h.2)
  have low : -1<coordinate a b v := (lt_div_iff₀ hd).mpr (by linarith [h.1])
  have high : coordinate a b v<1 := (div_lt_iff₀ hd).mpr (by linarith [h.2])
  have cs : HasDerivAt (coordinate a b) (2/(b-a)) v :=
    (((((hasDerivAt_id v).const_mul 2).sub_const a).sub_const b).div_const (b-a)).congr_deriv (by ring)
  have inside : 0<1-(coordinate a b v)^2 := by nlinarith [mul_pos (sub_pos.mpr high) (show 0<1+coordinate a b v by linarith)]
  have rad : 0<(v-a)*(b-v) := mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  have hs : Real.sqrt (1-(coordinate a b v)^2)=2*Real.sqrt ((v-a)*(b-v))/(b-a) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt inside.le,div_pow,mul_pow,Real.sq_sqrt rad.le]
    unfold coordinate
    field_simp
    ring
  apply ((Real.hasDerivAt_arcsin low.ne' high.ne).comp v cs).congr_deriv
  rw [hs]
  unfold abelWeight
  field_simp [Real.sqrt_ne_zero'.mpr rad]

theorem abel_kernel_integral {a b : ℝ} (hab : a<b) :
    ∫ v in a..b, abelWeight a b v=Real.pi := by
  have cont : Continuous (fun w => Real.arcsin (coordinate a b w)) := by unfold coordinate;fun_prop
  have hi : IntervalIntegrable (abelWeight a b) volume a b := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg cont.continuousOn
    · simpa only [min_eq_left hab.le,max_eq_right hab.le] using (fun x (hx : x∈Ioo a b) => abel_primitive hx)
    · intro x hx
      unfold abelWeight
      positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le cont.continuousOn (fun x hx => abel_primitive hx) hi]
  have ha : coordinate a b a = -1 := by unfold coordinate;apply (div_eq_iff (sub_ne_zero.mpr hab.ne')).mpr;ring
  have hb : coordinate a b b = 1 := by unfold coordinate;apply (div_eq_iff (sub_ne_zero.mpr hab.ne')).mpr;ring
  rw [ha,hb,Real.arcsin_one,Real.arcsin_neg_one]
  ring

theorem scalar_branch_at_zero {k : ℝ} (hk : 0<k) : 4/(Real.pi*k)-1=0 ↔ k=4/Real.pi := by
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · rintro rfl
    field_simp
    norm_num

theorem slope_at_zero {d : ℝ} (h : (-(Real.pi/4))*d+(16/Real.pi^2-5/3)=0) :
    d=(4/Real.pi)*(16/Real.pi^2-5/3) := by
  field_simp at h ⊢
  linarith

theorem rim_quantitative {t z c : ℝ} (hz : 0≤z) (hc : 0<c) (ht : t≤c/2)
    (hs : c*z/(1+z)≤t) : z≤2*t/c := by
  apply (le_div_iff₀ hc).mpr
  have h := (div_le_iff₀ (show 0<1+z by linarith)).mp hs
  nlinarith [mul_nonneg (show 0≤c/2-t by linarith) hz]

theorem moment_rate_floor {n rate : ℝ} (hn : 4≤n) (hl : 0<rate) (h1 : rate≤1)
    (hs : let m := (rate^2+n)/(rate*(n-1))
          rate*(n-1)*(n-3)*(rate*m^2+m^3) ≤ rate^4+2*n*rate^2+n*(n+2)) :
    n^3*(n-3)/(n-1)^2 ≤ rate^2*(1+2*n+n*(n+2)) := by
  let m := (rate^2+n)/(rate*(n-1))
  have a : 0<n-1 := by linarith
  have b : 0≤n-3 := by linarith
  have hden := mul_pos hl a
  have hm : n/(rate*(n-1)) ≤ m := div_le_div_of_nonneg_right (by nlinarith) hden.le
  have hm3 : (n/(rate*(n-1)))^3 ≤ m^3 := by gcongr
  have hf : rate^4≤1 := pow_le_one₀ hl.le h1
  have hsq : rate^2≤1 := pow_le_one₀ hl.le h1
  calc n^3*(n-3)/(n-1)^2 = rate^2*(rate*(n-1)*(n-3)*(n/(rate*(n-1)))^3) := by field_simp
    _ ≤ rate^2*(rate*(n-1)*(n-3)*(rate*m^2+m^3)) := by
      gcongr
      nlinarith [mul_nonneg hl.le (sq_nonneg m)]
    _ ≤ rate^2*(rate^4+2*n*rate^2+n*(n+2)) := by gcongr
    _ ≤ rate^2*(1+2*n+n*(n+2)) := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (show 0≤n by linarith) (sub_nonneg.mpr hsq)]) (sq_nonneg rate)

/-- The contribution of a polar half-ray entering a disk. Here d is the
half-length of its full chord and c is the signed projection of the center. -/
theorem half_ray {d c : ℝ} (hd : 0<d) (hc : |c|<d) :
    (∫ x in (0:ℝ)..(d-c), 1 / Real.sqrt (d^2-(x+c)^2))=Real.pi/2-Real.arcsin (c/d) := by
  have hcr := abs_lt.mp hc
  have hu : 0<d-c := sub_pos.mpr hcr.2
  let g (x : ℝ) := Real.arcsin ((x+c)/d)
  have cg : Continuous g := by unfold g;fun_prop
  have der (x : ℝ) (hx : x∈Ioo 0 (d-c)) : HasDerivAt g (1/Real.sqrt (d^2-(x+c)^2)) x := by
    have low : -1<(x+c)/d := (lt_div_iff₀ hd).mpr (by linarith [hx.1])
    have high : (x+c)/d<1 := (div_lt_iff₀ hd).mpr (by linarith [hx.2])
    have hsq : 0<d^2-(x+c)^2 := by
      nlinarith [mul_pos (show 0<d-(x+c) by linarith [hx.2]) (show 0<d+(x+c) by linarith [hx.1])]
    have hs : Real.sqrt (1-((x+c)/d)^2)=Real.sqrt (d^2-(x+c)^2)/d := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by nlinarith [mul_pos (sub_pos.mpr high) (show 0<1+(x+c)/d by linarith)]),div_pow,div_pow,Real.sq_sqrt hsq.le]
      field_simp
    apply ((Real.hasDerivAt_arcsin low.ne' high.ne).comp x (((hasDerivAt_id x).add_const c).div_const d)).congr_deriv
    change (1/Real.sqrt (1-((x+c)/d)^2))*(1/d)=_
    rw [hs]
    field_simp [Real.sqrt_ne_zero'.mpr hsq]
  have hi : IntervalIntegrable (fun x : ℝ => 1/Real.sqrt (d^2-(x+c)^2)) volume 0 (d-c) := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg cg.continuousOn
    · simpa only [min_eq_left hu.le,max_eq_right hu.le] using der
    · intro x hx;positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.le cg.continuousOn der hi]
  simp [g,hd.ne']

theorem opposite_half_rays {d c : ℝ} (hd : 0<d) (hc : |c|<d) :
    (∫ x in (0:ℝ)..(d-c), 1 / Real.sqrt (d^2-(x+c)^2))+
      (∫ x in (0:ℝ)..(d-(-c)), 1 / Real.sqrt (d^2-(x+(-c))^2))=Real.pi := by
  rw [half_ray hd hc,half_ray hd (show |-c|<d by simpa using hc),neg_div,Real.arcsin_neg]
  ring

end GaussianSmallDisk
