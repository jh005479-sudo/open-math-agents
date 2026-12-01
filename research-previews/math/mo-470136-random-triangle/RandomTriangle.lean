import Mathlib

open Set MeasureTheory Filter Topology Real Complex
namespace RandomTrianglePhase

/-- The positive logarithmic width of a slice in the two side-ratio coordinates. -/
noncomputable def phase (u theta : ℝ) := Real.posLog ‖(1:ℂ)+(u:ℂ)*circleMap 0 1 theta‖
noncomputable def integrand (B s : ℝ) := phase (Real.exp (-s)) (B*s)
noncomputable def transform (B : ℝ) := ∫ s in Ioi (0:ℝ), integrand B s

theorem phase_nonneg (u theta : ℝ) : 0≤phase u theta := le_max_left _ _

theorem phase_le {u : ℝ} (hu : 0≤u) (theta : ℝ) : phase u theta ≤ Real.log (1+u) := by
  rw [phase,Real.posLog_eq_log_max_one (norm_nonneg _)]
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left ..))
  refine max_le (by linarith) ?_
  exact (norm_add_le _ _).trans (by simp [abs_of_nonneg hu])

theorem phase_zero {u : ℝ} (hu : 0≤u) : phase u 0=Real.log (1+u) := by
  rw [phase,show (1:ℂ)+(u:ℂ)*circleMap 0 1 0=((1+u:ℝ):ℂ) by simp [circleMap],
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith),Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)];linarith)]

theorem phase_pi {u : ℝ} (hu : u∈Icc 0 1) : phase u Real.pi=0 := by
  rw [phase,show (1:ℂ)+(u:ℂ)*circleMap 0 1 Real.pi=((1-u:ℝ):ℂ) by simp [circleMap,Complex.exp_pi_mul_I,sub_eq_add_neg],
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2),Real.posLog_eq_log_max_one (sub_nonneg.mpr hu.2),
    max_eq_left (by linarith [hu.1]),Real.log_one]

theorem continuous_integrand (B : ℝ) : Continuous (integrand B) := by
  unfold integrand phase circleMap
  exact Real.continuous_posLog.comp (by fun_prop)

theorem integrable_transform (B : ℝ) : IntegrableOn (integrand B) (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono' (continuous_integrand B).aestronglyMeasurable
  filter_upwards with s
  change ‖phase (Real.exp (-s)) (B*s)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (phase_nonneg _ _)]
  apply (phase_le (Real.exp_pos _).le _).trans
  linarith [Real.log_le_sub_one_of_pos (show 0<1+Real.exp (-s) by positivity)]

theorem transform_strict {B : ℝ} (hB : 0<B) : transform B < transform 0 := by
  let G : ℝ→ℝ := fun s => integrand 0 s-integrand B s
  have hG : Continuous G := (continuous_integrand 0).sub (continuous_integrand B)
  have hGi : IntegrableOn G (Ioi 0) := (integrable_transform 0).sub (integrable_transform B)
  have hGn (s : ℝ) : 0≤G s := by
    unfold G integrand
    rw [zero_mul,phase_zero (Real.exp_pos _).le]
    exact sub_nonneg.mpr (phase_le (Real.exp_pos _).le _)
  let t := Real.pi/B
  have ht : 0<t := div_pos Real.pi_pos hB
  have hGt : 0<G t := by
    unfold G integrand
    rw [zero_mul,phase_zero (Real.exp_pos _).le,show B*t=Real.pi by dsimp [t];field_simp,
      phase_pi ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩,sub_zero]
    exact Real.log_pos (by linarith [Real.exp_pos (-t)])
  have hs : 0 < volume (Function.support G ∩ Ioi 0) :=
    (hG.isOpen_support.inter isOpen_Ioi).measure_pos volume ⟨t,hGt.ne',ht⟩
  have hpos := (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hGn) hGi).2 hs
  change 0 < ∫ s in Ioi (0:ℝ), integrand 0 s-integrand B s at hpos
  rw [integral_sub (integrable_transform 0) (integrable_transform B)] at hpos
  exact sub_pos.mp hpos

/-- The angular variable changes the sorted triangle's Jacobian by precisely this factor. -/
theorem shape_jacobian {rho gamma : ℝ} (hd : 0<1-rho*Real.cos gamma) :
    HasDerivAt (fun r : ℝ => Real.arctan (r*Real.sin gamma/(1-r*Real.cos gamma)))
      (Real.sin gamma/(1+rho^2-2*rho*Real.cos gamma)) rho := by
  have h := (Real.hasDerivAt_arctan _).comp rho (((hasDerivAt_id rho).mul_const (Real.sin gamma)).div
    ((hasDerivAt_const rho 1).sub ((hasDerivAt_id rho).mul_const (Real.cos gamma))) hd.ne')
  apply h.congr_deriv
  change (1 / (1+(rho*Real.sin gamma/(1-rho*Real.cos gamma))^2)) *
    ((1*Real.sin gamma*(1-rho*Real.cos gamma)-rho*Real.sin gamma*(0-1*Real.cos gamma))/(1-rho*Real.cos gamma)^2) = _
  have e : (1-rho*Real.cos gamma)^2+(rho*Real.sin gamma)^2=1+rho^2-2*rho*Real.cos gamma := by
    nlinarith [congrArg (fun t : ℝ => rho^2*t) (Real.sin_sq_add_cos_sq gamma)]
  have hz : 0<1+rho^2-2*rho*Real.cos gamma := by rw [←e];positivity
  have he : 1+(rho*Real.sin gamma/(1-rho*Real.cos gamma))^2=(1+rho^2-2*rho*Real.cos gamma)/(1-rho*Real.cos gamma)^2 := by
    field_simp [hd.ne']
    nlinarith [e]
  rw [he,show 1*Real.sin gamma*(1-rho*Real.cos gamma)-rho*Real.sin gamma*(0-1*Real.cos gamma)=Real.sin gamma by ring]
  field_simp [hd.ne',hz.ne']

end RandomTrianglePhase


open Set Filter Topology MeasureTheory
namespace RandomTrianglePhase

/-- On each period, freezing the slowly varying argument costs at most the decrease
in its exponential envelope times the period. The two errors telescope. -/
theorem periodic_freezing {F : ℝ→ℝ→ℝ} {avg : ℝ→ℝ} {B h : ℝ} (hh : 0<h)
    (hF : Continuous (Function.uncurry F)) (ha : Continuous avg)
    (hFl : ∀ s t z : ℝ, |F s z-F t z|≤|Real.exp (-s)-Real.exp (-t)|)
    (hal : ∀ s t : ℝ, |avg s-avg t|≤|Real.exp (-s)-Real.exp (-t)|)
    (freeze : ∀ s : ℝ, ∫ x in s..s+h, F s (B*x) = h*avg s)
    (hi : IntegrableOn (fun s => F s (B*s)-avg s) (Ioi 0)) :
    |∫ s in Ioi (0:ℝ), F s (B*s)-avg s| ≤ 2*h := by
  let f (s : ℝ) := F s (B*s)-avg s
  let e (s : ℝ) := Real.exp (-s)
  have cF : Continuous (fun s => F s (B*s)) := hF.comp (continuous_id.prodMk (continuous_const.mul continuous_id))
  have cf : Continuous f := cF.sub ha
  have cell (s : ℝ) : |∫ x in s..s+h, f x| ≤ 2*h*(e s-e (s+h)) := by
    let f₀ (x : ℝ) := F s (B*x)-avg s
    have cfrozen : Continuous (fun x : ℝ => F s (B*x)) := hF.comp (continuous_const.prodMk (continuous_const.mul continuous_id))
    have cf₀ : Continuous f₀ := (hF.comp (continuous_const.prodMk (continuous_const.mul continuous_id))).sub continuous_const
    have z : ∫ x in s..s+h, f₀ x=0 := by
      unfold f₀
      rw [intervalIntegral.integral_sub (cfrozen.intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..),freeze,intervalIntegral.integral_const]
      change h*avg s-(s+h-s)*avg s=0
      ring
    have hb (x : ℝ) (hx : x∈Set.uIoc s (s+h)) : ‖f x-f₀ x‖≤2*(e s-e (s+h)) := by
      rw [uIoc_of_le (by linarith)] at hx
      have ex : e x≤e s := (Real.exp_le_exp.mpr (neg_le_neg hx.1.le))
      have ey : e (s+h)≤e x := (Real.exp_le_exp.mpr (neg_le_neg hx.2))
      have h1 := hFl x s (B*x)
      have h2 := hal x s
      change _≤|e x-e s| at h1 h2
      rw [abs_of_nonpos (sub_nonpos.mpr ex)] at h1 h2
      rw [Real.norm_eq_abs,abs_le]
      obtain ⟨h1a,h1b⟩ := abs_le.mp h1
      obtain ⟨h2a,h2b⟩ := abs_le.mp h2
      dsimp [f,f₀]
      constructor <;> linarith
    have he := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [intervalIntegral.integral_sub (cf.intervalIntegrable ..) (cf₀.intervalIntegrable ..),z,sub_zero,
      Real.norm_eq_abs,show s+h-s=h by ring,abs_of_pos hh] at he
    linarith
  have many (k : ℕ) : |∫ x in 0..(k:ℝ)*h, f x|≤2*h*(1-e ((k:ℝ)*h)) := by
    induction k with
    | zero => simp [e]
    | succ k ih =>
      have hs : ((k+1:ℕ):ℝ)*h=(k:ℝ)*h+h := by push_cast;ring
      rw [hs,← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 ((k:ℝ)*h)) (cf.intervalIntegrable ((k:ℝ)*h) ((k:ℝ)*h+h))]
      apply (abs_add_le ..).trans
      linarith [cell ((k:ℝ)*h)]
  have lim : Tendsto (fun k : ℕ => (k:ℝ)*h) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have hlim := (intervalIntegral_tendsto_integral_Ioi 0 hi lim).abs
  apply le_of_tendsto hlim (.of_forall fun k => (many k).trans ?_)
  nlinarith [mul_nonneg hh.le (Real.exp_pos (-((k:ℝ)*h))).le]

end RandomTrianglePhase


open Set Filter Topology MeasureTheory Real Complex
namespace RandomTrianglePhase

noncomputable def angularMean (u : ℝ) := (2*Real.pi)⁻¹ * ∫ theta in (0:ℝ)..(2*Real.pi), phase u theta
noncomputable def averagedTransform := ∫ s in Ioi (0:ℝ), angularMean (Real.exp (-s))

theorem continuous_phase : Continuous (Function.uncurry phase) := by
  unfold Function.uncurry phase circleMap
  exact Real.continuous_posLog.comp (by fun_prop)

theorem continuous_angularMean : Continuous angularMean :=
  continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' continuous_phase _ _)

theorem log_clipped_lipschitz {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    |Real.posLog x-Real.posLog y|≤|x-y| := by
  have basic (a b : ℝ) (ha : 1≤a) (hab : a≤b) : Real.log b-Real.log a≤b-a := by
    have hp : 0<a := by linarith
    have hl := Real.log_le_sub_one_of_pos (div_pos (hp.trans_le hab) hp)
    rw [Real.log_div (hp.trans_le hab).ne' hp.ne'] at hl
    have hd : b/a≤b-a+1 := (div_le_iff₀ hp).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ha)])
    linarith
  have symm (a b : ℝ) (ha : 1≤a) (hb : 1≤b) : |Real.log a-Real.log b|≤|a-b| := by
    rcases le_total a b with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) h)),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [basic a b ha h]
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) h)),abs_of_nonneg (sub_nonneg.mpr h)]
      exact basic b a hb h
  rw [Real.posLog_eq_log_max_one hx,Real.posLog_eq_log_max_one hy]
  apply (symm (max 1 x) (max 1 y) (le_max_left ..) (le_max_left ..)).trans
  simpa [abs_nonneg] using abs_max_sub_max_le_max (1:ℝ) x 1 y

theorem phase_lipschitz (u v theta : ℝ) : |phase u theta-phase v theta|≤|u-v| := by
  let q := circleMap 0 1 theta
  apply (log_clipped_lipschitz (norm_nonneg _) (norm_nonneg _)).trans
  calc
    |‖(1:ℂ)+(u:ℂ)*q‖-‖1+(v:ℂ)*q‖| ≤ ‖(1+(u:ℂ)*q)-(1+(v:ℂ)*q)‖ := abs_norm_sub_norm_le ..
    _ = |u-v| := by
      rw [show (1+(u:ℂ)*q)-(1+(v:ℂ)*q)=((u-v:ℝ):ℂ)*q by push_cast;ring,norm_mul]
      simp only [q,norm_circleMap_zero,abs_one,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem mean_lipschitz (u v : ℝ) : |angularMean u-angularMean v|≤|u-v| := by
  have hc (r : ℝ) : Continuous (phase r) := continuous_phase.comp (continuous_const.prodMk continuous_id)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=2*Real.pi)
    (fun x _ => show ‖phase u x-phase v x‖≤|u-v| from phase_lipschitz u v x)
  rw [intervalIntegral.integral_sub ((hc u).intervalIntegrable ..) ((hc v).intervalIntegrable ..),
    Real.norm_eq_abs,sub_zero,abs_of_pos (show 0<2*Real.pi by positivity)] at h
  rw [angularMean,angularMean,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (show 0<2*Real.pi by positivity))]
  calc (2*Real.pi)⁻¹ * |_ - _| ≤ (2*Real.pi)⁻¹ * (|u-v| * (2*Real.pi)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

theorem mean_bound (u : ℝ) : |angularMean u|≤|u| := by
  have h := mean_lipschitz u 0
  have hz : angularMean 0=0 := by simp [angularMean,phase]
  simpa only [hz,sub_zero] using h

theorem quantitative_phase_averaging {B : ℝ} (hB : 0<B) :
    |transform B-averagedTransform|≤4*Real.pi/B := by
  let M (s : ℝ) := angularMean (Real.exp (-s))
  let F (s theta : ℝ) := phase (Real.exp (-s)) theta
  have cM : Continuous M := continuous_angularMean.comp (by fun_prop)
  have cF : Continuous (Function.uncurry F) := continuous_phase.comp ((Real.continuous_exp.comp continuous_fst.neg).prodMk continuous_snd)
  have hM : IntegrableOn M (Ioi 0) := by
    apply (integrableOn_exp_neg_Ioi 0).mono' cM.aestronglyMeasurable
    filter_upwards with s
    simpa only [M,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using mean_bound (Real.exp (-s))
  let h := 2*Real.pi/B
  have hp : 0<h := div_pos (by positivity) hB
  have freeze (s : ℝ) : ∫ x in s..s+h, F s (B*x)=h*M s := by
    have per : Function.Periodic (phase (Real.exp (-s))) (2*Real.pi) := fun t => by
      unfold phase
      rw [periodic_circleMap 0 1 t]
    have eq := per.intervalIntegral_add_eq (B*s) 0
    rw [zero_add] at eq
    rw [intervalIntegral.integral_comp_mul_left (F s) hB.ne',show B*(s+h)=B*s+2*Real.pi by dsimp [h];field_simp]
    change B⁻¹*(∫ x in B*s..B*s+2*Real.pi, phase (Real.exp (-s)) x)=h*M s
    rw [eq]
    dsimp only [h,M,angularMean]
    field_simp
  have z := periodic_freezing hp cF cM (fun s t z => phase_lipschitz _ _ _) (fun s t => mean_lipschitz _ _) freeze ((integrable_transform B).sub hM)
  change |∫ s in Ioi (0:ℝ), integrand B s-M s|≤2*h at z
  rw [integral_sub (integrable_transform B) hM] at z
  change |transform B-averagedTransform| ≤ 2*h at z
  convert z using 1;dsimp [h];ring

theorem transform_phase_limit : Tendsto transform atTop (𝓝 averagedTransform) := by
  rw [Metric.tendsto_atTop]
  intro eps he
  refine ⟨4*Real.pi/eps+1,fun B hB => ?_⟩
  have hb : 0<B := by linarith [div_pos (show 0<4*Real.pi by positivity) he]
  change |transform B-averagedTransform|<eps
  apply (quantitative_phase_averaging hb).trans_lt
  apply (div_lt_iff₀ hb).mpr
  have h : 4*Real.pi/eps < B := by linarith
  linarith [(div_lt_iff₀ he).mp h]

end RandomTrianglePhase


open Set Filter Topology MeasureTheory Real Complex
namespace RandomTrianglePhase

theorem positive_log_width {Z : ℝ} (hZ : 0≤Z) :
    (∫ y in (1:ℝ)..max 1 Z, 1/y)=Real.posLog Z := by
  simp only [one_div]
  rw [integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le (le_max_left ..)),div_one,
    Real.posLog_eq_log_max_one hZ]

theorem jensen_unit (a : ℂ) :
    circleAverage (fun w : ℂ => Real.log ‖w+a‖) 0 1=Real.posLog ‖a‖ := by
  simpa only [sub_neg_eq_add,norm_neg] using (circleAverage_log_norm_sub_const_eq_posLog (a:=-a))

theorem jensen_radius {u : ℝ} (hu : 0<u) (a : ℂ) :
    circleAverage (fun w : ℂ => Real.log ‖w+a‖) 0 u=Real.log (max u ‖a‖) := by
  have h := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a:=-a) (c:=0) hu.ne'
  simp only [sub_neg_eq_add,zero_add] at h
  rw [h,Real.posLog_eq_log_max_one (mul_nonneg (inv_nonneg.mpr hu.le) (norm_nonneg _)),←Real.log_mul hu.ne' (ne_of_gt (zero_lt_one.trans_le (le_max_left ..)))]
  congr 1
  rw [mul_max_of_nonneg _ _ hu.le,mul_one,←mul_assoc,mul_inv_cancel₀ hu.ne',one_mul]

theorem positive_log_inner {a : ℝ} (ha : a∈Ioc 0 1) :
    (∫ u in a..1, Real.log (u/a)/u)=(Real.log a)^2/2 := by
  let F (x : ℝ) := (Real.log (x/a))^2/2
  have hF (x : ℝ) (hx : 0<x) : HasDerivAt F (Real.log (x/a)/x) x := by
    have h := ((((hasDerivAt_id x).div_const a).log (div_ne_zero hx.ne' ha.1.ne')).pow 2).div_const 2
    apply h.congr_deriv
    change 2*(Real.log (x/a))^(2-1)*((1/a)/(x/a))/2 = _
    norm_num
    field_simp [ha.1.ne',hx.ne']
  have hc : ContinuousOn F (Icc a 1) := fun x hx => (hF x (ha.1.trans_le hx.1)).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun x => Real.log (x/a)/x) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha.2]
    have hlog : ContinuousOn (fun x : ℝ => Real.log (x/a)) (Icc a 1) :=
      (continuousOn_id.div_const a).log (fun x hx => div_ne_zero (ha.1.trans_le hx.1).ne' ha.1.ne')
    exact hlog.div continuousOn_id (fun x hx => (ha.1.trans_le hx.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2 hc (fun x hx => hF x (ha.1.trans hx.1)) hi]
  dsimp [F]
  rw [one_div,Real.log_inv,div_self ha.1.ne',Real.log_one]
  ring

end RandomTrianglePhase


open Set Filter Topology MeasureTheory Real Complex
namespace RandomTrianglePhase

private theorem circle_radius_factor (u theta : ℝ) :
    circleMap 0 u theta=(u:ℂ)*circleMap 0 1 theta := by simp [circleMap]

theorem double_jensen {u : ℝ} (hu : 0<u) :
    angularMean u = circleAverage (fun w : ℂ => Real.log (max u ‖1-w‖)) 0 1 := by
  let f (w : ℂ) := 1+w
  have hf : Meromorphic f := fun x => (MeromorphicAt.const 1 x).add (MeromorphicAt.id x)
  have swap := congrFun (ValueDistribution.circleAverage_circleAverage_eq_proximity_top hf) u
  rw [ValueDistribution.proximity_top] at swap
  have hfphase : angularMean u = circleAverage (fun z : ℂ => Real.posLog ‖f z‖) 0 u := by
    simp [angularMean,phase,circleAverage, f,circle_radius_factor u]
  rw [hfphase,←swap]
  apply congrArg (fun g : ℂ → ℝ => circleAverage g 0 1)
  funext w
  have h := jensen_radius hu (1-w)
  change circleAverage (fun z : ℂ => Real.log ‖1+z-w‖) 0 u=_
  simpa only [show ∀ z : ℂ,1+z-w=z+(1-w) by intro z;ring] using h

private theorem clipped_difference {u d : ℝ} (hu : 0<u) (hd : 0<d) :
    Real.posLog (u/d)=Real.log (max u d)-Real.log d := by
  rw [Real.posLog_eq_log_max_one (div_pos hu hd).le,←Real.log_div (ne_of_gt (lt_of_lt_of_le hd (le_max_right ..))) hd.ne',
    ←max_div_div_right hd.le,div_self hd.ne',max_comm]

theorem clipped_circle {u : ℝ} (hu : 0<u) :
    CircleIntegrable (fun w : ℂ => Real.posLog (u/‖1-w‖)) 0 1 ∧
    angularMean u = circleAverage (fun w : ℂ => Real.posLog (u/‖1-w‖)) 0 1 := by
  let f (w : ℂ) := Real.log (max u ‖1-w‖)
  let g (w : ℂ) := Real.log ‖1-w‖
  have hf : CircleIntegrable f 0 1 := by
    apply ContinuousOn.circleIntegrable'
    apply Continuous.continuousOn
    exact ((continuous_const.max (continuous_const.sub continuous_id).norm).log
      (fun x => ne_of_gt (hu.trans_le (le_max_left ..))))
  have hg : CircleIntegrable g 0 1 := by
    simpa [g,norm_sub_rev] using (circleIntegrable_log_norm_sub_const (a:=(1:ℂ)) (c:=0) 1)
  have eq : (fun w : ℂ => Real.posLog (u/‖1-w‖)) =ᶠ[codiscreteWithin (Metric.sphere 0 |(1:ℝ)|)] (f-g) := by
    filter_upwards [compl_singleton_mem_codiscreteWithin (1:ℂ) (s:=Metric.sphere 0 |(1:ℝ)|)] with x hx
    have hx' : x≠1 := hx
    exact clipped_difference hu (norm_pos_iff.mpr (sub_ne_zero.mpr hx'.symm))
  have zero : circleAverage g 0 1=0 := by
    simp [g,norm_sub_rev]
  exact ⟨(hf.sub hg).congr_codiscreteWithin eq.symm,by
    rw [circleAverage_congr_codiscreteWithin eq one_ne_zero,circleAverage_sub hf hg,zero,sub_zero]
    exact double_jensen hu⟩

end RandomTrianglePhase


open Set Filter Topology MeasureTheory Real Complex
namespace RandomTrianglePhase

theorem radial_phase (d : ℝ) (hd : 0≤d) :
    (∫ s in Ioi (0:ℝ), Real.posLog (Real.exp (-s)/d))=(Real.posLog (1/d))^2/2 := by
  rcases hd.eq_or_lt with hd|hd
  · simp [←hd]
  let L := Real.posLog (1/d)
  have hL : 0≤L := Real.posLog_nonneg
  have eq (s : ℝ) (hs : 0 ≤ s) : Real.posLog (Real.exp (-s)/d)=max 0 (L-s) := by
    simp only [L,Real.posLog_def,Pi.sup_apply,Pi.zero_apply,Real.log_div (Real.exp_ne_zero _) hd.ne',Real.log_exp,Real.log_div one_ne_zero hd.ne',Real.log_one]
    by_cases h : 0≤-Real.log d
    · simp only [zero_sub,max_eq_right h];ring_nf
    · have h' : -s-Real.log d≤0 := by linarith
      simp [zero_sub,max_eq_left (le_of_not_ge h),max_eq_left h',hs]
  have vanish (s : ℝ) (hs : s∈Ioi 0 \ Ioc 0 L) : Real.posLog (Real.exp (-s)/d)=0 := by
    have hl : L<s := lt_of_not_ge (fun h => hs.2 ⟨hs.1,h⟩)
    rw [eq s hs.1.le,max_eq_left (by linarith)]
  calc ∫ s in Ioi (0:ℝ), Real.posLog (Real.exp (-s)/d)
      = ∫ s in Ioc 0 L, Real.posLog (Real.exp (-s)/d) :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ h => h.1) vanish
    _ = ∫ s in Ioc 0 L, L-s := setIntegral_congr_fun measurableSet_Ioc (fun s hs => by rw [eq s hs.1.le,max_eq_right (sub_nonneg.mpr hs.2)])
    _ = ∫ s in (0:ℝ)..L, L-s := (intervalIntegral.integral_of_le hL).symm
    _ = L^2/2 := by rw [intervalIntegral.integral_sub (f:=fun _ : ℝ => L) (g:=fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable ..),intervalIntegral.integral_const,integral_id];simp;ring

noncomputable def reducedProbability (a b : ℝ) := (12/(Real.pi^2*a^2))*transform (b/a)

theorem reduced_strict {a b : ℝ} (ha : 0<a) (hb : 0<b) : reducedProbability a b<reducedProbability a 0 := by
  simp only [reducedProbability,zero_div]
  exact mul_lt_mul_of_pos_left (transform_strict (div_pos hb ha)) (by positivity)

theorem scaled_error {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    |reducedProbability a b - (12/(Real.pi^2*a^2))*averagedTransform| ≤ 48/(Real.pi*a*b) := by
  rw [reducedProbability,←mul_sub,abs_mul,abs_of_pos (show 0<12/(Real.pi^2*a^2) by positivity)]
  calc 12/(Real.pi^2*a^2)*|transform (b/a)-averagedTransform|
    _ ≤ 12/(Real.pi^2*a^2)*(4*Real.pi/(b/a)) := mul_le_mul_of_nonneg_left (quantitative_phase_averaging (div_pos hb ha)) (by positivity)
    _ = _ := by field_simp;ring

theorem reduced_limit {a : ℝ} (ha : 0<a) : Tendsto (reducedProbability a) atTop (𝓝 ((12/(Real.pi^2*a^2))*averagedTransform)) := by
  exact (transform_phase_limit.comp (tendsto_id.atTop_div_const ha)).const_mul _

theorem scaled_constant {a : ℝ} (ha : 0<a) (h : averagedTransform=7*Real.pi^2/216) :
    (12/(Real.pi^2*a^2))*averagedTransform=7/(18*a^2) := by rw [h];field_simp;ring

end RandomTrianglePhase


open Set Filter Topology MeasureTheory Real Complex
namespace RandomTrianglePhase

noncomputable def chordRadius (theta : ℝ) := ‖1-circleMap 0 1 theta‖

/-- Fubini turns the rapid-phase limit into one squared logarithm of a chord length. -/
theorem average_chord_integral :
    IntervalIntegrable (fun theta => (Real.posLog (1/chordRadius theta))^2/2) volume 0 (2*Real.pi) ∧
    averagedTransform=(2*Real.pi)⁻¹ * ∫ theta in (0:ℝ)..(2*Real.pi), (Real.posLog (1/chordRadius theta))^2/2 := by
  let mu : Measure ℝ := volume.restrict (Ioi 0)
  let nu : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))
  let G (s theta : ℝ) := Real.posLog (Real.exp (-s)/chordRadius theta)
  have gi (s : ℝ) : Integrable (G s) nu :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp (clipped_circle (Real.exp_pos (-s))).1
  have ge (s : ℝ) : ∫ theta, G s theta ∂nu=(2*Real.pi)*angularMean (Real.exp (-s)) := by
    rw [(clipped_circle (Real.exp_pos (-s))).2,circleAverage_def,intervalIntegral.integral_of_le two_pi_pos.le,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ two_pi_pos.ne',one_mul]
    rfl
  have meas : Measurable (Function.uncurry G) := by unfold Function.uncurry G chordRadius;fun_prop
  have pair : Integrable (Function.uncurry G) (mu.prod nu) := by
    refine (integrable_prod_iff meas.aestronglyMeasurable).2 ⟨.of_forall gi,?_⟩
    have val (s : ℝ) : (∫ theta, ‖G s theta‖ ∂nu)=(2*Real.pi)*angularMean (Real.exp (-s)) := by
      have hp (t : ℝ) : ‖G s t‖=G s t := Real.norm_of_nonneg Real.posLog_nonneg
      simp_rw [hp];exact ge s
    change Integrable (fun s => ∫ theta, ‖G s theta‖ ∂nu) mu
    simp_rw [val]
    apply Integrable.const_mul
    refine (integrableOn_exp_neg_Ioi 0).mono' (continuous_angularMean.comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with s
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using mean_bound (Real.exp (-s))
  have radial (theta : ℝ) : ∫ s, G s theta ∂mu=(Real.posLog (1/chordRadius theta))^2/2 :=
    radial_phase _ (norm_nonneg _)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mpr (pair.integral_prod_right.congr (.of_forall radial)),?_⟩
  change (∫ s, angularMean (Real.exp (-s)) ∂mu)=_
  calc ∫ s, angularMean (Real.exp (-s)) ∂mu
    _ = (2*Real.pi)⁻¹ * ∫ s, ∫ theta, G s theta ∂nu ∂mu := by
      simp_rw [ge];rw [integral_const_mul,←mul_assoc,inv_mul_cancel₀ two_pi_pos.ne',one_mul]
    _ = (2*Real.pi)⁻¹ * ∫ theta, ∫ s, G s theta ∂mu ∂nu := by rw [integral_integral_swap pair]
    _ = _ := by simp_rw [radial];rw [intervalIntegral.integral_of_le two_pi_pos.le]

theorem chord_sine {theta : ℝ} (ht : theta∈Icc 0 (2*Real.pi)) :
    chordRadius theta=2*Real.sin (theta/2) := by
  have hp := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤theta/2 by linarith [ht.1]) (show theta/2≤Real.pi by linarith [ht.2])
  have half := Real.cos_two_mul_eq_one_sub (theta/2)
  rw [show 2*(theta/2)=theta by ring] at half
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖(1:ℂ)-circleMap 0 1 theta‖^2=_
  rw [Complex.sq_norm,Complex.normSq_sub]
  simp [circleMap,Complex.normSq_eq_norm_sq,Complex.exp_mul_I,Complex.cos_ofReal_re] 
  nlinarith

end RandomTrianglePhase


open Set Filter Topology MeasureTheory Real Complex
namespace RandomTrianglePhase

theorem log_sine_presentation :
    averagedTransform=(2*Real.pi)⁻¹ * ∫ theta in (0:ℝ)..(Real.pi/3), (Real.log (2*Real.sin (theta/2)))^2 := by
  let Q (t : ℝ) := (Real.posLog (1/chordRadius t))^2/2
  have full : IntervalIntegrable Q volume 0 (2*Real.pi) := average_chord_integral.1
  have I {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤2*Real.pi) : IntervalIntegrable Q volume a b := by
    apply full.mono_set
    rw [uIcc_of_le hab,uIcc_of_le two_pi_pos.le]
    exact Icc_subset_Icc ha hb
  have iso (t : ℝ) (ht : t∈Icc 0 (2*Real.pi)) : Q (2*Real.pi-t)=Q t := by
    have H : 2*Real.pi-t∈Icc 0 (2*Real.pi) := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    simp only [Q,chord_sine ht,chord_sine H,show (2*Real.pi-t)/2=Real.pi-t/2 by ring,Real.sin_pi_sub]
  have reflect : (∫ t in Real.pi..2*Real.pi,Q t) = ∫ t in (0:ℝ)..Real.pi,Q t := by
    have eq := intervalIntegral.integral_comp_sub_left Q (a:=Real.pi) (b:=2*Real.pi) (2*Real.pi)
    rw [sub_self,show 2*Real.pi-Real.pi=Real.pi by ring] at eq
    rw [←eq]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
    exact (iso t ⟨Real.pi_pos.le.trans ht.1,ht.2⟩).symm
  have outside : ∫ t in Real.pi/3..Real.pi,Q t=0 := by
    calc ∫ t in Real.pi/3..Real.pi,Q t
      _ = ∫ _ in Real.pi/3..Real.pi,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
        have a : 0≤t := by linarith [ht.1,Real.pi_pos]
        have sn := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤Real.pi/6 by linarith [Real.pi_pos]) (show t/2≤Real.pi/2 by linarith [ht.2]) (show Real.pi/6≤t/2 by linarith [ht.1])
        rw [Real.sin_pi_div_six] at sn
        have d : 1≤chordRadius t := by rw [chord_sine ⟨a,by linarith [ht.2,Real.pi_pos]⟩];linarith
        have q : 0≤1/chordRadius t := by positivity [norm_nonneg (1-circleMap 0 1 t)]
        have small : 1/chordRadius t≤1 := (div_le_one (by linarith)).mpr d
        change (Real.posLog (1/chordRadius t))^2/2=0
        rw [(Real.posLog_eq_zero_iff _).2 (by rwa [abs_of_nonneg q])]
        norm_num
      _ = 0 := by simp
  have inner : ∫ t in (0:ℝ)..Real.pi/3,Q t = ∫ t in (0:ℝ)..Real.pi/3,(Real.log (2*Real.sin (t/2)))^2 / 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by positivity)] at ht
    have cs := chord_sine (theta:=t) ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩
    have d0 : 0≤chordRadius t := norm_nonneg _
    have sn := Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤t/2 by linarith [ht.1,Real.pi_pos]) (show Real.pi/6≤Real.pi/2 by linarith [Real.pi_pos]) (show t/2≤Real.pi/6 by linarith [ht.2])
    rw [Real.sin_pi_div_six] at sn
    have d1 : chordRadius t≤1 := by rw [cs];linarith
    dsimp only [Q]
    rw [←cs]
    rcases d0.eq_or_lt with z|z
    · simp [←z]
    · have q : 0<1/chordRadius t := by positivity
      have large : 1≤1/chordRadius t := (le_div_iff₀ z).mpr (by linarith)
      rw [Real.posLog_eq_log (by rwa [abs_of_pos q]),one_div,Real.log_inv,neg_sq]
  rw [average_chord_integral.2]
  change (2*Real.pi)⁻¹ * (∫ t in (0:ℝ)..2*Real.pi,Q t)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (I le_rfl Real.pi_pos.le (by linarith [Real.pi_pos])) (I Real.pi_pos.le (by linarith [Real.pi_pos]) le_rfl),reflect,
    ←intervalIntegral.integral_add_adjacent_intervals (I le_rfl (by positivity : (0:ℝ)≤Real.pi/3) (by linarith [Real.pi_pos])) (I (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])),outside,add_zero,inner,intervalIntegral.integral_div]
  ring

end RandomTrianglePhase

namespace RandomTrianglePhase
open MeasureTheory Filter Topology

/-- Specializing the formally derived integral to Borwein and Straub's classical
log-sine value gives the exact probability limit and a global finite-frequency error bound. -/
theorem exact_limit_of_log_sine {a : ℝ} (ha : 0<a)
    (hLs : (∫ t in (0:ℝ)..(Real.pi/3), (Real.log (2*Real.sin (t/2)))^2)=7*Real.pi^3/108) :
    Tendsto (reducedProbability a) atTop (𝓝 (7/(18*a^2))) ∧
    ∀ b : ℝ, 0<b → |reducedProbability a b-7/(18*a^2)|≤48/(Real.pi*a*b) := by
  have h : averagedTransform=7*Real.pi^2/216 := by
    rw [log_sine_presentation,hLs];field_simp;ring
  have hc := scaled_constant ha h
  rw [←hc]
  exact ⟨reduced_limit ha,fun b hb => scaled_error ha hb⟩

end RandomTrianglePhase


open Set Filter Topology MeasureTheory Real Complex
namespace RandomTrianglePhase

private theorem bernoulli3 : (Polynomial.bernoulli 3).eval (1/3)=1/27 := by
  simp_rw [Polynomial.bernoulli,Finset.sum_range_succ,Polynomial.eval_add,Polynomial.eval_monomial]
  norm_num [Nat.choose,bernoulli_one,bernoulli_eq_bernoulli'_of_ne_one,bernoulli'_two,bernoulli'_three]

private theorem bernoulli4 : (Polynomial.bernoulli 4).eval (1/3)=13/810 := by
  simp_rw [Polynomial.bernoulli,Finset.sum_range_succ,Polynomial.eval_add,Polynomial.eval_monomial]
  norm_num [Nat.choose,bernoulli_one,bernoulli_eq_bernoulli'_of_ne_one,bernoulli'_two,bernoulli'_three,bernoulli'_four]

theorem sine_modes : HasSum (fun n : ℕ => Real.sin (n*(2*Real.pi/3))/(n:ℝ)^3) (2*Real.pi^3/81) := by
  apply (congr_arg₂ HasSum ?_ ?_).to_iff.mp <| hasSum_one_div_nat_pow_mul_sin one_ne_zero (by norm_num : 1/3∈Icc (0:ℝ) 1)
  · funext n
    rw [show 2*Real.pi*↑n*(1/3)=↑n*(2*Real.pi/3) by ring]
    ring_nf
  · have e : (1/3:ℝ)=(algebraMap ℚ ℝ) (1/3:ℚ) := by simp
    rw [e,Polynomial.eval_map,Polynomial.eval₂_at_apply,show 2*1+1=3 by decide,bernoulli3]
    norm_num [Nat.factorial];ring

theorem cosine_modes : HasSum (fun n : ℕ => Real.cos (n*(2*Real.pi/3))/(n:ℝ)^4) (-13*Real.pi^4/2430) := by
  apply (congr_arg₂ HasSum ?_ ?_).to_iff.mp <| hasSum_one_div_nat_pow_mul_cos (by decide :2≠0) (by norm_num : 1/3∈Icc (0:ℝ) 1)
  · funext n
    rw [show 2*Real.pi*↑n*(1/3)=↑n*(2*Real.pi/3) by ring]
    ring_nf
  · have e : (1/3:ℝ)=(algebraMap ℚ ℝ) (1/3:ℚ) := by simp
    rw [e,Polynomial.eval_map,Polynomial.eval₂_at_apply,show 2*2=4 by decide,bernoulli4]
    norm_num [Nat.factorial];ring

theorem active_kernel_first_derivative {t : ℝ} (ht : 0<1+Real.cos t) :
    HasDerivAt (fun s : ℝ => -s/2+Real.log (2*(Real.cosh s+Real.cos t))/2) (-(1/2)) 0 := by
  have hn : 2*(Real.cosh 0+Real.cos t)≠0 := mul_ne_zero two_ne_zero (by simpa using ht.ne')
  have h1 := ((((Real.hasDerivAt_cosh 0).add_const (Real.cos t)).const_mul 2).log hn).div_const 2
  have h := (((hasDerivAt_id (0:ℝ)).neg).div_const 2).add h1
  convert! h using 1
  norm_num

theorem probability_coefficient_normalization :
    12/Real.pi^2 * (1/Real.pi * (2*Real.pi^3/81))=8/27 ∧
    12/Real.pi^2 * (2/Real.pi * (-(8/(3*Real.sqrt 3))*(-13*Real.pi^4/2430)+(2*Real.pi^3/81)/6))
      =8/81+416*Real.pi/(1215*Real.sqrt 3) := by
  constructor <;> field_simp <;> ring

end RandomTrianglePhase


open Set Filter Topology MeasureTheory Real Complex
namespace RandomTrianglePhase

private theorem alternating_squares : HasSum (fun n : ℕ => (-1:ℝ)^n/(n:ℝ)^2) (-Real.pi^2/12) := by
  have ev : (Polynomial.bernoulli 2).eval (1/2) = -1/12 := by
    simp_rw [Polynomial.bernoulli,Finset.sum_range_succ,Polynomial.eval_add,Polynomial.eval_monomial]
    norm_num [Nat.choose,bernoulli_one,bernoulli_eq_bernoulli'_of_ne_one,bernoulli'_two]
  apply (congr_arg₂ HasSum ?_ ?_).to_iff.mp <| hasSum_one_div_nat_pow_mul_cos one_ne_zero (by norm_num : 1/2∈Icc (0:ℝ) 1)
  · funext n
    rw [show 2*Real.pi*↑n*(1/2)=↑n*Real.pi by ring,Real.cos_nat_mul_pi]
    ring_nf
  · have e : (1/2:ℝ)=(algebraMap ℚ ℝ) (1/2:ℚ) := by simp
    rw [e,Polynomial.eval_map,Polynomial.eval₂_at_apply,show 2*1=2 by decide,ev]
    norm_num [Nat.factorial];ring

theorem transform_zero : transform 0=Real.pi^2/12 := by
  let T (n : ℕ) (s : ℝ) := -((-Real.exp (-s))^n/(n:ℝ))
  have factor (n : ℕ) (s : ℝ) : T n s= (-((-1:ℝ)^n)/(n:ℝ))*Real.exp (-(n:ℝ)*s) := by
    simp only [T,show -Real.exp (-s)=(-1)*Real.exp (-s) by ring,mul_pow,←Real.exp_nat_mul,show (n:ℝ)*(-s)=-(n:ℝ)*s by ring]
    ring
  have int (n : ℕ) : IntegrableOn (T n) (Ioi 0) := by
    by_cases hn : n=0
    · simp [hn,T]
    · simp_rw [funext (factor n)]
      exact (integrableOn_exp_mul_Ioi (show -(n:ℝ)<0 by exact neg_neg_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) 0).const_mul _
  have value (n : ℕ) : (∫ s in Ioi (0:ℝ),T n s)=-((-1:ℝ)^n/(n:ℝ)^2) := by
    by_cases hn : n=0
    · simp [hn,T]
    · have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp_rw [factor]
      rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hnR)]
      simp;ring
  have normval (n : ℕ) : (∫ s in Ioi (0:ℝ),‖T n s‖)=1/(n:ℝ)^2 := by
    by_cases hn : n=0
    · simp [hn,T]
    · have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have eq (s : ℝ) : ‖T n s‖=(1/(n:ℝ))*Real.exp (-(n:ℝ)*s) := by
        rw [factor,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs,abs_div,abs_neg,←pow_abs,abs_neg,abs_one,one_pow,abs_of_pos hnR]
      simp_rw [eq]
      rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hnR)]
      simp;ring
  have whole := integral_tsum_of_summable_integral_norm int (show Summable (fun n => ∫ s in Ioi (0:ℝ),‖T n s‖) by simpa only [normval] using hasSum_zeta_two.summable)
  simp_rw [value] at whole
  rw [tsum_neg,alternating_squares.tsum_eq,neg_div,neg_neg] at whole
  rw [whole]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hu := Real.exp_pos (-s)
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (show |-Real.exp (-s)|<1 by rw [abs_neg,abs_of_pos hu];exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))).neg
  have h' : HasSum (fun n => T (n+1) s) (Real.log (1+Real.exp (-s))) := by
    simpa [T,sub_neg_eq_add] using h
  have sum := (hasSum_nat_add_iff 1 (f:=fun n=>T n s)).mp h'
  simp [T] at sum
  simpa only [integrand,zero_mul,phase_zero hu.le] using sum.tsum_eq.symm

theorem normalized_strict {a b : ℝ} (ha : 0<a) (hb : 0<b) : reducedProbability a b<1/a^2 := by
  apply (reduced_strict ha hb).trans_eq
  rw [reducedProbability,zero_div,transform_zero]
  field_simp

end RandomTrianglePhase


open Set Filter Topology MeasureTheory Real Complex
namespace RandomTrianglePhase

/-- Six integrations by parts on the positive half-line, retaining both endpoint corrections
and the exact remainder. The zero-limit and integrability assumptions hold for each fixed mode. -/
theorem six_integrations {w : ℝ} (hw : 0<w) (f : ℕ → ℝ → ℝ)
    (hd : ∀ j t, HasDerivAt (f j) (f (j+1) t) t)
    (hi : ∀ j, IntegrableOn (f j) (Ioi 0)) (hz : ∀ j, Tendsto (f j) atTop (𝓝 0)) :
    let J (j : ℕ) := ∫ t in Ioi (0:ℝ), f j t*Real.cos (w*t)
    J 0 = -f 1 0/w^2+f 3 0/w^4-(f 5 0+J 6)/w^6 := by
  let J (j : ℕ) := ∫ t in Ioi (0:ℝ), f j t*Real.cos (w*t)
  have ci (j : ℕ) : IntegrableOn (fun t => f j t*Real.cos (w*t)) (Ioi 0) := by
    have c : Continuous (fun t : ℝ => f j t*Real.cos (w*t)) := (continuous_iff_continuousAt.mpr (fun t => (hd j t).continuousAt)).mul (by fun_prop)
    apply Integrable.mono (hi j) c.aestronglyMeasurable
    filter_upwards with t
    change ‖f j t*Real.cos (w*t)‖≤‖f j t‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have z (j : ℕ) (g : ℝ → ℝ) (bound : ∀ s, ‖g s‖≤1) : Tendsto (fun s => f j s*g s) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a:=fun t => ‖f j t‖)
    · exact fun t => by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (bound t)
    · simpa using (hz j).norm
  have stepTwo (j : ℕ) : J j = -(f (j+1) 0) / w^2 - J (j+2) / w^2 := by
    let P (t : ℝ) := f j t*Real.sin (w*t)/w + f (j+1) t*Real.cos (w*t)/w^2
    have der (t : ℝ) : HasDerivAt P (f j t*Real.cos (w*t)+f (j+2) t*Real.cos (w*t)/w^2) t := by
      have wD : HasDerivAt (fun s : ℝ => w*s) w t := by simpa using (hasDerivAt_id t).const_mul w
      apply (((hd j t).mul ((Real.hasDerivAt_sin _).comp t wD)).div_const w |>.add
        (((hd (j+1) t).mul ((Real.hasDerivAt_cos _).comp t wD)).div_const (w^2))).congr_deriv
      simp only [Function.comp_apply]
      field_simp
      ring
    have limit : Tendsto P atTop (𝓝 0) := by
      simpa only [zero_div,zero_add] using ((z j _ (fun t => Real.abs_sin_le_one (w*t))).div_const w).add
        ((z (j+1) _ (fun t => Real.abs_cos_le_one (w*t))).div_const (w^2))
    have derivative := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ)) (fun t _ => der t) ((ci j).add ((ci (j+2)).div_const _)) limit
    rw [integral_add (ci j) ((ci (j+2)).div_const _),integral_div] at derivative
    change J j + J (j+2)/w^2 = _ at derivative
    simp [P] at derivative
    rw [neg_div]
    linarith
  change J 0=_
  rw [stepTwo 0,stepTwo 2,stepTwo 4]
  norm_num
  ring

/-- A uniform error estimate for each mode once the differentiated moving-boundary
formula supplies a pointwise exponential envelope for the sixth derivative. -/
theorem remainder_envelope {w C : ℝ} (hw : 0<w) (f : ℝ → ℝ) (v : ℝ)
    (hf : ∀ t∈Ioi (0:ℝ), |f t|≤C*Real.exp (-t)) (hv : |v|≤C) :
    |(v+∫ t in Ioi (0:ℝ), f t*Real.cos (w*t))/w^6|≤2*C/w^6 := by
  have hn := norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul C)
    (f:=fun t => f t*Real.cos (w*t)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hf t ht))
  rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one] at hn
  rw [Real.norm_eq_abs] at hn
  rw [abs_div,abs_of_pos (pow_pos hw _)]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hw.le _)
  linarith [abs_add_le v (∫ t in Ioi (0:ℝ), f t*Real.cos (w*t))]
  
end RandomTrianglePhase


open Set Filter Topology MeasureTheory Real Complex
namespace RandomTrianglePhase

/-- The ordinary complex-log integral before the geometric positive-part clipping. -/
theorem raw_complex_transform (B : ℝ) :
    (∫ s in Ioi (0:ℝ), Complex.log (1+Complex.exp ((-1+(B:ℂ)*Complex.I)*s))) =
    ((-(Real.pi^2/12):ℝ):ℂ)/(-1+(B:ℂ)*Complex.I) := by
  let c : ℂ := -1+(B:ℂ)*Complex.I
  have cr : c.re= -1 := by simp [c]
  have cn : c≠0 := by intro h;have e := congrArg Complex.re h;rw [cr] at e;norm_num at e
  let T (n : ℕ) (s : ℝ) := -((-Complex.exp (c*s))^n/(n:ℂ))
  have factor (n : ℕ) (s : ℝ) : T n s= (-((-1:ℂ)^n)/(n:ℂ))*Complex.exp (((n:ℂ)*c)*s) := by
    simp only [T,show -Complex.exp (c*s)=(-1)*Complex.exp (c*s) by ring,mul_pow,←Complex.exp_nat_mul,mul_assoc]
    ring
  have hr (n : ℕ) : ((n:ℂ)*c).re= -(n:ℝ) := by simp [Complex.mul_re,cr]
  have hi (n : ℕ) : IntegrableOn (T n) (Ioi 0) := by
    by_cases hn : n=0
    · simp [hn,T]
    · simp_rw [funext (factor n)]
      exact (integrableOn_exp_mul_complex_Ioi (show ((n:ℂ)*c).re<0 by rw [hr];exact neg_neg_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))) 0).const_mul _
  have val (n : ℕ) : (∫ s in Ioi (0:ℝ),T n s)=((-1:ℂ)^n/(n:ℂ)^2)/c := by
    by_cases hn : n=0
    · simp [hn,T]
    · have nh : ((n:ℂ)*c).re<0 := by rw [hr];exact neg_neg_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      simp_rw [factor];rw [integral_const_mul,integral_exp_mul_complex_Ioi nh]
      simp
      ring
  have normval (n : ℕ) : (∫ s in Ioi (0:ℝ),‖T n s‖)=1/(n:ℝ)^2 := by
    by_cases hn : n=0
    · simp [hn,T]
    · have nh : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have eq (s : ℝ) : ‖T n s‖=(1/(n:ℝ))*Real.exp (-(n:ℝ)*s) := by
        rw [factor,norm_mul,norm_div,norm_neg,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_natCast,Complex.norm_exp,Complex.mul_re,hr]
        simp
      simp_rw [eq];rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos nh)]
      simp;ring
  have sum : HasSum (fun n : ℕ => ((-1:ℂ)^n/(n:ℂ)^2)/c) (((-(Real.pi^2/12):ℝ):ℂ)/c) := by
    simpa [neg_div] using (Complex.hasSum_ofReal.mpr alternating_squares).div_const c
  have whole := integral_tsum_of_summable_integral_norm hi (show Summable (fun n => ∫ s in Ioi (0:ℝ),‖T n s‖) by simpa only [normval] using hasSum_zeta_two.summable)
  simp_rw [val] at whole
  rw [sum.tsum_eq] at whole
  change _ = ((-(Real.pi^2/12):ℝ):ℂ)/c
  rw [whole]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have small : ‖-Complex.exp (c*s)‖<1 := by rw [norm_neg,Complex.norm_exp,Real.exp_lt_one_iff];simpa [Complex.mul_re,cr] using (neg_neg_of_pos (show 0<s from hs))
  have power := (Complex.hasSum_taylorSeries_neg_log (z:=-Complex.exp (c*s)) small).neg
  simpa [T,sub_neg_eq_add] using power.tsum_eq.symm

end RandomTrianglePhase
