import Mathlib
open Set Filter Topology
namespace GaussianBall

noncomputable def profile (rate r : ℝ) := Real.exp (rate*r-r^2/2)
noncomputable def exterior (A B r : ℝ) := A+B/r
def compatible (R rate : ℝ) : Prop := (rate-R)^2-1+2*(rate-R)/R=0
noncomputable def bulkFactor (rate r : ℝ) :=
  r^4-(10+2*rate^2)*r^2+15+6*rate^2+rate^4
noncomputable def shellFactor (R rate : ℝ) :=
  6*(rate-R)/R^2-(rate-R)^3+3*(rate-R)

/-- Equality of the values and the first two ordinary derivatives of the radial profiles. -/
def Matches (R rate A B : ℝ) : Prop :=
  profile rate R=exterior A B R ∧ deriv (profile rate) R=deriv (exterior A B) R ∧
    deriv (deriv (profile rate)) R=deriv (deriv (exterior A B)) R

theorem profile_deriv (rate r : ℝ) :
    HasDerivAt (profile rate) ((rate-r)*profile rate r) r := by
  have h : HasDerivAt (fun t : ℝ => rate*t-t^2/2) (rate-r) r := by
    convert! ((hasDerivAt_id r).const_mul rate).sub (((hasDerivAt_id r).pow 2).div_const 2) using 1; first | rfl | (dsimp; ring)
  convert! h.exp using 1; first | rfl | (simp only [profile, mul_comm])

theorem profile_second (rate r : ℝ) :
    HasDerivAt (deriv (profile rate)) (((rate-r)^2-1)*profile rate r) r := by
  have he : deriv (profile rate) = fun y => (rate-y)*profile rate y :=
    funext fun y => (profile_deriv rate y).deriv
  rw [he]
  convert! ((hasDerivAt_const r rate).sub (hasDerivAt_id r)).mul (profile_deriv rate r) using 1; first | rfl | (dsimp; ring)

theorem profile_third (rate r : ℝ) :
    HasDerivAt (deriv (deriv (profile rate))) (((rate-r)^3-3*(rate-r))*profile rate r) r := by
  have he : deriv (deriv (profile rate)) = fun y => ((rate-y)^2-1)*profile rate y :=
    funext fun y => (profile_second rate y).deriv
  rw [he]
  convert! ((((hasDerivAt_const r rate).sub (hasDerivAt_id r)).pow 2).sub_const 1).mul
    (profile_deriv rate r) using 1; first | rfl | (dsimp; ring)

theorem exterior_deriv (A B : ℝ) {r : ℝ} (hr : r≠0) :
    HasDerivAt (exterior A B) (-B/r^2) r := by
  convert! (((hasDerivAt_const r B).div (hasDerivAt_id r) hr).const_add A) using 1; first | rfl | (dsimp; ring)

theorem exterior_second (A B : ℝ) {r : ℝ} (hr : r≠0) :
    HasDerivAt (deriv (exterior A B)) (2*B/r^3) r := by
  have he : deriv (exterior A B) =ᶠ[𝓝 r] (fun y => -B/y^2) := by
    filter_upwards [eventually_ne_nhds hr] with y hy
    exact (exterior_deriv A B hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! (hasDerivAt_const r (-B)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr) using 1; first | rfl | (dsimp; field_simp; ring)

theorem exterior_third (A B : ℝ) {r : ℝ} (hr : r≠0) :
    HasDerivAt (deriv (deriv (exterior A B))) (-6*B/r^4) r := by
  have he : deriv (deriv (exterior A B)) =ᶠ[𝓝 r] (fun y => 2*B/y^3) := by
    filter_upwards [eventually_ne_nhds hr] with y hy
    exact (exterior_second A B hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! (hasDerivAt_const r (2*B)).div ((hasDerivAt_id r).pow 3) (pow_ne_zero 3 hr) using 1; first | rfl | (dsimp; field_simp; ring)

theorem matching_iff {R rate : ℝ} (hR : 0<R) :
    (∃ A B : ℝ, Matches R rate A B) ↔ compatible R rate := by
  have hF : 0<profile rate R := Real.exp_pos _
  constructor
  · rintro ⟨A,B,_,h1,h2⟩
    rw [(profile_deriv _ _).deriv,(exterior_deriv _ _ hR.ne').deriv] at h1
    rw [(profile_second _ _).deriv,(exterior_second _ _ hR.ne').deriv] at h2
    unfold compatible
    field_simp at h1 h2 ⊢
    have hp : (R^2*profile rate R)*(R*((rate-R)^2-1)+(rate-R)*2)=0 := by
      linear_combination 2*h1+h2
    have hz := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (pow_ne_zero 2 hR.ne') hF.ne')
    simpa only [mul_zero] using hz
  · intro hc
    let B := -R^2*(rate-R)*profile rate R
    let A := profile rate R+R*(rate-R)*profile rate R
    refine ⟨A,B,?_,?_,?_⟩
    · simp [exterior,A,B];field_simp;ring
    · rw [(profile_deriv _ _).deriv,(exterior_deriv _ _ hR.ne').deriv]
      dsimp [B];field_simp
    · rw [(profile_second _ _).deriv,(exterior_second _ _ hR.ne').deriv]
      unfold compatible at hc
      have he : (rate-R)^2-1= -(2*(rate-R)/R) := by linarith
      dsimp [B];rw [he];field_simp

theorem no_match_equal_rate {R : ℝ} (hR : 0<R) : ¬∃ A B : ℝ, Matches R R A B := by
  rw [matching_iff hR]
  simp [compatible]

theorem shell_sign {R rate : ℝ} (hR : 0<R) (_hr : 0<rate) (hc : compatible R rate) :
    shellFactor R rate = 2*(rate-R)*(3/R^2+rate/R) := by
  unfold compatible at hc
  unfold shellFactor
  field_simp at hc ⊢
  linear_combination (-(rate-R)*R)*hc

theorem all_branches {R rate : ℝ} (hR : 0<R) :
    compatible R rate ↔ rate=R-R⁻¹+Real.sqrt (1+R⁻¹^2) ∨ rate=R-R⁻¹-Real.sqrt (1+R⁻¹^2) := by
  have hsq := Real.sq_sqrt (show 0≤1+R⁻¹^2 by positivity)
  have hzero : compatible R rate ↔
      (rate-(R-R⁻¹+Real.sqrt (1+R⁻¹^2)))*(rate-(R-R⁻¹-Real.sqrt (1+R⁻¹^2)))=0 := by
    unfold compatible
    rw [show (rate-(R-R⁻¹+Real.sqrt (1+R⁻¹^2)))*(rate-(R-R⁻¹-Real.sqrt (1+R⁻¹^2))) =
      (rate-R)^2+2*(rate-R)*R⁻¹+R⁻¹^2-(Real.sqrt (1+R⁻¹^2))^2 by ring,hsq]
    rw [div_eq_mul_inv]
    constructor <;> intro h <;> linarith
  simpa only [mul_eq_zero,sub_eq_zero] using hzero

end GaussianBall

open Set Filter Topology
namespace GaussianBall

/-- The radial form of the screened Laplacian in three dimensions at positive radius. -/
noncomputable def screened (rate : ℝ) (u : ℝ → ℝ) (r : ℝ) :=
  rate^2*u r-deriv (deriv u) r-2*deriv u r/r

noncomputable def first (rate r : ℝ) := (rate^2+3-r^2)*profile 0 r

theorem screened_gaussian {r : ℝ} (rate : ℝ) (hr : r≠0) :
    screened rate (profile 0) r=first rate r := by
  rw [screened,(profile_deriv 0 r).deriv,(profile_second 0 r).deriv]
  unfold first
  field_simp
  ring

theorem first_deriv (rate r : ℝ) :
    HasDerivAt (first rate) (r*(r^2-rate^2-5)*profile 0 r) r := by
  convert! ((hasDerivAt_const r (rate^2+3)).sub ((hasDerivAt_id r).pow 2)).mul
    (profile_deriv 0 r) using 1; first | rfl | (dsimp; ring)

theorem first_second (rate r : ℝ) :
    HasDerivAt (deriv (first rate)) ((-r^4+(rate^2+8)*r^2-rate^2-5)*profile 0 r) r := by
  rw [show deriv (first rate)=(fun z => z*(z^2-rate^2-5)*profile 0 z) from
    funext fun z => (first_deriv rate z).deriv]
  convert! ((hasDerivAt_id r).mul ((((hasDerivAt_id r).pow 2).sub_const (rate^2)).sub_const 5)).mul
    (profile_deriv 0 r) using 1; first | rfl | (dsimp; ring)

theorem screened_twice {r : ℝ} (rate : ℝ) (hr : r≠0) :
    screened rate (screened rate (profile 0)) r=bulkFactor rate r * profile 0 r := by
  have he : screened rate (profile 0) =ᶠ[𝓝 r] first rate := by
    filter_upwards [eventually_ne_nhds hr] with t ht using screened_gaussian rate ht
  rw [screened,he.self_of_nhds,he.deriv.self_of_nhds,he.deriv.deriv.self_of_nhds,
    (first_deriv rate r).deriv,(first_second rate r).deriv]
  unfold first bulkFactor
  field_simp
  ring

theorem third_jump {R rate A B : ℝ} (hR : 0<R) (h : Matches R rate A B) :
    deriv (deriv (deriv (exterior A B))) R-deriv (deriv (deriv (profile rate))) R =
      shellFactor R rate*profile rate R := by
  obtain ⟨_,h1,_⟩ := h
  rw [(profile_deriv _ _).deriv,(exterior_deriv _ _ hR.ne').deriv] at h1
  rw [(exterior_third _ _ hR.ne').deriv,(profile_third _ _).deriv]
  unfold shellFactor
  field_simp at h1 ⊢
  linear_combination (-6)*h1

end GaussianBall

open Set
namespace GaussianBall

theorem shell_positive_on_upper {R rate : ℝ} (hR : 0<R) (hr : 0<rate)
    (hc : compatible R rate) (h : R<rate) : 0<shellFactor R rate := by
  rw [shell_sign hR hr hc];positivity

theorem shell_negative_on_lower {R rate : ℝ} (hR : 0<R) (hr : 0<rate)
    (hc : compatible R rate) (h : rate<R) : shellFactor R rate<0 := by
  rw [shell_sign hR hr hc]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr h)) (by positivity)

theorem bulk_positive_on_upper {R rate t : ℝ} (hR : 0<R)
    (hc : compatible R rate) (h : R<rate) (ht : 0≤t) (htR : t≤R) :
    0<bulkFactor rate t := by
  let q := rate-R
  have hq : 0<q := sub_pos.mpr h
  have E : (q^2-1)*R+2*q=0 := by
    unfold compatible at hc
    dsimp [q]
    field_simp at hc
    linarith
  have hq2 : q^2<1 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hR.le]
  have hx : 0<1-q^2 := sub_pos.mpr hq2
  have hRq : R*(1-q^2)=2*q := by linarith
  have hrate : rate=R+q := by dsimp [q];ring
  have center : (rate^2+5-R^2)*(1-q^2)=5-(q^2)^2 := by
    rw [hrate]
    linear_combination 2*q*hRq
  have hctr : 0<rate^2+5-R^2 := by
    have hpow : (q^2)^2<1 := by nlinarith [sq_nonneg q,mul_pos hx (show 0<1+q^2 by positivity)]
    exact (mul_pos_iff_of_pos_right hx).mp (by linarith)
  have bound : ((rate^2+5-R^2)^2-4*rate^2-10)*(1-q^2) = 15-q^2+3*(q^2)^2-(q^2)^3 := by
    rw [hrate]
    linear_combination (-4*R*(1-q^2)+4*q*(q^2+1))*hRq
  have hpol : 0<15-q^2+3*(q^2)^2-(q^2)^3 := by
    nlinarith [sq_nonneg (q^2),mul_nonneg (sq_nonneg (q^2)) hx.le]
  have hsq : 0<(rate^2+5-R^2)^2-4*rate^2-10 := (mul_pos_iff_of_pos_right hx).mp (by rw [bound]; exact hpol)
  have htsq : t^2≤R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr htR) (show 0≤R+t by linarith)]
  have htctr : rate^2+5-R^2 ≤ rate^2+5-t^2 := by linarith
  have hs := sq_le_sq' (by linarith : -(rate^2+5-t^2)≤rate^2+5-R^2) htctr
  unfold bulkFactor
  nlinarith

theorem bulk_negative_at_lower_edge {R rate : ℝ} (hR : 0<R) (hr : 0<rate)
    (hc : compatible R rate) (h : rate<R) : bulkFactor rate R<0 := by
  let q := rate-R
  have hq : q<0 := sub_neg.mpr h
  have E : (q^2-1)*R+2*q=0 := by
    unfold compatible at hc
    dsimp [q]
    field_simp at hc
    linarith
  have hq2 : 1<q^2 := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hR.le]
  have hq3 : q^2<3 := by
    have hh : -R<q := by dsimp [q];linarith
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hR.le]
  have hRq : R*(1-q^2)=2*q := by linarith
  have he : bulkFactor rate R*(1-q^2)=15-q^2+3*(q^2)^2-(q^2)^3 := by
    rw [show rate=R+q by dsimp [q];ring]
    unfold bulkFactor
    linear_combination (-4*R*(1-q^2)+4*q*(q^2+1))*hRq
  have hpos : 0<15-q^2+3*(q^2)^2-(q^2)^3 := by
    nlinarith [mul_pos (sq_pos_of_pos (lt_trans zero_lt_one hq2)) (sub_pos.mpr hq3)]
  by_contra! hh
  have hp := mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr hq2.le)
  linarith

theorem positive_at_origin (rate : ℝ) : 0<bulkFactor rate 0 := by
  simp only [bulkFactor,zero_pow (by decide : 4≠0),zero_pow (by decide : 2≠0),mul_zero,sub_zero,zero_add]
  positivity

theorem negative_near_lower_edge {R rate : ℝ} (hR : 0<R) (hr : 0<rate)
    (hc : compatible R rate) (h : rate<R) : ∀ᶠ t in 𝓝 R, bulkFactor rate t<0 := by
  have hcont : Continuous (bulkFactor rate) := by unfold bulkFactor;fun_prop
  exact hcont.continuousAt.eventually_lt_const (bulk_negative_at_lower_edge hR hr hc h)

theorem upper_branch_above_radius {R : ℝ} (hR : 0<R) :
    R<R-R⁻¹+Real.sqrt (1+R⁻¹^2) := by
  have h := Real.sq_sqrt (show 0≤1+R⁻¹^2 by positivity)
  have hroot := Real.sqrt_nonneg (1+R⁻¹^2)
  by_contra! hn
  have hh : Real.sqrt (1+R⁻¹^2) ≤ R⁻¹ := by linarith
  have hsq := sq_le_sq' (by linarith [inv_pos.mpr hR] : -R⁻¹≤Real.sqrt (1+R⁻¹^2)) hh
  linarith

theorem lower_branch_positive_iff {R : ℝ} (hR : 0<R) :
    0<R-R⁻¹-Real.sqrt (1+R⁻¹^2) ↔ 3<R^2 := by
  have h := Real.sq_sqrt (show 0≤1+R⁻¹^2 by positivity)
  have hroot := Real.sqrt_nonneg (1+R⁻¹^2)
  have he : (R-R⁻¹)^2=R^2-2+R⁻¹^2 := by field_simp;ring
  constructor
  · intro hl
    have hp : Real.sqrt (1+R⁻¹^2)<R-R⁻¹ := by linarith
    have hp' : 0<R-R⁻¹+Real.sqrt (1+R⁻¹^2) := by linarith
    nlinarith [mul_pos hl hp']
  · intro ht
    have he' : (R-R⁻¹)*R=R^2-1 := by field_simp
    have hp : 0<R-R⁻¹ := (mul_pos_iff_of_pos_right hR).mp (by linarith)
    by_contra! hn
    have hle : R-R⁻¹≤Real.sqrt (1+R⁻¹^2) := by linarith
    have hsq := sq_le_sq' (by linarith : -Real.sqrt (1+R⁻¹^2)≤R-R⁻¹) hle
    linarith

end GaussianBall

open Set Filter Topology MeasureTheory
namespace GaussianBall

noncomputable def shellPrimitive (rate u : ℝ) := (1+rate*u)*Real.exp (-rate*u)
noncomputable def radialDistance (r ρ t : ℝ) := Real.sqrt (r^2+ρ^2-2*r*ρ*t)

theorem shellPrimitive_derivative (rate u : ℝ) :
    HasDerivAt (shellPrimitive rate) (-(rate^2)*u*Real.exp (-rate*u)) u := by
  have h := (((hasDerivAt_id u).const_mul rate).const_add 1).mul
    (((hasDerivAt_id u).const_mul (-rate)).exp)
  convert! h using 1; first | rfl | (dsimp; ring)

theorem radialDistance_pos {r ρ t : ℝ} (hr : 0<r) (hρ : 0<ρ) (ht : t<1) :
    0<radialDistance r ρ t := by
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg (r-ρ),mul_pos (mul_pos hr hρ) (sub_pos.mpr ht)]

theorem angular_antiderivative {rate r ρ t : ℝ} (hlambda : 0<rate) (hr : 0<r) (hρ : 0<ρ) (ht : t<1) :
    HasDerivAt (fun y => shellPrimitive rate (radialDistance r ρ y)/(rate^2*r*ρ))
      (Real.exp (-rate*radialDistance r ρ t)) t := by
  have hs := radialDistance_pos hr hρ ht
  have hrad : 0<r^2+ρ^2-2*r*ρ*t := Real.sqrt_pos.mp hs
  have hp : HasDerivAt (fun y : ℝ => r^2+ρ^2-2*r*ρ*y) (-(2*r*ρ)) t := by
    exact ((hasDerivAt_const t (r^2+ρ^2)).sub ((hasDerivAt_id t).const_mul (2*r*ρ))).congr_deriv (by ring)
  have hv := (shellPrimitive_derivative rate (radialDistance r ρ t)).comp t (hp.sqrt hrad.ne')
  apply (hv.div_const (rate^2*r*ρ)).congr_deriv
  change (-(rate^2)*radialDistance r ρ t*Real.exp (-rate*radialDistance r ρ t)*
    (-(2*r*ρ)/(2*radialDistance r ρ t)) / (rate^2*r*ρ))=_
  field_simp [hs.ne']

/-- The three-dimensional spherical mean as a one-dimensional angular integral. -/
theorem angular_integral {rate r ρ : ℝ} (hlambda : 0<rate) (hr : 0<r) (hρ : 0<ρ) :
    (∫ t in (-1:ℝ)..1, Real.exp (-rate*radialDistance r ρ t))/2 =
      (shellPrimitive rate |r-ρ|-shellPrimitive rate (r+ρ))/(2*rate^2*r*ρ) := by
  have F : Continuous (fun t => shellPrimitive rate (radialDistance r ρ t)/(rate^2*r*ρ)) := by
    unfold shellPrimitive radialDistance;fun_prop
  have f : Continuous (fun t => Real.exp (-rate*radialDistance r ρ t)) := by
    unfold radialDistance;fun_prop
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show (-1:ℝ)≤1 by norm_num)
    F.continuousOn (fun t ht => angular_antiderivative hlambda hr hρ ht.2) (f.intervalIntegrable ..)
  have h1 : radialDistance r ρ 1=|r-ρ| := by
    unfold radialDistance
    rw [show r^2+ρ^2-2*r*ρ*1=(r-ρ)^2 by ring,Real.sqrt_sq_eq_abs]
  have h2 : radialDistance r ρ (-1)=r+ρ := by
    unfold radialDistance
    rw [show r^2+ρ^2-2*r*ρ*(-1)=(r+ρ)^2 by ring,Real.sqrt_sq (add_pos hr hρ).le]
  rw [h,h1,h2]
  ring

end GaussianBall

open Set Filter Topology MeasureTheory
namespace GaussianBall

noncomputable def clip (f : ℝ → ℝ) (x : ℝ) := if 0<x then f x else 0

theorem clip_hasDeriv {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hf : f 0=0) (hg : g 0=0) (t : ℝ) : HasDerivAt (clip f) (clip g t) t := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · rw [clip,if_neg h.not_gt]
    apply (hasDerivAt_const t 0).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx using if_neg hx.not_gt
  · have hl : HasDerivWithinAt (clip f) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro z hz;exact if_neg (not_lt.mpr hz)
      · simp [clip]
    have hr : HasDerivWithinAt (clip f) (g 0) (Ici 0) 0 := by
      apply (hd 0).hasDerivWithinAt.congr
      · intro z hz
        change 0 ≤ z at hz
        rcases hz.eq_or_lt with he|hp
        · subst z; simp [clip,hf]
        · exact if_pos hp
      · simp [clip,hf]
    rw [hg] at hr
    have hu := hl.union hr
    rw [Set.Iic_union_Ici,hasDerivWithinAt_univ] at hu
    simpa [clip] using hu
  · rw [show clip g t=g t from if_pos h]
    apply (hd t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx using if_pos hx

noncomputable def errorBase (t : ℝ) := (1+t)*Real.exp (-(2*t))-1+t
noncomputable def errorSlope (t : ℝ) := 1-(1+2*t)*Real.exp (-(2*t))
noncomputable def errorCurvature (t : ℝ) := 4*t*Real.exp (-(2*t))

theorem error_deriv (t : ℝ) : HasDerivAt (clip errorBase) (clip errorSlope t) t := by
  apply clip_hasDeriv _ (by simp [errorBase]) (by simp [errorSlope])
  intro z
  have he : HasDerivAt (fun y : ℝ => Real.exp (-(2*y))) ((-2)*Real.exp (-(2*z))) z := by
    convert! ((((hasDerivAt_id z).const_mul 2).neg).exp) using 1; first | rfl | (dsimp; ring)
  convert! (((((hasDerivAt_id z).const_add 1).mul he).sub_const 1).add (hasDerivAt_id z)) using 1
  first | rfl | (dsimp [errorSlope];ring)

theorem slope_deriv (t : ℝ) : HasDerivAt (clip errorSlope) (clip errorCurvature t) t := by
  apply clip_hasDeriv _ (by simp [errorSlope]) (by simp [errorCurvature])
  intro z
  have he : HasDerivAt (fun y : ℝ => Real.exp (-(2*y))) ((-2)*Real.exp (-(2*z))) z := by
    convert! ((((hasDerivAt_id z).const_mul 2).neg).exp) using 1; first | rfl | (dsimp; ring)
  convert! (hasDerivAt_const z 1).sub ((((hasDerivAt_id z).const_mul 2).const_add 1).mul he) using 1
  first | rfl | (dsimp [errorCurvature];ring)

theorem curvature_continuous : Continuous (clip errorCurvature) := by
  have h : clip errorCurvature = fun z => 4*max z 0*Real.exp (-(2*max z 0)) := by
    funext z
    by_cases hz : 0<z
    · simp [clip,errorCurvature,hz,max_eq_left hz.le]
    · simp [clip,hz,max_eq_right (not_lt.mp hz)]
  rw [h];fun_prop

theorem integral_derivative_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [T2Space K] {μ : Measure K} [IsFiniteMeasure μ]
    {f g : ℝ → K → ℝ} (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ r a, HasDerivAt (fun t => f t a) (g r a) r) (r : ℝ) :
    HasDerivAt (fun t => ∫ a, f t a ∂μ) (∫ a, g r a ∂μ) r := by
  let S : Set ℝ := Icc (r-1) (r+1)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=r-1) (b:=r+1)).prod (isCompact_univ (X:=K))).image hg.norm |>.bddAbove
  have cf (t : ℝ) : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
  have cg (t : ℝ) : Continuous (g t) := hg.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=S) (μ:=μ) (bound:=fun _ => C)
    (Icc_mem_nhds (by linarith) (by linarith)) (.of_forall fun t => (cf t).aestronglyMeasurable)
    ((cf r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cg r).aestronglyMeasurable (.of_forall fun a t ht => hC ⟨(t,a),⟨ht,mem_univ _⟩,rfl⟩)
    (integrable_const _) (.of_forall fun a t _ => hd t a)).2

/-- Every finite radial mixture of angular-kernel correction terms has zero second derivative
at its rightmost source radius. The parameter weights may have either sign. -/
theorem mixture_derivatives_at_edge {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [T2Space K] {μ : Measure K} [IsFiniteMeasure μ]
    {ρ c : K → ℝ} (hρ : Continuous ρ) (hc : Continuous c) {R lambdaRate : ℝ} (hlambda : 0<lambdaRate)
    (hlim : ∀ a, ρ a≤R) :
    let F := fun r : ℝ => ∫ a, c a * clip errorBase (lambdaRate*(ρ a-r)) ∂μ
    Differentiable ℝ F ∧ Differentiable ℝ (deriv F) ∧ deriv (deriv F) R=0 := by
  let d (r : ℝ) (a : K) := lambdaRate*(ρ a-r)
  have cd : Continuous (Function.uncurry d) := continuous_const.mul ((hρ.comp continuous_snd).sub continuous_fst)
  have der (r : ℝ) (a : K) : HasDerivAt (fun t : ℝ => d t a) (-lambdaRate) r := by
    exact (((hasDerivAt_const r (ρ a)).sub (hasDerivAt_id r)).const_mul lambdaRate).congr_deriv (by ring)
  have cb := continuous_iff_continuousAt.mpr (fun r => (error_deriv r).continuousAt)
  have cs := continuous_iff_continuousAt.mpr (fun r => (slope_deriv r).continuousAt)
  let f (r : ℝ) (a : K) := c a*clip errorBase (d r a)
  let g (r : ℝ) (a : K) := c a*(clip errorSlope (d r a)*(-lambdaRate))
  let h (r : ℝ) (a : K) := c a*((clip errorCurvature (d r a)*(-lambdaRate))*(-lambdaRate))
  have cf : Continuous (Function.uncurry f) := (hc.comp continuous_snd).mul (cb.comp cd)
  have cg : Continuous (Function.uncurry g) := (hc.comp continuous_snd).mul ((cs.comp cd).mul continuous_const)
  have ch : Continuous (Function.uncurry h) := (hc.comp continuous_snd).mul (((curvature_continuous.comp cd).mul continuous_const).mul continuous_const)
  have h1 (r : ℝ) (a : K) : HasDerivAt (fun t => f t a) (g r a) r :=
    ((error_deriv _).comp r (der r a)).const_mul _
  have h2 (r : ℝ) (a : K) : HasDerivAt (fun t => g t a) (h r a) r :=
    (((slope_deriv _).comp r (der r a)).mul_const _).const_mul _
  have he : deriv (fun r => ∫ a, f r a ∂μ) = fun r => ∫ a, g r a ∂μ :=
    funext fun r => (integral_derivative_compact cf cg h1 r).deriv
  refine ⟨fun r => (integral_derivative_compact cf cg h1 r).differentiableAt, ?_, ?_⟩
  · change Differentiable ℝ (deriv (fun r => ∫ a, f r a ∂μ))
    rw [he]
    exact fun r => (integral_derivative_compact cg ch h2 r).differentiableAt
  change deriv (deriv (fun r => ∫ a, f r a ∂μ)) R=0
  rw [he]
  rw [(integral_derivative_compact cg ch h2 R).deriv]
  have hz (a : K) : h R a=0 := by
    have hn : ¬0<d R a := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hlambda.le (sub_nonpos.mpr (hlim a)))
    simp [h,clip,hn]
  simp [hz]

end GaussianBall

open Set Filter Topology MeasureTheory
namespace GaussianBall

noncomputable def shellMoment (rate r ρ : ℝ) :=
  r*Real.exp (rate*r)*((∫ t in (-1:ℝ)..1, Real.exp (-rate*radialDistance r ρ t))/2)

theorem continuous_shellMoment (rate r : ℝ) : Continuous (shellMoment rate r) := by
  have hc : Continuous (Function.uncurry (fun (ρ t : ℝ) => Real.exp (-rate*radialDistance r ρ t))) := by
    unfold radialDistance Function.uncurry;fun_prop
  exact continuous_const.mul ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hc (-1) 1).div_const 2)

theorem moment_zero {rate r : ℝ} (hr : 0<r) : shellMoment rate r 0=r := by
  have hd (t : ℝ) : radialDistance r 0 t=r := by simp [radialDistance,Real.sqrt_sq hr.le]
  simp only [shellMoment,hd,intervalIntegral.integral_const,sub_neg_eq_add,smul_eq_mul]
  rw [neg_mul,Real.exp_neg]
  field_simp
  norm_num

theorem point_decomposition {R rate ρ : ℝ} (hR : 0<R) (hl : 0<rate) (hp : 0≤ρ) :
    ∃ A B : ℝ, ∀ r : ℝ, R/2≤r →
      shellMoment rate r ρ = A+B*r+
        Real.exp (rate*ρ)/(2*rate^2*max ρ (R/2))*clip errorBase (rate*(ρ-r)) := by
  rcases hp.eq_or_lt with rfl|hp
  · refine ⟨0,1,fun r hr => ?_⟩
    have hz : 0<r := by linarith
    have hn : ¬0<rate*(0-r) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith))
    simp only [moment_zero hz,clip,hn,if_false,mul_zero,one_mul,zero_add,add_zero]
  let d := 2*rate^2*ρ
  let E := Real.exp (rate*ρ)
  let J := Real.exp (-rate*ρ)
  let A := ((1-rate*ρ)*E-(1+rate*ρ)*J)/d
  let B := rate*(E-J)/d
  refine ⟨A,B,fun r hr => ?_⟩
  have hrpos : 0<r := by linarith
  have h := angular_integral hl hrpos hp
  rw [shellMoment,h]
  by_cases ht : ρ≤r
  · have hn : ¬0<rate*(ρ-r) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr ht))
    simp only [clip,hn,if_false,mul_zero,add_zero,abs_of_nonneg (sub_nonneg.mpr ht)]
    have e₁ : Real.exp (-rate*(r-ρ))=E/Real.exp (rate*r) := by
      dsimp [E]; rw [←Real.exp_sub];congr 1;ring
    have e₂ : Real.exp (-rate*(r+ρ))=J/Real.exp (rate*r) := by
      dsimp [J]; rw [←Real.exp_sub];congr 1;ring
    simp only [shellPrimitive,e₁,e₂]
    dsimp [A,B,d]
    field_simp
    ring
  · have hlt := lt_of_not_ge ht
    have hn : 0<rate*(ρ-r) := mul_pos hl (sub_pos.mpr hlt)
    simp only [clip,hn,if_pos,abs_of_neg (sub_neg.mpr hlt),neg_sub,max_eq_left (hr.trans hlt.le)]
    have e₁ : Real.exp (-rate*(ρ-r))= E*Real.exp (-(2*(rate*(ρ-r))))/Real.exp (rate*r) := by
      dsimp [E];rw [←Real.exp_add,←Real.exp_sub];congr 1;ring
    have e₂ : Real.exp (-rate*(r+ρ))=J/Real.exp (rate*r) := by
      dsimp [J];rw [←Real.exp_sub];congr 1;ring
    simp only [shellPrimitive,e₁,e₂,errorBase]
    change _=A+B*r+E/d*_
    dsimp [A,B,d]
    field_simp
    ring

noncomputable def externalA (rate R ρ : ℝ) := 2*shellMoment rate R ρ-shellMoment rate (2*R) ρ
noncomputable def externalB (rate R ρ : ℝ) := (shellMoment rate (2*R) ρ-shellMoment rate R ρ)/R
noncomputable def correctionWeight (rate R ρ : ℝ) := Real.exp (rate*ρ)/(2*rate^2*max ρ (R/2))

theorem shell_decomposition {R rate ρ r : ℝ} (hR : 0<R) (hl : 0<rate) (hp : 0≤ρ)
    (hpR : ρ≤R) (hr : R/2≤r) : shellMoment rate r ρ =
    externalA rate R ρ+externalB rate R ρ*r+correctionWeight rate R ρ*clip errorBase (rate*(ρ-r)) := by
  obtain ⟨a,b,h⟩ := point_decomposition hR hl hp
  have h1 := h R (by linarith)
  have h2 := h (2*R) (by linarith)
  have hc1 : ¬0<rate*(ρ-R) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr hpR))
  have hc2 : ¬0<rate*(ρ-2*R) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith))
  simp [clip,hc1] at h1
  simp [clip,hc2] at h2
  rw [h r hr]
  unfold externalA externalB correctionWeight
  rw [h1,h2]
  field_simp
  ring

end GaussianBall

open Set Filter Topology MeasureTheory
namespace GaussianBall

theorem derivative_eq_on_interval {u v : ℝ → ℝ} {a b : ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (h : Set.EqOn u v (Ioc a b)) :
    Set.EqOn (deriv u) (deriv v) (Ioc a b) := by
  intro x hx
  have hs := uniqueDiffOn_Ioc a b x hx
  rw [← (hu x).derivWithin hs,← (hv x).derivWithin hs]
  exact derivWithin_congr h (h hx)

theorem gaussian_moment_first (rate r : ℝ) :
    HasDerivAt (fun z => z*profile rate z) (profile rate r+r*((rate-r)*profile rate r)) r := by
  convert! (hasDerivAt_id r).mul (profile_deriv rate r) using 1
  first | rfl | (try dsimp;ring)

theorem gaussian_moment_second (rate r : ℝ) :
    HasDerivAt (deriv (fun z => z*profile rate z)) ((2*(rate-r)+r*((rate-r)^2-1))*profile rate r) r := by
  have e : deriv (fun z => z*profile rate z) = fun z => profile rate z+z*deriv (profile rate) z :=
    funext fun z => by rw [(gaussian_moment_first rate z).deriv,(profile_deriv rate z).deriv]
  rw [e]
  convert! (profile_deriv rate r).add ((hasDerivAt_id r).mul (profile_second rate r)) using 1
  first | rfl | (try dsimp; rw [(profile_deriv rate r).deriv];ring)

/-- The radial angular integral permits the Gaussian data only on the two matching branches.
A signed radial law is represented by the disjoint union of its two Jordan parts, with
constant weights +1 and -1 on the two copies of the compact radius interval. -/
theorem radial_compatibility {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [T2Space K] {μ : Measure K} [IsFiniteMeasure μ]
    {ρ w : K → ℝ} (hρ : Continuous ρ) (hw : Continuous w) {R rate : ℝ}
    (hR : 0<R) (hl : 0<rate) (hp : ∀ k, ρ k ∈ Icc 0 R)
    (heq : ∀ r∈Ioc (R/2) R, ∫ k, w k*shellMoment rate r (ρ k) ∂μ = r*profile rate r) :
    compatible R rate := by
  let a (k : K) := w k*externalA rate R (ρ k)
  let b (k : K) := w k*externalB rate R (ρ k)
  let c (k : K) := w k*correctionWeight rate R (ρ k)
  have ha : Continuous a := hw.mul (((continuous_shellMoment rate R).comp hρ).const_mul 2 |>.sub
    ((continuous_shellMoment rate (2*R)).comp hρ))
  have hb : Continuous b := hw.mul ((((continuous_shellMoment rate (2*R)).comp hρ).sub
    ((continuous_shellMoment rate R).comp hρ)).div_const R)
  have hc : Continuous c := by
    unfold c correctionWeight
    fun_prop (disch := intro k; have hp := le_max_right (ρ k) (R/2); positivity)
  let C (r : ℝ) := ∫ k, c k*clip errorBase (rate*(ρ k-r)) ∂μ
  let Ext (r : ℝ) := (∫ k, a k ∂μ)+(∫ k, b k ∂μ)*r+C r
  obtain ⟨hC,hDC,hDC0⟩ := mixture_derivatives_at_edge (μ:=μ) hρ hc hl (fun k => (hp k).2)
  change Differentiable ℝ C at hC
  change Differentiable ℝ (deriv C) at hDC
  change deriv (deriv C) R = 0 at hDC0
  have Dext (r : ℝ) : HasDerivAt Ext ((∫ k, b k ∂μ)+deriv C r) r := by
    exact (((hasDerivAt_const r (∫ k, a k ∂μ)).add ((hasDerivAt_id r).const_mul (∫ k, b k ∂μ))).add
      (hC r).hasDerivAt).congr_deriv (by ring)
  have hDE : deriv Ext = fun r => (∫ k, b k ∂μ)+deriv C r := funext fun r => (Dext r).deriv
  have hsmE : Differentiable ℝ (deriv Ext) := by
    rw [hDE]
    exact fun x => ((hDC x).hasDerivAt.const_add (∫ k, b k ∂μ)).differentiableAt
  have hsame : EqOn Ext (fun r => r*profile rate r) (Ioc (R/2) R) := by
    intro r hr
    change Ext r = r * profile rate r
    rw [←heq r hr]
    have cn : Continuous (clip errorBase) := continuous_iff_continuousAt.mpr (fun u => (error_deriv u).continuousAt)
    have cc : Continuous (fun k => c k * clip errorBase (rate*(ρ k-r))) := hc.mul (cn.comp (continuous_const.mul (hρ.sub continuous_const)))
    have ia := ha.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
    have ib : Integrable (fun k => b k*r) μ :=
      (hb.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have iab : Integrable (fun k => a k+b k*r) μ := ia.add ib
    have ic := cc.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
    change (∫ k, a k ∂μ)+(∫ k, b k ∂μ)*r+(∫ k, c k*clip errorBase (rate*(ρ k-r)) ∂μ)=_
    rw [←integral_mul_const,←integral_add ia ib,←integral_add iab ic]
    apply integral_congr_ae
    refine .of_forall fun k => ?_
    change a k+b k*r+c k*clip errorBase (rate*(ρ k-r)) = w k*shellMoment rate r (ρ k)
    rw [shell_decomposition hR hl (hp k).1 (hp k).2 hr.1.le]
    dsimp only [a,b,c]
    ring
  have d1 := derivative_eq_on_interval (fun x => (Dext x).differentiableAt)
    (fun x => (gaussian_moment_first rate x).differentiableAt) hsame
  have d2 := derivative_eq_on_interval hsmE (fun x => (gaussian_moment_second rate x).differentiableAt) d1
  have h := d2 (show R∈Ioc (R/2) R from ⟨by linarith,le_rfl⟩)
  rw [(gaussian_moment_second _ _).deriv,hDE,deriv_const_add (f:=deriv C) (x:=R) (∫ k, b k ∂μ),hDC0] at h
  have hnon : profile rate R ≠0 := (Real.exp_pos _).ne'
  have hz := (mul_eq_zero.mp h.symm).resolve_right hnon
  unfold compatible
  field_simp
  linarith

end GaussianBall
