import Mathlib

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace GaussianEven

noncomputable def shape (x : ℝ) := Real.sqrt (1+x^2)
noncomputable def jet (n : ℕ) := iteratedDeriv n shape

theorem jet_derivative (n : ℕ) (x : ℝ) : HasDerivAt (jet n) (jet (n+1) x) x := by
  have hs : ContDiff ℝ ∞ shape := by unfold shape; fun_prop (disch := first | positivity | (intro t; positivity))
  change HasDerivAt (iteratedDeriv n shape) (iteratedDeriv (n+1) shape x) x
  rw [iteratedDeriv_succ]
  exact (hs.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (WithTop.natCast_lt_top _)) x).hasDerivAt

theorem first_law (x : ℝ) : (1+x^2)*jet 1 x-x*jet 0 x=0 := by
  have hd := (((hasDerivAt_id x).pow 2).const_add 1).sqrt (show 1+x^2≠0 by positivity)
  have eq : deriv shape x=(2*x)/(2*shape x) := by
    exact hd.deriv.trans (by dsimp [shape]; ring)
  have hp : 0<shape x := Real.sqrt_pos.mpr (by positivity)
  have hsq : (shape x)^2=1+x^2 := Real.sq_sqrt (by positivity)
  simp only [jet,iteratedDeriv_one,iteratedDeriv_zero,eq]
  field_simp [hp.ne']
  nlinarith [congrArg (fun a : ℝ => x*a) hsq]

theorem zero_derivative {f : ℝ→ℝ} {x v : ℝ} (h : ∀ z, f z=0) (hd : HasDerivAt f v x) : v=0 := by
  rw [funext h] at hd
  simpa using hd.deriv.symm

theorem derivative_recurrence (n : ℕ) : ∀ x : ℝ,
    (1+x^2)*jet (n+2) x + ((2*(n:ℝ)+1)*x)*jet (n+1) x + ((n:ℝ)^2-1)*jet n x=0 := by
  induction n with
  | zero =>
    intro x
    have hx : HasDerivAt (fun z : ℝ => 1+z^2) (2*x) x :=
      (((hasDerivAt_id x).pow 2).const_add 1).congr_deriv (by simp only [id_eq];ring)
    have d := zero_derivative first_law ((hx.mul (jet_derivative 1 x)).sub
      ((hasDerivAt_id x).mul (jet_derivative 0 x)))
    dsimp only [id_eq] at d
    norm_num at d ⊢
    linarith
  | succ n ih =>
    intro x
    have hx : HasDerivAt (fun z : ℝ => 1+z^2) (2*x) x :=
      (((hasDerivAt_id x).pow 2).const_add 1).congr_deriv (by simp only [id_eq];ring)
    have d := zero_derivative ih (((hx.mul (jet_derivative (n+2) x)).add
      (((hasDerivAt_id x).const_mul (2*(n:ℝ)+1)).mul (jet_derivative (n+1) x))).add
      ((jet_derivative n x).const_mul ((n:ℝ)^2-1)))
    dsimp only [id_eq] at d
    push_cast
    linear_combination d

theorem even_coefficient_ne_zero (k : ℕ) : jet (2*k) 0≠0 := by
  induction k with
  | zero => norm_num [jet,shape]
  | succ k ih =>
    have h := derivative_recurrence (2*k) 0
    simp only [zero_pow (by decide : 2≠0),add_zero,mul_zero,zero_mul,one_mul] at h
    rw [show 2*(k+1)=2*k+2 by omega]
    by_contra hz
    rw [hz,zero_add] at h
    have hsq := (mul_eq_zero.mp h).resolve_right ih
    push_cast at hsq
    by_cases hk : k=0
    · subst k;norm_num at hsq
    · have hp : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
      nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hp]

/-- A bounded sequence of shell tests which vanishes in the limit off a single
radius extracts precisely the atom at that radius. -/
theorem detects_atom {K : Type*} [MeasurableSpace K] [MeasurableSingletonClass K]
    {μ : Measure K} [IsFiniteMeasure μ] {D : ℕ→K→ℝ} {a : K} {c B : ℝ}
    (hm : ∀ k, AEStronglyMeasurable (D k) μ) (hb : ∀ k p, ‖D k p‖≤B)
    (hlim : ∀ p, Tendsto (fun k => D k p) atTop (𝓝 (({a} : Set K).indicator (fun _ => c) p))) :
    Tendsto (fun k => ∫ p, D k p ∂μ) atTop (𝓝 (μ.real {a} * c)) := by
  have h := tendsto_integral_of_dominated_convergence (fun _ => B) hm (integrable_const B)
    (fun k => .of_forall (hb k)) (.of_forall hlim)
  simpa only [integral_indicator_const c (measurableSet_singleton a),smul_eq_mul] using h

theorem detects_signed_atom {K : Type*} [MeasurableSpace K] [MeasurableSingletonClass K]
    {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : ℕ→K→ℝ} {a : K} {c B : ℝ}
    (hμ : ∀ k, AEStronglyMeasurable (D k) μ) (hν : ∀ k, AEStronglyMeasurable (D k) ν)
    (hb : ∀ k p, ‖D k p‖≤B)
    (hlim : ∀ p, Tendsto (fun k => D k p) atTop (𝓝 (({a} : Set K).indicator (fun _ => c) p)))
    (hc : c≠0) (hz : Tendsto (fun k => (∫ p, D k p ∂μ)-(∫ p, D k p ∂ν)) atTop (𝓝 0)) :
    μ.real {a}=ν.real {a} := by
  have h := tendsto_nhds_unique ((detects_atom hμ hb hlim).sub (detects_atom hν hb hlim)) hz
  exact (mul_right_cancel₀ hc (sub_eq_zero.mp h))

/-- The convex moment bound used after evaluating the first two powers of the
Helmholtz operator at the center of the even-dimensional ball. -/
theorem radial_moment_bound {K : Type*} [MeasurableSpace K] {μ : Measure K} [IsProbabilityMeasure μ]
    {X : K→ℝ} {rate m : ℝ} (hl : 0≤rate) (hm : 0 ≤ m) (hX : ∀ᵐ a ∂μ, 0≤X a)
    (hi : Integrable X μ) (he : ∫ a, X a ∂μ=m)
    (hj : Integrable (fun a => rate*(X a)^2+(X a)^3) μ) :
    rate*m^2+m^3 ≤ ∫ a, rate*(X a)^2+(X a)^3 ∂μ := by
  let tangent (a : K) := (rate*m^2+m^3)+(2*rate*m+3*m^2)*(X a-m)
  have ht : Integrable tangent μ := (integrable_const _).add ((hi.sub (integrable_const m)).const_mul _)
  have hmono : ∀ᵐ a ∂μ, tangent a ≤ rate*(X a)^2+(X a)^3 := by
    filter_upwards [hX] with a ha
    unfold tangent
    nlinarith [mul_nonneg (sq_nonneg (X a-m)) (show 0≤rate+X a+2*m by linarith)]
  have h := integral_mono_ae ht hj hmono
  have htval : ∫ a, tangent a ∂μ=rate*m^2+m^3 := by
    unfold tangent
    have hd : Integrable (fun a => X a-m) μ := hi.sub (integrable_const m)
    have hp : Integrable (fun a => (2*rate*m+3*m^2)*(X a-m)) μ := hd.const_mul _
    rw [integral_add (integrable_const (rate*m^2+m^3)) hp,
      integral_const_mul,integral_sub hi (integrable_const m),he]
    simp
  simpa only [htval] using h

theorem fourth_dimension_at_half :
    let rate : ℝ := 1/2
    let m := (rate^2+4)/(3*rate)
    rate^4+8*rate^2+24 < 3*rate*(rate*m^2+m^3) := by norm_num

end GaussianEven
