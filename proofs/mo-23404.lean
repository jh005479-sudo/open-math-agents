import OMAStatements.S_mo_23404

/-!
# Expected distance with missing uniform coordinates

Frank asked for a solution or useful two-sided bounds in every dimension:
https://mathoverflow.net/questions/23404/expected-distance-between-two-points-with-missing-coordinates.
Willie Wong's reply gives the root-mean-square upper bound in the question.
The statement was formalized by marcusbuffett in lefttosolve2/open-math-agents#151579.

The marginal second moments suffice for the upper bound. For a stronger lower
bound, first take the absolute value of each missing-coordinate discrepancy,
then apply Jensen's inequality for the norm. The coordinate mean is explicit
even when the known target lies outside the interval. The stronger lower
bound is sharp for centered targets under unrestricted dependence.
-/

namespace DistanceBounds
open OMA.S_mo_23404 MeasureTheory Set
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem integrableCoord (law : MeasurePreserving X μ uniform)
    (f : ℝ → ℝ) (hf : Continuous f) : Integrable (fun w => f (X w)) μ := by
  apply law.integrable_comp_of_integrable
  unfold uniform
  apply Integrable.smul_measure _ (by norm_num)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
    (hf.intervalIntegrable _ _)

theorem integrateCoord (law : MeasurePreserving X μ uniform) (f : ℝ → ℝ)
    (hf : Continuous f) : (∫ w, f (X w) ∂μ) = (∫ x in (-1:ℝ)..1, f x) / 2 := by
  rw [← integral_map law.measurable.aemeasurable hf.aestronglyMeasurable,law.map_eq]
  rw [uniform,integral_smul_measure,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  norm_num
  ring

theorem meanSub (law : MeasurePreserving X μ uniform) (b : ℝ) :
    (∫ w, b-X w ∂μ) = b := by
  rw [integrateCoord law (fun x => b-x) (by fun_prop),intervalIntegral.integral_sub (f := fun _ : ℝ => b) (g := fun x : ℝ => x)
    (continuous_const.intervalIntegrable _ _) ((continuous_id : Continuous (fun x : ℝ => x)).intervalIntegrable _ _)]
  rw [integral_id,intervalIntegral.integral_const]
  simp
  ring

theorem second (law : MeasurePreserving X μ uniform) (b : ℝ) :
    (∫ w, (b-X w)^2 ∂μ) = b^2 + 1/3 := by
  rw [integrateCoord law (fun x => (b-x)^2) (by fun_prop)]
  simp_rw [show ∀ x : ℝ, (b-x)^2 = b^2 - (2*b)*x + x^2 by intro x; ring]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun x : ℝ => b^2-2*b*x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x : ℝ => x^2)).intervalIntegrable _ _), intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) ((by fun_prop : Continuous (fun x : ℝ => 2*b*x)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_id, integral_pow,intervalIntegral.integral_const]
  norm_num
  ring

noncomputable def meanAbs (b : ℝ) : ℝ := if b ≤ -1 then -b else if 1 ≤ b then b else (1+b^2)/2

private theorem linMinus (b l r : ℝ) :
    (∫ x in l..r, b-x) = (r-l)*b-(r^2-l^2)/2 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => b) (g := fun x : ℝ => x) (continuous_const.intervalIntegrable _ _) ((continuous_id : Continuous (fun x : ℝ => x)).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id]
  rfl

private theorem linPlus (b l r : ℝ) :
    (∫ x in l..r, x-b) = (r^2-l^2)/2-(r-l)*b := by
  rw [intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ : ℝ => b) ((continuous_id : Continuous (fun x : ℝ => x)).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id]
  rfl

theorem firstAbs (law : MeasurePreserving X μ uniform) (b : ℝ) :
    (∫ w, |b-X w| ∂μ) = meanAbs b := by
  rw [integrateCoord law (fun x => |b-x|) (by fun_prop)]
  have posInt (l r : ℝ) (lr : l ≤ r) (rb : r ≤ b) :
      (∫ x in l..r, |b-x|) = (r-l)*b-(r^2-l^2)/2 := by
    rw [← linMinus]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le lr] at hx
    exact abs_of_nonneg (sub_nonneg.mpr (hx.2.trans rb))
  have negInt (l r : ℝ) (lr : l ≤ r) (bl : b ≤ l) :
      (∫ x in l..r, |b-x|) = (r^2-l^2)/2-(r-l)*b := by
    rw [← linPlus]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le lr] at hx
    change |b-x| = x-b
    rw [abs_of_nonpos (sub_nonpos.mpr (bl.trans hx.1)),neg_sub]
  unfold meanAbs
  split_ifs with h₁ h₂
  · rw [negInt (-1) 1 (by norm_num) h₁]; ring
  · rw [posInt (-1) 1 (by norm_num) h₂]; ring
  · have c : Continuous (fun x : ℝ => |b-x|) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (-1) b)
      (c.intervalIntegrable b 1),posInt (-1) b (by linarith) le_rfl,negInt b 1 (by linarith) le_rfl]
    ring

end DistanceBounds

namespace DistanceBounds
open OMA.S_mo_23404 MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {k m : ℕ} (a : Fin k → ℝ) (b : Fin m → ℝ) (U : Ω → Fin m → ℝ)

private theorem rms (f : Ω → ℝ) (hf : Integrable f μ)
    (h₂ : Integrable (fun w => f w ^ 2) μ) : (∫ w, f w ∂μ)^2 ≤ ∫ w, f w^2 ∂μ := by
  let c := ∫ w, f w ∂μ
  have pos : 0 ≤ ∫ w, (f w - c)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  simp_rw [show ∀ x : ℝ, (x-c)^2 = x^2 - (2*c)*x+c^2 by intro x;ring] at pos
  rw [integral_add (f := fun w => f w^2 - (2*c)*f w) (g := fun _ => c^2)
    (h₂.sub (hf.const_mul _)) (integrable_const _), integral_sub (f := fun w => f w^2)
    (g := fun w => (2*c)*f w) h₂ (hf.const_mul _),integral_const_mul,integral_const] at pos
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at pos
  change 0 ≤ _ - 2*c*c + c^2 at pos
  change c^2 ≤ _
  linarith only [pos,show 2*c*c = 2*c^2 by ring]


theorem formula_sq (x : Fin m → ℝ) : ‖differences a b x‖^2 =
    (∑ i, (a i)^2) + ∑ i, (b i-x i)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
  rfl

theorem bounds (law : ∀ i, MeasurePreserving (fun w => U w i) μ uniform) :
    ‖differences a b 0‖ ≤ (∫ w, ‖differences a b (U w)‖ ∂μ) ∧
    (∫ w, ‖differences a b (U w)‖ ∂μ) ≤ Real.sqrt (‖differences a b 0‖^2 + (m:ℝ)/3) := by
  let f (w : Ω) := differences a b (U w)
  have coords : ∀ i, Integrable (fun w => f w i) μ := by
    rintro (i|i)
    · exact integrable_const _
    · exact integrableCoord (law i) (fun x => b i-x) (by fun_prop)
  have vec : (∫ w, f w ∂μ) = differences a b 0 := by
    apply PiLp.ext
    intro i
    rw [eval_integral_piLp coords]
    cases i with
    | inl i => simp [f,differences]
    | inr i => simpa [f,differences] using (meanSub (law i) (b i))
  have squares (i : Fin m) : Integrable (fun w => (b i - U w i)^2) μ :=
    integrableCoord (law i) (fun x => (b i-x)^2) (by fun_prop)
  have si := integrable_finsetSum Finset.univ (fun i _ => squares i)
  have h₂ : Integrable (fun w => ‖f w‖^2) μ := by
    simp only [f,formula_sq]
    apply Integrable.add
    · exact integrable_const _
    · exact si
  have moment₂ : (∫ w, ‖f w‖^2 ∂μ) = ‖differences a b 0‖^2 + (m:ℝ)/3 := by
    simp only [f,formula_sq,Pi.zero_apply,sub_zero]
    rw [integral_add (integrable_const _) si,integral_finsetSum _ (fun i _ => squares i)]
    simp only [second (law _), integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
      Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  constructor
  · rw [← vec]
    exact norm_integral_le_integral_norm _
  · apply Real.le_sqrt_of_sq_le
    rw [← moment₂]
    exact rms (fun w => ‖f w‖) (Integrable.of_eval_piLp coords).norm h₂

end DistanceBounds


namespace DistanceBounds
open OMA.S_mo_23404 MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {k m : ℕ} (a : Fin k → ℝ) (b : Fin m → ℝ) (U : Ω → Fin m → ℝ)

/-- A lower bound obtained by taking the absolute difference in each missing
coordinate before applying convexity of the Euclidean norm. -/
theorem improved (law : ∀ i, MeasurePreserving (fun w => U w i) μ uniform) :
    Real.sqrt ((∑ i, (a i)^2) + ∑ i, (meanAbs (b i))^2) ≤
    (∫ w, ‖differences a b (U w)‖ ∂μ) := by
  let v (w : Ω) : EuclideanSpace ℝ (Fin k ⊕ Fin m) :=
    WithLp.toLp 2 (Sum.elim a (fun i => |b i-U w i|))
  let y : EuclideanSpace ℝ (Fin k ⊕ Fin m) :=
    WithLp.toLp 2 (Sum.elim a (fun i => meanAbs (b i)))
  have coords : ∀ i, Integrable (fun w => v w i) μ := by
    rintro (i|i)
    · exact integrable_const _
    · exact integrableCoord (law i) (fun x => |b i-x|) (by fun_prop)
  have vec : ∫ w, v w ∂μ = y := by
    apply PiLp.ext
    intro i
    rw [eval_integral_piLp coords]
    cases i with
    | inl i => simp [y,v]
    | inr i => exact firstAbs (law i) (b i)
  have norms (w : Ω) : ‖v w‖ = ‖differences a b (U w)‖ := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp [v,differences,Real.norm_eq_abs]
  have yn : ‖y‖ = Real.sqrt ((∑ i, (a i)^2) + ∑ i, (meanAbs (b i))^2) := by
    rw [EuclideanSpace.norm_eq,Fintype.sum_sum_type]
    simp [y,Real.norm_eq_abs]
  rw [← yn,← vec,← show (fun w => ‖v w‖) = (fun w => ‖differences a b (U w)‖) from funext norms]
  exact norm_integral_le_integral_norm _

omit [IsProbabilityMeasure μ] in
/-- With centered targets and a single uniform variable repeated in all missing
coordinates, the lower bound is attained in every dimension. -/
theorem centered_attains (m : ℕ) (X : Ω → ℝ) (hX : MeasurePreserving X μ uniform) :
    (∫ w, ‖differences (0 : Fin 0 → ℝ) (0 : Fin m → ℝ) (fun _ => X w)‖ ∂μ) =
    Real.sqrt (m:ℝ) / 2 := by
  have normAt (w : Ω) : ‖differences (0 : Fin 0 → ℝ) (0 : Fin m → ℝ) (fun _ => X w)‖ =
      Real.sqrt (m:ℝ) * |0-X w| := by
    rw [← Real.sqrt_sq (norm_nonneg _),formula_sq]
    simp [Real.sqrt_mul (Nat.cast_nonneg m),Real.sqrt_sq_eq_abs]
  simp_rw [normAt]
  rw [integral_const_mul,firstAbs hX 0]
  norm_num [meanAbs]
  ring

end DistanceBounds

theorem OMA.solution : type_of% @OMA.S_mo_23404.main :=
  by
  intro Ω inst μ hμ k m a b U law
  exact DistanceBounds.bounds a b U law
