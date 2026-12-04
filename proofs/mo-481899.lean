import OMAStatements.S_mo_481899

open Set MeasureTheory
open scoped unitInterval InnerProductSpace

namespace RidgeEvaluationProof

open OMA.S_mo_481899

theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity

theorem width_lt_one (i : ℕ) : width i < 1 := by
  unfold width
  exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero i)

theorem cut_pos (i : ℕ) : 0 < cut i := sub_pos.mpr (width_lt_one i)

theorem cut_lt_one (i : ℕ) : cut i < 1 := by
  exact sub_lt_self _ (width_pos i)

theorem cut_strict : StrictMono cut := by
  intro i j hij
  exact sub_lt_sub_left
    (pow_lt_pow_right_of_lt_one₀ (by norm_num : (0:ℝ)<1/2) (by norm_num) (Nat.succ_lt_succ hij)) 1

theorem unit_direction (i : ℕ) : (cut i)^2 + (-height i)^2 = 1 := by
  have hc := pow_le_pow_left₀ (cut_pos i).le (cut_lt_one i).le 2
  have h := Real.sq_sqrt (show 0 ≤ 1-(cut i)^2 by linarith)
  unfold height
  nlinarith

theorem bias_strict : StrictAnti bias := by
  intro i j hij
  have h := cut_strict hij
  unfold bias
  nlinarith [mul_pos (sub_pos.mpr h) (add_pos (cut_pos j) (cut_pos i))]

theorem ridge_corner (i : ℕ) : ridge i corner = cut i * width i := by
  change max (cut i * 1 - height i * 0 + bias i) 0 = _
  have hp := mul_pos (cut_pos i) (width_pos i)
  have h : cut i * width i = cut i - (cut i)^2 := by unfold cut; ring
  simp only [mul_one, mul_zero, sub_zero, bias]
  rw [h] at hp ⊢
  exact max_eq_left hp.le

theorem ridge_bounds (i : ℕ) (z : Square) : 0 ≤ ridge i z ∧ ridge i z ≤ ridge i corner := by
  refine ⟨le_max_right _ _, ?_⟩
  rw [ridge_corner]
  apply max_le
  · have h := mul_le_mul_of_nonneg_left z.1.2.2 (cut_pos i).le
    have hy := mul_nonneg (Real.sqrt_nonneg (1 - (cut i)^2)) z.2.2.1
    change cut i * z.1.val - height i * z.2.val + bias i ≤ _
    change 0 ≤ height i * z.2.val at hy
    unfold bias
    have eq : cut i * width i = cut i - (cut i)^2 := by unfold cut; ring
    linarith
  · exact (mul_pos (cut_pos i) (width_pos i)).le

theorem ridge_zero (i : ℕ) {z : Square} (hx : z.1.val ≤ cut i) : ridge i z = 0 := by
  apply max_eq_right
  have h := mul_le_mul_of_nonneg_left hx (cut_pos i).le
  have hy : 0 ≤ height i * z.2.val := mul_nonneg (Real.sqrt_nonneg _) z.2.2.1
  unfold bias
  nlinarith

noncomputable def probe (i : ℕ) : Square := (⟨cut (i+1), (cut_pos _).le, (cut_lt_one _).le⟩,0)

theorem probe_positive (i : ℕ) : 0 < ridge i (probe i) := by
  have h := mul_pos (cut_pos i) (sub_pos.mpr (cut_strict (Nat.lt_succ_self i)))
  apply lt_of_lt_of_le _ (le_max_left _ _)
  change 0 < cut i * cut (i+1) - height i * 0 + bias i
  unfold bias
  nlinarith only [h]

theorem probe_triangular {i j : ℕ} (hij : i < j) : ridge j (probe i) = 0 :=
  ridge_zero j (cut_strict.monotone hij)

theorem independent_functions (n : ℕ) : LinearIndependent ℝ (fun i : Fin n => ridge i.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hsum := congrArg (fun f : C(Square,ℝ) => f (probe i.val)) hc
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.zero_apply] at hsum
    rw [Finset.sum_eq_single i] at hsum
    · exact (mul_eq_zero.mp hsum).resolve_right (probe_positive i).ne'
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h | h
      · rw [ih j h,zero_mul]
      · rw [probe_triangular h,mul_zero]
    · simp

theorem positive_interval : (volume : Measure I).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x,hx⟩ := hne
  have hcl : (x : ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact x.2
  have hopen := (hO.inter isOpen_Ioo).measure_ne_zero (volume : Measure ℝ)
    (mem_closure_iff.mp hcl O hO hx)
  rw [unitInterval.volume_apply]
  intro hz
  apply hopen
  apply measure_mono_null _ hz
  rintro y ⟨hy,hi⟩
  exact ⟨⟨y,hi.1.le,hi.2.le⟩,hy,rfl⟩

theorem intoL2_injective : Function.Injective intoL2 := by
  let : (volume : Measure I).IsOpenPosMeasure := positive_interval
  exact ContinuousMap.toLp_injective (p := 2) (μ := (volume : Measure Square)) (𝕜 := ℝ)

theorem independent_L2 (n : ℕ) : LinearIndependent ℝ (fun i : Fin n => intoL2 (ridge i.val)) := by
  exact (independent_functions n).map' intoL2.toLinearMap (LinearMap.ker_eq_bot.mpr intoL2_injective)

theorem ridge_norm_bound (i : ℕ) :
    ‖intoL2 (ridge i)‖^2 ≤ width i * (ridge i corner)^2 := by
  let u : I := ⟨cut i, (cut_pos i).le, (cut_lt_one i).le⟩
  let S : Set Square := (Ioi u) ×ˢ (univ : Set I)
  have hS : MeasurableSet S := measurableSet_Ioi.prod MeasurableSet.univ
  have hvol : (volume : Measure Square).real S = width i := by
    change ((volume.prod volume) (Ioi u ×ˢ (univ : Set I))).toReal = _
    rw [Measure.prod_prod, measure_univ, mul_one, unitInterval.volume_Ioi]
    change (ENNReal.ofReal (1-cut i)).toReal = _
    simp [cut,(width_pos i).le]
  have ae : ⇑(intoL2 (ridge i)) =ᵐ[volume] ⇑(ridge i) :=
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) _ _
  calc
    ‖intoL2 (ridge i)‖^2 = ∫ z : Square, ridge i z ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ae] with z hz
      simp [hz, pow_two]
    _ ≤ ∫ z : Square, S.indicator (fun _ => (ridge i corner)^2) z := by
      apply integral_mono (((ridge i).continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((integrable_const _).indicator hS)
      intro z
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz]
        exact pow_le_pow_left₀ (ridge_bounds i z).1 (ridge_bounds i z).2 2
      · rw [indicator_of_notMem hz]
        change (ridge i z)^2 ≤ 0
        rw [ridge_zero i]
        · simp
        · by_contra! h
          exact hz ⟨h,trivial⟩
    _ = _ := by rw [integral_indicator hS, setIntegral_const, hvol, smul_eq_mul]

theorem lower_at_last (i : ℕ) (w : SquareL2)
    (h : ⟪intoL2 (ridge i), w⟫_ℝ = ridge i corner) : (2:ℝ)^(i+1) ≤ ‖w‖^2 := by
  have hp : 0 < ridge i corner := by rw [ridge_corner]; exact mul_pos (cut_pos i) (width_pos i)
  have a := real_inner_le_norm (intoL2 (ridge i)) w
  rw [h] at a
  have b := pow_le_pow_left₀ hp.le a 2
  rw [mul_pow] at b
  have h₁ := b.trans (mul_le_mul_of_nonneg_right (ridge_norm_bound i) (sq_nonneg ‖w‖))
  have h₂ : (ridge i corner)^2 * 1 ≤ (ridge i corner)^2 * (width i * ‖w‖^2) := by
    linarith only [h₁]
  have h₃ := (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp h₂
  apply (mul_le_mul_iff_right₀ (width_pos i)).mp
  simpa [width, ← mul_pow] using h₃

theorem unique_representer (n : ℕ) (x : Square) : ∃! w, reproduces n x w := by
  let V := space n
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range _)
  let b : Module.Basis (Fin n) ℝ V := Module.Basis.span (independent_L2 n)
  let c : V →L[ℝ] ℝ := (b.constr ℝ (fun j : Fin n => ridge j.val x)).toContinuousLinearMap
  let u := (InnerProductSpace.toDual ℝ V).symm c
  have hb (i : Fin n) : (b i : SquareL2) = intoL2 (ridge i.val) :=
    Module.Basis.coe_span_apply _ _
  have hc (i : Fin n) : c (b i) = ridge i.val x := b.constr_basis ℝ _ i
  have hu (v : V) : ⟪u,v⟫_ℝ = c v := InnerProductSpace.toDual_symm_apply
  refine ⟨(u : SquareL2), ⟨u.2, ?_⟩, ?_⟩
  · intro i
    rw [← hb, real_inner_comm]
    exact (hu (b i)).trans (hc i)
  · rintro w ⟨hw,hm⟩
    let v : V := ⟨w, hw⟩
    have hEq : (InnerProductSpace.toDual ℝ V v).toLinearMap = c.toLinearMap := by
      apply b.ext
      intro i
      change ⟪v,b i⟫_ℝ = c (b i)
      rw [real_inner_comm, hc]
      change ⟪(b i : SquareL2),w⟫_ℝ = _
      rw [hb]
      exact hm i
    have eq : InnerProductSpace.toDual ℝ V v = c := by
      ext z
      exact LinearMap.congr_fun hEq z
    exact congrArg Subtype.val ((InnerProductSpace.toDual ℝ V).injective (eq.trans ((InnerProductSpace.toDual ℝ V).apply_symm_apply c).symm))

theorem lower_for_prefix (n : ℕ) {w : SquareL2} (hw : reproduces (n+1) corner w) :
    (2:ℝ)^(n+1) ≤ ‖w‖^2 := lower_at_last n w (hw.2 (Fin.last n))

private theorem square_le_pow (m : ℕ) : ((m:ℝ)+4)^2 ≤ (2:ℝ)^(m+4) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m+1+4 = m+4+1 by omega, pow_succ (2:ℝ) (m+4), Nat.cast_succ]
    nlinarith [sq_nonneg (m:ℝ), show 0 ≤ (m:ℝ) by positivity]

theorem no_linear_bound (C : ℝ) : ∃ n : ℕ, 0 < n ∧
    ∃ w : SquareL2, reproduces n corner w ∧ C * n < ‖w‖^2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt C
  obtain ⟨w,hw,_⟩ := unique_representer (m+4) corner
  refine ⟨m+4,by omega,w,hw,?_⟩
  have h := lower_for_prefix (m+3) hw
  have h' := square_le_pow m
  push_cast
  have hpos : 0 < (m:ℝ)+4 := by positivity
  nlinarith only [h,h',mul_pos (by linarith : 0 < (m:ℝ)+4-C) hpos]

end RidgeEvaluationProof

open RidgeEvaluationProof OMA.S_mo_481899 in
theorem OMA.solution : type_of% @OMA.S_mo_481899.main := by
  exact ⟨unit_direction, fun _ _ h => cut_strict.injective (congrArg Prod.fst h),
    bias_strict.injective, fun i z => (ridge_bounds i z).1, independent_L2,
    unique_representer, fun n _ hw => lower_for_prefix n hw, no_linear_bound⟩
