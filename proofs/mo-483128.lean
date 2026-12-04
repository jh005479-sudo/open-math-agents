import OMAStatements.S_mo_483128

/-!
Use the interval self-map f(x) = x + x(1−x)sin(1/x)/2, extended at zero.
There are pairwise separated intervals accumulating at zero on which the two
endpoints move inwards. The straight-line deformation to a constant interior
point keeps their frontiers free of fixed points. Each index is one, and
admissibility is preserved when finitely many of these intervals are united.
-/

open Set Real OMA.S_mo_483128
open scoped unitInterval
namespace IntervalIndexCounterexample


noncomputable def wave (x : ℝ) := x * Real.sin x⁻¹

theorem wave_continuous : Continuous wave := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε he
    refine ⟨ε, he, ?_⟩
    intro y hy
    simp only [Real.dist_eq, sub_zero] at hy
    simpa [Real.dist_eq, wave, abs_mul] using
      (lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg y)
        (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)) hy :
        |y| * |Real.sin y⁻¹| < ε)
  · exact continuousAt_id.mul (Real.continuous_sin.continuousAt.comp
      (continuousAt_inv₀ hx))

noncomputable def value (x : ℝ) := x + (1-x) * wave x / 2

theorem value_mem (x : I) : value x ∈ Icc (0:ℝ) 1 := by
  have h₁ := x.property.1
  have h₂ := x.property.2
  have hp : 0 ≤ (1-(x:ℝ)) * x := mul_nonneg (sub_nonneg.mpr h₂) h₁
  have hu := mul_le_mul_of_nonneg_left (Real.sin_le_one ((x:ℝ)⁻¹)) hp
  have hl := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin ((x:ℝ)⁻¹)) hp
  dsimp [value,wave]
  constructor
  · nlinarith [sq_nonneg (x:ℝ)]
  · nlinarith [sq_nonneg (1-(x:ℝ))]

noncomputable def oscillation : C(I,I) where
  toFun x := ⟨value x, value_mem x⟩
  continuous_toFun := by
    have h : Continuous value := continuous_id.add (((continuous_const.sub continuous_id).mul wave_continuous).div_const 2)
    exact (h.comp continuous_subtype_val).subtype_mk _

noncomputable def angle (n : ℕ) : ℝ := (n+1:ℕ) * (2 * π)
noncomputable def leftR (n : ℕ) : ℝ := (π/2 + angle n)⁻¹
noncomputable def rightR (n : ℕ) : ℝ := (angle n - π/2)⁻¹

theorem angle_lb (n : ℕ) : 2 * π ≤ angle n := by
  have h : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
  simpa only [angle, Nat.cast_add, Nat.cast_one, one_mul] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*π)

theorem ends (n : ℕ) : 0 < leftR n ∧ leftR n < rightR n ∧ rightR n < 1 := by
  have h := angle_lb n
  have hpi := Real.pi_gt_three
  have low : 1 < angle n - π/2 := by linarith
  have flip : angle n - π/2 < π/2+angle n := by linarith
  dsimp [leftR,rightR]
  exact ⟨inv_pos.mpr (by linarith), (inv_lt_inv₀ (by linarith) (by linarith)).mpr flip,
    (inv_lt_one₀ (by linarith)).mpr low⟩

theorem gap {i j : ℕ} (hij : i < j) : rightR j < leftR i := by
  have hi := angle_lb i
  have hpi := Real.pi_pos
  have hj : (i+1:ℝ)+1 ≤ (j+1:ℕ) := by exact_mod_cast Nat.succ_le_succ hij
  have hs := mul_le_mul_of_nonneg_right hj (by positivity : (0:ℝ) ≤ 2*π)
  have step : angle i + 2*π ≤ angle j := by
    dsimp [angle]; push_cast at *; linarith
  exact (inv_lt_inv₀ (by linarith : 0 < angle j - π/2) (by linarith : 0 < π/2 + angle i)).mpr (by linarith)

noncomputable def left (n : ℕ) : I := ⟨leftR n,(ends n).1.le,((ends n).2.1.trans (ends n).2.2).le⟩
noncomputable def right (n : ℕ) : I := ⟨rightR n,((ends n).1.trans (ends n).2.1).le,(ends n).2.2.le⟩

theorem inward_left (n : ℕ) : left n < oscillation (left n) := by
  change leftR n < value (leftR n)
  have hs : sin (leftR n)⁻¹ = 1 := by
    simp only [leftR,inv_inv,angle]
    exact (Real.sin_add_nat_mul_two_pi (π/2) (n+1)).trans Real.sin_pi_div_two
  have h := ends n
  simp only [value,wave,hs,mul_one]
  nlinarith [mul_pos (by linarith [h.2.1,h.2.2] : 0 < 1-leftR n) h.1]

theorem inward_right (n : ℕ) : oscillation (right n) < right n := by
  change value (rightR n) < rightR n
  have hs : sin (rightR n)⁻¹ = -1 := by
    simp only [rightR,inv_inv,angle]
    exact (Real.sin_nat_mul_two_pi_sub (π/2) (n+1)).trans (congrArg Neg.neg Real.sin_pi_div_two)
  have h := ends n
  simp only [value,wave,hs,mul_neg_one]
  nlinarith [mul_pos (sub_pos.mpr h.2.2) (h.1.trans h.2.1)]



def block (n : ℕ) := Ioo (left n) (right n)

def sample (n : ℕ) := ⋃ i : Fin n, block i.val

theorem ordered (n : ℕ) : left n < right n := (ends n).2.1

theorem block_admissible (n : ℕ) : Admissible oscillation (block n) := by
  refine ⟨isOpen_Ioo,?_⟩
  intro x hx
  rw [block,frontier_Ioo (ordered n)] at hx
  rcases hx with h | h
  · subst x; exact (inward_left n).ne'
  · have he : x=right n := h; subst x; exact (inward_right n).ne

theorem admissible_union {n : ℕ} {f : C(I,I)} {V : Fin n → Set I}
    (h : ∀ i, Admissible f (V i)) : Admissible f (⋃ i, V i) := by
  have hop : IsOpen (⋃ i, V i) := isOpen_iUnion (fun i => (h i).1)
  refine ⟨hop,?_⟩
  intro x hx
  rw [frontier,hop.interior_eq,closure_iUnion_of_finite] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
  apply (h i).2 x
  rw [frontier,(h i).1.interior_eq]
  exact ⟨hi,fun hv => hx.2 (mem_iUnion.mpr ⟨i,hv⟩)⟩

theorem blocks_disjoint {i j : ℕ} (h : i < j) : Disjoint (block i) (block j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hgap : right j < left i := gap h
  exact (lt_asymm (hx.1.trans hy.2) hgap)

theorem singleton_index {idx : C(I,I) → Set I → ℤ} (law : IndexLaws idx)
    (n : ℕ) : idx oscillation (block n) = 1 := by
  obtain ⟨c,hc₁,hc₂⟩ := exists_between (ordered n)
  let H : C(I×I,I) := ⟨fun z => Icc.convexComb (oscillation z.2) c z.1,
    Icc.continuous_convexComb_prod.comp
      ((oscillation.continuous.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst))⟩
  trans idx (.const I c) (block n)
  · apply law.homotopy oscillation (.const I c) (block n) H isOpen_Ioo
    · intro x; simp [H]
    · intro x; simp [H]
    · intro t x hx
      rw [block,frontier_Ioo (ordered n)] at hx
      have h₀ := t.property.1
      have h₁ := t.property.2
      rcases hx with hx | hx
      · subst x
        apply ne_of_gt
        change (left n:ℝ) < (1-(t:ℝ)) * (oscillation (left n):ℝ) + (t:ℝ) * (c:ℝ)
        have hf : (left n:ℝ) < (oscillation (left n):ℝ) := inward_left n
        have hc : (left n:ℝ) < (c:ℝ) := hc₁
        rcases eq_or_lt_of_le h₀ with ht | ht
        · rw [←ht];simpa using hf
        · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hf.le),
            mul_pos ht (sub_pos.mpr hc)]
      · have he : x=right n := hx
        subst x
        apply ne_of_lt
        change (1-(t:ℝ)) * (oscillation (right n):ℝ) + (t:ℝ) * (c:ℝ) < (right n:ℝ)
        have hf : (oscillation (right n):ℝ) < (right n:ℝ) := inward_right n
        have hc : (c:ℝ) < (right n:ℝ) := hc₂
        rcases eq_or_lt_of_le h₀ with ht | ht
        · rw [←ht];simpa using hf
        · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hf.le),
            mul_pos ht (sub_pos.mpr hc)]
  · exact law.normalized _ _ isOpen_Ioo ⟨hc₁,hc₂⟩

theorem interval_unbounded (n : ℕ) :
    Admissible oscillation (sample n) ∧
    (∑ i : Fin n, endpointIndex oscillation (left i) (right i)) = (n:ℤ) ∧
    ∀ idx, IndexLaws idx → idx oscillation (sample n) = (n:ℤ) := by
  have hs : ∀ i : Fin n, Admissible oscillation (block i.val) := fun i => block_admissible i
  have hu := admissible_union hs
  refine ⟨hu,?_,?_⟩
  · simp [endpointIndex, inward_right, fun i => (inward_left i).not_gt]
  · intro idx law
    change idx oscillation (⋃ i : Fin n, block i.val) = _
    rw [law.additive _ _ _ hs _ hu]
    · simp [singleton_index law]
    · intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact blocks_disjoint h
      · exact (blocks_disjoint h).symm


end IntervalIndexCounterexample

open IntervalIndexCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_483128.main := by
  constructor
  · refine ⟨⟨Set.projIcc 0 1 (by norm_num), continuous_projIcc⟩,?_⟩
    intro x
    exact Set.projIcc_val (by norm_num : (0:ℝ) ≤ 1) x
  · refine ⟨oscillation,left,right,fun i => ends i,fun _ _ h => gap h,interval_unbounded,?_⟩
    intro idx law M
    obtain ⟨n,hn⟩ := exists_nat_gt M
    obtain ⟨ad,_,formula⟩ := interval_unbounded n
    refine ⟨sample n,ad,?_⟩
    simpa only [formula idx law, abs_of_nonneg (Nat.cast_nonneg n : (0:ℤ) ≤ n)] using hn
