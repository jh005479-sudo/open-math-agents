import OMAStatements.S_mo_472391
import Mathlib

/-!
# Supporting results for the counterexample to MathOverflow 472391

The manuscript supplies a real-line witness. This file verifies the consequence
for the registered Euclidean-space theorem conditional on that witness, a
quadratic tangency bound, a mesh estimate, and the Cantor-address estimates.
-/

open Set Filter MeasureTheory Metric Real Asymptotics
open scoped Topology NNReal ENNReal

namespace HausdorffDerivative

theorem mesh_cell {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1) (j : ℕ) :
    let u (k : ℕ) := (2 / L + k)⁻¹
    0 < u (j+1) ∧ u (j+1) < u j ∧
    u j-u (j+1) ≤ (3/2 : ℝ) * (u (j+1))^2 := by
  dsimp
  push_cast
  have ha : 2 ≤ 2/L := (le_div_iff₀ hL).mpr (by linarith)
  have hb : 2 ≤ 2/L + (j : ℝ) := by
    have hj : 0 ≤ (j:ℝ) := by positivity
    linarith
  have hc : 0 < 2/L + (j : ℝ) := by linarith
  have hd : 0 < 2/L + ((j : ℝ)+1) := by linarith
  refine ⟨inv_pos.mpr hd, (inv_lt_inv₀ hd hc).mpr (by linarith), ?_⟩
  rw [show 2 / L + ((j:ℝ)+1) = (2/L+j)+1 by ring]
  generalize ha' : 2/L+(j:ℝ) = a at hb hc ⊢
  field_simp
  nlinarith

/-- Quadratic agreement with the identity gives derivative one, regardless of the
behavior of the function's derivative nearby. -/
theorem tangent {f : ℝ → ℝ} {z C : ℝ} (hz : f z = z)
    (herr : ∀ y : ℝ, |f y-y| ≤ C*|y-z|^2) : HasDerivAt f 1 z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : ℝ => f (z+h) - f z - h • (1:ℝ)) =O[𝓝 0] fun h => h^2 := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards with h
    simpa [hz, Real.norm_eq_abs, abs_pow, sub_sub, add_comm, add_left_comm, add_assoc] using herr (z+h)
  have hsmall := isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)
  simpa only [pow_one] using hO.trans_isLittleO hsmall

noncomputable abbrev H {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (k : ℝ) :
    Measure X := Measure.hausdorffMeasure k

private theorem null_image {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {q : ℝ} (hq : 0 ≤ q) {f : X → Y} {c : ℝ≥0} (hf : LipschitzWith c f)
    {A : Set X} (hA : H q A = 0) : H q (f '' A) = 0 := by
  apply nonpos_iff_eq_zero.mp
  exact (hf.hausdorffMeasure_image_le hq A).trans (by simp [H] at hA ⊢; simp [hA])

abbrev Line := OMA.S_mo_472391.Euclidean 1

noncomputable def coord : Line ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

private theorem null_preimage {q : ℝ} (hq : 0 ≤ q) {A : Set ℝ} (hA : H q A = 0) :
    H q (coord ⁻¹' A) = 0 := by
  have him : coord ⁻¹' A = coord.symm '' A := by
    ext x
    exact ⟨fun hx => ⟨coord x, hx, coord.symm_apply_apply x⟩,
      fun ⟨y, hy, he⟩ => by subst x; simpa using hy⟩
  rw [him]
  exact null_image hq coord.symm.lipschitz hA

private theorem positive_preimage {q : ℝ} (hq : 0 ≤ q) {A : Set ℝ} (hA : H q A ≠ 0) :
    H q (coord ⁻¹' A) ≠ 0 := by
  intro h
  apply hA
  simpa only [Set.image_preimage_eq _ coord.surjective] using null_image hq coord.lipschitz h

/-- A classical real-line construction satisfying the two geometric null-set
conditions refutes the exact, registered Euclidean-space statement. -/
theorem refute_of_witness {K E : Set ℝ} {f : ℝ → ℝ}
    (hK : H (1/2) K ≠ 0) (hK1 : H 1 K = 0)
    (hE : H (1/2) E = 0) (hE1 : H 1 E = 0)
    (hc : Continuous f)
    (hslope : ∀ x ∈ K, HasDerivAt f 1 x)
    (hflat : ∀ x ∉ K, x ∉ E → HasDerivAt f 0 x) :
    ¬ type_of% @OMA.S_mo_472391.main := by
  let F : Line → ℝ := f ∘ coord
  let D := fderiv ℝ F
  have hhalf : (0:ℝ) ≤ 1/2 := by norm_num
  have hfpos := positive_preimage hhalf hK
  have hId : ContinuousLinearMap.toSpanSingleton ℝ (1:ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    ext; simp
  have hone (x : Line) (hx : coord x ∈ K) :
      HasFDerivAt F coord.toContinuousLinearMap x := by
    simpa [F, hId] using (hslope (coord x) hx).hasFDerivAt.comp x coord.hasFDerivAt
  have hzero (x : Line) (hx : coord x ∉ K) (he : coord x ∉ E) : HasFDerivAt F (0 : Line →L[ℝ] ℝ) x := by
    simpa [F] using (hflat (coord x) hx he).hasFDerivAt.comp x coord.hasFDerivAt
  have hne : coord.toContinuousLinearMap ≠ 0 := by
    intro h
    have hh := DFunLike.congr_fun h (coord.symm 1)
    simp at hh
  have hD1 : D =ᵐ[H 1] 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (null_preimage (by norm_num) hK1),
      compl_mem_ae_iff.mpr (null_preimage (by norm_num) hE1)] with x hx he
    exact (hzero x hx he).fderiv
  have hDhalf : ¬D =ᵐ[H (1/2)] 0 := by
    intro hd
    apply hfpos
    apply compl_mem_ae_iff.mp
    filter_upwards [hd] with x hx
    exact fun hk => hne ((hone x hk).fderiv.symm.trans hx)
  have hdif : ∀ᵐ x ∂(H (1/2) : Measure Line), DifferentiableAt ℝ F x := by
    filter_upwards [compl_mem_ae_iff.mpr (null_preimage hhalf hE)] with x he
    by_cases hx : coord x ∈ K
    · exact (hone x hx).differentiableAt
    · exact (hzero x hx he).differentiableAt
  intro claim
  have eq := claim 1 (1/2) hhalf (by norm_num) Set.univ F isOpen_univ
    ((hc.comp coord.continuous).continuousOn) (by simpa [H] using hdif)
  change eLpNormEssSup D _ = eLpNormEssSup D _ at eq
  simp only [Measure.restrict_univ, Nat.cast_one] at eq
  apply hDhalf
  exact (eLpNormEssSup_eq_zero_iff (f:=D) (μ:=H (1/2))).mp
    (eq.trans ((eLpNormEssSup_eq_zero_iff (f:=D) (μ:=H 1)).mpr hD1))

end HausdorffDerivative

open Set Filter Real
open scoped Topology

namespace HausdorffDerivative

abbrev Digits := ℕ → Fin 2

def stretch (b : ℕ) (a : Digits) (i : ℕ) : Fin (b+2) :=
  if a i = 0 then 0 else Fin.last (b+1)

noncomputable def code (b : ℕ) (a : Digits) : ℝ := Real.ofDigits (stretch b a)
def dust (b : ℕ) : Set ℝ := Set.range (code b)

theorem code_mem (b : ℕ) (a : Digits) : code b a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

theorem code_head (b : ℕ) (a : Digits) :
    code b a = ((if a 0 = 0 then 0 else (b:ℝ)+1) + code b (fun i => a (i+1))) / (b+2) := by
  rw [code, Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, zero_add, pow_one]
  change (↑(stretch b a 0).val : ℝ) * ((↑(b+2 : ℕ) : ℝ))⁻¹ +
    ((↑(b+2 : ℕ) : ℝ))⁻¹ * code b (fun i => a (i+1)) = _
  by_cases hz : a 0 = 0 <;> simp [stretch, hz, Nat.cast_add] <;> ring

theorem code2 (a : Digits) : code 0 a = Real.ofDigits a := by
  unfold code
  congr 1
  ext i
  by_cases hi : a i = 0
  · simp [stretch, hi]
  · have ho : a i = 1 := by omega
    simp [stretch, ho]

theorem code_continuous (b : ℕ) : Continuous (code b) := by
  apply Real.continuous_ofDigits.comp
  apply continuous_pi
  intro i
  have h : Continuous (fun a : Fin 2 => if a=0 then (0 : Fin (b+2)) else Fin.last (b+1)) :=
    continuous_of_discreteTopology
  exact h.comp (continuous_apply i)

theorem compact_dust (b : ℕ) : IsCompact (dust b) := isCompact_range (code_continuous b)

theorem code_close (b : ℕ) (a z : Digits) (n : ℕ) (h : ∀ i < n, a i = z i) :
    |code b a-code b z| ≤ (((b:ℝ)+2)^n)⁻¹ := by
  have hh := @Real.abs_ofDigits_sub_ofDigits_le (b+2) (stretch b a) (stretch b z) n
    (fun i hi => by simp [stretch, h i hi])
  simpa [code, Nat.cast_add] using hh

theorem code_shift (b : ℕ) (a : Digits) (n : ℕ) :
    code b a = (∑ i ∈ Finset.range n, Real.ofDigitsTerm (stretch b a) i) +
      (((b:ℝ)+2)^n)⁻¹ * code b (fun i => a (i+n)) := by
  change Real.ofDigits (stretch b a) = _ + _ * Real.ofDigits (fun i => stretch b a (i+n))
  simpa only [Nat.cast_add, Nat.cast_ofNat] using Real.ofDigits_eq_sum_add_ofDigits (stretch b a) n

private theorem first_lower {a z : Digits} (ha : a 0 = 0) (hz : z 0 ≠ 0) :
    1/2 ≤ code 2 z - code 2 a := by
  rw [code_head 2 z, code_head 2 a, if_neg hz, if_pos ha]
  have h1 := (code_mem 2 (fun i => a (i+1))).2
  have h2 := (code_mem 2 (fun i => z (i+1))).1
  norm_num at *
  linarith

theorem code_four_separate (a z : Digits) (n : ℕ) (h : ∀ i < n, a i = z i) (hn : a n ≠ z n) :
    ((4:ℝ)^n)⁻¹ ≤ 2*|code 2 a-code 2 z| := by
  have hp : ∑ i ∈ Finset.range n, Real.ofDigitsTerm (stretch 2 a) i =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm (stretch 2 z) i :=
    Finset.sum_congr rfl fun i hi => by simp [Real.ofDigitsTerm, stretch,h i (Finset.mem_range.mp hi)]
  rw [code_shift 2 a n, code_shift 2 z n, hp, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  norm_num
  have hd : (1/2 : ℝ) ≤ |code 2 (fun i => a (i+n))-code 2 (fun i => z (i+n))| := by
    by_cases ha : a n = 0
    · have hz : z n ≠ 0 := by grind
      have hl := first_lower (a := fun i => a (i+n)) (z := fun i => z (i+n)) (by simpa) (by simpa)
      exact hl.trans (le_trans (le_abs_self _) (abs_sub_comm ..).le)
    · have hz : z n = 0 := by omega
      have hl := first_lower (a := fun i => z (i+n)) (z := fun i => a (i+n)) (by simpa) (by simpa)
      exact hl.trans (le_abs_self _)
  have hx := mul_le_mul_of_nonneg_left hd (show 0 ≤ ((4:ℝ)^n)⁻¹ by positivity)
  nlinarith

theorem code_comparisons (a z : Digits) :
    |code 0 a-code 0 z|^2 ≤ 2*|code 2 a-code 2 z| ∧
    |code 14 a-code 14 z| ≤ 4*|code 2 a-code 2 z|^2 := by
  classical
  by_cases hh : a = z
  · subst z; simp
  have hex : ∃ i, a i ≠ z i := by
    by_contra! h; exact hh (funext h)
  let n := Nat.find hex
  have hn : a n ≠ z n := Nat.find_spec hex
  have hp (i : ℕ) (hi : i<n) : a i = z i := of_not_not (Nat.find_min hex hi)
  have hsmall := code_close 0 a z n hp
  have hlarge := code_close 14 a z n hp
  norm_num at hsmall hlarge
  have hc := code_four_separate a z n hp hn
  have h2 : (((2:ℝ)^n)⁻¹)^2 = ((4:ℝ)^n)⁻¹ := by rw [← inv_pow, ← pow_mul, Nat.mul_comm, pow_mul]; norm_num; simp [one_div]
  have h4 : (((4:ℝ)^n)⁻¹)^2 = ((16:ℝ)^n)⁻¹ := by rw [← inv_pow, ← pow_mul, Nat.mul_comm, pow_mul]; norm_num; simp [one_div]
  constructor
  · exact (pow_le_pow_left₀ (abs_nonneg _) hsmall 2).trans (h2.le.trans hc)
  · have hsq := pow_le_pow_left₀ (by positivity) hc 2
    rw [h4] at hsq
    nlinarith

end HausdorffDerivative
