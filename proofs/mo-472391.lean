import OMAStatements.S_mo_472391
import Mathlib

/-!
Nate River's MathOverflow question 472391 asks whether changing Hausdorff
dimension preserves the essential supremum of a gradient. For the real
dimension in the registered statement, an elementary two-scale Cantor
construction gives a counterexample in dimension one at parameter one half.
A base-four Cantor set carries derivative one; a countable mesh of scaled
base-sixteen Cantor staircases makes the derivative zero almost everywhere
for length. The fractional Hausdorff exceptional set is null as well.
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

open Set Real Filter
open scoped Topology
namespace HausdorffDerivative

private theorem address_order (b n : ℕ) (a z : Digits)
    (hp : ∀ i < n, a i = z i) (ha : a n = 0) (hz : z n ≠ 0) :
    code b a ≤ code b z ∧ (0 < b → code b a < code b z) := by
  have hprefix : ∑ i ∈ Finset.range n, Real.ofDigitsTerm (stretch b a) i =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm (stretch b z) i :=
    Finset.sum_congr rfl fun i hi => by simp [Real.ofDigitsTerm,stretch,hp i (Finset.mem_range.mp hi)]
  rw [code_shift b a n, code_shift b z n, hprefix]
  have hb : 0 < (b:ℝ)+2 := by positivity
  have hh : 0 < (((b:ℝ)+2)^n)⁻¹ := by positivity
  rw [code_head b (fun i => a (i+n)), code_head b (fun i => z (i+n))]
  simp only [zero_add,ha,hz,if_true,if_false]
  have h1 := (code_mem b (fun i => a (i+1+n))).2
  have h0 := (code_mem b (fun i => z (i+1+n))).1
  constructor
  · gcongr
    linarith [Nat.cast_nonneg (α:=ℝ) b]
  · intro hb'
    have hb' : (0:ℝ)<b := by exact_mod_cast hb'
    gcongr
    linarith

private theorem binary_mono (a z : Digits) (ha : code 14 a ≤ code 14 z) :
    code 0 a ≤ code 0 z := by
  classical
  by_cases h : a=z
  · subst z; rfl
  have hx : ∃ i, a i ≠ z i := by by_contra! hh; exact h (funext hh)
  let n := Nat.find hx
  have hn := Nat.find_spec hx
  have hp (i : ℕ) (hi : i<n) : a i=z i := of_not_not (Nat.find_min hx hi)
  by_cases h0 : a n=0
  · exact (address_order 0 n a z hp h0 (by grind)).1
  · have hz : z n=0 := by change a n ≠ z n at hn; omega
    exact False.elim ((not_lt_of_ge ha) ((address_order 14 n z a (fun i hi => (hp i hi).symm) hz h0).2 (by decide)))

private def below (x : ℝ) : Set ℝ := insert 0 {v | ∃ a : Digits, code 14 a ≤ x ∧ code 0 a=v}

private theorem below_bounded (x : ℝ) : ∀ y ∈ below x, y ≤ 1 := by
  rintro y (rfl | ⟨a,_,rfl⟩)
  · norm_num
  · exact (code_mem 0 a).2

noncomputable def staircase (x : ℝ) : ℝ := sSup (below x)

theorem staircase_mem (x : ℝ) : staircase x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_csSup ⟨1,below_bounded x⟩ (Set.mem_insert _ _),
   csSup_le (Set.insert_nonempty ..) (below_bounded x)⟩

theorem staircase_mono : Monotone staircase := by
  intro x y h
  apply csSup_le (Set.insert_nonempty ..)
  intro v hv
  apply le_csSup ⟨1,below_bounded y⟩
  rcases hv with rfl | ⟨a,ha,rfl⟩
  · exact Set.mem_insert ..
  · exact Or.inr ⟨a,ha.trans h,rfl⟩

theorem staircase_code (a : Digits) : staircase (code 14 a) = code 0 a := by
  apply le_antisymm (csSup_le (Set.insert_nonempty ..) ?_) (le_csSup ⟨1,below_bounded _⟩ (Or.inr ⟨a,le_rfl,rfl⟩))
  rintro v (rfl | ⟨z,h,rfl⟩)
  · exact (code_mem 0 a).1
  · exact binary_mono z a h

theorem staircase_surj : Set.SurjOn staircase (dust 14) (Set.Icc 0 1) := by
  intro y hy
  obtain ⟨a, _, ha⟩ := Real.ofDigits_SurjOn (by decide : 1<2) hy
  exact ⟨code 14 a, ⟨a,rfl⟩, (staircase_code a).trans ((code2 a).trans ha)⟩

theorem staircase_continuous : Continuous staircase := by
  let g (x : ℝ) : Set.Icc (0:ℝ) 1 := ⟨staircase x,staircase_mem x⟩
  have hm : Monotone g := fun _ _ h => staircase_mono h
  have hsur : Function.Surjective g := by
    intro ⟨t,ht⟩
    obtain ⟨x,_,hx⟩ := staircase_surj ht
    exact ⟨x, Subtype.ext hx⟩
  exact continuous_subtype_val.comp (hm.continuous_of_surjective hsur)

theorem staircase_locally_constant {x : ℝ} (hx : x ∉ dust 14) :
    ∀ᶠ y in 𝓝 x, staircase y = staircase x := by
  have ho := (compact_dust 14).isClosed.isOpen_compl
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp ho x hx
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  apply congrArg sSup
  ext v
  have hle (a : Digits) : code 14 a ≤ x ↔ code 14 a ≤ y := by
    have hn : code 14 a ∉ Metric.ball x ε := fun h => hB h ⟨a,rfl⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy hn
    constructor <;> intro h <;> by_contra! he <;> rw [abs_lt] at hy <;> rw [not_lt] at hn <;>
      rcases le_total (code 14 a) x with hax | hax <;> simp [abs_of_nonpos,abs_of_nonneg,sub_nonneg,hax] at hn <;> linarith
  simp only [below, Set.mem_insert_iff, Set.mem_ofPred_eq, hle]

end HausdorffDerivative

open Set Real MeasureTheory
open scoped Topology NNReal ENNReal
namespace HausdorffDerivative

private theorem code_four_inj : Function.Injective (code 2) := by
  classical
  intro a z h
  by_contra hne
  have hx : ∃ k, a k ≠ z k := by by_contra! hh; exact hne (funext hh)
  let n := Nat.find hx
  have hlo := code_four_separate a z n (fun i hi => of_not_not (Nat.find_min hx hi)) (Nat.find_spec hx)
  rw [h, sub_self, abs_zero, mul_zero] at hlo
  exact (not_le_of_gt (show 0 < ((4:ℝ)^n)⁻¹ by positivity)) hlo

/-- On outer Cantor addresses, reinterpret the same digits in another base. -/
noncomputable def recode (b : ℕ) (x : ℝ) : ℝ := code b (Function.invFun (code 2) x)

theorem recode_on (b : ℕ) (a : Digits) : recode b (code 2 a) = code b a := by
  rw [recode, Function.leftInverse_invFun code_four_inj a]

theorem recode_image (b : ℕ) : recode b '' dust 2 = dust b := by
  ext x
  constructor
  · rintro ⟨_, ⟨a,rfl⟩, rfl⟩; exact ⟨a,(recode_on b a).symm⟩
  · rintro ⟨a,rfl⟩; exact ⟨code 2 a, ⟨a,rfl⟩, recode_on b a⟩

theorem four_null : (Measure.hausdorffMeasure 1 : Measure ℝ) (dust 2) = 0 := by
  rw [hausdorffMeasure_real]
  let K := dust 2
  have hK : K ⊆ (fun x : ℝ => 4*x) ⁻¹' K ∪
      (fun x : ℝ => 4*x) ⁻¹' ((fun x : ℝ => x+(-3)) ⁻¹' K) := by
    rintro _ ⟨a,rfl⟩
    by_cases ha : a 0 = 0
    · left
      refine ⟨fun i => a (i+1), ?_⟩
      rw [code_head 2 a, if_pos ha]
      norm_num; ring
    · right
      refine ⟨fun i => a (i+1), ?_⟩
      rw [code_head 2 a, if_neg ha]
      norm_num; ring
  have hl := (measure_mono (μ := volume) hK).trans (measure_union_le _ _)
  rw [Real.volume_preimage_mul_left (by norm_num) _, Real.volume_preimage_mul_left (by norm_num) _,
    measure_preimage_add_right] at hl
  have hfin : volume K ≠ ⊤ := (compact_dust 2).measure_lt_top.ne
  have hfinite : ENNReal.ofReal |(4:ℝ)⁻¹| * volume K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinite,hfinite⟩) hl
  rw [ENNReal.toReal_add hfinite hfinite, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at ht
  apply (ENNReal.toReal_eq_zero_iff ..).mp (by norm_num at ht; linarith [ENNReal.toReal_nonneg (a:=volume K)]) |>.resolve_right hfin

private theorem holder_of_dist {A : Set ℝ} {f : ℝ → ℝ} {C r : ℝ≥0}
    (h : ∀ x ∈ A, ∀ y ∈ A, |f x-f y| ≤ C * |x-y|^(r:ℝ)) : HolderOnWith C r f A := by
  intro x hx y hy
  rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

theorem upper_holder : HolderOnWith 4 2 (recode 14) (dust 2) := by
  apply holder_of_dist
  rintro _ ⟨a,rfl⟩ _ ⟨z,rfl⟩
  simpa [recode_on] using (code_comparisons a z).2

theorem lower_holder : HolderOnWith 2 (1/2) (recode 0) (dust 2) := by
  apply holder_of_dist
  rintro _ ⟨a,rfl⟩ _ ⟨z,rfl⟩
  simp only [recode_on]
  have hd := (code_comparisons a z).1
  have hr := Real.sq_sqrt (abs_nonneg (code 2 a-code 2 z))
  norm_num [← Real.sqrt_eq_rpow]
  nlinarith [Real.sqrt_nonneg |code 2 a-code 2 z|, abs_nonneg (code 0 a-code 0 z)]

theorem sixteen_half_null : (Measure.hausdorffMeasure (1/2) : Measure ℝ) (dust 14) = 0 := by
  have h := upper_holder.hausdorffMeasure_image_le (by norm_num) (d:=1/2) (by norm_num)
  rw [recode_image] at h
  have hz : volume (dust 2) = 0 := by simpa only [hausdorffMeasure_real] using four_null
  norm_num [hz] at h
  exact h

theorem four_half_positive : (Measure.hausdorffMeasure (1/2) : Measure ℝ) (dust 2) ≠ 0 := by
  intro hz
  have h := lower_holder.hausdorffMeasure_image_le (by norm_num) (d:=1) (by norm_num)
  rw [recode_image] at h
  have he : dust 0 = Set.Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩; exact code_mem _ _
    · intro h
      obtain ⟨a,_,ha⟩ := Real.ofDigits_SurjOn (by decide : 1<2) h
      exact ⟨a,(code2 a).trans ha⟩
  norm_num [he, hausdorffMeasure_real, Real.volume_Icc, hz] at h

end HausdorffDerivative

open Set Real Filter Metric
open scoped Topology
namespace HausdorffDerivative

structure Gap (K : Set ℝ) where
  left : ℝ
  right : ℝ
  left_mem : left ∈ K
  right_mem : right ∈ K
  lt : left < right
  empty : ∀ z ∈ Set.Ioo left right, z ∉ K

namespace Gap
variable {K : Set ℝ}

theorem separation (g h : Gap K) : g=h ∨ g.right ≤ h.left ∨ h.right ≤ g.left := by
  by_cases h1 : g.right ≤ h.left
  · exact Or.inr (Or.inl h1)
  by_cases h2 : h.right ≤ g.left
  · exact Or.inr (Or.inr h2)
  left
  have hl : g.left = h.left := by
    by_contra he
    rcases lt_or_gt_of_ne he with hh | hh
    · exact g.empty h.left ⟨hh,lt_of_not_ge h1⟩ h.left_mem
    · exact h.empty g.left ⟨hh,lt_of_not_ge h2⟩ g.left_mem
  have hr : g.right = h.right := by
    by_contra he
    rcases lt_or_gt_of_ne he with hh | hh
    · exact h.empty g.right ⟨hl ▸ g.lt, hh⟩ g.right_mem
    · exact g.empty h.right ⟨hl.symm ▸ h.lt, hh⟩ h.right_mem
  cases g; cases h; congr

noncomputable instance : Countable (Gap K) := by
  let tag (g : Gap K) : ℚ := (exists_rat_btwn g.lt).choose
  have ht (g : Gap K) : g.left < (tag g : ℝ) ∧ (tag g : ℝ)<g.right := (exists_rat_btwn g.lt).choose_spec
  apply Function.Injective.countable (f:=tag)
  intro g h eq
  have hq := congrArg (fun r:ℚ => (r:ℝ)) eq
  rcases separation g h with he | he | he
  · exact he
  · linarith [ht g, ht h]
  · linarith [ht g, ht h]

theorem exists_at (K : Set ℝ) (hc : IsCompact K) (h0 : 0∈K) (h1 : 1∈K)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hn : x∉K) :
    ∃ g : Gap K, x ∈ Set.Ioo g.left g.right := by
  obtain ⟨a,ha⟩ := (hc.inter_right isClosed_Iic).exists_isGreatest
    (show (K ∩ Set.Iic x).Nonempty from ⟨0,h0,hx.1.le⟩)
  obtain ⟨b,hb⟩ := (hc.inter_right isClosed_Ici).exists_isLeast
    (show (K ∩ Set.Ici x).Nonempty from ⟨1,h1,hx.2.le⟩)
  have hl : a<x := lt_of_le_of_ne ha.1.2 (fun he => hn (he ▸ ha.1.1))
  have hr : x<b := lt_of_le_of_ne hb.1.2 (fun he => hn (he.symm ▸ hb.1.1))
  refine ⟨⟨a,b,ha.1.1,hb.1.1,hl.trans hr,?_⟩,hl,hr⟩
  intro y hy hyK
  rcases le_total y x with h | h
  · exact hy.1.not_ge (ha.2 ⟨hyK,h⟩)
  · exact hy.2.not_ge (hb.2 ⟨hyK,h⟩)

end Gap

noncomputable def width (L : ℝ) (j : ℕ) : ℝ := (2/L+j)⁻¹

private theorem width_cover {L y : ℝ} (hL : 0<L) (hy : 0<y) (hyL : y≤L/2) :
    ∃ j : ℕ, width L (j+1) ≤ y ∧ y ≤ width L j := by
  have hA : 2/L ≤ y⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hy]; field_simp; linarith
  let j := ⌊y⁻¹-2/L⌋₊
  have h1 : (j:ℝ) ≤ y⁻¹-2/L := Nat.floor_le (by linarith)
  have h2 : y⁻¹-2/L < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨j, ?_, ?_⟩
  · unfold width
    rw [inv_le_comm₀ (by positivity) hy]
    push_cast; linarith
  · unfold width
    rw [le_inv_comm₀ hy (by positivity)]
    linarith

abbrev Cell (K : Set ℝ) := Gap K × Bool × ℕ

noncomputable def leftEnd {K : Set ℝ} (i : Cell K) : ℝ :=
  if i.2.1 then i.1.right-width (i.1.right-i.1.left) i.2.2
  else i.1.left+width (i.1.right-i.1.left) (i.2.2+1)

noncomputable def rightEnd {K : Set ℝ} (i : Cell K) : ℝ :=
  if i.2.1 then i.1.right-width (i.1.right-i.1.left) (i.2.2+1)
  else i.1.left+width (i.1.right-i.1.left) i.2.2

theorem cell_cover {K : Set ℝ} (hc : IsCompact K) (h0 : 0∈K) (h1 : 1∈K)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hn : x∉K) :
    ∃ i : Cell K, x∈Set.Icc (leftEnd i) (rightEnd i) := by
  obtain ⟨g,hg⟩ := Gap.exists_at K hc h0 h1 hx hn
  have hL := sub_pos.mpr g.lt
  by_cases hm : x-g.left ≤ (g.right-g.left)/2
  · obtain ⟨j,hj,hj'⟩ := width_cover hL (sub_pos.mpr hg.1) hm
    refine ⟨(g,false,j),?_⟩
    simp only [leftEnd,rightEnd,Bool.false_eq_true,if_false,Set.mem_Icc]
    constructor <;> linarith
  · obtain ⟨j,hj,hj'⟩ := width_cover hL (sub_pos.mpr hg.2) (show g.right-x ≤ (g.right-g.left)/2 by linarith)
    refine ⟨(g,true,j),?_⟩
    simp only [leftEnd,rightEnd,if_true,Set.mem_Icc]
    constructor <;> linarith

end HausdorffDerivative

open Set Metric Filter
open scoped Topology
namespace HausdorffDerivative

theorem staircase_zero : staircase 0 = 0 := by
  obtain ⟨x, ⟨a,rfl⟩, hz⟩ := staircase_surj (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
  exact le_antisymm ((staircase_mono (code_mem 14 a).1).trans hz.le) (staircase_mem 0).1

theorem staircase_one : staircase 1 = 1 := by
  obtain ⟨x, ⟨a,rfl⟩, hz⟩ := staircase_surj (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
  exact le_antisymm (staircase_mem 1).2 (hz.ge.trans (staircase_mono (code_mem 14 a).2))

structure Grid (ι : Type*) where
  lo : ι → ℝ
  hi : ι → ℝ
  lt : ∀ i, lo i < hi i
  sep : ∀ i j, i=j ∨ hi i ≤ lo j ∨ hi j ≤ lo i

namespace Grid
variable {ι : Type*} (g : Grid ι)

noncomputable def interp (i : ι) (x : ℝ) : ℝ :=
  g.lo i + (g.hi i-g.lo i)*staircase ((x-g.lo i)/(g.hi i-g.lo i))

theorem interp_left (i : ι) : g.interp i (g.lo i)=g.lo i := by simp [interp,staircase_zero]
theorem interp_right (i : ι) : g.interp i (g.hi i)=g.hi i := by
  simp [interp,sub_ne_zero.mpr (g.lt i).ne', staircase_one]

theorem interp_mono (i : ι) : Monotone (g.interp i) := by
  intro x y h
  unfold interp
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (staircase_mono (div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_nonneg.mpr (g.lt i).le)))
    (sub_nonneg.mpr (g.lt i).le))

theorem interp_mem (i : ι) {x : ℝ} (hx : x∈Set.Icc (g.lo i) (g.hi i)) :
    g.interp i x∈Set.Icc (g.lo i) (g.hi i) := by
  exact ⟨(g.interp_left i).ge.trans (g.interp_mono i hx.1),
         (g.interp_mono i hx.2).trans (g.interp_right i).le⟩

theorem interp_onto (i : ι) {y : ℝ} (hy : y∈Set.Icc (g.lo i) (g.hi i)) :
    ∃ x ∈ Set.Icc (g.lo i) (g.hi i), g.interp i x = y := by
  let L := g.hi i-g.lo i
  have hL : 0<L := sub_pos.mpr (g.lt i)
  have ht : (y-g.lo i)/L ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hy.1) hL.le,
     (div_le_one hL).mpr (sub_le_sub_right hy.2 _)⟩
  obtain ⟨z, ⟨a,rfl⟩,hz⟩ := staircase_surj ht
  obtain ⟨ha,hb⟩ := code_mem 14 a
  refine ⟨g.lo i+L*code 14 a, ⟨by nlinarith,by dsimp [L] at *; nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hb)]⟩, ?_⟩
  unfold interp
  change g.lo i+L*staircase ((g.lo i+L*code 14 a-g.lo i)/L)=y
  rw [show (g.lo i+L*code 14 a-g.lo i)/L=code 14 a by field_simp; ring, hz]
  field_simp; ring

noncomputable def fill (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ i, x∈Set.Icc (g.lo i) (g.hi i) then g.interp h.choose x else x

theorem compatible (i j : ι) {x : ℝ} (hi : x∈Set.Icc (g.lo i) (g.hi i))
    (hj : x∈Set.Icc (g.lo j) (g.hi j)) : g.interp i x = g.interp j x := by
  rcases g.sep i j with h | h | h
  · subst j; rfl
  · have hx : x = g.hi i := le_antisymm hi.2 (h.trans hj.1)
    have hy : x = g.lo j := le_antisymm (hi.2.trans h) hj.1
    exact (hx ▸ g.interp_right i).trans (hy ▸ (g.interp_left j).symm)
  · have hx : x = g.lo i := le_antisymm (hj.2.trans h) hi.1
    have hy : x = g.hi j := le_antisymm hj.2 (h.trans hi.1)
    exact (hx ▸ g.interp_left i).trans (hy ▸ (g.interp_right j).symm)

theorem fill_on (i : ι) {x : ℝ} (hx : x∈Set.Icc (g.lo i) (g.hi i)) :
    g.fill x = g.interp i x := by
  classical
  have he : ∃ j, x∈Set.Icc (g.lo j) (g.hi j) := ⟨i,hx⟩
  rw [fill, dif_pos he]; exact g.compatible _ _ he.choose_spec hx

theorem fill_off {x : ℝ} (hx : ¬∃ i, x∈Set.Icc (g.lo i) (g.hi i)) :
    g.fill x = x := by classical exact dif_neg hx

theorem fill_mono : Monotone g.fill := by
  classical
  intro x y hxy
  by_cases hx : ∃ i, x∈Set.Icc (g.lo i) (g.hi i)
  · obtain ⟨i,hi⟩ := hx
    rw [g.fill_on i hi]
    have hI := g.interp_mem i hi
    by_cases hy : ∃ j, y∈Set.Icc (g.lo j) (g.hi j)
    · obtain ⟨j,hj⟩ := hy
      rw [g.fill_on j hj]
      have hJ := g.interp_mem j hj
      rcases g.sep i j with h | h | h
      · subst j; exact g.interp_mono i hxy
      · exact hI.2.trans (h.trans hJ.1)
      · have he : x=y := le_antisymm hxy (hj.2.trans (h.trans hi.1))
        subst y; exact (g.compatible i j hi hj).le
    · rw [g.fill_off hy]; exact hI.2.trans (le_of_not_ge (fun hn => hy ⟨i,hi.1.trans hxy,hn⟩))
  · rw [g.fill_off hx]
    by_cases hy : ∃ j, y∈Set.Icc (g.lo j) (g.hi j)
    · obtain ⟨j,hj⟩ := hy
      rw [g.fill_on j hj]
      exact (le_of_not_ge (fun hn => hx ⟨j,hn, hxy.trans hj.2⟩)).trans (g.interp_mem j hj).1
    · rw [g.fill_off hy]; exact hxy

theorem fill_surjective : Function.Surjective g.fill := by
  classical
  intro y
  by_cases h : ∃ i, y∈Set.Icc (g.lo i) (g.hi i)
  · obtain ⟨i,hi⟩ := h
    obtain ⟨x,hx,he⟩ := g.interp_onto i hi
    exact ⟨x,(g.fill_on i hx).trans he⟩
  · exact ⟨y,g.fill_off h⟩

theorem fill_continuous : Continuous g.fill := g.fill_mono.continuous_of_surjective g.fill_surjective
end Grid
end HausdorffDerivative

open Set Filter
namespace HausdorffDerivative

private theorem width_pos {L : ℝ} (hL : 0<L) (j : ℕ) : 0 < width L j := by
  unfold width; positivity

private theorem width_anti {L : ℝ} (hL : 0<L) : Antitone (width L) := by
  intro i j hij
  unfold width
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  gcongr

private theorem width_half {L : ℝ} (hL : 0<L) (i : ℕ) : width L i ≤ L/2 := by
  have h := width_anti hL (Nat.zero_le i)
  rwa [show width L 0=L/2 by simp [width]] at h

private theorem width_strict {L : ℝ} (hL : 0<L) (j : ℕ) : width L (j+1) < width L j := by
  unfold width
  apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
  push_cast
  linarith

private theorem cell_enclosure {K : Set ℝ} (i : Cell K) :
    i.1.left < leftEnd i ∧ leftEnd i < rightEnd i ∧ rightEnd i < i.1.right := by
  rcases i with ⟨g,b,j⟩
  have hL := sub_pos.mpr g.lt
  have h0 := width_pos hL (j+1)
  have h1 := width_strict hL j
  have h2 := width_half hL j
  cases b <;> simp only [leftEnd,rightEnd,if_true,if_false,Bool.false_eq_true] <;>
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem same_side {L : ℝ} (hL : 0<L) (i j : ℕ) :
    i=j ∨ width L j ≤ width L (i+1) ∨ width L i ≤ width L (j+1) := by
  rcases lt_trichotomy i j with h|h|h
  · exact Or.inr (Or.inl (width_anti hL h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (width_anti hL h))

private theorem cell_separation {K : Set ℝ} (i j : Cell K) :
    i=j ∨ rightEnd i ≤ leftEnd j ∨ rightEnd j ≤ leftEnd i := by
  have hI := cell_enclosure i
  have hJ := cell_enclosure j
  rcases i with ⟨g,b,m⟩
  rcases j with ⟨h,c,n⟩
  rcases g.separation h with hgh|hgh|hgh
  · subst h
    have hL := sub_pos.mpr g.lt
    have hm := width_half hL m
    have hn := width_half hL n
    cases b <;> cases c <;> simp only [leftEnd,rightEnd,if_true,if_false,Bool.false_eq_true]
    · rcases same_side hL m n with e|e|e
      · subst n; exact Or.inl rfl
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
    · rcases same_side hL m n with e|e|e
      · subst n; exact Or.inl rfl
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · exact Or.inr (Or.inl (hI.2.2.le.trans (hgh.trans hJ.1.le)))
  · exact Or.inr (Or.inr (hJ.2.2.le.trans (hgh.trans hI.1.le)))

noncomputable def dustGrid (K : Set ℝ) : Grid (Cell K) where
  lo := leftEnd
  hi := rightEnd
  lt i := (cell_enclosure i).2.1
  sep := cell_separation

theorem cell_disjoint {K : Set ℝ} {x : ℝ} (i : Cell K)
    (hx : x∈Set.Icc (leftEnd i) (rightEnd i)) : x∉K := by
  exact i.1.empty x ⟨(cell_enclosure i).1.trans_le hx.1,hx.2.trans_lt (cell_enclosure i).2.2⟩

theorem cell_error {K : Set ℝ} (hK : K ⊆ Set.Icc 0 1) (i : Cell K)
    {x z : ℝ} (hx : x∈Set.Icc (leftEnd i) (rightEnd i)) (hz : z∈K) :
    rightEnd i - leftEnd i ≤ (3/2 : ℝ) * |x-z|^2 := by
  rcases i with ⟨g,b,j⟩
  let L := g.right-g.left
  have hL : 0<L := sub_pos.mpr g.lt
  have hL' : L≤1 := by dsimp [L]; linarith [(hK g.left_mem).1,(hK g.right_mem).2]
  have hm := mesh_cell hL hL' j
  change 0 < width L (j+1) ∧ width L (j+1) < width L j ∧ _ at hm
  have hd := width_half hL j
  have hz' : z ≤ g.left ∨ g.right ≤ z := by
    by_contra! h
    exact g.empty z h hz
  have hh : width L (j+1) ≤ |x-z| := by
    rcases hx with ⟨hlo,hhi⟩
    dsimp [L] at *
    cases b <;> simp only [leftEnd,rightEnd,Bool.false_eq_true,if_false,if_true] at hlo hhi <;>
      rcases hz' with h|h <;> rcases le_total x z with he|he <;>
      first | (rw [abs_of_nonpos (sub_nonpos.mpr he)]; linarith [hm.2.1]) | (rw [abs_of_nonneg (sub_nonneg.mpr he)]; linarith [hm.2.1])
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.1.le hh 2) (show 0≤(3/2:ℝ) by norm_num))
  have hw : rightEnd (g,b,j)-leftEnd (g,b,j) = width L j-width L (j+1) := by
    cases b <;> simp [leftEnd,rightEnd,L]
  rw [hw]
  exact hm.2.2.trans h

end HausdorffDerivative

open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
namespace HausdorffDerivative

theorem dust_subset (b : ℕ) : dust b ⊆ Set.Icc 0 1 := by
  rintro _ ⟨a,rfl⟩
  exact code_mem b a

theorem dust_endpoints (b : ℕ) : (0:ℝ)∈dust b ∧ (1:ℝ)∈dust b := by
  constructor
  · refine ⟨fun _ => 0,?_⟩
    simp [code,stretch,Real.ofDigits,Real.ofDigitsTerm]
  · refine ⟨fun _ => 1,?_⟩
    have h : stretch b (fun _ => 1) = fun _ => Fin.last (b+1) := by
      funext i; simp [stretch]
    rw [code,h]
    exact Real.ofDigits_const_last_eq_one (b+1)

namespace Grid
variable {ι : Type*} (g : Grid ι)

private noncomputable def chart (i : ι) (t : ℝ) : ℝ :=
  g.lo i + (g.hi i-g.lo i)*t

noncomputable def bad : Set ℝ := ⋃ i, g.chart i '' dust 14

theorem bad_half_null [Countable ι] : H (1/2) g.bad = 0 := by
  apply measure_iUnion_null_iff.mpr
  intro i
  let C : ℝ≥0 := ⟨g.hi i-g.lo i,(sub_pos.mpr (g.lt i)).le⟩
  have hL : LipschitzWith C (g.chart i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq,chart]
    change _ ≤ (g.hi i-g.lo i)*|x-y|
    rw [show g.lo i+(g.hi i-g.lo i)*x-(g.lo i+(g.hi i-g.lo i)*y)=(g.hi i-g.lo i)*(x-y) by ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr (g.lt i).le)]
  apply nonpos_iff_eq_zero.mp
  exact (hL.hausdorffMeasure_image_le (d:=(1/2:ℝ)) (by norm_num) _).trans (by rw [sixteen_half_null, mul_zero])

private theorem chart_start (i : ι) : g.lo i∈g.bad := by
  apply Set.mem_iUnion.mpr
  exact ⟨i,0,(dust_endpoints 14).1,by simp [chart]⟩

private theorem chart_end (i : ι) : g.hi i∈g.bad := by
  apply Set.mem_iUnion.mpr
  exact ⟨i,1,(dust_endpoints 14).2,by simp [chart]⟩

theorem fill_flat {x : ℝ} (i : ι) (hx : x∈Set.Icc (g.lo i) (g.hi i)) (hE : x ∉ g.bad) :
    HasDerivAt g.fill 0 x := by
  have hL := sub_pos.mpr (g.lt i)
  let p (y : ℝ) := (y-g.lo i)/(g.hi i-g.lo i)
  have hp : Continuous p := (continuous_id.sub continuous_const).div_const _
  have hn : p x ∉ dust 14 := by
    intro h
    apply hE
    apply Set.mem_iUnion.mpr
    refine ⟨i,p x,h,?_⟩
    dsimp [chart,p]; field_simp; ring
  have hopen : x∈Set.Ioo (g.lo i) (g.hi i) :=
    ⟨lt_of_le_of_ne hx.1 (fun h => hE (h ▸ g.chart_start i)),
     lt_of_le_of_ne hx.2 (fun h => hE (h.symm ▸ g.chart_end i))⟩
  apply (hasDerivAt_const x (g.fill x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hopen, hp.continuousAt.eventually (staircase_locally_constant hn)] with y hy he
  rw [g.fill_on i ⟨hy.1.le,hy.2.le⟩,g.fill_on i hx]
  change g.lo i+(g.hi i-g.lo i)*staircase (p y) = g.lo i+(g.hi i-g.lo i)*staircase (p x)
  rw [he]

end Grid
end HausdorffDerivative

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace HausdorffDerivative

private theorem fill_tangent {K : Set ℝ} (hK : K ⊆ Set.Icc 0 1) {z : ℝ} (hz : z∈K) :
    HasDerivAt (dustGrid K).fill 1 z := by
  let g := dustGrid K
  have hOff : ¬∃ i, z∈Set.Icc (g.lo i) (g.hi i) := by
    rintro ⟨i,hi⟩
    exact cell_disjoint i hi hz
  apply tangent (C:=3/2) (g.fill_off hOff)
  intro y
  by_cases hy : ∃ i, y∈Set.Icc (g.lo i) (g.hi i)
  · obtain ⟨i,hi⟩ := hy
    rw [g.fill_on i hi]
    have hv := g.interp_mem i hi
    have hh : |g.interp i y-y| ≤ g.hi i-g.lo i := by
      rw [abs_le]
      constructor <;> linarith [hv.1,hv.2,hi.1,hi.2]
    exact hh.trans (cell_error hK i hi hz)
  · rw [g.fill_off hy,sub_self,abs_zero]
    positivity

noncomputable def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem clamp_local {x : ℝ} (hx : x∈Set.Ioo 0 1) :
    ∀ᶠ y in 𝓝 x, clamp y = y := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  simp [clamp,min_eq_right hy.2.le,max_eq_right hy.1.le]

private theorem clamp_outside {x : ℝ} (hx : x<0 ∨ 1<x) :
    ∀ᶠ y in 𝓝 x, clamp y = clamp x := by
  rcases hx with h|h
  · filter_upwards [Iio_mem_nhds h] with y hy
    have hy' : y<0 := hy
    simp [clamp,min_eq_right (le_trans hy'.le zero_le_one),min_eq_right (le_trans h.le zero_le_one),
      max_eq_left hy'.le,max_eq_left h.le]
  · filter_upwards [Ioi_mem_nhds h] with y hy
    have hy' : 1<y := hy
    simp [clamp,min_eq_left h.le,min_eq_left hy'.le]

theorem counterexample : ¬ type_of% @OMA.S_mo_472391.main := by
  let K := dust 2
  let g := dustGrid K
  let U : Set ℝ := Set.Ioo 0 1
  let B : Set ℝ := {0,1}
  let E := g.bad ∪ B
  let f (x : ℝ) := g.fill (clamp x)
  have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hb : H (1/2) B=0 := by
    let _ : NullSingletonClass (H (1/2) : Measure ℝ) :=
      Measure.nullSingletonClass_hausdorff ℝ (by norm_num)
    have hfin : B.Finite := by simp [B]
    exact hfin.countable.measure_zero _
  have hE : H (1/2) E=0 :=
    nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [g.bad_half_null,hb,zero_add]))
  have hK : H (1/2) (K∩U) ≠ 0 := by
    intro hn
    apply four_half_positive
    have hs : K ⊆ (K∩U) ∪ B := by
      intro x hx
      obtain ⟨hlo,hhi⟩ := dust_subset 2 hx
      rcases hlo.eq_or_lt with hx0|hx0
      · right; exact Or.inl hx0.symm
      rcases hhi.eq_or_lt with hx1|hx1
      · right; exact Or.inr (Set.mem_singleton_iff.mpr hx1)
      · left; exact ⟨hx,hx0,hx1⟩
    apply nonpos_iff_eq_zero.mp
    exact ((measure_mono hs).trans (measure_union_le _ _)).trans (by rw [hn,hb,zero_add])
  apply refute_of_witness (K:=K∩U) (E:=E) (f:=f) hK
    (measure_mono_null Set.inter_subset_left four_null) hE
    (nonpos_iff_eq_zero.mp ((Measure.hausdorffMeasure_mono (by norm_num : (1/2:ℝ) ≤ 1) E).trans hE.le))
    (g.fill_continuous.comp hc)
  · intro x hx
    apply (fill_tangent (dust_subset 2) hx.1).congr_of_eventuallyEq
    filter_upwards [clamp_local hx.2] with y hy
    simp [f,hy,g,K]
  · intro x hx he
    by_cases hu : x∈U
    · have hn : x∉K := fun h => hx ⟨h,hu⟩
      obtain ⟨i,hi⟩ := cell_cover (compact_dust 2) (dust_endpoints 2).1 (dust_endpoints 2).2 hu hn
      apply (g.fill_flat i hi (fun h => he (Or.inl h))).congr_of_eventuallyEq
      filter_upwards [clamp_local hu] with y hy
      simp [f,hy]
    · have h0 : x≠0 := fun h => he (Or.inr (Or.inl h))
      have h1 : x≠1 := fun h => he (Or.inr (Or.inr (Set.mem_singleton_iff.mpr h)))
      have hout : x<0 ∨ 1<x := by
        by_contra! hh
        exact hu ⟨lt_of_le_of_ne hh.1 h0.symm,lt_of_le_of_ne hh.2 h1⟩
      apply (hasDerivAt_const x (f x)).congr_of_eventuallyEq
      filter_upwards [clamp_outside hout] with y hy
      simp [f,hy]

end HausdorffDerivative

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472391.main) := HausdorffDerivative.counterexample
