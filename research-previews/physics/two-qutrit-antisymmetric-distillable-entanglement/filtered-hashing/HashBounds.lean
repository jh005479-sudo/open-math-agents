import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace AntisymmetricHashing
open Finset

/-- Weighted Cauchy--Schwarz in the normalization used for the filtered output. -/
theorem weighted_filter_bound {ι : Type*} [Fintype ι] (a b z : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hz : ∀ i, 0 < z i)
    (hbudget : ∑ i, a i / z i ≤ 1) :
    (∑ i, Real.sqrt (a i * b i)) ^ 2 ≤ ∑ i, b i * z i := by
  have hf (i : ι) : 0 ≤ a i / z i := div_nonneg (ha i) (hz i).le
  have hg (i : ι) : 0 ≤ b i * z i := mul_nonneg (hb i) (hz i).le
  have hp (i : ι) : a i / z i * (b i * z i) = a i * b i := by
    field_simp [(hz i).ne']
  have hs := Real.sum_sqrt_mul_sqrt_le (s := univ) hf hg
  simp_rw [← Real.sqrt_mul (hf _), hp] at hs
  have hroot : Real.sqrt (∑ i, a i / z i) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hbudget
  have h := hs.trans (mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _))
  simp only [one_mul] at h
  have hn : 0 ≤ ∑ i, Real.sqrt (a i * b i) := by positivity
  calc
    _ ≤ (Real.sqrt (∑ i, b i * z i)) ^ 2 := pow_le_pow_left₀ hn h 2
    _ = _ := Real.sq_sqrt (sum_nonneg fun i _ => hg i)

/-- A nonnegative fractional coordinate-cover dual bounds every admissible
    weighted family of child values. -/
theorem fractional_cover_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ℝ) (cost : ι → ℝ) (hit : κ → ι → ℝ) (child : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hc : ∀ i, 0 ≤ cost i)
    (hnode : ∀ k, child k ≤ ∑ i, hit k i * cost i)
    (hcover : ∀ i, ∑ k, w k * hit k i ≤ 1) :
    ∑ k, w k * child k ≤ ∑ i, cost i := by
  calc
    _ ≤ ∑ k, w k * (∑ i, hit k i * cost i) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hnode k) (hw k)
    _ = ∑ k, ∑ i, (w k * hit k i) * cost i := by simp_rw [mul_sum, mul_assoc]
    _ = ∑ i, (∑ k, w k * hit k i) * cost i := by rw [sum_comm]; simp_rw [sum_mul]
    _ ≤ _ := sum_le_sum fun i _ => by
      simpa using mul_le_mul_of_nonneg_right (hcover i) (hc i)

end AntisymmetricHashing
#print axioms AntisymmetricHashing.weighted_filter_bound
#print axioms AntisymmetricHashing.fractional_cover_bound
