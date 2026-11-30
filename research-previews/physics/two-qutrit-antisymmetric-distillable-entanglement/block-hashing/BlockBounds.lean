import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace AntisymmetricBlockHashing

/-- Tensorization of a directional entropy-drop estimate from multi-information
    data processing and the per-coordinate inequalities. -/
theorem tensorize_entropy_drop {ι : Type*} [Fintype ι]
    (mass input output : ℝ) (si se cap : ι → ℝ)
    (hmass : 0 ≤ mass) (hcap : ∀ i, 0 ≤ cap i)
    (hdp : (∑ i, se i) - output ≤ (∑ i, si i) - input)
    (hlocal : ∀ i, mass * (si i - se i) ≤ cap i) :
    mass * max 0 (input - output) ≤ ∑ i, cap i := by
  rcases le_total (input - output) 0 with hn | hp
  · simpa [max_eq_left hn] using Finset.sum_nonneg (fun i _ => hcap i)
  rw [max_eq_right hp]
  calc
    _ ≤ mass * ((∑ i, si i) - ∑ i, se i) := by
      apply mul_le_mul_of_nonneg_left _ hmass
      linarith
    _ = ∑ i, mass * (si i - se i) := by rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hlocal i

/-- Exact normalization of the n swap terms for nonempty equal-size blocks. -/
theorem block_witness_normalization (d : ℝ) (hd : 1 < d) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * d * (d * (d-1)) ^ k / (d * (d-1)) ^ (k+1)
      = ((k + 1 : ℕ) : ℝ) / (d-1) := by
  have hd' : d ≠ 0 := by linarith
  have hd'' : d - 1 ≠ 0 := by linarith
  rw [pow_succ]
  field_simp

end AntisymmetricBlockHashing
#print axioms AntisymmetricBlockHashing.tensorize_entropy_drop
#print axioms AntisymmetricBlockHashing.block_witness_normalization
