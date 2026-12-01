import Mathlib

namespace StabilizerMatching

/-- A complex skew matrix on five modes has zero determinant. -/
theorem det_five (A : Matrix (Fin 5) (Fin 5) ℂ) (h : A.transpose = -A) :
    A.det = 0 := by
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_transpose, Matrix.det_neg] at hdet
  norm_num at hdet
  linear_combination (norm := ring_nf) (1/2 : ℂ) * hdet

/-- Summing all four parity characters annihilates every nonzero displacement. -/
theorem walsh_four (a b : Bool) :
    (1 : ℤ) + (if a then -1 else 1) + (if b then -1 else 1) +
      (if xor a b then -1 else 1) = (if a || b then 0 else 4) := by
  cases a <;> cases b <;> decide

/-- If the squared norm across orthogonal coefficient blocks is at most one,
a common two-unit upper bound survives summation. -/
theorem block_bound {ι : Type*} [Fintype ι] (mass value : ι → ℝ)
    (h : ∀ i, value i ≤ 2 * mass i) (budget : ∑ i, mass i ≤ 1) :
    ∑ i, value i ≤ 2 := by
  calc
    ∑ i, value i ≤ ∑ i, 2 * mass i := Finset.sum_le_sum (fun i _ => h i)
    _ = 2 * ∑ i, mass i := (Finset.mul_sum ..).symm
    _ ≤ 2 := by linarith

end StabilizerMatching

#print axioms StabilizerMatching.det_five
#print axioms StabilizerMatching.walsh_four
#print axioms StabilizerMatching.block_bound
