import Mathlib

open Finset

namespace GlauberFilters

/-- Weighted Cauchy applied entrywise, with both symmetric square terms kept. -/
theorem off_diagonal_bound {I : Type*} [Fintype I] (x : I → ℝ)
    (w : I → I → ℝ) (wpos : ∀ i j, 0 ≤ w i j) (wsym : ∀ i j, w i j = w j i)
    (η : ℝ) (row : ∀ i, ∑ j, w i j ≤ η) :
    2 * ∑ i, ∑ j, w i j * |x i * x j| ≤ 2 * η * ∑ i, (x i)^2 := by
  classical
  have bound : ∀ i j, 2 * (w i j * |x i * x j|) ≤
      w i j * (x i)^2 + w j i * (x j)^2 := by
    intro i j
    rw [← wsym i j, abs_mul]
    have ht : 0 ≤ (x i)^2 + (x j)^2 - 2 * |x i| * |x j| := by
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    nlinarith [mul_nonneg (wpos i j) ht]
  have split : (∑ i, ∑ j, (w i j * (x i)^2 + w j i * (x j)^2)) =
      2 * ∑ i, ∑ j, w i j * (x i)^2 := by
    simp_rw [sum_add_distrib]
    rw [sum_comm (f := fun i j => w j i * (x j)^2)]
    ring
  have single : (∑ i, ∑ j, w i j * (x i)^2) ≤ η * ∑ i, (x i)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (row i) (sq_nonneg _)
  calc
    2 * ∑ i, ∑ j, w i j * |x i * x j| =
        ∑ i, ∑ j, 2 * (w i j * |x i * x j|) := by simp_rw [mul_sum]
    _ ≤ ∑ i, ∑ j, (w i j * (x i)^2 + w j i * (x j)^2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => bound i j
    _ = 2 * ∑ i, ∑ j, w i j * (x i)^2 := split
    _ ≤ 2 * η * ∑ i, (x i)^2 := by linarith

/-- From a uniform loss in squared norm to the Rayleigh quotient on the image. -/
theorem filter_energy {E s t a b : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (ha : 0 < a) (hb : s*a ≤ b) (hE : E ≤ t*(a-b)) :
    E/b ≤ t*(1-s)/s := by
  have hbp : 0 < b := lt_of_lt_of_le (mul_pos hs ha) hb
  apply (div_le_div_iff₀ hbp hs).2
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hb), mul_le_mul_of_nonneg_right hE hs.le]

/-- Exact locality for a polynomial filter, a lower cross correlation, and a
    strict upper bound on the discarded subspace force the projection's rank. -/
theorem projected_correlation_rank
    {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [AddCommGroup G] [Module ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (A B : E →ₗ[ℝ] F) (T : F →ₗ[ℝ] F) (Q : F →ₗ[ℝ] G) {δ κ : ℝ}
    (hlt : δ < κ)
    (lower : ∀ x, κ * ‖x‖^2 ≤ inner ℝ (A x) (B x))
    (locality : ∀ x, inner ℝ (A x) (B x) = inner ℝ (A x) (T (B x)))
    (decay : ∀ x, Q (B x) = 0 → inner ℝ (A x) (T (B x)) ≤ δ * ‖x‖^2) :
    Module.finrank ℝ E ≤ Module.finrank ℝ G := by
  have hinj : Function.Injective (Q.comp B) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra h
    have hp : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr h)
    have hor := (lower x).trans_eq (locality x)
    have hbad := hor.trans (decay x hx)
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hlt hp)) hbad
  exact LinearMap.finrank_le_finrank_of_injective hinj

#print axioms off_diagonal_bound
#print axioms filter_energy
#print axioms projected_correlation_rank
end GlauberFilters
