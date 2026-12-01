import Mathlib

open Finset

namespace MarginalPairs

/-- Antisymmetric choices between unordered label pairs conserve the
    conditional output mass, even before averaging over shared signs. -/
theorem response_sum {I : Type*} [Fintype I] (p : I → ℝ) (c : ℝ)
    (h : I → I → ℝ) (hp : ∑ i, p i = 1)
    (hskew : ∀ i j, h i j = -h j i) :
    ∑ i, (p i + c * p i * ∑ j, p j * h i j) = 1 := by
  classical
  have swap : ∀ i j, p i * p j * h i j = -(p j * p i * h j i) := by
    intro i j
    rw [hskew i j]
    ring
  have zero : (∑ i, ∑ j, p i * p j * h i j) = 0 := by
    have neg : (∑ i, ∑ j, p i * p j * h i j) = -(∑ i, ∑ j, p i * p j * h i j) := by
      calc
        _ = ∑ i, ∑ j, -(p j * p i * h j i) := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          exact swap i j
        _ = -(∑ i, ∑ j, p j * p i * h j i) := by simp only [sum_neg_distrib]
        _ = _ := by congr 1; exact sum_comm
    linarith
  simp only [sum_add_distrib, hp]
  have eq : (∑ i, c * p i * ∑ j, p j * h i j) = c * ∑ i, ∑ j, p i * p j * h i j := by
    simp only [mul_sum, mul_assoc]
  rw [eq, zero]
  ring

/-- Summing the two pair differences recovers the centered joint entry
    for any normalized marginals and scalar table. -/
theorem double_center {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (w : I → J → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) (a : I) (b : J) :
    (∑ i, p i * ∑ j, q j * (w a b - w i b - w a j + w i j)) =
      w a b - (∑ i, p i * w i b) - (∑ j, q j * w a j) +
      ∑ i, p i * ∑ j, q j * w i j := by
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, hp, hq, one_mul]

/-- Both rational visibility costs lie strictly below a common rational
    lower bound for the Krivine rounding constant. -/
theorem application_costs :
    (26 : ℚ)/75 * (309/191) < 561/1000 ∧
    (1 : ℚ)/100 * 2 * (1-1/30)^2 / (1/30) < 561/1000 := by norm_num

end MarginalPairs

#print axioms MarginalPairs.response_sum
#print axioms MarginalPairs.double_center
#print axioms MarginalPairs.application_costs
