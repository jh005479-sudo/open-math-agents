import Mathlib

open Finset

namespace SparseBell

/-- Glue two finite outcome laws over the same separator assignment s.
    Lean's division by zero implements the zero-mass separator convention. -/
noncomputable def glue {S X Y : Type*} [Fintype X]
    (p : S → X → ℝ) (q : S → Y → ℝ) (s : S) (x : X) (y : Y) : ℝ :=
  p s x * q s y / ∑ x', p s x'

/-- The gluing operation preserves nonnegativity and both full bag marginals,
    even when their common separator marginal vanishes. -/
theorem glue_marginals {S X Y : Type*} [Fintype X] [Fintype Y]
    (p : S → X → ℝ) (q : S → Y → ℝ)
    (hp : ∀ s x, 0 ≤ p s x) (hq : ∀ s y, 0 ≤ q s y)
    (compatible : ∀ s, ∑ x, p s x = ∑ y, q s y) :
    (∀ s x y, 0 ≤ glue p q s x y) ∧
    (∀ s x, ∑ y, glue p q s x y = p s x) ∧
    (∀ s y, ∑ x, glue p q s x y = q s y) := by
  classical
  refine ⟨fun s x y => div_nonneg (mul_nonneg (hp s x) (hq s y))
    (sum_nonneg fun i _ => hp s i), ?_, ?_⟩
  · intro s x
    simp only [glue, ← sum_div, ← mul_sum, ← compatible]
    by_cases h : ∑ i, p s i = 0
    · have hle := single_le_sum (s := univ) (fun i _ => hp s i) (mem_univ x)
      rw [h] at hle
      rw [le_antisymm hle (hp s x)]
      simp
    · field_simp
  · intro s y
    simp only [glue, ← sum_div, ← sum_mul]
    by_cases h : ∑ i, p s i = 0
    · have hle := single_le_sum (s := univ) (fun i _ => hq s i) (mem_univ y)
      rw [← compatible s, h] at hle
      rw [le_antisymm hle (hq s y)]
      simp
    · field_simp

/-- The arithmetic inference from independent cycles and the two input counts
    to a lower bound on scored edges in a connected witness. -/
theorem scored_pairs {k a b c e : ℕ} (ha : k < a) (hb : k < b)
    (hc : 2*k ≤ c+1) (rank : e+1 = a+b+c) : 4*k ≤ e := by omega

/-- Exact instance of the commuting-circuit threshold for degree 25. -/
theorem degree_twenty_five :
    let z := ((2303 : ℚ)/2305)^24
    (5101923 : ℚ)/10000000 < (1+z^2+2*(96/2305)*z)/4 ∧
      (1+z^2+2*(96/2305)*z)/4 < 5101924/10000000 := by
  norm_num

end SparseBell

#print axioms SparseBell.glue_marginals
#print axioms SparseBell.scored_pairs
#print axioms SparseBell.degree_twenty_five
