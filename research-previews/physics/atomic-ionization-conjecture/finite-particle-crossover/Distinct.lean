import Mathlib

open Finset

namespace DistinctPairs

/-- Sum over all ordered pairs inside E, giving weight p i to a first endpoint
    and excluding a repeated second endpoint. Division by N-1 is external. -/
theorem same_set {ι : Type*} [DecidableEq ι] (E : Finset ι) (p : ι → ℝ) :
    ∑ i ∈ E, ∑ _j ∈ E.erase i, p i = ((E.card - 1 : ℕ) : ℝ) * ∑ i ∈ E, p i := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  simp [card_erase_of_mem hi, nsmul_eq_mul]

/-- The second marginal of the without-replacement ordered law. -/
theorem second_total {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (hn : ∑ i, p i = 1) (j : ι) : ∑ i ∈ univ.erase j, p i = 1-p j := by
  have h := sum_erase_add (s := univ) p (mem_univ j)
  rw [hn] at h
  linarith

/-- The margin that keeps the N=3 case inside the ball-counting argument. -/
theorem inner_mass_margin (z δ μ : ℝ) (hn : 0 ≤ z) (hz : z ≤ 1/3)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/24) (hm : (1-z)*(1-2*δ) ≤ μ) :
    (1-z)/3 ≤ μ-z ∧ 1/4 ≤ μ-z := by
  constructor <;> nlinarith [mul_nonneg hn hδ]

end DistinctPairs

#print axioms DistinctPairs.same_set
#print axioms DistinctPairs.second_total
#print axioms DistinctPairs.inner_mass_margin
