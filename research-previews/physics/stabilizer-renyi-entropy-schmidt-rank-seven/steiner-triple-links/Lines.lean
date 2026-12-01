import Mathlib

open Finset

namespace StabilizerLines

/-- A family of disjoint two-element sets in a k-element set has at most
    floor(k/2) members. The definition also covers the empty matching. -/
theorem matching_ceiling {ι α : Type*} [DecidableEq α]
    (edges : Finset ι) (verts : Finset α) (ends : ι → Finset α)
    (pairwise : (edges : Set ι).PairwiseDisjoint ends)
    (pairs : ∀ e ∈ edges, (ends e).card = 2)
    (inside : ∀ e ∈ edges, ends e ⊆ verts) : edges.card ≤ verts.card / 2 := by
  have h : edges.biUnion ends ⊆ verts := by
    intro x hx
    obtain ⟨e, he, hex⟩ := mem_biUnion.mp hx
    exact inside e he hex
  have bound := Finset.card_le_card h
  rw [card_biUnion pairwise, sum_congr rfl pairs] at bound
  simpa using (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa using bound)

/-- A tail expectation inequality from nested volume sampling controls the
    expected count increment and its lower-tail deficit. -/
theorem deficit {ι : Type*} [Fintype ι] (p n : ι → ℝ) (c old : ℝ)
    (hp : ∑ i, p i = 1)
    (tail : ∑ i, p i * max (n i-c) 0 ≤ old) :
    (∑ i, p i * n i) - old + ∑ i, p i * max (c-n i) 0 ≤ c := by
  have point : ∀ x : ℝ, x + max (c-x) 0 = c + max (x-c) 0 := by
    intro x
    rcases le_total x c with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have eq : (∑ i, p i*n i) + ∑ i, p i * max (c-n i) 0 =
      (∑ i, p i*c) + ∑ i, p i * max (n i-c) 0 := by
    simp only [← sum_add_distrib, ← mul_add, point]
  rw [← sum_mul, hp, one_mul] at eq
  linarith

/-- Both conditional trace fractions in the fixed-anchor calculation equal
    the reciprocal of d-3. -/
theorem trace_fractions (d : ℚ) (hd : 8 ≤ d) :
    let m := (d-1)*(d-2)/6
    m / ((d-1)*(d-2)*(d-3)/6) = 1/(d-3) ∧
    m*(d/4-1)/((d-1)*(d-2)*(d-3)*(d-4)/24) = 1/(d-3) := by
  dsimp
  have h₁ : d-1 ≠ 0 := by linarith
  have h₂ : d-2 ≠ 0 := by linarith
  have h₃ : d-3 ≠ 0 := by linarith
  have h₄ : d-4 ≠ 0 := by linarith
  constructor <;> field_simp [h₁, h₂, h₃, h₄]
  all_goals ring

end StabilizerLines

#print axioms StabilizerLines.matching_ceiling
#print axioms StabilizerLines.deficit
#print axioms StabilizerLines.trace_fractions
