import Mathlib

namespace OneOrbitalLiebThirring

/-- Between open, disjoint first-event shooting classes lies an amplitude in neither. -/
theorem shooting_separator {a b : ℝ} (hab : a ≤ b) {under overshoot : Set ℝ}
    (hu : IsOpen under) (ho : IsOpen overshoot) (hd : Disjoint under overshoot)
    (ha : a ∈ under) (hb : b ∈ overshoot) :
    ∃ t ∈ Set.Icc a b, t ∉ under ∧ t ∉ overshoot := by
  by_contra! h
  have cover : Set.Icc a b ⊆ under ∪ overshoot := by
    intro t ht
    by_cases htu : t ∈ under
    · exact Or.inl htu
    · exact Or.inr (h t ht htu)
  have connected : IsPreconnected (Set.Icc a b) := isPreconnected_Icc
  obtain ⟨t, _, htu, hto⟩ := connected under overshoot hu ho cover
    ⟨a, ⟨le_rfl, hab⟩, ha⟩ ⟨b, ⟨hab, le_rfl⟩, hb⟩
  exact Set.disjoint_left.mp hd htu hto

/-- The sharp spectral rank-one formula converts a ground-state mass into a ratio. -/
theorem ratio_from_mass {mass : ℝ}
    (hl : 63.78307 < mass) (hu : mass < 63.78318) :
    0.928420 < 6 * Real.pi^2 / mass ∧ 6 * Real.pi^2 / mass < 0.928423 := by
  have hm : 0 < mass := by linarith
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hp3 : (3.14159265358979323846 : ℝ)^2 < Real.pi^2 := by
    exact pow_lt_pow_left₀ hp1 (by norm_num) (by norm_num)
  have hp4 : Real.pi^2 < (3.14159265358979323847 : ℝ)^2 := by
    exact pow_lt_pow_left₀ hp2 Real.pi_pos.le (by norm_num)
  constructor
  · apply (lt_div_iff₀ hm).2
    nlinarith
  · apply (div_lt_iff₀ hm).2
    nlinarith

/-- The sum of rank-one inequalities suffices for orbitals with the stated overlap. -/
theorem low_overlap {n : ℕ} (t d : Fin n → ℝ) (total k : ℝ) (hk : 0 ≤ k)
    (hone : ∀ i, (1.05075 * k) * d i ≤ t i)
    (hoverlap : total ≤ 1.05075 * ∑ i, d i) :
    k * total ≤ ∑ i, t i := by
  calc
    k * total ≤ k * (1.05075 * ∑ i, d i) := mul_le_mul_of_nonneg_left hoverlap hk
    _ = ∑ i, (1.05075 * k) * d i := by rw [← Finset.mul_sum]; ring
    _ ≤ ∑ i, t i := Finset.sum_le_sum (fun i _hi => hone i)

end OneOrbitalLiebThirring

#print axioms OneOrbitalLiebThirring.shooting_separator
#print axioms OneOrbitalLiebThirring.ratio_from_mass
#print axioms OneOrbitalLiebThirring.low_overlap
