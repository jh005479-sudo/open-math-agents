import A362809LastPrime

namespace A362809SearchBounds
open ArithmeticFunction Finset

/-- Every prime of a rough obstruction must be absent from its divisor sum. -/
theorem coprime_sigma (v : ℕ) (h3 : v.Coprime 3)
    (eqn : 2*sigma 1 v=3*(v+1)) : v.Coprime (sigma 1 v) := by
  have h : v.Coprime (3*(v+1)) := h3.mul_right (by simp)
  rw [←eqn] at h
  exact h.coprime_dvd_right (dvd_mul_left _ _)

/-- A prefix of complete prime powers in an obstruction inherits the gcd test. -/
theorem coprime_prefix (u m : ℕ) (hc : u.Coprime m) (h3 : (u*m).Coprime 3)
    (eqn : 2*sigma 1 (u*m)=3*(u*m+1)) : u.Coprime (sigma 1 u) := by
  have h := coprime_sigma (u*m) h3 eqn
  rw [isMultiplicative_sigma.map_mul_of_coprime hc] at h
  exact (h.coprime_dvd_left (dvd_mul_right u m)).coprime_dvd_right (dvd_mul_right _ _)

theorem self_lt_sigma (m : ℕ) (hm : 1 < m) : m < sigma 1 m := by
  have nz : m ≠ 0 := by omega
  have sub : ({1,m}:Finset ℕ) ⊆ m.divisors := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,nz⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,nz⟩
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [sigma_one_apply]
  have ne : 1≠m := by omega
  change m+1 ≤ ∑ i ∈ m.divisors, i
  simpa [Finset.sum_pair ne, Nat.add_comm] using bound

/-- Every proper unitary prefix of a candidate must have abundancy below 3/2. -/
theorem deficient_prefix (u m : ℕ) (hu : 0 < u) (hm : 1 < m) (hc : u.Coprime m)
    (eqn : 2*sigma 1 (u*m)=3*(u*m+1)) : 2*sigma 1 u < 3*u := by
  by_cases e : u=1
  · simp [e]
  have gt : 1 < u := by omega
  rw [isMultiplicative_sigma.map_mul_of_coprime hc] at eqn
  by_contra! h
  have bound := Nat.mul_le_mul h (show m+1 ≤ sigma 1 m from self_lt_sigma m hm)
  nlinarith [bound]

end A362809SearchBounds
