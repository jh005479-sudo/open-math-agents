import research.A113917Catalog

/-! Exact scaling of the largest value reachable by zero-split squaring when
the radix is raised to a power of two, starting from a power-of-two radix. -/
namespace ZeroSplit.Growth

/-- The set of numbers reachable from 2 in the catalog statement for A113917. -/
abbrev catalogReachable (b : Nat) : Set Nat :=
  {x | Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit b) 2 x}

private theorem seen_power {e : Nat} (he : 2 ≤ e) (x : Nat) :
    x ∈ catalogReachable (2^e) ↔ ∃ k : Nat, x = 2^(2^k % e) := by
  have hb : 2 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ e by omega)
  exact (max_catalog_reach hb x).trans (exact_power_orbit he x)

private theorem late_value (u v j : Nat) :
    2^(2^(u+j) % (2^u*v)) = (2^(2^j % v))^(2^u) := by
  rw [Nat.pow_add, Nat.mul_mod_mul_left, Nat.pow_mul']

/-- After the first u steps the reachable values are exactly the
2^u-th powers of values reachable in the smaller radix. -/
theorem scaled_orbit {v : Nat} (hv : 2 ≤ v) (u x : Nat) :
    x ∈ catalogReachable (2^(2^u*v)) ↔
      (∃ k : Nat, k < u ∧ x = 2^(2^k)) ∨ (∃ y ∈ catalogReachable (2^v), x = y^(2^u)) := by
  have one : 1 ≤ 2^u := Nat.pow_pos (by decide)
  have big : 2 ≤ 2^u*v := by nlinarith
  have bound : 2^u ≤ 2^u*v := by nlinarith
  rw [seen_power big]
  constructor
  · rintro ⟨k,rfl⟩
    by_cases early : k < u
    · have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) early
      exact Or.inl ⟨k,early,by rw [Nat.mod_eq_of_lt (lt_of_lt_of_le lt bound)]⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show u ≤ k by omega)
      exact Or.inr ⟨_,(seen_power hv _).mpr ⟨j,rfl⟩,late_value u v j⟩
  · rintro (⟨k,early,rfl⟩ | ⟨y,hy,rfl⟩)
    · have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) early
      exact ⟨k,by rw [Nat.mod_eq_of_lt (lt_of_lt_of_le lt bound)]⟩
    · obtain ⟨j,rfl⟩ := (seen_power hv _).mp hy
      exact ⟨u+j,(late_value u v j).symm⟩

/-- If m is the greatest value in radix 2^v, then m^(2^u) is the
greatest value in radix (2^v)^(2^u), for every v ≥ 2. -/
theorem scaled_greatest {v m : Nat} (hv : 2 ≤ v) (u : Nat)
    (h : IsGreatest (catalogReachable (2^v)) m) : IsGreatest (catalogReachable (2^(2^u*v))) (m^(2^u)) := by
  refine ⟨(scaled_orbit hv u _).mpr (Or.inr ⟨m,h.1,rfl⟩),?_⟩
  intro x hx
  rcases (scaled_orbit hv u x).mp hx with ⟨k,early,rfl⟩ | ⟨y,hy,rfl⟩
  · have seed : 2 ∈ catalogReachable (2^v) := Relation.ReflTransGen.refl
    exact (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) early.le)).trans
      (Nat.pow_le_pow_left (h.2 seed) _)
  · exact Nat.pow_le_pow_left (h.2 hy) _

/-- For radix 2^(2^(u+1)), the exact greatest value is its integer square root. -/
theorem square_root_greatest (u : Nat) :
    IsGreatest (catalogReachable (2^(2^(u+1)))) (2^(2^u)) := by
  have base : IsGreatest (catalogReachable (2^2)) 2 := by
    refine ⟨Relation.ReflTransGen.refl,?_⟩
    intro x hx
    obtain ⟨k,rfl⟩ := (seen_power (by decide : 2 ≤ 2) _).mp hx
    have small := Nat.mod_lt (2^k) (by decide : 0 < 2)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show (2^k)%2 ≤ 1 by omega)
  rw [Nat.pow_succ]
  exact scaled_greatest (by decide : 2 ≤ 2) u base

end ZeroSplit.Growth
