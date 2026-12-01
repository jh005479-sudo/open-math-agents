import A057905GroupedEndpoint

namespace A057905Mod63

/-- Any two pairs of strictly positive roots fail to have complementary cube sums. -/
private theorem separate (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    a^3 + b^3 + c^3 + d^3 ≠ 7373170279850 :=
  fun e => A057905Batch.endpoint_not_four_cubes ⟨a,b,c,d,ha,hb,hc,hd,e⟩

private theorem pos {a k : ℕ} (h : a^3 % 63 = k) (hk : 0 < k) : 0 < a := by
  by_contra! h0
  have zero : a = 0 := by omega
  simp [zero] at h
  omega

/-- Both residue-pattern disjointness obligations of the proposed mod-63 reduction
follow by specializing the unrestricted endpoint. -/
theorem disjoint_pattern (i j k l : ℕ) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    Disjoint
      {s : ℕ | ∃ a b : Fin 20000, a.val^3 % 63 = i ∧ b.val^3 % 63 = j ∧
        s = a.val^3 + b.val^3}
      {s : ℕ | ∃ c d : Fin 20000, c.val^3 % 63 = k ∧ d.val^3 % 63 = l ∧
        s + c.val^3 + d.val^3 = 7373170279850} := by
  apply Set.disjoint_left.mpr
  intro s hleft hright
  obtain ⟨a,b,ha,hb,rfl⟩ := hleft
  obtain ⟨c,d,hc,hd,e⟩ := hright
  exact separate _ _ _ _ (pos ha hi) (pos hb hj) (pos hc hk) (pos hd hl) e

theorem all_eights :
    Disjoint
      {s : ℕ | ∃ a b : Fin 20000, a.val^3 % 63 = 8 ∧ b.val^3 % 63 = 8 ∧ s = a.val^3 + b.val^3}
      {s : ℕ | ∃ c d : Fin 20000, c.val^3 % 63 = 8 ∧ d.val^3 % 63 = 8 ∧ s + c.val^3 + d.val^3 = 7373170279850} := @disjoint_pattern 8 8 8 8 (by decide) (by decide) (by decide) (by decide)
theorem mixed :
    Disjoint
      {s : ℕ | ∃ a b : Fin 20000, a.val^3 % 63 = 35 ∧ b.val^3 % 63 = 62 ∧ s = a.val^3 + b.val^3}
      {s : ℕ | ∃ c d : Fin 20000, c.val^3 % 63 = 62 ∧ d.val^3 % 63 = 62 ∧ s + c.val^3 + d.val^3 = 7373170279850} := @disjoint_pattern 35 62 62 62 (by decide) (by decide) (by decide) (by decide)

end A057905Mod63
#print axioms A057905Mod63.all_eights
#print axioms A057905Mod63.mixed
