import research.A113918Six.Table

namespace ZeroSplit.BaseSix

private def between (lo hi : Nat) : Tree → Bool
  | .empty => true
  | .node l e r =>
    (decide (lo < e.key) && decide (e.key < hi)) &&
      between lo e.key l && between e.key hi r

private theorem between_spec (t : Tree) (lo hi : Nat) (h : between lo hi t = true) :
    (t.entries.map Entry.key).Nodup ∧
      ∀ x ∈ t.entries.map Entry.key, lo < x ∧ x < hi := by
  induction t generalizing lo hi with
  | empty => simp [Tree.entries]
  | node l e r il ir =>
    simp only [between,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨lower,upper⟩,left⟩,right⟩ := h
    obtain ⟨ndL,boundsL⟩ := il _ _ left
    obtain ⟨ndR,boundsR⟩ := ir _ _ right
    simp only [Tree.entries,List.map_append,List.map_cons]
    constructor
    · apply List.pairwise_append.mpr
      refine ⟨ndL,List.nodup_cons.mpr ⟨?_,ndR⟩,?_⟩
      · intro m
        exact Nat.lt_irrefl _ (boundsR _ m).1
      · intro x hx y hy
        have a := (boundsL _ hx).2
        rcases List.mem_cons.mp hy with rfl|m
        · exact Nat.ne_of_lt a
        · exact Nat.ne_of_lt (Nat.lt_trans a (boundsR _ m).1)
    · intro x hx
      rcases List.mem_append.mp hx with lmem|rmem
      · have bounds := boundsL _ lmem
        exact ⟨bounds.1,Nat.lt_trans bounds.2 upper⟩
      · rcases List.mem_cons.mp rmem with rfl|m
        · exact ⟨lower,upper⟩
        · have bounds := boundsR _ m
          exact ⟨Nat.lt_trans lower bounds.1,bounds.2⟩

private def nodes : Tree → Nat
  | .empty => 0
  | .node l _ r => nodes l + (nodes r + 1)

private theorem nodes_eq (t : Tree) : t.entries.length = nodes t := by
  induction t with
  | empty => rfl
  | node l e r il ir => simp [Tree.entries,nodes,il,ir]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem distinct : values.Nodup :=
  (between_spec table 0 3100840870711697060720215048 (by rfl)).1

theorem count : values.length = 34762 := by
  rw [values,List.length_map,nodes_eq]
  rfl

end ZeroSplit.BaseSix
