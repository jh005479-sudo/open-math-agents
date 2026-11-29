import OMAStatements.S_oeis_a113917
import research.A113918Paths
import research.A113917Growth

namespace ZeroSplit.Growth

private theorem left_end (l : List Nat) :
    (l = [] ∨ l.getLast? = some 0) ↔ (∀ h : l ≠ [], l.getLast h = 0) := by
  by_cases h : l = []
  · subst l; simp
  · rw [List.getLast?_eq_some_getLast h]; simp [h]

private theorem right_end (l : List Nat) :
    (l = [] ∨ l.head? = some 0) ↔ (∀ h : l ≠ [], l.head h = 0) := by
  cases l <;> simp

theorem max_catalog_edge {b : Nat} (hb : 2 ≤ b) (x y : Nat) :
    OMA.S_oeis_a113917.ZeroSplit b x y ↔ y ∈ next b x := by
  rw [← catalog_edge hb (Nat.digits b) (Nat.ofDigits b) (Nat.digits_zero b)
      (fun _ hn => Nat.digits_of_two_le_of_pos hb hn) rfl (fun _ _ => rfl)]
  constructor
  · rintro ⟨pre,run,post,eq,ne,clean,le,re,val⟩
    exact ⟨run,pre,post,eq,ne,fun m => clean 0 m rfl,val.symm,(left_end _).mp le,
      (right_end _).mp re⟩
  · rintro ⟨run,pre,post,eq,ne,clean,val,le,re⟩
    exact ⟨pre,run,post,eq,ne,fun d hd same => clean (same ▸ hd),
      (left_end _).mpr le,(right_end _).mpr re,val.symm⟩

theorem max_catalog_reach {b : Nat} (hb : 2 ≤ b) (x : Nat) :
    Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit b) 2 x ↔ Reaches b x := by
  constructor
  · intro h
    induction h with
    | refl => exact .start
    | tail _ edge ih => exact .step ih ((max_catalog_edge hb _ _).mp edge)
  · intro h
    induction h with
    | start => exact .refl
    | step _ edge ih => exact .tail ih ((max_catalog_edge hb _ _).mpr edge)

theorem catalog_crosses_iff {b : Nat} (hb : 2 < b) :
    (∃ x, Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit b) 2 x ∧ b ≤ x) ↔
      ¬ ∃ e : Nat, b = 2^e := by
  simp only [max_catalog_reach (show 2 ≤ b by omega), crosses_iff hb]

end ZeroSplit.Growth
