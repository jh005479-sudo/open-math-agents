import Mathlib.Data.Set.Card
import research.A113918Catalog
import research.A113918BaseFive
import research.A113918BaseSix

namespace ZeroSplit

private theorem finite_cardinality {b : Nat} (hb : 2 ≤ b) (l : List Nat)
    (distinct : l.Nodup) (lists : ∀ x, Reaches b x ↔ x ∈ l) :
    (OMA.S_oeis_a113918.Reach b).Finite ∧ (OMA.S_oeis_a113918.Reach b).ncard = l.length := by
  have eq : OMA.S_oeis_a113918.Reach b = (l.toFinset : Set Nat) := by
    ext x
    exact (catalog_reach hb x).trans ((lists x).trans (by simp))
  rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup distinct]
  exact ⟨Finset.finite_toSet _,rfl⟩

theorem catalog_count_five : (OMA.S_oeis_a113918.Reach 5).Finite ∧
    (OMA.S_oeis_a113918.Reach 5).ncard = 3050 := by
  rw [← BaseFive.count]
  exact finite_cardinality (by decide) BaseFive.values BaseFive.distinct BaseFive.reachable

theorem catalog_count_six : (OMA.S_oeis_a113918.Reach 6).Finite ∧
    (OMA.S_oeis_a113918.Reach 6).ncard = 34762 := by
  rw [← BaseSix.count]
  exact finite_cardinality (by decide) BaseSix.values BaseSix.distinct BaseSix.reachable

end ZeroSplit
