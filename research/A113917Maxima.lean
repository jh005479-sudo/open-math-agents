import Mathlib.Data.Finset.Max
import research.A113918Catalog
import research.A113917Catalog
import research.A113918BaseFive
import research.A113918BaseSix

namespace ZeroSplit.Growth

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- The two independently formalized OEIS conjectures are equivalent in
every admissible base: their reachable sets agree and contain the seed. -/
theorem finite_iff_greatest {b : Nat} (hb : 2 ≤ b) :
    (OMA.S_oeis_a113918.Reach b).Finite ↔
      ∃ m, IsGreatest {x : Nat | Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit b) 2 x} m := by
  have eq : {x : Nat | Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit b) 2 x} =
      OMA.S_oeis_a113918.Reach b := by
    ext x
    exact (max_catalog_reach hb x).trans (catalog_reach hb x).symm
  rw [eq]
  constructor
  · intro finite
    have seed : 2 ∈ OMA.S_oeis_a113918.Reach b := (catalog_reach hb 2).mpr .start
    have nonempty : finite.toFinset.Nonempty := ⟨2,finite.mem_toFinset.mpr seed⟩
    exact ⟨finite.toFinset.max' nonempty,by simpa using finite.toFinset.isGreatest_max' nonempty⟩
  · rintro ⟨m,upper⟩
    apply (Finset.range (m+1)).finite_toSet.subset
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (upper.2 hx))

private theorem greatest_of_table {b m : Nat} (hb : 2 ≤ b) (values : List Nat)
    (enumerates : ∀ x, Reaches b x ↔ x ∈ values) (largest : values.max? = some m) :
    Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit b) 2 m ∧
      ∀ x, Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit b) 2 x → x ≤ m := by
  obtain ⟨mem,upper⟩ := List.max?_eq_some_iff.mp largest
  exact ⟨(max_catalog_reach hb _).mpr ((enumerates m).mpr mem),
    fun x h => upper x ((enumerates x).mp ((max_catalog_reach hb x).mp h))⟩

theorem greatest_five : IsGreatest
    {x : Nat | Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit 5) 2 x} 266423227914725931 := by
  have h := greatest_of_table (b := 5) (m := 266423227914725931) (by decide)
    BaseFive.values BaseFive.reachable (by rfl)
  exact ⟨h.1,fun {x} hx => h.2 x hx⟩

theorem greatest_six : IsGreatest
    {x : Nat | Relation.ReflTransGen (OMA.S_oeis_a113917.ZeroSplit 6) 2 x} 3100840870711697060720215047 := by
  let m := 3100840870711697060720215047
  let greatestEntry : Entry := ⟨m, 60, 334111166149264⟩
  have found : BaseSix.table.find m = some greatestEntry := by rfl
  obtain ⟨present,key⟩ := Tree.find_spec _ found
  have bounded : BaseSix.table.every (fun e => decide (e.key ≤ m)) = true := by rfl
  refine ⟨(max_catalog_reach (by decide : 2 ≤ 6) _).mpr
    ((BaseSix.reachable m).mpr (List.mem_map.mpr ⟨greatestEntry,present,key⟩)),?_⟩
  intro x hx
  have mem := (BaseSix.reachable x).mp ((max_catalog_reach (by decide : 2 ≤ 6) x).mp hx)
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  exact of_decide_eq_true ((Tree.every_spec _ _).mp bounded e he)

end ZeroSplit.Growth
