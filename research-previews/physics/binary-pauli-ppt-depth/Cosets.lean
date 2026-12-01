import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Abel

namespace BinaryPauliDepth

variable {G : Type*} [AddCommGroup G]

/-- Adjoin one element of order dividing two to an additive subgroup. -/
def extend (L : AddSubgroup G) (v : G) (hv : v + v = 0) : AddSubgroup G where
  carrier := {x | x ∈ L ∨ x - v ∈ L}
  zero_mem' := Or.inl L.zero_mem
  add_mem' := by
    intro x y hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (L.add_mem hx hy)
    · right
      rw [show x + y - v = x + (y - v) by abel]
      exact L.add_mem hx hy
    · right
      rw [show x + y - v = (x - v) + y by abel]
      exact L.add_mem hx hy
    · left
      have e : x + y = (x - v) + (y - v) + (v + v) := by abel
      rw [e, hv, add_zero]
      exact L.add_mem hx hy
  neg_mem' := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (L.neg_mem hx)
    · right
      have e : -x - v = -(x - v) - (v + v) := by abel
      rw [e, hv, sub_zero]
      exact L.neg_mem hx

/-- A translate of the extension is the union of the two input translates. -/
theorem coset_union (L : AddSubgroup G) (a v x : G) (hv : v + v = 0) :
    x - a ∈ extend L v hv ↔ x - a ∈ L ∨ x - (a + v) ∈ L := by
  change (x - a ∈ L ∨ x - a - v ∈ L) ↔ _
  rw [sub_sub]

/-- A direction outside L gives disjoint translates. -/
theorem translates_disjoint (L : AddSubgroup G) (a v x : G) (hv : v ∉ L)
    (hx : x - a ∈ L) : x - (a + v) ∉ L := by
  intro h
  apply hv
  rw [show v = (x - a) - (x - (a + v)) by abel]
  exact L.sub_mem hx h

noncomputable section
open Classical

/-- The two equally weighted translate densities give the density on the extension. -/
theorem paired_mass (L : AddSubgroup G) (a v x : G) (q : ℚ)
    (outside : v ∉ L) (orderTwo : v + v = 0) :
    (if x - a ∈ L then q else 0) + (if x - (a + v) ∈ L then q else 0) =
      (if x - a ∈ extend L v orderTwo then q else 0) := by
  rw [coset_union]
  by_cases h : x - a ∈ L
  · simp [h, translates_disjoint L a v x outside h]
  · simp [h]

end
end BinaryPauliDepth

#print axioms BinaryPauliDepth.extend
#print axioms BinaryPauliDepth.coset_union
#print axioms BinaryPauliDepth.translates_disjoint
#print axioms BinaryPauliDepth.paired_mass
