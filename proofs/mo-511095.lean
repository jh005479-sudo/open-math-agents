import OMAStatements.S_mo_511095

/-!
# Finite projections can miss an existential witness

In the integers equipped with their successor relation, remove the constant-2 sequence
from the countable power. All finite projections remain onto, but only one of the
constant sequences 0 and 1 still has a successor. Their images in every finite power
are exchanged in the relevant direction by translation, an automorphism.

Carlyle suggested a different counterexample involving square roots in the source
discussion. Emil Jeřábek pointed out the significance of existential witnesses.
Source: https://mathoverflow.net/questions/511095
-/

section
open FirstOrder FirstOrder.Language
open scoped FirstOrder

local instance successorStructure : Language.graph.Structure ℤ where
  RelMap | .adj => fun xs => xs 1 = xs 0 + 1

private def sequences : Language.graph.Substructure (ℕ → ℤ) where
  carrier := {v | v ≠ fun _ => 2}
  fun_mem := fun f => isEmptyElim f

private def constant (z : ℤ) (h : z ≠ 2) : sequences :=
  ⟨fun _ => z, fun eq => h (congrFun eq 0)⟩

private theorem finite_projection (F : Finset ℕ) (g : ℕ → ℤ) :
    ∃ y ∈ sequences, ∀ i ∈ F, y i = g i := by
  obtain ⟨j,hj⟩ := F.exists_notMem
  refine ⟨fun i => if i ∈ F then g i else 0, ?_, fun i hi => if_pos hi⟩
  intro h
  have e := congrFun h j
  simp [hj] at e

private def successorExists : Language.graph.Formula Unit :=
  (adj.boundedFormula₂ (.var (.inl ())) (.var (.inr (0 : Fin 1)))).ex

private theorem realizes_successor (y : sequences) :
    successorExists.Realize (fun _ => y) ↔ ∃ z : sequences, ∀ i, z.val i = y.val i + 1 := by
  simp only [successorExists, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  apply exists_congr
  intro z
  simp only [Fin.snoc_zero]
  rfl

private def successorTranslation (n : ℕ) : (Fin n → ℤ) ≃[Language.graph] (Fin n → ℤ) where
  toFun x i := x i+1
  invFun x i := x i-1
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_fun' := fun f => isEmptyElim f
  map_rel' := by
    rintro _ ⟨⟩ xs
    change (∀ i, xs 1 i+1 = (xs 0 i+1)+1) ↔ ∀ i, xs 1 i = xs 0 i+1
    simp

private theorem no_projection_test (φ : Language.graph.Formula Unit) (n : ℕ) :
    φ.Realize (M := Fin n → ℤ) (fun _ _ => 1) ↔
      φ.Realize (M := Fin n → ℤ) (fun _ _ => 0) := by
  have eq : successorTranslation n ∘ (fun _ : Unit => fun _ => (0:ℤ)) = (fun _ _ => 1) := by
    funext u i
    change (0:ℤ)+1=1
    decide
  rw [←eq]
  exact StrongHomClass.realize_formula (successorTranslation n) φ

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511095.main) := by
  intro h
  obtain ⟨φ, n, th⟩ := h Language.graph ℤ ℕ sequences finite_projection successorExists
  let z := constant 0 (by decide)
  let o := constant 1 (by decide)
  have yes : successorExists.Realize (fun _ => z) :=
    (realizes_successor z).mpr ⟨o, fun _ => rfl⟩
  have no : ¬ successorExists.Realize (fun _ => o) := by
    intro h
    obtain ⟨w,hw⟩ := (realizes_successor o).mp h
    exact w.property (funext hw)
  obtain ⟨i,hi⟩ := th z
  obtain ⟨j,hj⟩ := th o
  exact no (hj.mpr ((no_projection_test φ n).mpr (hi.mp yes)))
end
