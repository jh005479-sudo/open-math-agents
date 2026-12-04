import Mathlib

/-!
# An exponentially growing point-evaluation norm for unit ridge functions

Source: https://mathoverflow.net/questions/481899/
Contributor: @jh005479-sudo

On the unit square with Lebesgue area we use a single infinite sequence of
nonnegative rectified affine functions. Both the unit normal and the bias
are different for every index. At the fixed corner (1,0), the squared
L² norm of the evaluation representer on the span of the first n functions
is at least 2^n for every positive n. Thus no constant can bound it by Cn
even when the sequence, dimension of the domain and evaluation point are fixed.

Dirk's comment on the original question suggested looking for concentrated
bumps. Here the concentrating functions have precisely the unit-normal
rectified affine form required by the edit. Iosif Pinelis discussed the
dependence of the constant on the family.
-/

open Set MeasureTheory
open scoped unitInterval InnerProductSpace

namespace OMA.S_mo_481899

abbrev Square := I × I

noncomputable def width (i : ℕ) : ℝ := (1/2 : ℝ)^(i+1)

noncomputable def cut (i : ℕ) : ℝ := 1 - width i

noncomputable def height (i : ℕ) : ℝ := Real.sqrt (1 - (cut i)^2)

noncomputable def bias (i : ℕ) : ℝ := -(cut i)^2

noncomputable def ridge (i : ℕ) : C(Square,ℝ) :=
  ⟨fun z => max (cut i * z.1.val - height i * z.2.val + bias i) 0, by fun_prop⟩

def corner : Square := (1,0)

noncomputable abbrev SquareL2 := Lp ℝ 2 (volume : Measure Square)

noncomputable def intoL2 : C(Square,ℝ) →L[ℝ] SquareL2 := ContinuousMap.toLp 2 volume ℝ

noncomputable def space (n : ℕ) : Submodule ℝ SquareL2 :=
  Submodule.span ℝ (range (fun i : Fin n => intoL2 (ridge i.val)))

def reproduces (n : ℕ) (x : Square) (w : SquareL2) : Prop :=
  w ∈ space n ∧ ∀ i : Fin n, ⟪intoL2 (ridge i.val), w⟫_ℝ = ridge i.val x

theorem main :
    (∀ i : ℕ, (cut i)^2 + (-height i)^2 = 1) ∧
    Function.Injective (fun i : ℕ => (cut i, -height i)) ∧ Function.Injective bias ∧
    (∀ i : ℕ, ∀ z : Square, 0 ≤ ridge i z) ∧
    (∀ n : ℕ, LinearIndependent ℝ (fun i : Fin n => intoL2 (ridge i.val))) ∧
    (∀ n : ℕ, ∀ x : Square, ∃! w : SquareL2, reproduces n x w) ∧
    (∀ n : ℕ, ∀ w : SquareL2, reproduces (n+1) corner w → (2:ℝ)^(n+1) ≤ ‖w‖^2) ∧
    (∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ ∃ w : SquareL2, reproduces n corner w ∧ C * n < ‖w‖^2) := by
  sorry

end OMA.S_mo_481899
