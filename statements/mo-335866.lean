import Mathlib

/-!
# A reflexive directed-complete partial order isomorphic to its countable power

Source: https://mathoverflow.net/questions/335866/reflexive-object-and-infinite-products

The author specifies that CPO consists of directed-complete partially ordered
sets and monotone functions preserving suprema of nonempty directed sets.
The exponential carries the pointwise order on all Scott-continuous maps.
The product carries the pointwise order on sequences. Both isomorphisms
below are continuous in each direction. The proof constructs a nontrivial
complete lattice satisfying the two isomorphisms simultaneously.
-/

namespace OMA.S_mo_335866

theorem main :
    ∃ (X : Type) (_ : PartialOrder X), Nontrivial X ∧
      (∀ S : Set X, S.Nonempty → DirectedOn (· ≤ ·) S → ∃ x, IsLUB S x) ∧
      (∃ e : X ≃o {f : X → X // ScottContinuous f},
        ScottContinuous e ∧ ScottContinuous e.symm) ∧
      (∃ e : X ≃o (ℕ → X), ScottContinuous e ∧ ScottContinuous e.symm) := by
  sorry

end OMA.S_mo_335866
