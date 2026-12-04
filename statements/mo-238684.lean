import Mathlib

/-!
# Isometry from a representation to its tensor square

DLN asks whether local regularity forces a unitary representation of the dyadic
symmetric group to embed equivariantly into its Hilbert tensor square.
The group at stage n permutes the binary strings of length n. Its embedding
into the next symmetric group acts on the old string and fixes the new bit.

For a stage group K, an orthonormal Hilbert basis indexed by K × ℕ, with K
acting by left translation on the first index, expresses exactly the stated
hypothesis. Its closed spans at each natural-number index are orthogonal
regular representations. This is the basis description of ℂ[K] tensored
with an infinite-dimensional separable trivial representation. The action
on the Hilbert tensor square is the completion of the ordinary diagonal
action on algebraic tensors.

Original question by DLN, 2016-05-12
https://mathoverflow.net/questions/238684/
-/

namespace OMA.S_mo_238684
noncomputable section
open UniformSpace
open scoped TensorProduct

def embed (X : Type*) : Equiv.Perm X →* Equiv.Perm (X × Bool) where
  toFun g := g.prodCongr (Equiv.refl Bool)
  map_one' := by ext x <;> rfl
  map_mul' _ _ := by ext x <;> rfl

def Bits : ℕ → Type
  | 0 => Unit
  | n+1 => Bits n × Bool

instance bitsFintype : ∀ n, Fintype (Bits n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd _ _ (bitsFintype n) inferInstance

instance bitsDecidableEq : ∀ n, DecidableEq (Bits n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => by
    letI : DecidableEq (Bits n) := bitsDecidableEq n
    exact inferInstanceAs (DecidableEq (Bits n × Bool))

def bitOrigin : (n : ℕ) → Bits n
  | 0 => ()
  | n+1 => (bitOrigin n,false)

instance bitsNonempty (n : ℕ) : Nonempty (Bits n) := ⟨bitOrigin n⟩

abbrev G (n : ℕ) := Equiv.Perm (Bits n)

noncomputable def groupStep (n : ℕ) : G n →* G (n+1) := embed (Bits n)

noncomputable def groupMap (i j : ℕ) (h : i ≤ j) : G i →* G j :=
  Nat.leRecOn (C := fun k => G i →* G k) h (fun {k} f => (groupStep k).comp f) (MonoidHom.id _)

instance : DirectedSystem G (fun i j h => (groupMap i j h : G i → G j)) where
  map_self := by
    intro i x
    rw [groupMap,Nat.leRecOn_self]
    rfl
  map_map := by
    intro k j i h hk x
    have step {r s : ℕ} (hrs : r ≤ s) :
        groupMap r (s+1) (Nat.le_succ_of_le hrs) = (groupStep s).comp (groupMap r s hrs) :=
      Nat.leRecOn_succ hrs _
    induction k, hk using Nat.le_induction with
    | base =>
      have idj : groupMap j j le_rfl = MonoidHom.id _ := Nat.leRecOn_self _
      rw [idj]
      rfl
    | succ t ht ih =>
      rw [step ht,step (h.trans ht)]
      exact congrArg (fun z : G t => groupStep t z) ih

abbrev GroupLimit := DirectLimit G groupMap

def groupStage (i : ℕ) (g : G i) : GroupLimit := ⟦⟨i,g⟩⟧

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable abbrev squareAction (u : H →ₗᵢ[ℂ] H) :=
  TensorProduct.mapIsometry u u

noncomputable def completedSquare (u : H →ₗᵢ[ℂ] H) :
    Completion (H ⊗[ℂ] H) → Completion (H ⊗[ℂ] H) :=
  Completion.map (squareAction u)
end

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H], ¬FiniteDimensional ℂ H →
      ∀ ρ : GroupLimit →* (H ≃ₗᵢ[ℂ] H),
        (∀ n : ℕ, ∃ b : HilbertBasis (G n × ℕ) ℂ H, ∀ (a g : G n) (m : ℕ),
          ρ (groupStage n a) (b (g,m)) = b (a*g,m)) →
        ∃ S : H →ₗᵢ[ℂ] Completion (H ⊗[ℂ] H),
          ∀ g x, S (ρ g x) = completedSquare (ρ g).toLinearIsometry (S x) := by
  sorry

end
end OMA.S_mo_238684
