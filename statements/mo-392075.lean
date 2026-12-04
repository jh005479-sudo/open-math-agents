import Mathlib

/-!
# Continuous open images and the Banach–Mazur game
Source: https://mathoverflow.net/questions/392075/banach-mazur-game-and-mappings

For an arbitrary nonempty topological space, characterize the existence of a
winning strategy for Player II by a continuous mapping representation. The
source spaces in this characterization have a π-base in which every
decreasing sequence has nonempty intersection. The maps are continuous
open surjections. No separation or countability assumption is imposed.
-/
namespace OMA.S_mo_392075
universe u

/-- A move in the Banach–Mazur game is a nonempty open set. -/
structure Move (X : Type u) [TopologicalSpace X] where
  carrier : Set X
  isOpen : IsOpen carrier
  nonempty : carrier.Nonempty

/-- The second player's state can store the entire finite history. -/
structure Strategy (X : Type u) [TopologicalSpace X] where
  State : Type u
  start : State
  next : State → Move X → State
  reply : State → Move X → Move X
  inside : ∀ s U, (reply s U).carrier ⊆ U.carrier

variable {X : Type u} [TopologicalSpace X]

def Strategy.state (σ : Strategy X) (U : ℕ → Move X) : ℕ → σ.State
  | 0 => σ.start
  | n+1 => σ.next (σ.state U n) (U n)

def Strategy.answer (σ : Strategy X) (U : ℕ → Move X) (n : ℕ) : Move X :=
  σ.reply (σ.state U n) (U n)

/-- A legal play alternates I's moves with the responses of the strategy. -/
def Wins (σ : Strategy X) : Prop :=
  ∀ U : ℕ → Move X, (∀ n, (U (n+1)).carrier ⊆ (σ.answer U n).carrier) →
    ∃ x : X, ∀ n, x ∈ (σ.answer U n).carrier

/-- Every descending sequence from this π-base has nonempty intersection. -/
def CompletePiBase (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∃ B : Set (Set Y),
    (∀ V ∈ B, IsOpen V ∧ V.Nonempty) ∧
    (∀ U : Set Y, IsOpen U → U.Nonempty → ∃ V ∈ B, V ⊆ U) ∧
    (∀ A : ℕ → Set Y, (∀ n, A n ∈ B) → (∀ n, A (n+1) ⊆ A n) →
      ∃ y, ∀ n, y ∈ A n)

theorem main : ∀ (X : Type u) [TopologicalSpace X] [Nonempty X],
    (∃ σ : Strategy X, Wins σ) ↔
    ∃ (Y : Type u) (_ : TopologicalSpace Y), CompletePiBase Y ∧
      ∃ f : Y → X, Continuous f ∧ IsOpenMap f ∧ Function.Surjective f := by
  sorry

end OMA.S_mo_392075
