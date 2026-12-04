import Mathlib

/-!
# Free conservativity, congruence presentations, and multiset difference
Source: https://mathoverflow.net/questions/503708/strong-conservativity-and-extra-structure-in-free-objects
Credit: @jh005479-sudo

Expansions of a generated algebra correspond to congruences on expanded
terms in its generators with the given old equalities and old
representatives of every class. Applying this to the free objects at
every rank gives a criterion for free conservativity. The example is
commutative monoids with monus. The multiset expansion is unique at
every rank. Its equations and the maps preserving monus are identified
explicitly, and a Boolean algebra witnesses a proper subvariety.
-/

namespace OMA.S_mo_503708

universe u

inductive Term (σ : Type u) (arity : σ → ℕ) (X : Type u) : Type u where
  | var (x : X)
  | app (symbol : σ) (args : Fin (arity symbol) → Term σ arity X)

abbrev Operations (σ : Type u) (arity : σ → ℕ) (A : Type u) :=
  (g : σ) → (Fin (arity g) → A) → A

def eval {σ X A : Type u} {a : σ → ℕ} (ops : Operations σ a A) (v : X → A) :
    Term σ a X → A
  | .var x => v x
  | .app g w => ops g (fun j => eval ops v (w j))

def subst {σ X Y : Type u} {a : σ → ℕ} (v : X → Term σ a Y) :
    Term σ a X → Term σ a Y
  | .var x => v x
  | .app g w => .app g (fun j => subst v (w j))

def combined {σ τ A : Type u} {a : σ → ℕ} {b : τ → ℕ}
    (old : Operations σ a A) (extra : Operations τ b A) :
    Operations (σ ⊕ τ) (Sum.elim a b) A
  | .inl g => old g
  | .inr h => extra h

def oldTerm {σ τ X : Type u} {a : σ → ℕ} (b : τ → ℕ) :
    Term σ a X → Term (σ ⊕ τ) (Sum.elim a b) X
  | .var x => .var x
  | .app g w => .app (.inl g) (fun j => oldTerm b (w j))

abbrev Equations (σ : Type u) (a : σ → ℕ) :=
  Set (Term σ a (ULift.{u} ℕ) × Term σ a (ULift.{u} ℕ))

def Models {σ A : Type u} {a : σ → ℕ} (ops : Operations σ a A) (E : Equations σ a) : Prop :=
  ∀ e ∈ E, ∀ v, eval ops v e.1 = eval ops v e.2

/-- A congruence on expanded terms describes a presentation with the prescribed
old reduct when it gives precisely the old equalities on old terms and every
class has an old representative. -/
structure Presents {σ τ X A : Type u} {a : σ → ℕ} {b : τ → ℕ}
    (old : Operations σ a A) (gen : X → A) (E : Equations (σ ⊕ τ) (Sum.elim a b))
    (R : Term (σ ⊕ τ) (Sum.elim a b) X → Term (σ ⊕ τ) (Sum.elim a b) X → Prop) : Prop where
  equiv : Equivalence R
  compat : ∀ g s t, (∀ j, R (s j) (t j)) → R (.app g s) (.app g t)
  laws : ∀ e ∈ E, ∀ v, R (subst v e.1) (subst v e.2)
  faithful : ∀ s t, R (oldTerm b s) (oldTerm b t) ↔ eval old gen s = eval old gen t
  total : ∀ t, ∃ s, R t (oldTerm b s)


structure MonusLaws {A : Type u} (z : A) (add sub : A → A → A) : Prop where
  self : ∀ x, sub x x=z
  zero : ∀ x, sub z x=z
  balance : ∀ x y, add x (sub y x)=add y (sub x y)
  iter : ∀ x y w, sub (sub x y) w=sub x (add y w)


universe v
inductive BagTerm (V : Type u) where
  | zero
  | var (i : V)
  | plus (s t : BagTerm V)
  | minus (s t : BagTerm V)

def bagEval {V : Type u} {A : Type v} [Zero A] [Add A] [Sub A]
    (v : V → A) : BagTerm V → A
  | .zero => 0
  | .var i => v i
  | .plus s t => bagEval v s + bagEval v t
  | .minus s t => bagEval v s - bagEval v t


theorem main :
    (∀ {σ τ X A : Type u} {a : σ → ℕ} {b : τ → ℕ}
       (old : Operations σ a A) (gen : X → A), Function.Surjective (eval old gen) →
       ∀ E : Equations (σ ⊕ τ) (Sum.elim a b),
       ((∃ extra : Operations τ b A, Models (combined old extra) E) ↔
         ∃ R, Presents old gen E R) ∧
       ∀ R, Presents old gen E R ↔ ∃! extra : Operations τ b A,
         Models (combined old extra) E ∧ ∀ s t, R s t ↔
         eval (combined old extra) gen s = eval (combined old extra) gen t) ∧
    (∀ (I B : Type u) [AddCommMonoid B] (v : I → B), ∃! f : (I →₀ ℕ) →+ B,
       ∀ i, f (Finsupp.single i 1)=v i) ∧
    (∀ I : Type u, ∃! sub : (I →₀ ℕ) → (I →₀ ℕ) → (I →₀ ℕ),
       MonusLaws 0 (·+·) sub) ∧
    (∀ (I : Type u) [Nonempty I] (V : Type u) (s t : BagTerm V),
       (∀ v : V → I →₀ ℕ, bagEval v s=bagEval v t) ↔
       (∀ v : V → ℕ, bagEval v s=bagEval v t)) ∧
    (∀ (I J : Type u) (f : (I →₀ ℕ) →+ (J →₀ ℕ)),
       (∀ x y, f (x-y)=f x-f y) ↔
       ∀ i k : I, i ≠ k → ∀ j : J, f (Finsupp.single i 1) j=0 ∨ f (Finsupp.single k 1) j=0) ∧
    (∃ f : (Bool →₀ ℕ) →+ (Unit →₀ ℕ), (∀ i, f (Finsupp.single i 1)=Finsupp.single () 1) ∧
       ¬ ∀ x y, f (x-y)=f x-f y) ∧
    (∀ (I : Type u) (x y z : I →₀ ℕ), (x+z)-(y+z)=x-y) ∧
    (Std.Associative Bool.or ∧ Std.Commutative Bool.or ∧
       (∀ x, Bool.or false x=x) ∧ MonusLaws false Bool.or (fun x y => x && !y) ∧
       ∃ x y z : Bool, ((x || z) && !(y || z)) ≠ (x && !y)) := by
  sorry

end OMA.S_mo_503708
