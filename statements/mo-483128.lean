import Mathlib

/-!
# Unbounded fixed-point index for one continuous interval map

Source: https://mathoverflow.net/questions/483128/is-the-fixed-point-index-bounded

The question asks for a bound with both the compact ANR and its self-map fixed.
It suffices to take the unit interval, itself a finite simplicial complex and a
retract of the real line. An open set is admissible when its frontier has no
fixed point. The three laws used here are weak normalization for a constant map,
homotopy invariance through admissible maps, and finite additivity. These are
standard properties of the Brown–Dold fixed-point index, stated only on the
interval where they are needed. See "An elementary proof of the uniqueness of the
fixed point index", Pacific J. Math. 35 (1970), https://msp.org/pjm/1970/35-3/pjm-v35-n3-p03-p.pdf, for the axiomatic approach.
On an interior interval with nonfixed endpoints, the one-dimensional degree of
the displacement x − f(x) is the difference of the endpoint sign indicators.
The theorem includes this explicit integer calculation as well.
-/

open Set
open scoped unitInterval
namespace OMA.S_mo_483128


def Admissible (f : C(I,I)) (U : Set I) : Prop :=
  IsOpen U ∧ ∀ x ∈ frontier U, f x ≠ x

structure IndexLaws (idx : C(I,I) → Set I → ℤ) : Prop where
  normalized : ∀ (U : Set I) (c : I), IsOpen U → c ∈ U → idx (.const I c) U = 1
  homotopy : ∀ (f g : C(I,I)) (U : Set I) (H : C(I×I,I)), IsOpen U →
    (∀ x, H (0,x) = f x) → (∀ x, H (1,x) = g x) →
    (∀ t, ∀ x ∈ frontier U, H (t,x) ≠ x) → idx f U = idx g U
  additive : ∀ (f : C(I,I)) (n : ℕ) (V : Fin n → Set I),
    (∀ i, Admissible f (V i)) → Pairwise (fun i j => Disjoint (V i) (V j)) →
    Admissible f (⋃ i, V i) → idx f (⋃ i, V i) = ∑ i, idx f (V i)

noncomputable def endpointIndex (f : C(I,I)) (a b : I) : ℤ :=
  (if f b < b then 1 else 0) - (if f a < a then 1 else 0)


theorem main :
    (∃ r : C(ℝ,I), ∀ x : I, r (x:ℝ) = x) ∧
    ∃ (f : C(I,I)) (a b : ℕ → I),
      (∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) ∧
      (∀ i j, i < j → b j < a i) ∧
      (∀ n : ℕ,
        Admissible f (⋃ i : Fin n, Ioo (a i) (b i)) ∧
        (∑ i : Fin n, endpointIndex f (a i) (b i)) = (n:ℤ) ∧
        ∀ idx, IndexLaws idx → idx f (⋃ i : Fin n, Ioo (a i) (b i)) = (n:ℤ)) ∧
      (∀ idx, IndexLaws idx → ∀ M : ℤ, ∃ U : Set I, Admissible f U ∧ M < |idx f U|) := by
  sorry

end OMA.S_mo_483128
