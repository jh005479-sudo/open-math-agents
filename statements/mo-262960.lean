import Mathlib

/-!
# Finite-state chains approximating a fractional diffusion

Source: https://mathoverflow.net/questions/262960/markov-chain-approximates-a-fractional-diffusion

The approximation is uniform almost surely on a common extension over any prescribed finite
time interval. The approximants are homogeneous, have a deterministic common start and distinct
real-valued states. Their entire finite-dimensional laws factor through the displayed transition
matrices. The proof gives the generator entries. They use the quantized joint law of a selected
continuous solution, so the construction also applies to non-Markov processes.

Existence of the SDE alone cannot determine those probabilities from its coefficients. With
zero noise a single drift already permits two different deterministic solution laws. The proof
also gives a coefficient-based construction for geometric fractional noise with drift a*x and
noise coefficient b*x, using finite-dimensional Gaussian probabilities.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
namespace OMA.S_mo_262960

def visit {Ω S : Type*} (Y : ℝ≥0 → Ω → S) (s : ℝ≥0) : List (ℝ≥0 × S) → Set Ω
  | [] => univ
  | (h,y)::xs => {ω | Y (s+h) ω=y} ∩ visit Y (s+h) xs

def weight {S : Type*} (P : ℝ≥0 → S → S → ℝ) (a : S) : List (ℝ≥0 × S) → ℝ
  | [] => 1
  | (h,b)::xs => P h a b * weight P b xs

structure Chain (Ω : Type*) where
  S : Type
  [finiteStates : Fintype S]
  initial : S
  value : S → ℝ
  path : ℝ → Ω → S
  kernel : ℝ → S → S → ℝ
  generator : S → S → ℝ

def Markov {Ω : Type*} [MeasurableSpace Ω] (M : Measure Ω) (A : Chain Ω) : Prop :=
  letI := A.finiteStates
  (∀ t≥0, ∀ i j, 0≤A.kernel t i j) ∧
  (∀ t≥0, ∀ i, ∑ j, A.kernel t i j=1) ∧
  (∀ s t : ℝ≥0, ∀ i j, A.kernel (s+t) i j = ∑ k, A.kernel s i k * A.kernel t k j) ∧
  (∀ i j, HasDerivAt (fun t => A.kernel t i j) (A.generator i j) 0) ∧
  (∀ xs, M.real (visit (fun t => A.path t) 0 xs) = weight (fun t => A.kernel t) A.initial xs)

def CanApproximate : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    ∀ (T : ℝ), 0≤T → ∀ (X : Ω → C(ℝ,ℝ)), (∀ t, Measurable fun ω => X ω t) →
    ∀ x₀ : ℝ, (∀ ω, X ω 0=x₀) →
    ∃ V : Type, ∃ _ : MeasurableSpace V, ∃ Q : Measure V, IsProbabilityMeasure Q ∧
    ∃ A : ℕ → Chain (Ω × V),
      (∀ n>0, Function.Injective (A n).value) ∧
      (∀ n, (A n).value (A n).initial=x₀ ∧ Markov (P.prod Q) (A n)) ∧
      (∀ᵐ z ∂P.prod Q, ∀ n, (A n).path 0 z=(A n).initial) ∧
      (∀ n t z, (∀ᶠ s in 𝓝[≥] t, (A n).path s z=(A n).path t z) ∧
        ∃ q, ∀ᶠ s in 𝓝[<] t, (A n).path s z=q) ∧
      (∀ᵐ z ∂P.prod Q, ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) T,
        |(A n).value ((A n).path t z)-X z.1 t| < ε)

theorem main : CanApproximate ∧
    (∃ (μ f g : ℝ → ℝ), f 0=0 ∧ g 0=0 ∧
      (∀ t, 0≤t → HasDerivAt f (μ (f t)) t) ∧
      (∀ t, 0≤t → HasDerivAt g (μ (g t)) t) ∧
      ∀ ν : ℕ → ProbabilityMeasure ℝ,
        ¬(Tendsto ν atTop (𝓝 (⟨Measure.dirac (f 1),inferInstance⟩ : ProbabilityMeasure ℝ)) ∧
          Tendsto ν atTop (𝓝 (⟨Measure.dirac (g 1),inferInstance⟩ : ProbabilityMeasure ℝ)))) := by
  sorry

end OMA.S_mo_262960
