import Mathlib

/-!
# Weak continuity in time of regular conditional probabilities

Source: https://mathoverflow.net/questions/69811/weak-continuity-of-regular-conditional-probabilities-in-time

The question asks whether conditioning a real càdlàg process on the observed level at time
t can give terminal conditional distributions weakly continuous in t, assuming densities.
The time horizon is 2. Conditioning is preterminal because conditioning on the
terminal observation gives a point mass. The equality of joint measures in
`Regular` is the defining disintegration property. `ProbabilityMeasure ℝ`
carries Mathlib's topology of weak convergence. The counterexample also has a
right-continuous natural filtration: up to the horizon every past observation is a
measurable function of the current one, and the entire observation map stays
unchanged for a right-hand interval. Usual completion preserves conditional
probabilities up to almost-sure equality.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace OMA.S_mo_69811


abbrev Markov := {K : Kernel ℝ ℝ // IsMarkovKernel K}
def lawValue (K : Markov) (x : ℝ) : ProbabilityMeasure ℝ :=
  ⟨K.1 x, by letI := K.2; infer_instance⟩
def Regular (μ : Measure (ℝ × ℝ)) (X : ℝ → ℝ × ℝ → ℝ) (K : ℝ → Markov) : Prop :=
  ∀ t ∈ Ico (0:ℝ) 2, μ.map (fun w => (X t w,X 2 w)) = μ.map (X t) ⊗ₘ (K t).1


theorem main :
    ∃ (μ : Measure (ℝ × ℝ)) (X : ℝ → ℝ × ℝ → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ t, Measurable (X t)) ∧
      (∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t ∧
        ∃ l, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 l)) ∧
      (∀ t < 2, ∀ s ≤ t, ∃ g : ℝ → ℝ, Measurable g ∧ X s = g ∘ X t) ∧
      (∀ t < 2, ∃ r > t, ∀ s ∈ Icc t r, X s = X t) ∧
      μ.map (X 2) ≪ volume ∧ (∀ t < 2, μ.map (X t) ≪ volume) ∧
      μ.map (X 0) = volume.restrict (Ioo 0 1) ∧
      (∃ K, Regular μ X K ∧ ∀ t ∈ Ico (0:ℝ) 2, ∀ x, (K t).1 x ≪ volume) ∧
      (∀ K, Regular μ X K →
        (∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),
          ¬ ContinuousAt (fun t => lawValue (K t) x) 1) ∧
        (∀ᵐ w ∂μ, ¬ ContinuousAt (fun t => lawValue (K t) (X t w)) 1)) := by
  sorry

end OMA.S_mo_69811
