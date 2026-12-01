import Mathlib

namespace IonizationThreshold

/-- A sufficiently occupied bounded attractive well opens the removal gap. -/
theorem well_binding (eN eP E₀ E₁ ε occ n : ℝ) (h0 : E₀ ≤ E₁)
    (he : 0 < ε) (hocc : n-1 < occ) (trial : eN ≤ E₀-ε*occ)
    (lower : E₁-ε*(n-1) ≤ eP) : eN < eP := by
  nlinarith [mul_pos he (sub_pos.mpr hocc)]

/-- The extra term in the virial formula is controlled with the same sign for
    arbitrary cutoff derivative, using the lower energy bound. -/
theorem perturbed_kinetic (T V W D E ε n : ℝ) (he : 0 ≤ ε)
    (energy : E = T+V-ε*W) (virial : 2*T+V+ε*D=0)
    (K L : ℝ) (lower : -K-ε*n ≤ E) (error : -L ≤ D+W) :
    T ≤ K+ε*(n+L) := by
  nlinarith [mul_nonneg he (show 0 ≤ D+W+L by linarith)]

/-- Remove two upper errors which both vanish as the positive parameter tends to zero. -/
theorem remove_error (A B : ℝ) (f : ℝ → ℝ)
    (lim : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds B))
    (bound : ∀ ε > 0, A ≤ f ε) : A ≤ B := by
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact bound ε hε

end IonizationThreshold

#print axioms IonizationThreshold.well_binding
#print axioms IonizationThreshold.perturbed_kinetic
#print axioms IonizationThreshold.remove_error
