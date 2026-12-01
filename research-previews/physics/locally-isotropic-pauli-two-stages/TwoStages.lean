import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CovariantPauliTwoStages
open Finset

/-- The local-purity bound used to detect the three-qubit single-stage example. -/
theorem correlation_bound {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (ha : ∑ i ∈ s, (a i)^2 ≤ d) (hb : ∑ i ∈ s, (b i)^2 ≤ d) :
    (∑ i ∈ s, |a i * b i|) ≤ d := by
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun i => |a i|) (fun i => |b i|)
  simp only [sq_abs, ← abs_mul] at hcs
  have hprod := mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) hd
  have h : (∑ i ∈ s, |a i * b i|)^2 ≤ d*d := hcs.trans hprod
  by_contra! hh
  have hpos := mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hd hh) hd)
  nlinarith only [h, hpos]

/-- The graph weight and all residual product weights sum to one after division by k. -/
theorem residual_mass {ι : Type*} (s : Finset ι) (u g : ι → ℝ)
    (k t : ℝ) (hk : 0 < k) (hu : ∑ i ∈ s, u i = k) (hg : ∑ i ∈ s, g i = k) :
    t + (∑ i ∈ s, (u i - t * g i)) / k = 1 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu, hg]
  field_simp
  ring

/-- Cleared-denominator positivity when one stabilizer character correction is used. -/
theorem residual_nonneg (d g u v : ℝ) (hv : 0 < v) (h : u*g ≤ d*v) :
    0 ≤ d-u/v*g := by
  have h1 : u/v*g = (u*g)/v := by ring
  rw [h1]
  exact sub_nonneg.mpr ((div_le_iff₀ hv).mpr h)

end CovariantPauliTwoStages

#print axioms CovariantPauliTwoStages.correlation_bound
#print axioms CovariantPauliTwoStages.residual_mass
#print axioms CovariantPauliTwoStages.residual_nonneg
