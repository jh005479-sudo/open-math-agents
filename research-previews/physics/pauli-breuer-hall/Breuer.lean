import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BinaryPauliBreuer

open Finset

/-- The two possible nonconstant adjacency eigenvalues from the graph identity. -/
theorem spectral_roots (d x : ℝ) (h : x^2 = d/4*x + d^2/8) :
    x = d/2 ∨ x = -d/4 := by
  have hp : (x - d/2) * (x + d/4) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with h1 | h2
  · left; linarith
  · right; linarith

/-- Testing the graph lower bound and projecting the Gram vector onto constants
    gives the sharp elliptic-quadric bound. The two hypotheses are denominator-cleared. -/
theorem ellipse_ratio (d s t : ℝ) (hd : 2 < d) (hst : s ≤ t)
    (h : 2 * (d^2 + d) * t ≤ (d-2)*(d+1)*d) : 1+s ≤ d/2 := by
  have hd2 : 0 < d*(d+1) := by positivity
  have h1 : (2*t) * (d*(d+1)) ≤ (d-2) * (d*(d+1)) := by nlinarith only [h]
  have h2 := (mul_le_mul_iff_left₀ hd2).mp h1
  linarith

/-- Finite signed Fourier pairing of two laws obeying the elliptic bound. -/
theorem signed_pairing {ι : Type*} (k : Finset ι) (d : ℝ) (hd : 0 < d)
    (f g sign : ι → ℝ) (hs : ∀ x ∈ k, sign x ^ 2 = 1)
    (hf : ∑ x ∈ k, f x ^ 2 ≤ d / 2) (hg : ∑ x ∈ k, g x ^ 2 ≤ d / 2) :
    (∑ x ∈ k, (sign x * f x) * g x) ≤ d / 2 := by
  have hf' : ∑ x ∈ k, (sign x * f x)^2 = ∑ x ∈ k, f x^2 := by
    apply sum_congr rfl
    intro x hx
    rw [mul_pow, hs x hx, one_mul]
  have hcs := sum_mul_sq_le_sq_mul_sq k (fun x => sign x * f x) g
  rw [hf'] at hcs
  have hbound := mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hsq := hcs.trans hbound
  by_contra! hh
  have hp := mul_pos (sub_pos.mpr hh) (add_pos (lt_trans (half_pos hd) hh) (half_pos hd))
  nlinarith only [hp, hsq]

end BinaryPauliBreuer

#print axioms BinaryPauliBreuer.spectral_roots
#print axioms BinaryPauliBreuer.ellipse_ratio
#print axioms BinaryPauliBreuer.signed_pairing
