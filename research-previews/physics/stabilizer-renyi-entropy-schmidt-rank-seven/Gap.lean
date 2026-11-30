import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RankSeven

open scoped BigOperators

/-- A signed dual row may be used when its measured constraint is exact.
For an upper-bound row the multiplier must be nonnegative. -/
theorem dual_bound {R T : Type*} [Fintype R] [Fintype T]
    (x w : T → ℝ) (a : R → T → ℝ) (b coeff : R → ℝ)
    (nonneg : ∀ t, 0 ≤ x t)
    (rows : ∀ r, (∑ t, a r t * x t) = b r ∨
      ((∑ t, a r t * x t) ≤ b r ∧ 0 ≤ coeff r))
    (dominates : ∀ t, w t ≤ ∑ r, coeff r * a r t) :
    (∑ t, w t * x t) ≤ ∑ r, coeff r * b r := by
  calc
    _ ≤ ∑ t, (∑ r, coeff r * a r t) * x t :=
      Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (dominates t) (nonneg t))
    _ = ∑ r, coeff r * ∑ t, a r t * x t := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r _
      rcases rows r with heq | ⟨hle, hpos⟩
      · rw [heq]
      · exact mul_le_mul_of_nonneg_left hle hpos

/-- Five nonnegative gaps a,b,c,e,f have weighted budget at most one; the
polynomial determined by the five residual monomials then adds at most 3/112. -/
theorem uniform_gap (a b c e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hf : 0 ≤ f)
    (budget : a + 2*b + 3*c + 6*e + 7*f ≤ 1) :
    84*f*(f*(a+b)*(b+c)+a*c*e) ≤ 3/112 := by
  let x := a+b
  let y := b+c
  let z := 7*f+6*e
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hsum : x+y+z ≤ 1 := by dsimp [x,y,z]; linarith
  have hac : a*c ≤ x*y := by
    exact mul_le_mul (by dsimp [x]; linarith) (by dsimp [y]; linarith) hc hx
  have hswap := mul_le_mul_of_nonneg_right hac he
  have hswap' := mul_le_mul_of_nonneg_left hswap hf
  have hzz : 49*(f*(f+e)) ≤ z^2 := by
    dsimp [z]
    nlinarith [mul_nonneg hf he, sq_nonneg e]
  have hscale := mul_le_mul_of_nonneg_right hzz (mul_nonneg hx hy)
  have hxy : 4*(x*y) ≤ (x+y)^2 := by nlinarith [sq_nonneg (x-y)]
  have hprod : 4*((x+y)*z) ≤ 1 := by
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ x+y+z) hsum
    nlinarith [sq_nonneg (x+y-z)]
  have hprod' := mul_self_le_mul_self (by positivity : 0 ≤ 4*((x+y)*z)) hprod
  have hxy' := mul_le_mul_of_nonneg_right hxy (sq_nonneg z)
  change 84*f*(f*x*y+a*c*e) ≤ 3/112
  nlinarith only [hswap', hscale, hxy', hprod']

end RankSeven

#print axioms RankSeven.dual_bound
#print axioms RankSeven.uniform_gap
