import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace BinaryBMV

open scoped BigOperators

/-- Bounds for each fixed spectral-count ensemble. Here x is the normalized
share of the total exponent assigned to the upper energy level. -/
theorem sector_sandwich {ι : Type*} [Fintype ι] (p x : ι → ℝ) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) (hcap : ∀ i, x i ≤ 1) :
    Real.exp (t * ∑ i, p i*x i) ≤ ∑ i, p i*Real.exp (t*x i) ∧
    (∑ i, p i*Real.exp (t*x i)) ≤ 1 - (∑ i, p i*x i) + (∑ i, p i*x i)*Real.exp t := by
  constructor
  · have h := convexOn_exp.map_sum_le (t := Finset.univ)
      (fun i _ => hp i) hsum (fun i _ => Set.mem_univ (t*x i))
    simp only [smul_eq_mul] at h
    calc
      _ = Real.exp (∑ i, p i*(t*x i)) := by
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := h
  · have point (i : ι) : Real.exp (t*x i) ≤ (1-x i)+x i*Real.exp t := by
      have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
        (sub_nonneg.mpr (hcap i)) (hx i) (by ring : 1-x i+x i=1)
      simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm (x i) t] using h
    calc
      _ ≤ ∑ i, p i*((1-x i)+x i*Real.exp t) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i) (hp i)
      _ = ∑ i, (p i + (Real.exp t-1)*(p i*x i)) := by
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, hsum, ← Finset.mul_sum]
        ring

/-- The divided difference of a positive integer power on [l,∞) is at least
its derivative at l. The statement avoids division at a repeated eigenvalue. -/
theorem power_gap (r : ℕ) (l x y : ℝ) (hl : 0 ≤ l) (hlx : l ≤ x) (hxy : x ≤ y) :
    ((r+1 : ℕ) : ℝ) * l^r * (y-x) ≤ y^(r+1)-x^(r+1) := by
  have hx : 0 ≤ x := hl.trans hlx
  have hy : 0 ≤ y := hx.trans hxy
  have hgap : 0 ≤ y-x := sub_nonneg.mpr hxy
  induction r with
  | zero => simp
  | succ r ih =>
      have hterm : 0 ≤ ((r+1 : ℕ) : ℝ) * l^r * (y-x) := by positivity
      calc
        _ = l * (((r+1 : ℕ) : ℝ) * l^r * (y-x)) + l^(r+1) * (y-x) := by
          push_cast
          ring
        _ ≤ y * (y^(r+1)-x^(r+1)) + x^(r+1) * (y-x) :=
          add_le_add (mul_le_mul (hlx.trans hxy) ih hterm hy)
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hlx _) hgap)
        _ = _ := by ring

/-- This is the eigenvalue-pair estimate for the Hilbert–Schmidt commutator
in the quantitative comparison, including both possible eigenvalue orders. -/
theorem power_product (r s : ℕ) (l x y : ℝ) (hl : 0 ≤ l) (hx : l ≤ x) (hy : l ≤ y) :
    ((r+1 : ℕ) : ℝ) * ((s+1 : ℕ) : ℝ) * l^(r+s) * (x-y)^2 ≤
      (x^(r+1)-y^(r+1))*(x^(s+1)-y^(s+1)) := by
  have ordered (u v : ℝ) (hu : l ≤ u) (huv : u ≤ v) :
      ((r+1 : ℕ) : ℝ) * ((s+1 : ℕ) : ℝ) * l^(r+s) * (v-u)^2 ≤
        (v^(r+1)-u^(r+1))*(v^(s+1)-u^(s+1)) := by
    have hg : 0 ≤ v-u := sub_nonneg.mpr huv
    have a := power_gap r l u v hl hu huv
    have b := power_gap s l u v hl hu huv
    have ha : 0 ≤ ((r+1 : ℕ) : ℝ) * l^r * (v-u) := by positivity
    have hb : 0 ≤ ((s+1 : ℕ) : ℝ) * l^s * (v-u) := by positivity
    calc
      _ = (((r+1 : ℕ) : ℝ)*l^r*(v-u)) * (((s+1 : ℕ) : ℝ)*l^s*(v-u)) := by
        rw [pow_add]
        ring
      _ ≤ _ := mul_le_mul a b hb (ha.trans a)
  rcases le_total y x with hyx | hxy
  · exact ordered y x hy hyx
  · convert ordered x y hx hxy using 1 <;> ring

end BinaryBMV
#print axioms BinaryBMV.sector_sandwich
#print axioms BinaryBMV.power_gap
#print axioms BinaryBMV.power_product
