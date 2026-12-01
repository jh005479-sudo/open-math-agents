import Mathlib

open Finset

namespace StabilizerFaces

/-- The scalar star estimate follows from positivity, including zero trace,
    and the two vanishing odd moments of the flat diagonal-Clifford ensemble. -/
theorem graph_second {ι : Type*} [Fintype ι] (p g : ι → ℝ) (h : ℝ)
    (hh : 0 ≤ h) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hg : ∀ i, 0 ≤ h + g i) (hfirst : ∑ i, p i * g i = 0)
    (hthird : ∑ i, p i * (g i)^3 = 0) : ∑ i, p i * (g i)^2 ≤ h^2 := by
  classical
  by_cases hz : h = 0
  · subst h
    have nonneg : ∀ i, 0 ≤ p i * g i := fun i => mul_nonneg (hp i) (by simpa using hg i)
    have point : ∀ i, p i * g i = 0 := by
      intro i
      have ub := single_le_sum (s := univ) (fun j _ => nonneg j) (mem_univ i)
      rw [hfirst] at ub
      exact le_antisymm ub (nonneg i)
    simp [pow_two, ←mul_assoc, point]
  have pos : 0 ≤ ∑ i, p i * ((h+g i) * (g i-h)^2) := by
    exact sum_nonneg fun i _ => mul_nonneg (hp i) (mul_nonneg (hg i) (sq_nonneg _))
  have eq : (∑ i, p i * ((h+g i) * (g i-h)^2)) =
      (∑ i, p i*(g i)^3) - h*(∑ i, p i*(g i)^2) -
      h^2*(∑ i, p i*g i) + h^3*(∑ i, p i) := by
    simp only [mul_sum, ←sum_add_distrib, ←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [eq,hfirst,hthird,hn] at pos
  by_contra! bad
  have impossible := mul_pos (lt_of_le_of_ne hh (Ne.symm hz)) (sub_pos.mpr bad)
  linarith

/-- For 3/5 ≤ s ≤ 1, the low-Bloch-norm factor is nonnegative. -/
theorem low_factor (s v : ℝ) (hs : 3/5 ≤ s) (ht : s ≤ 1)
    (hv : 0 ≤ v) (root : v^2=s) : 1 ≤ (2-s)*v := by
  have f : s^2-3*s+1 ≤ 0 := by
    nlinarith [mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr ht)]
  have h : 0 ≤ (s-1)*(s^2-3*s+1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) f
  have e : ((2-s)*v)^2-1 = (s-1)*(s^2-3*s+1) := by rw [mul_pow,root]; ring
  have h0 : 0 ≤ (2-s)*v := mul_nonneg (by linarith) hv
  nlinarith [sq_nonneg ((2-s)*v-1)]

/-- The high-Bloch-norm factor used by the qubit reduction. -/
theorem high_factor (v k : ℝ) (hv : 1 ≤ v) (hk : v ≤ k) (rk : k^2=3) :
    0 ≤ v*(v-1)*(2-(k-1)*(v+1)) := by
  have h : 0 ≤ (k-1)*(k-v) := mul_nonneg (by linarith) (by linarith)
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

/-- Final conversion from the scalar trace condition to witness purity. -/
theorem purity_conversion (s t : ℝ) (h : 4*t ≤ 3-s) : (1+s)/2+2*t ≤ 2 := by linarith

/-- A nonnegative random variable with these first three raw moments forces
    the indicated lower bound on the off-diagonal cubic trace. -/
theorem triangle_moments {ι : Type*} [Fintype ι] (p x : ι → ℝ) (v h : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i)
    (one : ∑ i, p i*x i = 1) (two : ∑ i, p i*(x i)^2 = 1+v)
    (three : ∑ i, p i*(x i)^3 = 1+3*v+2*h) : v*(v-1) ≤ 2*h := by
  have pos : 0 ≤ ∑ i, p i * (x i*(x i-(1+v))^2) :=
    sum_nonneg fun i _ => mul_nonneg (hp i) (mul_nonneg (hx i) (sq_nonneg _))
  have eq : (∑ i, p i * (x i*(x i-(1+v))^2)) =
      (∑ i, p i*(x i)^3) - (2*(1+v))*(∑ i, p i*(x i)^2) +
      (1+v)^2*(∑ i, p i*x i) := by
    simp only [mul_sum, ←sum_add_distrib, ←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [eq,one,two,three] at pos
  linarith

end StabilizerFaces

#print axioms StabilizerFaces.graph_second
#print axioms StabilizerFaces.low_factor
#print axioms StabilizerFaces.high_factor
#print axioms StabilizerFaces.purity_conversion

#print axioms StabilizerFaces.triangle_moments
