import Mathlib

open Finset

namespace StabilizerPurity

/-- Sharp third centered moment of seven reals, in polynomial form.
    Equality is possible for one value b and six values -b/6. -/
theorem seven_centered_cubic (x : Fin 7 → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (center : ∑ j, x j = 0) (size : ∑ j, (x j)^2 = 7*b^2/6) :
    ∑ j, (x j)^3 ≤ (5*b/6) * (7*b^2/6) := by
  have upper (i : Fin 7) : x i ≤ b := by
    have le := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin 7 => (x j + x i / 6)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have expand (j : Fin 7) :
        (x j + x i / 6)^2 = (x j)^2 + (x i/3)*x j + (x i)^2/36 := by ring
    have total : ∑ j, (x j + x i / 6)^2 = 7*b^2/6 + 7*(x i)^2/36 := by
      simp_rw [expand]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, center, size]
      simp
      ring
    rw [total] at le
    nlinarith
  have one (i : Fin 7) :
      (x i)^3 ≤ (2*b/3)*(x i)^2 + (11*b^2/36)*x i + b^3/36 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (upper i)) (sq_nonneg (x i+b/6))]
  have sumle := Finset.sum_le_sum (s := Finset.univ) (fun j _ => one j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    center, size] at sumle
  simp at sumle
  linarith

/-- Conditional ceiling on the leading eigenvalue from the compression inequality. -/
theorem top_cap {l L q : ℝ} (hbase : 2*L^2-2*L-1=0)
    (hpos : 0<L) (hq : 2<q) (hs : l+L<4)
    (hcompression : 8*(l-L)≤2*l^2-L*q-1) : l<L := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs.le),
    mul_pos hpos (sub_pos.mpr hq)]

end StabilizerPurity

#print axioms StabilizerPurity.seven_centered_cubic
#print axioms StabilizerPurity.top_cap
