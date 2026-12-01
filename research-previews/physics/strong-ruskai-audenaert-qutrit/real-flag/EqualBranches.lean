import Mathlib

open Matrix

namespace RealFlagChannels

/-- A resolution of the environment identity partitions the Choi factor. -/
theorem choi_sum {n e : Type*} [Fintype e] [DecidableEq e]
    (B : Matrix n e ℂ) (P Q R : Matrix e e ℂ) (h : P + Q + R = 1) :
    B * P * B.conjTranspose + B * Q * B.conjTranspose +
      B * R * B.conjTranspose = B * B.conjTranspose := by
  rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add, h,
    Matrix.mul_one]

/-- Equal images of three additive pieces normalize to the original marginal. -/
theorem equal_marginals {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    (m : E →+ F) (x y z : E) (hxy : m x = m y) (hxz : m x = m z) :
    m (3 • x) = m (x + y + z) ∧ m (3 • y) = m (x + y + z) ∧
      m (3 • z) = m (x + y + z) := by
  simp only [map_nsmul, map_add, ← hxy, ← hxz]
  simp [three_nsmul, add_assoc]

/-- A common change of basis preserves the noncommutative three-matrix trace. -/
theorem trace_word {n : Type*} [Fintype n] [DecidableEq n]
    (U V A B C : Matrix n n ℂ) (h : V * U = 1) :
    trace ((U * A * V) * (U * B * V) * (U * C * V)) = trace (A * B * C) := by
  have aux (X Y : Matrix n n ℂ) :
      (U * X * V) * (U * Y * V) = U * (X * Y) * V := by
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc V U, h, Matrix.one_mul]
  rw [aux, aux, Matrix.trace_mul_cycle, h, Matrix.one_mul]

end RealFlagChannels

#print axioms RealFlagChannels.choi_sum
#print axioms RealFlagChannels.equal_marginals
#print axioms RealFlagChannels.trace_word
