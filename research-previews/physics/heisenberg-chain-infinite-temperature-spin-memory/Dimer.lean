import Mathlib

namespace SpinMemoryDimer

open Matrix

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def A (d : ℝ) : M := !![d, 1; 1, -d]
def Z : M := !![1, 0; 0, -1]
def F (d : ℝ) : M := !![1, -d; -d, -1]

/-- Squared gap of the antiparallel two-spin block. Its Hamiltonian is A/2. -/
theorem A_square (d : ℝ) : A d * A d = (1 + d ^ 2) • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Scaled decomposition into a commuting and an oscillating part. -/
theorem split (d : ℝ) : (1 + d ^ 2) • Z = d • A d + F d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, F, Z] <;> ring

theorem anticommute (d : ℝ) : A d * F d + F d * A d = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, F]

theorem oscillating_norm (d : ℝ) : F d * F d = (1 + d ^ 2) • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [F, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end SpinMemoryDimer

#print axioms SpinMemoryDimer.A_square
#print axioms SpinMemoryDimer.split
#print axioms SpinMemoryDimer.anticommute
#print axioms SpinMemoryDimer.oscillating_norm
