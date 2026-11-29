import research.A138313Error
import OMAStatements.S_oeis_a138313
import OMAStatements.S_oeis_a138320

/-! An independent finite-prime-sieve proof for A138313 and A138320, with
uniform truncation and lower bounds for their actual summatory functions.

The asymptotic formula is classical; see H. Helfgott, chapter 6, "The sum
of μ²(n)/φ(n)" (https://webusers.imj-prg.fr/~harald.helfgott/anglais/PartII.pdf).
The existing Left to Solve submissions #94810 and #95083 prove the two
catalog limits using Dirichlet convolution and Euler products. Here each
prime correction acts on a finite harmonic sieve. These corrections give
certified lower estimates at any cutoff and a uniform explicit error. -/
namespace TotientHarmonic
open Finset
noncomputable section

private theorem cumulative_eq (w : Nat → ℝ) (n : Nat) :
    cumulative w n = ∑ k ∈ Icc 1 n, w k := by
  rw [cumulative,Finset.range_eq_Ico,Finset.sum_Ico_add' w 0 n (c := 1)]
  simp only [Nat.zero_add,Finset.Ico_add_one_right_eq_Icc]

theorem catalog_F (n : Nat) : fullSum n = OMA.S_oeis_a138313.F n := by
  rw [fullSum,cumulative_eq]; rfl

theorem catalog_H (n : Nat) : (harmonic n : ℝ) = OMA.S_oeis_a138313.H n := by
  simp only [OMA.S_oeis_a138313.H,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]

theorem catalog_F_rat (n : Nat) : (OMA.S_oeis_a138320.F n : ℝ) = fullSum n := by
  rw [OMA.S_oeis_a138320.F,fullSum,cumulative_eq,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Int.cast_pow,ArithmeticFunction.moebius_sq]
  by_cases h : Squarefree k <;> simp [h]

theorem catalog_H_rat (n : Nat) : (OMA.S_oeis_a138320.H n : ℝ) = harmonic n := by
  simp only [OMA.S_oeis_a138320.H,Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,
    harmonic_eq_sum_Icc,Rat.cast_inv,one_div]

theorem limit_A138313 : type_of% @OMA.S_oeis_a138313.main := by
  simpa only [catalog_F,catalog_H,OMA.S_oeis_a138313.B3MinusGamma] using full_limit

theorem limit_A138320 : type_of% @OMA.S_oeis_a138320.main := by
  simpa only [Rat.cast_sub,catalog_F_rat,catalog_H_rat] using full_limit

theorem uniform_catalog_error {T : Nat} (hT : 2 ≤ T) (n : Nat) :
    0 ≤ OMA.S_oeis_a138313.F n-sieveSum T n ∧
    OMA.S_oeis_a138313.F n-sieveSum T n ≤ 12*Real.exp 2/Real.sqrt ((T-1:Nat):ℝ) := by
  simpa only [catalog_F] using uniform_cutoff hT n

theorem quarter_catalog_gap {n : Nat} (hn : 2 ≤ n) :
    (1/4:ℝ) ≤ OMA.S_oeis_a138313.F n - OMA.S_oeis_a138313.H n := by
  simpa only [catalog_F,catalog_H] using quarter_gap hn

end
end TotientHarmonic
