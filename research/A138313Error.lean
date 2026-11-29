import research.A138313Limit

/-! Uniform bounds for the squarefree totient sum. The cutoff T keeps the
prime corrections for p < T and retains the ordinary harmonic weights at the
other primes. The following bounds hold for every integer n. -/
namespace TotientHarmonic
open Finset
noncomputable section

private def tail (k : Nat) := 12 * Real.exp 2 / Real.sqrt (k:ℝ)

private theorem decay_difference {p : Nat} (hp : 2 ≤ p) :
    majorant p ≤ tail (p-1) - tail p := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  let x := Real.sqrt (p:ℝ)
  let y := Real.sqrt ((p:ℝ)-1)
  have pp : 0 < (p:ℝ)-1 := by
    have two : 2 ≤ (p:ℝ) := by exact_mod_cast hp
    linarith
  have xx : x^2 = (p:ℝ) := Real.sq_sqrt pos.le
  have yy : y^2 = (p:ℝ)-1 := Real.sq_sqrt pp.le
  have xp : 0 < x := Real.sqrt_pos.mpr pos
  have yp : 0 < y := Real.sqrt_pos.mpr pp
  have xy : y ≤ x := Real.sqrt_le_sqrt (by linarith)
  have ident : (x-y)*(x+y)=1 := by nlinarith [xx,yy]
  have val : (p:ℝ)^(3/2:ℝ)=x^3 := by
    rw [show (3/2:ℝ)=1+(1/2:ℝ) by norm_num,Real.rpow_add pos,Real.rpow_one,← Real.sqrt_eq_rpow]
    change (p:ℝ)*x = x^3
    calc (p:ℝ)*x = x^2*x := congrArg (fun z => z*x) xx.symm
         _ = _ := by ring
  apply (majorant_decay p).trans
  unfold tail
  rw [Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_one,val]
  change (6*Real.exp 2)*(1/x^3) ≤ 12*Real.exp 2/y-12*Real.exp 2/x
  have bound : y*(x+y) ≤ 2*x^2 := by
    have := mul_le_mul xy (show x+y ≤ 2*x by linarith) (by linarith : 0 ≤ x+y) xp.le
    nlinarith
  have delta : y ≤ 2*x^2*(x-y) := by
    calc y = y*(x+y)*(x-y) := by rw [mul_assoc,mul_comm (x+y),ident,mul_one]
         _ ≤ _ := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr xy)
  have divBound : 1/x^3 ≤ 2/y-2/x := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right delta xp.le]
  calc _ ≤ (6*Real.exp 2)*(2/y-2/x) := mul_le_mul_of_nonneg_left divBound (by positivity)
       _ = _ := by ring

/-- The cutoff can be fixed independently of n. Its certified absolute error
is at most 12 exp(2)/sqrt(T-1), and it always underestimates the full sum. -/
theorem uniform_cutoff {T : Nat} (hT : 2 ≤ T) (n : Nat) :
    0 ≤ fullSum n-sieveSum T n ∧
      fullSum n-sieveSum T n ≤ 12*Real.exp 2/Real.sqrt ((T-1:Nat):ℝ) := by
  refine ⟨(cutoff_error T n).1,?_⟩
  have steps (k : Nat) :
      sieveSum (T+k) n-sieveSum T n ≤ tail (T-1)-tail (T+k-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have b := contribution_bound n (T+k)
      rw [Real.norm_eq_abs,abs_of_nonneg (contribution_nonnegative ..)] at b
      have dec := b.trans (decay_difference (p := T+k) (by omega))
      rw [← Nat.add_assoc,step_contribution,show T+k+1-1=T+k by omega]
      linarith
  have complete : sieveSum (T+(n+1)) n = fullSum n := by
    unfold sieveSum fullSum cumulative
    apply sum_congr rfl
    intro i hi
    exact full_weight (by omega) (by have := mem_range.mp hi; omega)
  have b := steps (n+1)
  rw [complete] at b
  have z : 0 ≤ tail (T+(n+1)-1) := by dsimp [tail]; positivity
  change fullSum n-sieveSum T n ≤ tail (T-1)
  linarith

private theorem gap_at_double (k : Nat) (hk : 0 < k) :
    (1/2:ℝ) ≤ (harmonic (2*k):ℝ)-harmonic k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases zero : k = 0
    · subst k; norm_num [harmonic_succ]
    · have prev := ih (Nat.pos_of_ne_zero zero)
      rw [show 2*(k+1)=(2*k+1)+1 by omega,harmonic_succ,harmonic_succ,harmonic_succ]
      push_cast
      have pos : 0 < (k:ℝ)+1 := by positivity
      have diff : ((2*(k:ℝ)+1)⁻¹) ≥ ((2*(k:ℝ)+1+1)⁻¹) :=
        inv_anti₀ (by positivity) (by linarith)
      have halves : (2*(k:ℝ)+1+1)⁻¹+(2*(k:ℝ)+1+1)⁻¹ = ((k:ℝ)+1)⁻¹ := by
        field_simp; ring
      linarith

/-- A nonasymptotic lower bound, using just the contribution of the prime two. -/
theorem quarter_gap {n : Nat} (hn : 2 ≤ n) : (1/4:ℝ) ≤ fullSum n-harmonic n := by
  have correction : sieveSum 3 n - harmonic n = coefficient 2 *
      ((harmonic (n/2):ℝ)-harmonic ((n/2)/2)) := by
    have two (m : Nat) : sieveSum 2 m = (harmonic m:ℝ) := by
      simp [show 2=0+1+1 by decide,partial_step,start]
    rw [show 3=2+1 by decide,step_contribution,contribution,if_pos Nat.prime_two,gap,two,two,two]; ring
  have positive : 1 ≤ n/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  have half : (1/2:ℝ) ≤ (harmonic (n/2):ℝ)-harmonic ((n/2)/2) := by
    by_cases low : n/2=1
    · rw [low]; norm_num [harmonic_succ]
    · have big : 0 < (n/2)/2 := by omega
      have b := gap_at_double _ big
      have ord : Monotone (fun n : Nat => (harmonic n:ℝ)) := by
        apply monotone_nat_of_le_succ; intro m; rw [harmonic_succ,Rat.cast_add]; exact le_add_of_nonneg_right (by positivity)
      have h := ord (Nat.mul_div_le (n/2) 2)
      linarith
  norm_num [coefficient] at correction
  linarith [(cutoff_error 3 n).1]

end
end TotientHarmonic
