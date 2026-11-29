import research.A138313Harmonic

namespace TotientHarmonic
open Finset Filter
open scoped Topology
noncomputable section

def contribution (n p : Nat) : ℝ :=
  if p.Prime then coefficient p * gap p p (n/p) else 0
def majorant (p : Nat) : ℝ :=
  if p.Prime then coefficient p * Real.exp 2 * (1+Real.log p) else 0
def limitingTerm (p : Nat) : ℝ := if p.Prime then coefficient p * Real.log p else 0
def fullSum (n : Nat) := cumulative (fun k => if Squarefree k then 1/(k.totient:ℝ) else 0) n

theorem reaches_full (n : Nat) : sieveSum (n+1) n = fullSum n := by
  unfold sieveSum fullSum cumulative
  apply sum_congr rfl
  intro i hi
  exact full_weight (by omega) (by have := mem_range.mp hi; omega)

theorem step_contribution (t n : Nat) :
    sieveSum (t+1) n = sieveSum t n + contribution n t := by
  simp only [partial_step,contribution,gap,Nat.div_div_eq_div_mul]

theorem telescoping (t n : Nat) :
    sieveSum t n = (harmonic n:ℝ) + ∑ p ∈ range t, contribution n p := by
  induction t with
  | zero => simp [start]
  | succ t ih => rw [step_contribution,ih,sum_range_succ]; ring

theorem weight_nonnegative (P : Finset Nat) (primes : ∀ p ∈ P, Nat.Prime p) (n : Nat) :
    0 ≤ weight P n := by
  unfold weight
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.prod_nonneg
  intro p hp
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast (primes p hp).one_le
  unfold factor
  split_ifs <;> positivity

theorem sieve_monotone (t : Nat) : Monotone (sieveSum t) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [sieveSum,cumulative,Finset.sum_range_succ,le_add_iff_nonneg_right]
  exact weight_nonnegative _ (fun _ h => (mem_filter.mp h).2) _

theorem contribution_nonnegative (n p : Nat) : 0 ≤ contribution n p := by
  unfold contribution
  split_ifs with h
  · exact mul_nonneg (coefficient_nonneg p) (sub_nonneg.mpr (sieve_monotone p (Nat.div_le_self ..)))
  · exact le_rfl

theorem contribution_bound (n p : Nat) : ‖contribution n p‖ ≤ majorant p := by
  by_cases hp : p.Prime
  · simp only [contribution,majorant,if_pos hp,Real.norm_eq_abs,abs_mul,abs_of_nonneg (coefficient_nonneg p)]
    have valid : 0 ≤ 1+Real.log (p:ℝ) := by
      have := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hp.one_le); linarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sieve_gap_bound _ hp.pos _).trans
      (mul_le_mul_of_nonneg_right (envelope_le p) valid)) (coefficient_nonneg p)
  · simp [contribution,majorant,hp]

theorem majorant_decay (p : Nat) : majorant p ≤ (6*Real.exp 2)*(1/(p:ℝ)^(3/2:ℝ)) := by
  by_cases prime : p.Prime
  · rw [majorant,if_pos prime]
    have two : 2 ≤ (p:ℝ) := by exact_mod_cast prime.two_le
    have pos : 0 < (p:ℝ) := by linarith
    have hp : 0 ≤ (p:ℝ)^(1/2:ℝ) := Real.rpow_nonneg pos.le _
    have half : 1 ≤ (p:ℝ)^(1/2:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have logbound := Real.log_le_rpow_div pos.le (show 0 < (1/2:ℝ) by norm_num)
    have logle : 1+Real.log (p:ℝ) ≤ 3*(p:ℝ)^(1/2:ℝ) := by linarith
    have cle : coefficient p ≤ 2/(p:ℝ)^2 := by
      unfold coefficient; apply (div_le_div_iff₀ (mul_pos pos (by linarith)) (sq_pos_of_pos pos)).mpr; nlinarith
    have convert : (p:ℝ)^(1/2:ℝ)*(p:ℝ)^(3/2:ℝ) = (p:ℝ)^2 := by
      rw [← Real.rpow_add pos]; norm_num
    calc
      coefficient p*Real.exp 2*(1+Real.log p) ≤ (2/(p:ℝ)^2)*Real.exp 2*(3*(p:ℝ)^(1/2:ℝ)) := by
        gcongr
      _ = (6*Real.exp 2)*(1/(p:ℝ)^(3/2:ℝ)) := by
        field_simp
        linear_combination 6*convert
  · simp only [majorant,if_neg prime]
    positivity

theorem summable_majorant : Summable majorant := by
  have series := (Real.summable_one_div_nat_rpow.mpr (show 1 < (3/2:ℝ) by norm_num)).mul_left (6*Real.exp 2)
  exact Summable.of_nonneg_of_le (fun p => (norm_nonneg _).trans (contribution_bound 0 p)) majorant_decay series

theorem column_limit (p : Nat) :
    Tendsto (fun n => contribution n p) atTop (𝓝 (limitingTerm p)) := by
  by_cases prime : p.Prime
  · simpa only [contribution,limitingTerm,if_pos prime,Function.comp_apply] using
      ((sieve_gap_limit p prime.pos).comp (div_top prime.pos)).const_mul (coefficient p)
  · simp [contribution,limitingTerm,prime]

theorem contribution_vanishes {p n : Nat} (less : n < p) : contribution n p = 0 := by
  simp [contribution,gap,Nat.div_eq_of_lt less,sieveSum,cumulative]

theorem all_contributions (n : Nat) : fullSum n - harmonic n = ∑' p, contribution n p := by
  rw [← reaches_full,telescoping,tsum_eq_sum (s := range (n+1))]
  · ring
  · intro p hp
    exact contribution_vanishes (by have h : ¬ p < n+1 := fun h => hp (mem_range.mpr h); omega)

/-- Truncation at any finite cutoff T gives a certified lower and upper
enclosure uniform in n, by summing the majorants for all omitted indices. -/
theorem cutoff_error (T n : Nat) :
    0 ≤ fullSum n - sieveSum T n ∧
      fullSum n - sieveSum T n ≤ ∑' p : Nat, if T ≤ p then majorant p else 0 := by
  let rest := fun p : Nat => if T ≤ p then contribution n p else 0
  have sumRest : Summable rest := by
    apply Summable.of_nonneg_of_le (fun p => by dsimp [rest]; split_ifs <;> first | apply contribution_nonnegative | rfl) _ summable_majorant
    intro p
    have b := contribution_bound n p
    rw [Real.norm_eq_abs,abs_of_nonneg (contribution_nonnegative n p)] at b
    dsimp [rest]; split_ifs <;> first | exact b | exact (contribution_nonnegative n p).trans b
  have hfin (p : Nat) : contribution n p = ((range T : Finset Nat) : Set Nat).indicator (contribution n) p + rest p := by
    by_cases h : p < T
    · simp [Set.indicator_apply,rest,h,not_le.mpr h]
    · simp [Set.indicator_apply,rest,h,le_of_not_gt h]
  have sumFin : Summable (((range T : Finset Nat) : Set Nat).indicator (contribution n)) := by
    have allSum : Summable (contribution n) := Summable.of_norm_bounded summable_majorant (contribution_bound n)
    exact allSum.indicator _
  have eq : fullSum n - sieveSum T n = ∑' p, rest p := by
    have h := all_contributions n
    simp_rw [hfin] at h
    rw [sumFin.tsum_add sumRest,← sum_eq_tsum_indicator] at h
    rw [telescoping]
    linarith
  rw [eq]
  refine ⟨tsum_nonneg (fun p => by dsimp [rest]; split_ifs <;> first | apply contribution_nonnegative | rfl),?_⟩
  have sb : Summable (fun p : Nat => if T ≤ p then majorant p else 0) := by
    apply (summable_majorant.indicator {p | T ≤ p}).congr
    intro p; by_cases h : T ≤ p <;> simp [Set.indicator_apply,h]
  apply sumRest.tsum_le_tsum _ sb
  intro p
  dsimp [rest]; split_ifs
  · simpa only [Real.norm_eq_abs,abs_of_nonneg (contribution_nonnegative n p)] using contribution_bound n p
  · rfl

theorem full_limit : Tendsto (fun n => fullSum n-(harmonic n:ℝ)) atTop
    (𝓝 (∑' p : Nat.Primes, Real.log (p:ℝ)/((p:ℝ)*((p:ℝ)-1)))) := by
  have L := tendsto_tsum_of_dominated_convergence summable_majorant column_limit
    (Filter.Eventually.of_forall fun n p => contribution_bound n p)
  have z : (∑' p : Nat.Primes, Real.log (p:ℝ)/((p:ℝ)*((p:ℝ)-1))) = ∑' p : Nat, limitingTerm p := by
    apply (_root_.tsum_subtype ({n : Nat | n.Prime} : Set Nat)
      (fun n : Nat => Real.log (n:ℝ)/((n:ℝ)*((n:ℝ)-1)))).trans
    apply tsum_congr
    intro p
    by_cases hp : p.Prime <;> simp [limitingTerm,coefficient,hp,Set.indicator_apply,div_eq_mul_inv,mul_comm]
  rw [z]
  simpa only [all_contributions] using L

end
end TotientHarmonic
