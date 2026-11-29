import research.A138313Sieve
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery

namespace TotientHarmonic
open Finset Filter
open scoped Topology
noncomputable section

theorem div_top {d : Nat} (hd : 0 < d) : Tendsto (fun n : Nat => n/d) atTop atTop := by
  refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b*d,fun n h => ?_⟩
  exact (Nat.le_div_iff_mul_le hd).mpr h

private theorem harmonic_mono : Monotone (fun n : Nat => (harmonic n : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ,Rat.cast_add]
  exact le_add_of_nonneg_right (by positivity)

private theorem harmonic_multiples {d : Nat} (hd : 0 < d) :
    Tendsto (fun n : Nat => (harmonic (d*n):ℝ) - harmonic n) atTop (𝓝 (Real.log d)) := by
  have grows : Tendsto (fun n : Nat => d*n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (by nlinarith)
  have cancel := (Real.tendsto_harmonic_sub_log.comp grows).sub Real.tendsto_harmonic_sub_log
  have limit := cancel.add (tendsto_const_nhds (x := Real.log (d:ℝ)))
  simp only [sub_self, zero_add] at limit
  refine limit.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  dsimp
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hd.ne') (by exact_mod_cast hn)]
  ring

theorem harmonic_gap_limit {d : Nat} (hd : 0 < d) :
    Tendsto (fun n : Nat => (harmonic n:ℝ) - harmonic (n/d)) atTop (𝓝 (Real.log d)) := by
  have lo := (harmonic_multiples hd).comp (div_top hd)
  have inc : Tendsto (fun n : Nat => n/d+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (div_top hd)
  have ups := ((harmonic_multiples hd).comp inc).add
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp inc)
  simp only [add_zero] at ups
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo ups
  · intro n
    exact sub_le_sub_right (harmonic_mono (Nat.mul_div_le n d)) _
  · intro n
    have h : n < d*(n/d+1) := by
      have m:=Nat.mod_lt n hd
      have e:=Nat.mod_add_div n d
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have upper := harmonic_mono h.le
    dsimp
    rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,one_div]
    linarith

theorem harmonic_gap_bound {d : Nat} (hd : 0 < d) (n : Nat) :
    |(harmonic n:ℝ) - harmonic (n/d)| ≤ 1 + Real.log d := by
  rw [abs_of_nonneg (sub_nonneg.mpr (harmonic_mono (Nat.div_le_self ..)))]
  by_cases hz : n = 0
  · subst n
    have pos : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast hd)
    simp only [Nat.zero_div,sub_self]; linarith
  have rel : n < d*(n/d+1) := by
    have m:=Nat.mod_lt n hd
    have e:=Nat.mod_add_div n d
    rw [Nat.mul_add,Nat.mul_one]; omega
  have cast : (n:ℝ) ≤ (d:ℝ)*(↑(n/d)+1) := by exact_mod_cast rel.le
  have ln := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hz) cast
  rw [Real.log_mul (by exact_mod_cast hd.ne') (by positivity)] at ln
  have lower := log_add_one_le_harmonic (n/d)
  push_cast at lower
  linarith [harmonic_le_one_add_log n]

def gap (t d n : Nat) : ℝ := sieveSum t n - sieveSum t (n/d)

theorem gap_step (t d n : Nat) : gap (t+1) d n = gap t d n +
    (if t.Prime then coefficient t * (gap t d (n/t) - gap t d (n/(t*t))) else 0) := by
  simp only [gap,partial_step,Nat.div_div_eq_div_mul]
  by_cases ht : t.Prime
  · simp only [if_pos ht,Nat.mul_comm d t,Nat.mul_comm d (t*t)]
    ring
  · simp [ht]

theorem sieve_gap_limit (t : Nat) {d : Nat} (hd : 0 < d) :
    Tendsto (fun n => gap t d n) atTop (𝓝 (Real.log d)) := by
  induction t with
  | zero => simpa only [gap,start] using harmonic_gap_limit hd
  | succ t ih =>
    by_cases ht : t.Prime
    · have lim := ih.add (((ih.comp (div_top ht.pos)).sub (ih.comp (div_top (Nat.mul_pos ht.pos ht.pos)))).const_mul (coefficient t))
      simpa only [gap_step,if_pos ht,sub_self,mul_zero,add_zero,Function.comp_apply] using lim
    · simpa only [gap_step,if_neg ht,add_zero] using ih

theorem coefficient_nonneg (p : Nat) : 0 ≤ coefficient p := by
  cases p with
  | zero => simp [coefficient]
  | succ p =>
    unfold coefficient
    push_cast
    have : 0 ≤ (p:ℝ) := by positivity
    apply div_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))

private theorem coefficient_sum (k : Nat) :
    ∑ t ∈ range (k+2), coefficient t = 1 - 1 / ((k:ℝ)+1) := by
  induction k with
  | zero => norm_num [Finset.sum_range_succ,coefficient]
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega,Finset.sum_range_succ,ih]
    unfold coefficient
    push_cast
    have h : 0 ≤ (k:ℝ) := by positivity
    rw [show (k:ℝ)+2-1=(k:ℝ)+1 by ring, show (k:ℝ)+1+1=(k:ℝ)+2 by ring]
    field_simp <;> ring

def envelope (t : Nat) := Real.exp (2 * ∑ j ∈ range t, coefficient j)

theorem envelope_le (t : Nat) : envelope t ≤ Real.exp 2 := by
  unfold envelope
  apply Real.exp_le_exp.mpr
  cases t with
  | zero => simp
  | succ t =>
    cases t with
    | zero => norm_num [coefficient]
    | succ k =>
      rw [coefficient_sum]
      have : 0 ≤ 1 / ((k:ℝ)+1) := by positivity
      linarith

theorem sieve_gap_bound (t : Nat) {d : Nat} (hd : 0 < d) (n : Nat) :
    |gap t d n| ≤ envelope t * (1+Real.log d) := by
  induction t generalizing n with
  | zero => simpa [gap,start,envelope] using harmonic_gap_bound hd n
  | succ t ih =>
    let B := envelope t * (1+Real.log d)
    have Bpos : 0 ≤ B := mul_nonneg (Real.exp_pos _).le
      (by have h := Real.log_nonneg (show 1 ≤ (d:ℝ) by exact_mod_cast hd); linarith)
    have hc := coefficient_nonneg t
    have grow : (1+2*coefficient t)*B ≤ envelope (t+1)*(1+Real.log d) := by
      have e : envelope (t+1) = Real.exp (2*coefficient t)*envelope t := by
        simp only [envelope,Finset.sum_range_succ,mul_add,Real.exp_add]; ring
      rw [e,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2*coefficient t)]) Bpos
    apply le_trans _ grow
    rw [gap_step]
    by_cases hp : t.Prime
    · rw [if_pos hp]
      have h : |gap t d (n/t)-gap t d (n/(t*t))| ≤ B+B :=
        (abs_sub _ _).trans (add_le_add (ih _) (ih _))
      calc
        _ ≤ |gap t d n| + |coefficient t*(gap t d (n/t)-gap t d (n/(t*t)))| := abs_add_le .. 
        _ ≤ B + coefficient t*(B+B) := by
          rw [abs_mul,abs_of_nonneg hc]; exact add_le_add (ih _) (mul_le_mul_of_nonneg_left h hc)
        _ = _ := by ring
    · rw [if_neg hp,add_zero]
      exact (ih n).trans (by nlinarith [mul_nonneg hc Bpos])

end
end TotientHarmonic
