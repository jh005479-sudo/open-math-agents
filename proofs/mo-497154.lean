import OMAStatements.S_mo_497154
import Mathlib

/-!
Andrej Leško asked in 2025 whether almost every integer has more primes
occurring exactly once than primes occurring at least twice. Aleksei Kulikov
gave the normal-order explanation in the comments; Sudharsan Rajendiran
registered the question. We give a self-contained finite second-moment proof.
The only asymptotic input concerning primes is divergence of their reciprocals.
-/

open Finset
namespace PrimeMultiplicity
open OMA.S_mo_497154

def heavy (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
def light (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => n.factorization p = 1)

private theorem factors_prod (s : Finset ℕ) (e : ℕ → ℕ)
    (h : ∀ p ∈ s, Nat.Prime p ∧ e p ≠ 0) :
    (∏ p ∈ s, p ^ e p).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs (q : ℕ) (hq : q ∈ s) := h q (Finset.mem_insert_of_mem hq)
    have ha := h p (Finset.mem_insert_self p s)
    have hprod : ∏ q ∈ s, q ^ e q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hs q hq).1.ne_zero
    rw [Finset.prod_insert hp, Nat.primeFactors_mul (pow_ne_zero _ ha.1.ne_zero) hprod,
      Nat.primeFactors_prime_pow ha.2 ha.1, ih hs, Finset.singleton_union]

theorem factors_heavy (n : ℕ) : (pp n).primeFactors = heavy n := by
  unfold pp heavy
  apply factors_prod
  intro p hp
  obtain ⟨h, he⟩ := Finset.mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors h, by omega⟩

theorem factors_light (n : ℕ) : (sqf n).primeFactors = light n := by
  have h := factors_prod (light n) (fun _ => 1) (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, by decide⟩)
  simpa [sqf, light] using h

theorem count_split (n : ℕ) : (heavy n).card + (light n).card = n.primeFactors.card := by
  have h : n.primeFactors.filter (fun p => ¬2 ≤ n.factorization p) = light n := by
    ext p
    simp only [light, Finset.mem_filter]
    constructor <;> rintro ⟨hp, he⟩
    · have hp' := Nat.mem_primeFactors.mp hp
      have ha := (hp'.1.dvd_iff_one_le_factorization hp'.2.2).mp hp'.2.1
      exact ⟨hp, by omega⟩
    · exact ⟨hp, by omega⟩
  rw [← h, heavy]
  exact Finset.card_filter_add_card_filter_not _

abbrev PrimeIndex := {p : ℕ // p.Prime}

def divInd (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

def picked (s : Finset PrimeIndex) (n : ℕ) : ℝ := ∑ p ∈ s, divInd p.val n

noncomputable def weight (s : Finset PrimeIndex) : ℝ := ∑ p ∈ s, (1 : ℝ) / p.val

theorem picked_le (s : Finset PrimeIndex) {n : ℕ} (hn : n ≠ 0) :
    picked s n ≤ (heavy n).card + (light n).card := by
  rw [← Nat.cast_add, count_split]
  unfold picked divInd
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
    (fun (p : PrimeIndex) hp => p.property.mem_primeFactors (Finset.mem_filter.mp hp).2 hn)
    (fun _ _ _ _ he => Subtype.ext he)

theorem divInd_nonneg (d n : ℕ) : 0 ≤ divInd d n := by
  unfold divInd
  split <;> norm_num

theorem sum_divInd (N d : ℕ) :
    ∑ i ∈ Finset.range N, divInd d (i + 1) = (N / d : ℕ) := by
  simp [divInd, Nat.card_multiples]

theorem heavy_point {n N : ℕ} (hn : n ≠ 0) (hN : n ≤ N) :
    ((heavy n).card : ℝ) ≤ ∑ p ∈ Finset.range (N+1), divInd (p^2) n := by
  unfold divInd
  rw [Finset.sum_boole]
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_of_mem_primeFactors hp; omega),
    ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn).mpr he⟩

noncomputable def squareMass : ℝ := ∑' k : ℕ, 1 / (k : ℝ)^2

theorem average_heavy (N : ℕ) :
    ∑ i ∈ Finset.range N, ((heavy (i+1)).card : ℝ) ≤ N * squareMass := by
  calc
    _ ≤ ∑ i ∈ Finset.range N, ∑ p ∈ Finset.range (N+1), divInd (p^2) (i+1) :=
      Finset.sum_le_sum fun i hi => heavy_point (by omega) (Finset.mem_range.mp hi)
    _ = ∑ p ∈ Finset.range (N+1), ((N / p^2 : ℕ) : ℝ) := by
      rw [Finset.sum_comm]; simp only [sum_divInd]
    _ ≤ ∑ p ∈ Finset.range (N+1), (N : ℝ) * (1 / (p : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro p _
      calc
        _ ≤ (N : ℝ) / ((p^2 : ℕ) : ℝ) := Nat.cast_div_le
        _ = _ := by push_cast; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _ (fun k _ => by positivity)

end PrimeMultiplicity

open Finset
namespace PrimeMultiplicity

theorem weight_nonneg (s : Finset PrimeIndex) : 0 ≤ weight s := by
  unfold weight
  positivity

private theorem floor_lower (N : ℕ) (p : PrimeIndex) :
    (N : ℝ) * (1 / p.val) - 1 ≤ (N / p.val : ℕ) := by
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have h : (N : ℝ) ≤ p.val * (((N / p.val : ℕ) : ℝ) + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ N p.property.pos).le
  have h' : (N : ℝ) / p.val ≤ ((N / p.val : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [h]
  linarith [show (N : ℝ) * (1 / p.val) = N / p.val by ring]

theorem first_moment (s : Finset PrimeIndex) (N : ℕ) :
    (N : ℝ) * weight s - s.card ≤ ∑ i ∈ Finset.range N, picked s (i+1) := by
  unfold picked weight
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [sum_divInd]
  calc
    _ = ∑ p ∈ s, ((N : ℝ) * (1 / p.val) - 1) := by simp [Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum fun p _ => floor_lower N p

private theorem pair_moment (p q : PrimeIndex) (N : ℕ) :
    ∑ i ∈ Finset.range N, divInd p.val (i+1) * divInd q.val (i+1) ≤
      (N : ℝ) * ((1 / (p.val : ℝ)) * (1 / (q.val : ℝ)) +
        (if p=q then 1 / (p.val : ℝ) else 0)) := by
  by_cases h : p = q
  · subst q
    have h' (i : ℕ) : divInd p.val i * divInd p.val i = divInd p.val i := by
      unfold divInd; split <;> norm_num
    simp only [h', sum_divInd, if_true]
    calc
      _ ≤ (N : ℝ) / p.val := Nat.cast_div_le
      _ ≤ _ := by
        have hp : 0 ≤ (N : ℝ) * ((1 / (p.val : ℝ)) * (1 / (p.val : ℝ))) := by positivity
        linarith [show (N : ℝ) * (1 / p.val) = N / p.val by ring]
  · have hc := (Nat.coprime_primes p.property q.property).mpr (fun he => h (Subtype.ext he))
    have h' (i : ℕ) : divInd p.val i * divInd q.val i = divInd (p.val*q.val) i := by
      unfold divInd
      have iff : p.val*q.val ∣ i ↔ p.val ∣ i ∧ q.val ∣ i :=
        ⟨fun hd => ⟨dvd_trans (dvd_mul_right _ _) hd, dvd_trans (dvd_mul_left _ _) hd⟩,
         fun hd => hc.mul_dvd_of_dvd_of_dvd hd.1 hd.2⟩
      by_cases hp : p.val ∣ i <;> by_cases hq : q.val ∣ i <;> simp [iff, hp, hq]
    simp only [h', sum_divInd, if_neg h, add_zero]
    calc
      _ ≤ (N : ℝ) / ((p.val*q.val : ℕ) : ℝ) := Nat.cast_div_le
      _ = _ := by push_cast; simp [div_eq_mul_inv, mul_comm]

theorem second_moment (s : Finset PrimeIndex) (N : ℕ) :
    ∑ i ∈ Finset.range N, (picked s (i+1))^2 ≤ N * ((weight s)^2 + weight s) := by
  classical
  let k (i : ℕ) (p q : PrimeIndex) := divInd p.val (i+1) * divInd q.val (i+1)
  have h (i : ℕ) : (picked s (i+1))^2 = ∑ p ∈ s, ∑ q ∈ s, k i p q := by
    simp only [k, picked, sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    exact mul_comm ..
  simp_rw [h]
  calc
    _ = ∑ p ∈ s, ∑ q ∈ s, ∑ i ∈ Finset.range N, k i p q := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ s, ∑ q ∈ s, (N : ℝ) * ((1 / (p.val : ℝ)) * (1 / (q.val : ℝ)) +
            (if p=q then 1 / (p.val : ℝ) else 0)) :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => pair_moment p q N
    _ = _ := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [weight, sq, Finset.sum_mul]

theorem variance_bound (s : Finset PrimeIndex) (N : ℕ) :
    ∑ i ∈ Finset.range N, (picked s (i+1) - weight s)^2 ≤
    N * weight s + 2 * weight s * s.card := by
  let μ := weight s
  have h (i : ℕ) :
      (picked s (i+1) - μ)^2 = (picked s (i+1))^2 - 2*μ*picked s (i+1) + μ^2 := by ring
  change (∑ i ∈ Finset.range N, (picked s (i+1)-μ)^2) ≤ _
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (first_moment s N) (show 0 ≤ 2 * weight s by
    have := weight_nonneg s; positivity)
  have h₂ := second_moment s N
  dsimp [μ]
  linarith

end PrimeMultiplicity

open Finset Filter
namespace PrimeMultiplicity
open OMA.S_mo_497154

private abbrev good (n : ℕ) : Prop := (heavy n).card < (light n).card

private theorem counted (N : ℕ) :
    ((Finset.range N).filter (fun i => good (i+1))).card = cnt N := by
  unfold cnt
  simp_rw [factors_heavy, factors_light]
  apply Finset.card_bij (fun i _ => i + 1)
  · intro i hi
    obtain ⟨hi, hg⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hi
    have hn : i ≠ 0 := by
      rintro rfl
      simp [good, heavy, light] at hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hg⟩
  · intro _ _ _ _ h; omega
  · intro n hn
    obtain ⟨hn,hg⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
    have he : n-1+1=n := by omega
    refine ⟨n-1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, he⟩
    simpa only [he] using hg

private theorem bad_mass (N : ℕ) :
    (∑ i ∈ range N, (if good (i+1) then (0 : ℝ) else 1)) = N - cnt N := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun i => good (i+1))
  rw [counted, Finset.card_range] at h
  have he : ∑ i ∈ range N, (if good (i+1) then (0:ℝ) else 1) =
      (((Finset.range N).filter (fun i => ¬good (i+1))).card : ℝ) := by
    simpa only [ite_not] using Finset.sum_boole (R := ℝ) (fun i => ¬good (i+1)) (range N)
  rw [he]
  have hh : (cnt N : ℝ) + (((Finset.range N).filter (fun i => ¬good (i+1))).card : ℝ) = N := by exact_mod_cast h
  linarith

private theorem point_error (s : Finset PrimeIndex) (i : ℕ) :
    (weight s)^2 * (if good (i+1) then (0:ℝ) else 1) ≤
      4 * weight s * ((heavy (i+1)).card : ℝ) + 4 * (picked s (i+1) - weight s)^2 := by
  let μ := weight s
  let X := picked s (i+1)
  let H : ℝ := (heavy (i+1)).card
  have hm : 0 ≤ μ := weight_nonneg s
  have hh : 0 ≤ H := by dsimp [H]; positivity
  by_cases hg : good (i+1)
  · rw [if_pos hg, mul_zero]; positivity [weight_nonneg s]
  · rw [if_neg hg, mul_one]
    have hl : ((light (i+1)).card : ℝ) ≤ H := by
      dsimp [H]; exact_mod_cast Nat.le_of_not_gt hg
    have hx : X ≤ 2*H := by
      have hx' := picked_le s (n:=i+1) (by omega)
      change X ≤ H + _ at hx'
      linarith
    change μ^2 ≤ 4*μ*H + 4*(X-μ)^2
    by_cases h : μ ≤ 4*H
    · nlinarith [mul_nonneg hm (sub_nonneg.mpr h), sq_nonneg (X-μ)]
    · have ha : 0 ≤ μ - 2*X := by linarith
      have hb : 0 ≤ 3*μ - 2*X := by linarith
      nlinarith [mul_nonneg ha hb, mul_nonneg hm hh]

/-- Any finite set of test primes yields a finite bound for the exceptional count. -/
theorem exceptional_bound (s : Finset PrimeIndex) (N : ℕ) (hμ : 0 < weight s) :
    weight s * ((N : ℝ) - cnt N) ≤ 4*N*(squareMass+1) + 8*s.card := by
  have h := Finset.sum_le_sum (s := Finset.range N) (fun i _ => point_error s i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, bad_mass] at h
  have h₁ := mul_le_mul_of_nonneg_left (average_heavy N) (show 0 ≤ 4*weight s by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (variance_bound s N) (by norm_num : (0:ℝ) ≤ 4)
  apply (mul_le_mul_iff_right₀ hμ).mp
  nlinarith only [h, h₁, h₂]

private theorem large_weight (B : ℝ) : ∃ s : Finset PrimeIndex, B < weight s := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  exact summable_of_sum_le (fun _ => by positivity) h

theorem density :
    Tendsto (fun N : ℕ => (cnt N : ℝ) / N) atTop (nhds 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hpos : 0 < 1-a := by linarith
    have hmass : 0 ≤ squareMass := tsum_nonneg (fun k => by positivity)
    let K := 4*(squareMass+1)+1
    have hK : 0 < K := by dsimp [K]; linarith
    obtain ⟨s,hs⟩ := large_weight (K/(1-a))
    have hw : 0 < weight s := (div_pos hK hpos).trans hs
    have hgap := (div_lt_iff₀ hpos).mp hs
    filter_upwards [eventually_ge_atTop (max 1 (8*s.card))] with N hN
    have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hcut : 8*(s.card : ℝ) ≤ N := by exact_mod_cast (show 8*s.card ≤ N by omega)
    have h := exceptional_bound s N hw
    have h' : weight s * ((N : ℝ) - cnt N) ≤ N*K := by dsimp [K]; linarith
    have h'' := mul_lt_mul_of_pos_left hgap hN0
    apply (lt_div_iff₀ hN0).mpr
    apply (mul_lt_mul_iff_right₀ hw).mp
    nlinarith only [h',h'']
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hc : cnt N ≤ N := by
      rw [← counted]
      exact (Finset.card_filter_le ..).trans (Finset.card_range N).le
    have : (cnt N : ℝ)/N ≤ 1 := (div_le_iff₀ hN0).mpr (by simpa using (show (cnt N:ℝ) ≤ N by exact_mod_cast hc))
    exact this.trans_lt hb

end PrimeMultiplicity

theorem OMA.solution : type_of% @OMA.S_mo_497154.main := PrimeMultiplicity.density
