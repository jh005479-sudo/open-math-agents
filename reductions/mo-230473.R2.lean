import OMAStatements.S_mo_230473
import Mathlib

/-!
# Simultaneous smooth shifted multiples for almost all primes

Ant asks whether each prime p > 3 has a positive exponent k for which every prime factor of 2^k p − 1 is smaller than p. We prove a simultaneous almost-all result: for any fixed finite set of exponents, a density-one set of primes works at every one of them. The argument works for arbitrary fixed integer multipliers b ≥ 2. It does not settle every prime.

The central unconditional finite theorem is a sieve. For each b ≥ 2 and each ε > 0 there is a modulus Q and a set A of fewer than ε·φ(Q) reduced residue classes containing every sufficiently large exceptional prime. Each auxiliary prime r>b rules out both the zero class and the class bp=1 mod r: the latter gives a divisor r between b and p and leaves quotient <p. The Chinese remainder theorem bounds the number of classes surviving by the product of r−2, against φ(Q) equal to the product of r−1. Divergence of prime reciprocals makes the ratio arbitrarily small.

The Lean file proves unconditionally that t times the sum of log(p)/p^(1+t) over primes failing any multiplier in the finite set tends to zero as t decreases to zero; the total prime mass tends to one. It derives the prime-progression weights from Mathlib's Dirichlet L-series. For ordinary counting density, the file proves the implication from the prime number theorem in arithmetic progressions. This classical theorem supplies the displayed ordinary density-one conclusion and is an explicit premise of that Lean lemma. See Ivan Soprunov, Theorem 2.1 (https://academic.csuohio.edu/soprunov-ivan/wp-content/uploads/sites/93/2023/02/primes.pdf).

There is an explicit successful subprogression inside every reduced arithmetic progression, simultaneously for any prescribed finite set of multipliers. Choose a representative x>1 and keep its residue modulo each bx−1. Every sufficiently large prime in the subprogression has bx−1 as an intermediate divisor of bp−1. In the other direction, Dickson's prime-tuples conjecture would give arbitrarily large primes failing *all* the prescribed multipliers. For M equal to the product of b−1, look for Mt+1 and each b[M/(b−1)]t+1 simultaneously prime. All forms have constant term one. This opposite conclusion is explicitly conditional.

H1 is the unconditional intermediate-divisor certificate. If none exists at any exponent, the remaining H2 seeks an exponent with 4^k>p and requires a finite primality-or-size test on cofactors below 2^k. When 4^k≤p any smooth witness would have an intermediate divisor: recursively peel a prime factor until the product crosses 2^k. The file proves that H2 is necessary for the original conjecture and, with H1, sufficient. The exceptional primes already have relative density zero at k=1.

Source and credit: the exponent-one observation is Ant's. Gerhard Paseman suggested modular witnesses in the original discussion (https://mathoverflow.net/questions/230473/how-big-are-the-prime-factors-of-2kp-1). The earlier reduction gives a Pell-equation test with the prime fixed and determines all working exponents for p=31 (https://github.com/lefttosolve2/open-math-agents/pull/150563). Here it is the multipliers that are fixed in the density theorem while the prime varies. The general distribution tools used here are classical.
-/

namespace OMA.SmoothShifts
open Finset

private def good (b n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ b*n-1 → q<n

/-- A certified factor of size at least b and less than n is sufficient
whenever all its own prime divisors are less than n. -/
theorem factor_witness {b n d : ℕ} (bn : 1<b*n) (large : b≤d) (div : d ∣ b*n-1)
    (small : ∀ q, q.Prime → q ∣ d → q<n) : good b n := by
  obtain ⟨c,hc⟩ := div
  have cut : c<n := by
    by_contra! le
    have := Nat.mul_le_mul large le
    omega
  intro q prime divides
  rw [hc] at divides
  exact (prime.dvd_mul.mp divides).elim (small q prime) (fun h =>
    (Nat.le_of_dvd (by
      by_contra! e
      have : c=0 := by omega
      subst c
      simp at hc
      omega) h).trans_lt cut)

theorem small_divisor {b n d : ℕ} (hb : 1<b) (hd : b≤d) (dn : d<n)
    (div : d∣b*n-1) : good b n := by
  apply factor_witness (by nlinarith) hd div
  intro q _ h
  exact (Nat.le_of_dvd (by omega) h).trans_lt dn

/-- Failure means the shifted number is a prime times a cofactor strictly
smaller than b. This equivalence applies at every positive scale. -/
theorem failure_iff {b n : ℕ} (hb : 1<b) (hn : 1<n) :
    ¬good b n ↔ ∃ a q : ℕ, 0<a ∧ a<b ∧ q.Prime ∧ n≤q ∧ b*n-1=a*q := by
  constructor
  · intro bad
    unfold good at bad
    push Not at bad
    obtain ⟨q,hq,d,large⟩ := bad
    obtain ⟨a,ha⟩ := d
    have pos : 1<b*n := by nlinarith
    refine ⟨a,q,?_,?_,hq,large,by simpa [Nat.mul_comm] using ha⟩
    · by_contra! zero
      have : a=0 := by omega
      simp [this] at ha
      omega
    · by_contra! le
      have := Nat.mul_le_mul large le
      rw [Nat.mul_comm n b] at this
      omega
  · rintro ⟨a,q,_,_,hq,large,eq⟩ ok
    exact (Nat.not_lt.mpr large) (ok q hq (eq ▸ dvd_mul_left _ _))

theorem residue_witness {b n r : ℕ} (hb : 1<b) (br : b≤r) (rn : r<n)
    (hit : (b:ZMod r)*(n:ZMod r)=1) : good b n := by
  apply small_divisor hb br rn
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_sub (by nlinarith : 1≤b*n),Nat.cast_mul,Nat.cast_one,hit,sub_self]
end OMA.SmoothShifts

namespace OMA.SmoothShifts

/-- In a smooth product, the first factor product to reach b is either prime
or less than b². -/
theorem crossing_divisor {b p : ℕ} (hb : 1<b) (gap : b*b≤p) (m : ℕ) (hm : b ≤ m)
    (smooth : ∀ q, q.Prime → q∣m → q<p) : ∃ d, d∣m ∧ b≤d ∧ d<p := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let q := m.minFac
    have qp : q.Prime := Nat.minFac_prime (by omega)
    obtain ⟨c,hc⟩ := Nat.minFac_dvd m
    change m=q*c at hc
    have qd : q∣m := ⟨c,hc⟩
    by_cases hit : b≤q
    · exact ⟨q,qd,hit,smooth _ qp qd⟩
    have cp : 0<c := by
      by_contra! z
      have ez : c=0 := by omega
      rw [ez,Nat.mul_zero] at hc
      omega
    have cd : c∣m := hc ▸ dvd_mul_left _ _
    by_cases long : b≤c
    · have smaller : c < m := by nlinarith [qp.two_le]
      obtain ⟨d,div,lo,hi⟩ := ih c smaller long (fun r pr rd => smooth r pr (rd.trans cd))
      exact ⟨d,div.trans cd,lo,hi⟩
    · have a : q*c<b*c := Nat.mul_lt_mul_of_pos_right (by omega) cp
      have a' : b*c<b*b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      exact ⟨m,dvd_rfl,hm,by omega⟩

theorem square_range_iff {b p : ℕ} (hb : 1<b) (gap : b*b≤p) :
    good b p ↔ ∃ d, d∣b*p-1 ∧ b≤d ∧ d<p := by
  constructor
  · intro smooth
    apply crossing_divisor hb gap _ _ smooth
    have p2 : 2≤p := by nlinarith
    have := Nat.mul_le_mul_left b p2
    omega
  · rintro ⟨d,div,lo,hi⟩
    exact small_divisor hb lo hi div
end OMA.SmoothShifts

namespace OMA.SmoothShifts
open ArithmeticFunction ArithmeticFunction.vonMangoldt Complex Filter LSeries
open scoped Topology
open scoped Classical

private noncomputable def primeTerm (P : ℕ → Prop) (t : ℝ) (n : ℕ) : ℝ :=
  if n.Prime ∧ P n then Real.log n / (n:ℝ)^(1+t) else 0

private noncomputable def primeMass (P : ℕ → Prop) (t : ℝ) : ℝ := t * ∑' n, primeTerm P t n

theorem term_nonneg (P : ℕ → Prop) (t : ℝ) (n : ℕ) : 0≤primeTerm P t n := by
  unfold primeTerm
  split_ifs with h
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_le)) (Real.rpow_nonneg (by positivity) _)
  · rfl

theorem term_summable (P : ℕ → Prop) {t : ℝ} (ht : 0<t) : Summable (primeTerm P t) := by
  have major : Summable (fun n : ℕ => residueClass (0:ZMod 1) n / (n:ℝ)^(1+t)) :=
    summable_real_of_abscissaOfAbsConv_lt ((abscissaOfAbsConv_residueClass_le_one _).trans_lt (by exact_mod_cast (show (1:ℝ)<1+t by linarith)))
  apply major.of_nonneg_of_le (term_nonneg P t)
  intro n
  unfold primeTerm
  split_ifs with h
  · simp [residueClass,Set.indicator, Subsingleton.elim (n:ZMod 1) 0,vonMangoldt_apply_prime h.1]
  · positivity [residueClass_nonneg (0:ZMod 1) n]

/-- The normalized log-weighted prime sum in a fixed reduced class
has residue 1/φ(q) at the edge of the Euler product. -/
theorem residue_limit {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (primeMass (fun n => (n:ZMod q)=a)) (𝓝[>] 0) (𝓝 ((q.totient:ℝ)⁻¹)) := by
  let all (t : ℝ) := ∑' n : ℕ, residueClass a n / (n:ℝ)^(1+t)
  let other (t : ℝ) (n : ℕ) := (if n.Prime then 0 else residueClass a n) / (n:ℝ)^(1+t)
  let past (n : ℕ) := (if n.Prime then 0 else residueClass a n) / (n:ℝ)
  have pastSum : Summable past := summable_residueClass_non_primes_div a
  have other_le {t : ℝ} (ht : 0<t) (n : ℕ) : other t n ≤ past n := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [other,past,residueClass_apply_zero]
    have one : (1:ℝ)≤n := by exact_mod_cast hn
    have pow : (n:ℝ) ≤ (n:ℝ)^(1+t) := by
      calc (n:ℝ) = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
           _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (by linarith)
    exact div_le_div_of_nonneg_left (by split_ifs <;> positivity [residueClass_nonneg a n])
      (by positivity) pow
  have other_nn (t : ℝ) (n : ℕ) : 0≤other t n := by
    unfold other; split_ifs <;> positivity [residueClass_nonneg a n]
  have decay : Tendsto (fun t => t * ∑' n, other t n) (𝓝[>] 0) (𝓝 0) := by
    have z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    apply squeeze_zero' (g:=fun t => t * ∑' n, past n) ?_ ?_ (by simpa using z.mul_const (∑' n, past n))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      exact mul_nonneg ht.le (tsum_nonneg (other_nn t))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      exact mul_le_mul_of_nonneg_left
        ((pastSum.of_nonneg_of_le (other_nn t) (other_le ht)).tsum_le_tsum (other_le ht) pastSum) ht.le
  have ap {x : ℝ} (hx : 1 < x) :
      ∑' n : ℕ, residueClass a n / (n:ℝ)^x =
        (LFunctionResidueClassAux a x).re + (q.totient:ℝ)⁻¹ / (x-1) := by
    refine ofReal_injective ?_
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hx,
      eqOn_LFunctionResidueClassAux ha (Set.mem_ofPred.mpr (ofReal_re x ▸ hx)), sub_add_cancel,
      LSeries,term]
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · simp only [hn,residueClass_apply_zero,ofReal_zero,zero_div]
    · rfl
  have identity {t : ℝ} (ht : 0<t) : all t =
      (LFunctionResidueClassAux a (1+t:ℝ)).re + (q.totient:ℝ)⁻¹ / t := by
    simpa [all] using ap (show 1<1+t by linarith)
  have aux : ContinuousWithinAt (fun t : ℝ => (LFunctionResidueClassAux a (1+t:ℝ)).re) (Set.Ici 0) 0 := by
    apply continuous_re.continuousAt.comp_continuousWithinAt
    apply (continuousOn_LFunctionResidueClassAux a _ (by simp)).comp
      (continuous_ofReal.comp (continuous_const.add continuous_id)).continuousWithinAt
    intro t ht
    change 1 ≤ (↑(1+t:ℝ):ℂ).re
    rw [ofReal_re];linarith [Set.mem_Ici.mp ht]
  have auxlim := aux.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have mainlim : Tendsto (fun t => t*all t) (𝓝[>] 0) (𝓝 (q.totient:ℝ)⁻¹) := by
    have h := ((tendsto_id.mono_left nhdsWithin_le_nhds).mul auxlim).add_const (q.totient:ℝ)⁻¹
    rw [zero_mul,zero_add] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    change t * _ + _ = t * all t
    rw [identity ht,mul_add,show t*((q.totient:ℝ)⁻¹/t)=(q.totient:ℝ)⁻¹ by field_simp]
  apply (by simpa using mainlim.sub decay : Tendsto _ _ _).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
  have ot := pastSum.of_nonneg_of_le (other_nn t) (other_le ht)
  have pt := term_summable (fun n => (n:ZMod q)=a) ht
  have split (n : ℕ) : residueClass a n / (n:ℝ)^(1+t) =
      primeTerm (fun n => (n:ZMod q)=a) t n + other t n := by
    by_cases pr : n.Prime
    · by_cases hit : (n:ZMod q)=a <;> simp [primeTerm,other,residueClass,Set.indicator,pr,hit,vonMangoldt_apply_prime pr]
    · simp [primeTerm,other,pr]
  simp only [primeMass,all,split,pt.tsum_add ot,mul_add,add_sub_cancel_right]
end OMA.SmoothShifts

namespace OMA.SmoothShifts
open Finset
open scoped Classical

private def modulus (S : Finset ℕ) : ℕ := ∏ r : S, (r : ℕ)
theorem modulus_eq (S : Finset ℕ) : modulus S=∏ r ∈ S, r := prod_attach S id

theorem modulus_pos {S : Finset ℕ} (pr : ∀ r ∈ S,Nat.Prime r) : 0 < modulus S := by
  rw [modulus_eq]
  exact prod_pos (fun i h => (pr i h).pos)

private noncomputable def residueEquiv (S : Finset ℕ) (pr : ∀ r ∈ S,Nat.Prime r) :
    ZMod (modulus S) ≃+* ∀ r : S,ZMod (r:ℕ) :=
  ZMod.prodEquivPi (fun r : S => (r:ℕ)) (fun x y ne =>
    (Nat.coprime_primes (pr x x.2) (pr y y.2)).mpr (fun eq => ne (Subtype.ext eq)))

private noncomputable def sieveClasses (b : ℕ) (S : Finset ℕ) (pr : ∀ r ∈ S,Nat.Prime r)
    [NeZero (modulus S)] : Finset (ZMod (modulus S)) :=
  univ.filter fun a => IsUnit a ∧ ∀ r : S, (b:ZMod (r:ℕ))*residueEquiv S pr a r ≠ 1

theorem sieve_card (b : ℕ) (S : Finset ℕ) (pr : ∀ r ∈ S,Nat.Prime r) (hb : 0<b)
    (large : ∀ r ∈ S,b<r) [NeZero (modulus S)] :
    (sieveClasses b S pr).card ≤ ∏ r ∈ S, (r-2) := by
  classical
  let (r : S) : Fact (Nat.Prime (r:ℕ)) := ⟨pr r r.2⟩
  let F (r : S) : Finset (ZMod (r:ℕ)) := univ \ {0,1}
  let e := residueEquiv S pr
  have bu (r : S) : (b : ZMod (r:ℕ))≠0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hb (large r r.2)
  let f (a : sieveClasses b S pr) (r : S) : F r := by
    have ok := (mem_filter.mp a.2).2
    have un : IsUnit (e a.val r) := ok.1.map ((Pi.evalRingHom (fun r : S => ZMod (r:ℕ)) r).comp e.toRingHom)
    refine ⟨(b:ZMod (r:ℕ))*e a.val r, mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨mul_ne_zero (bu _) un.ne_zero,ok.2 r⟩
  have inj : Function.Injective f := by
    intro a a' eq
    apply Subtype.ext
    apply e.injective
    funext r
    exact mul_left_cancel₀ (bu r) (congrArg Subtype.val (congrFun eq r))
  have card (r : S) : Fintype.card (F r)=(r:ℕ)-2 := by
    rw [Fintype.card_coe,card_univ_sdiff,ZMod.card,card_pair (zero_ne_one : (0:ZMod (r:ℕ))≠1)]
  rw [← prod_attach S (fun r => r-2)]
  simpa only [Fintype.card_coe,Fintype.card_pi,card,univ_eq_attach] using Fintype.card_le_of_injective f inj

theorem phi_modulus (S : Finset ℕ) (pr : ∀ r ∈ S,Nat.Prime r) :
    (modulus S).totient=∏ r ∈ S, (r-1) := by
  rw [modulus_eq]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S fresh ih =>
    have rp := pr r (mem_insert_self r S)
    have sub (i : ℕ) (hi : i∈S) := pr i (mem_insert_of_mem hi)
    have cop : r.Coprime (∏ i ∈ S,i) := Nat.coprime_prod_right_iff.mpr
      fun i hi => (Nat.coprime_primes rp (sub i hi)).mpr (fun eq => fresh (eq ▸ hi))
    rw [prod_insert fresh,prod_insert fresh,Nat.totient_mul cop,Nat.totient_prime rp,ih sub]

end OMA.SmoothShifts

namespace OMA.SmoothShifts
open Finset Filter

theorem finite_ratio (S : Finset ℕ) (large : ∀ r ∈ S,2≤r) :
    (∏ r ∈ S, ((r:ℝ)-2)) * (1+∑ r ∈ S, (r:ℝ)⁻¹) ≤ ∏ r ∈ S, ((r:ℝ)-1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S fresh ih =>
    have r2 : 2≤(r:ℝ) := by exact_mod_cast large r (mem_insert_self _ _)
    have sub (i : ℕ) (hi : i∈S) := large i (mem_insert_of_mem hi)
    have step := ih sub
    let z := ∑ i ∈ S,(i:ℝ)⁻¹
    have hz : 0≤z := sum_nonneg (fun i _ => by positivity)
    have aux : ((r:ℝ)-2)*(1+((r:ℝ)⁻¹+z)) ≤ ((r:ℝ)-1)*(1+z) := by
      have one := mul_inv_cancel₀ (by linarith : (r:ℝ)≠0)
      have nn : 0≤(r:ℝ)⁻¹ := by positivity
      nlinarith
    have nn : 0 ≤ ∏ i ∈ S, ((i:ℝ)-2) := prod_nonneg (fun i hi => sub_nonneg.mpr (by exact_mod_cast sub i hi))
    rw [prod_insert fresh,prod_insert fresh,sum_insert fresh]
    calc
      _ = (∏ i ∈ S, ((i:ℝ)-2))*(((r:ℝ)-2)*(1+((r:ℝ)⁻¹+z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left aux nn
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left step (by linarith : 0 ≤ (r:ℝ)-1)
        dsimp [z]
        linarith only [h]

theorem large_prime_sieve (B d : ℕ) :
    ∃ S : Finset ℕ, (∀ r ∈ S,r.Prime ∧ B<r ∧ 2≤r) ∧ d*(∏ r ∈ S,(r-2)) ≤ ∏ r ∈ S,(r-1) := by
  classical
  let f := fun n : ℕ => if n.Prime then (n:ℝ)⁻¹ else 0
  have div : ¬Summable f := by
    intro sum
    apply not_summable_one_div_on_primes
    exact sum.congr (fun n => by simp [Set.indicator, f,one_div])
  have shifted : ¬Summable (fun j => f (j+(B+1))) :=
    fun h => div ((summable_nat_add_iff (B+1)).mp h)
  have nn (i : ℕ) : 0≤f i := by simp only [f];split_ifs <;> positivity
  obtain ⟨N,hN⟩ := ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => nn (j+(B+1)))).mp
    shifted |>.eventually_ge_atTop (d:ℝ)).exists
  let S := ((range N).image (fun j => j+(B+1))).filter Nat.Prime
  have prop (r : ℕ) (hr : r∈S) : r.Prime ∧ B<r ∧ 2≤r := by
    obtain ⟨inside,prime⟩ := mem_filter.mp hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp inside
    exact ⟨prime,by omega,prime.two_le⟩
  have eq : (∑ r ∈ S, (r:ℝ)⁻¹)=∑ j ∈ range N, f (j+(B+1)) := by
    unfold S
    rw [sum_filter,sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
  have high : (d:ℝ)≤1+∑ r ∈ S, (r:ℝ)⁻¹ := by rw [eq];linarith
  have pos : 0 ≤ ∏ r ∈ S, ((r:ℝ)-2) := prod_nonneg (fun r hr => sub_nonneg.mpr (by exact_mod_cast (prop r hr).2.2))
  have cmp := (mul_le_mul_of_nonneg_left high pos).trans (finite_ratio S (fun r hr => (prop r hr).2.2))
  refine ⟨S,prop,?_⟩
  rw [mul_comm]
  have c2 : ((∏ r ∈ S,(r-2) : ℕ):ℝ)=∏ r ∈ S,((r:ℝ)-2) := by
    rw [Nat.cast_prod]; exact prod_congr rfl fun r hr => by rw [Nat.cast_sub (prop r hr).2.2];norm_num
  have c1 : ((∏ r ∈ S,(r-1) : ℕ):ℝ)=∏ r ∈ S,((r:ℝ)-1) := by
    rw [Nat.cast_prod]; exact prod_congr rfl fun r hr => by rw [Nat.cast_sub (prop r hr).1.one_le];norm_num
  exact_mod_cast (by simpa only [←c1,←c2] using cmp :
    ((∏ r ∈ S,(r-2):ℕ):ℝ) * (d:ℝ) ≤ ((∏ r ∈ S,(r-1):ℕ):ℝ))
end OMA.SmoothShifts

namespace OMA.SmoothShifts
open Finset
open scoped Classical
theorem large_bad_mem {b n : ℕ} (hb : 1<b) (pn : n.Prime) (bad : ¬good b n)
    (S : Finset ℕ) (pr : ∀ r ∈ S,r.Prime) (big : ∀ r ∈ S,b<r) (small : ∀ r ∈ S,r<n)
    [NeZero (modulus S)] : (n:ZMod (modulus S))∈sieveClasses b S pr := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_ ,?_⟩
  · apply (ZMod.isUnit_iff_coprime ..).mpr
    rw [modulus_eq]
    exact Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes pn (pr r hr)).mpr (by have := small r hr;omega)
  · intro r hit
    apply bad
    apply residue_witness hb (big r r.2).le (small r r.2)
    simpa only [map_natCast, Pi.natCast_apply] using hit
end OMA.SmoothShifts

namespace OMA.SmoothShifts
open Finset Filter
open scoped Topology Classical

theorem mass_nonneg (P : ℕ → Prop) {t : ℝ} (ht : 0≤t) : 0≤primeMass P t :=
  mul_nonneg ht (tsum_nonneg (term_nonneg P t))

/-- A finite exceptional prefix has no effect on the residue of a sum over primes. -/
theorem cover_bound {q : ℕ} [NeZero q] (A : Finset (ZMod q)) (P : ℕ → Prop) (N : ℕ)
    (cover : ∀ n, n.Prime → P n → N≤n → (n:ZMod q)∈A) :
    ∃ C : ℝ, ∀ {t : ℝ}, 0<t → primeMass P t ≤
      t*C + ∑ a ∈ A, primeMass (fun n => (n:ZMod q)=a) t := by
  let early (n : ℕ) : ℝ := if n∈range N then Real.log (n+1) else 0
  have en (n : ℕ) : 0≤early n := by
    dsimp [early];split_ifs <;> first | exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n]) | rfl
  have es : Summable early := summable_of_ne_finset_zero (s:=range N) (fun n hn => if_neg hn)
  refine ⟨∑' n,early n,?_⟩
  intro t ht
  let f (a : ZMod q) := primeTerm (fun n => (n:ZMod q)=a) t
  have fs (a : ZMod q) : Summable (f a) := term_summable _ ht
  have s := summable_sum (s:=A) (fun a _ => fs a)
  have cmp (n : ℕ) : primeTerm P t n ≤ early n+∑ a ∈ A, f a n := by
    have nn : 0 ≤ ∑ a ∈ A, f a n := sum_nonneg (fun _ _ => term_nonneg _ _ _)
    by_cases ok : n.Prime ∧ P n
    · rw [primeTerm,if_pos ok]
      have n1 : (1:ℝ)≤n := by exact_mod_cast ok.1.one_le
      by_cases prior : n<N
      · have h : 1≤(n:ℝ)^(1+t) := Real.one_le_rpow n1 (by linarith)
        have v := div_le_self (Real.log_nonneg n1) h
        have larger := Real.log_le_log (by positivity : 0<(n:ℝ)) (show (n:ℝ)≤n+1 by linarith)
        rw [show early n = Real.log (n+1) from if_pos (mem_range.mpr prior)]
        linarith
      · have mem := cover n ok.1 ok.2 (by omega)
        have h := single_le_sum (f:=fun a => f a n) (fun _ _ => term_nonneg _ _ _) mem
        have atn : f (n:ZMod q) n = Real.log n/(n:ℝ)^(1+t) := by simp [f,primeTerm,ok.1]
        rw [atn] at h
        linarith [en n]
    · simpa only [primeTerm,if_neg ok] using add_nonneg (en n) nn
  have raw := (term_summable P ht).tsum_le_tsum cmp (es.add s)
  have h := mul_le_mul_of_nonneg_left raw ht.le
  rwa [es.tsum_add s,Summable.tsum_finsetSum (fun a _ => fs a),mul_add,mul_sum] at h

theorem upper_cover {q : ℕ} [NeZero q] {A : Finset (ZMod q)} (units : ∀ a ∈ A,IsUnit a)
    (P : ℕ → Prop) (N : ℕ) (cover : ∀ n, n.Prime → P n → N≤n → (n:ZMod q)∈A)
    {c : ℝ} (bnd : (A.card:ℝ)*(q.totient:ℝ)⁻¹<c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), primeMass P t<c := by
  obtain ⟨C,cmp⟩ := cover_bound A P N cover
  have z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (z.mul_const C).add (tendsto_finsetSum A (fun a ha => residue_limit a (units a ha)))
  simp only [zero_mul,zero_add,sum_const,nsmul_eq_mul] at h
  filter_upwards [h.eventually_lt_const bnd,self_mem_nhdsWithin] with t hl (pos : 0<t)
  exact (cmp pos).trans_lt hl
end OMA.SmoothShifts

namespace OMA.SmoothShifts
open Finset Filter
open scoped Topology Classical

/-- An arbitrarily small fraction of reduced residue classes covers every
sufficiently large exceptional prime. -/
theorem thin_cover (b : ℕ) (hb : 1<b) {c : ℝ} (hc : 0<c) :
    ∃ (q : ℕ) (_ : NeZero q) (A : Finset (ZMod q)) (N : ℕ),
      (∀ a∈A, IsUnit a) ∧ (∀ n,n.Prime → ¬good b n → N≤n → (n:ZMod q)∈A) ∧
      (A.card:ℝ)*(q.totient:ℝ)⁻¹<c := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/c)
  have dpos : (0:ℝ)<d := (by positivity : (0:ℝ)<1/c).trans hd
  have cprod : 1 < c*d := by have := (div_lt_iff₀ hc).mp hd; linarith
  obtain ⟨S,hS,ratio⟩ := large_prime_sieve b d
  let pr := fun r hr => (hS r hr).1
  let large := fun r hr => (hS r hr).2.1
  let _ : NeZero (modulus S) := ⟨(modulus_pos pr).ne'⟩
  let A := sieveClasses b S pr
  have cnt := (Nat.mul_le_mul_left d (sieve_card b S pr (by omega) large)).trans ratio
  rw [←phi_modulus S pr] at cnt
  have phi : 0 < ((modulus S).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (modulus_pos pr)
  have cnt' : (d:ℝ)*(A.card:ℝ) ≤ ((modulus S).totient:ℝ) := by exact_mod_cast cnt
  have bound : (A.card:ℝ)*((modulus S).totient:ℝ)⁻¹<c := by
    rw [←div_eq_mul_inv, div_lt_iff₀ phi]
    have gt := mul_lt_mul_of_pos_right cprod phi
    nlinarith
  refine ⟨modulus S,inferInstance,A,(S.sup id + 1),fun a ha => (mem_filter.mp ha).2.1,?_,bound⟩
  intro n prime bad hn
  apply large_bad_mem hb prime bad _ pr large
  intro r hr
  have le : r≤S.sup id := le_sup (f:=id) hr
  omega

/-- Primes for which the fixed multiplier b fails have zero normalized
log-weighted prime mass. The normalization gives mass one to all primes. -/
theorem density_zero (b : ℕ) (hb : 1<b) :
    Tendsto (primeMass (fun p => ¬good b p)) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    exact hc.trans_le (mass_nonneg _ ht.le)
  · intro c hc
    obtain ⟨q,nz,A,N,units,cover,bound⟩ := thin_cover b hb hc
    exact upper_cover units _ N cover bound

theorem all_prime_mass : Tendsto (primeMass (fun _ => True)) (𝓝[>] 0) (𝓝 1) := by
  simpa only [Subsingleton.elim (_:ZMod 1) 0,eq_self,Nat.totient_one,Nat.cast_one,inv_one] using
    residue_limit (0:ZMod 1) (by rw [Subsingleton.elim (0:ZMod 1) 1];exact isUnit_one)

theorem mass_union_bound (P Q : ℕ → Prop) {t : ℝ} (ht : 0<t) :
    primeMass (fun n => P n ∨ Q n) t ≤ primeMass P t+primeMass Q t := by
  have terms (n : ℕ) : primeTerm (fun n => P n ∨ Q n) t n ≤ primeTerm P t n + primeTerm Q t n := by
    by_cases hp : n.Prime
    · have nn : 0 ≤ Real.log n / (n:ℝ)^(1+t) := div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)
      by_cases h : P n <;> by_cases g : Q n <;> simp [hp,h,g,primeTerm,nn]
    · simp [primeTerm,hp]
  have s := term_summable P ht
  have v := term_summable Q ht
  have h := mul_le_mul_of_nonneg_left ((term_summable _ ht).tsum_le_tsum terms (s.add v)) ht.le
  rwa [s.tsum_add v,mul_add] at h

theorem finite_density_zero (B : Finset ℕ) (positive : ∀ b∈B,1<b) :
    Tendsto (primeMass (fun p => ∃ b∈B, ¬good b p)) (𝓝[>] 0) (𝓝 0) := by
  induction B using Finset.induction_on with
  | empty =>
    have eq : primeMass (fun p => ∃ b∈(∅:Finset ℕ), ¬good b p) = fun _ => 0 := by funext t; simp [primeMass,primeTerm]
    rw [eq]
    exact tendsto_const_nhds
  | @insert b B fresh ih =>
    have left := density_zero b (positive b (mem_insert_self ..))
    have right := ih (fun i hi => positive i (mem_insert_of_mem hi))
    have lim := left.add right
    rw [zero_add] at lim
    apply squeeze_zero' ?_ ?_ lim
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      exact mass_nonneg _ ht.le
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      simpa only [exists_mem_insert] using mass_union_bound (fun n => ¬good b n) (fun n => ∃ i∈B, ¬good i n) ht
end OMA.SmoothShifts

namespace OMA.SmoothShifts
open Finset Filter
open scoped Topology Classical

private noncomputable def tally (P : ℕ → Prop) (X : ℕ) : ℝ :=
  ∑ n ∈ range X, if n.Prime ∧ P n then (1:ℝ) else 0

private noncomputable def frequency (P : ℕ → Prop) (X : ℕ) : ℝ := tally P X/(X.primeCounting':ℝ)

/-- The usual prime number theorem in arithmetic progressions in its
relative-frequency formulation. -/
private def equidistributed : Prop := ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →
  Tendsto (frequency (fun n => (n:ZMod q)=a)) atTop (𝓝 (q.totient:ℝ)⁻¹)

theorem frequency_cover {q : ℕ} [NeZero q] (A : Finset (ZMod q)) (P : ℕ → Prop) (N : ℕ)
    (cover : ∀ n, n.Prime → P n → N≤n → (n:ZMod q)∈A) (X : ℕ) :
    frequency P X ≤ (N:ℝ)/(X.primeCounting':ℝ)+∑ a ∈ A, frequency (fun n => (n:ZMod q)=a) X := by
  let hit (n : ℕ) (a : ZMod q) := if n.Prime ∧ (n:ZMod q)=a then (1:ℝ) else 0
  let exceptions (n : ℕ) : ℝ := if n<N then 1 else 0
  have one (n : ℕ) : (if n.Prime ∧ P n then (1:ℝ) else 0) ≤ exceptions n+∑ a∈A,hit n a := by
    have s : 0≤∑ a∈A,hit n a := sum_nonneg (fun a _ => by dsimp [hit]; split_ifs <;> norm_num)
    by_cases yes : n.Prime ∧ P n
    · rw [if_pos yes]
      by_cases small : n<N
      · simpa [exceptions,small] using s
      · have card := single_le_sum (f:=hit n) (fun a _ => by dsimp [hit];split_ifs <;> norm_num) (cover n yes.1 yes.2 (by omega))
        simpa [hit,exceptions,small,yes.1] using card
    · rw [if_neg yes];exact add_nonneg (by dsimp [exceptions];split_ifs <;> norm_num) s
  have count : ∑ n ∈ range X, exceptions n ≤ N := by
    calc
      _ = (((range X).filter (fun n => n<N)).card:ℝ) := by simp only [exceptions,sum_boole]
      _ ≤ (N:ℝ) := by
        exact_mod_cast (show ((range X).filter (fun n => n<N)).card ≤ N by
          simpa using card_le_card (show (range X).filter (fun n => n<N) ⊆ range N by
            intro x hx;exact mem_range.mpr (mem_filter.mp hx).2))
  have raw := sum_le_sum (s:=range X) (fun n _ => one n)
  rw [sum_add_distrib, sum_comm (s:=range X) (t:=A)] at raw
  apply le_trans (div_le_div_of_nonneg_right (raw.trans (add_le_add_left count _)) (Nat.cast_nonneg _))
  apply le_of_eq
  simp only [frequency,tally,add_div,sum_div,hit]
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro n _
  by_cases yes : n.Prime ∧ (n:ZMod q)=a <;> simp [yes]

theorem ordinary_density_from_AP (AP : equidistributed) (b : ℕ) (hb : 1<b) :
    Tendsto (frequency (fun p => ¬good b p)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact Filter.Eventually.of_forall (fun X => hc.trans_le (div_nonneg (sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Nat.cast_nonneg _)))
  · intro c hc
    obtain ⟨q,nz,A,N,units,cover,bound⟩ := thin_cover b hb hc
    have denom : Tendsto (fun X : ℕ => (X.primeCounting':ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting'
    have zero : Tendsto (fun X : ℕ => (N:ℝ)/(X.primeCounting':ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop denom
    have lim := zero.add (tendsto_finsetSum A (fun a ha => AP _ a (units a ha)))
    simp only [zero_add,sum_const,nsmul_eq_mul] at lim
    filter_upwards [lim.eventually_lt_const bound] with X hx
    exact (frequency_cover A _ N cover X).trans_lt hx

theorem ordinary_finite_from_AP (AP : equidistributed) (B : Finset ℕ) (hB : ∀ b∈B,1<b) :
    Tendsto (frequency (fun p => ∃ b∈B, ¬good b p)) atTop (𝓝 0) := by
  induction B using Finset.induction_on with
  | empty =>
    have eq : frequency (fun p => ∃ b∈(∅:Finset ℕ), ¬good b p) = fun _ => 0 := by
      funext X;simp [frequency,tally]
    rw [eq];exact tendsto_const_nhds
  | @insert b B fresh ih =>
    have L := ordinary_density_from_AP AP b (hB b (mem_insert_self ..))
    have R := ih (fun i hi => hB i (mem_insert_of_mem hi))
    have lim := L.add R
    rw [zero_add] at lim
    apply squeeze_zero ?_ ?_ lim
    · intro X
      exact div_nonneg (sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Nat.cast_nonneg _)
    · intro X
      simp only [frequency,←add_div,tally,←sum_add_distrib]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro n _
      simp only [exists_mem_insert]
      split_ifs <;> norm_num
      grind
end OMA.SmoothShifts

namespace OMA.SmoothShifts
open Finset

/-- Every reduced arithmetic progression contains a subprogression that
works simultaneously for the specified multipliers. -/
theorem successful_progression {m c : ℕ} (hm : 0 < m) (cop : c.Coprime m)
    (B : Finset ℕ) (hB : ∀ b ∈ B,1 < b) :
    ∃ M a : ℕ, 0 < M ∧ a.Coprime M ∧ m∣M ∧ a ≡ c [MOD m] ∧
      ∀ n, a+M ≤ n → n ≡ a [MOD M] → ∀ b∈B,good b n := by
  let a := c+2*m
  have apos : 1 < a := by dsimp [a];omega
  have ac : a.Coprime m := by simpa [a,Nat.add_mul_mod_self_left,Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_add_mul_right_right] using cop
  let D (b : ℕ) := b*a-1
  have bd (b : ℕ) (hb : b∈B) : b ≤ D b := by
    have := Nat.mul_le_mul_left b apos
    have := hB b hb
    dsimp [D];omega
  have dc (b : ℕ) (hb : b∈B) : a.Coprime (D b) := by
    have h : D b+1=b*a := Nat.sub_add_cancel (by nlinarith [hB b hb])
    rw [Nat.coprime_iff_gcd_eq_one]
    let g := a.gcd (D b)
    have d1 : g∣D b := Nat.gcd_dvd_right ..
    have d2 : g∣D b+1 := h ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) b
    exact Nat.dvd_one.mp ((Nat.dvd_add_right d1).mp d2)
  let P := ∏ b ∈ B, D b
  have pos : 0 < P := prod_pos (fun b hb => lt_of_lt_of_le (by have := hB b hb;omega) (bd b hb))
  let M := m*P
  have dM : m∣M := dvd_mul_right _ _
  refine ⟨M,a,Nat.mul_pos hm pos, Nat.Coprime.mul_right ac (Nat.coprime_prod_right_iff.mpr dc),
    dM,?_,?_⟩
  · dsimp [a];simp [Nat.ModEq]
  · intro n size cong b hb
    have dP : D b∣P := dvd_prod_of_mem D hb
    have dM' : D b∣M := dP.trans (dvd_mul_left _ _)
    have dp : D b ≤ M := Nat.le_of_dvd (Nat.mul_pos hm pos) dM'
    have hh := (cong.of_dvd dM').mul_left b
    have hpos : 1 ≤ b*a := by nlinarith [hB b hb]
    have hit : (b:ZMod (D b))*(n:ZMod (D b))=1 := by
      have eq : ((b*n:ℕ):ZMod (D b))=((b*a:ℕ):ZMod (D b)) :=
        (ZMod.natCast_eq_natCast_iff ..).mpr hh
      push_cast at eq
      rw [eq,←Nat.cast_mul,←Nat.sub_add_cancel hpos]
      change ((D b+1:ℕ):ZMod (D b))=1
      simp
    exact residue_witness (hB b hb) (bd b hb) (by omega) hit

theorem infinitely_many_successful {m c : ℕ} (hm : 0 < m) (cop : c.Coprime m)
    (B : Finset ℕ) (hB : ∀ b∈B,1 < b) (N : ℕ) :
    ∃ p > N, p.Prime ∧ p ≡ c [MOD m] ∧ ∀ b∈B,good b p := by
  obtain ⟨M,a,pos,co,div,moda,ok⟩ := successful_progression hm cop B hB
  obtain ⟨p,size,pr,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (N+(a+M)) pos.ne' co
  exact ⟨p,by omega,pr,(cong.of_dvd div).trans moda,ok p (by omega) cong⟩
end OMA.SmoothShifts

namespace OMA.SmoothShifts
open Finset

/-- A special case of Dickson's conjecture: linear forms with positive slopes
and common constant term one. Such a family always avoids any given prime
simultaneously at t = 0. -/
private def primeTuples : Prop := ∀ A : Finset ℕ, (∀ a∈A,0 < a) → ∀ T : ℕ,
  ∃ t > T, ∀ a∈A,(a*t+1).Prime

theorem tuple_admissible (A : Finset ℕ) (r : ℕ) (hr : r.Prime) :
    ∃ t : ℕ, ∀ a∈A,¬r∣a*t+1 := by
  exact ⟨0,fun _ _ => by simpa using hr.not_dvd_one⟩

/-- Under Dickson's conjecture, failure can occur simultaneously for any
finite list of multipliers, beyond any prescribed lower bound on the prime. -/
theorem conditional_failures (tuples : primeTuples) (B : Finset ℕ) (pos : ∀ b∈B,1 < b) (N : ℕ) :
    ∃ p > N,p.Prime ∧ ∀ b∈B,¬good b p := by
  let M := ∏ b ∈ B, (b-1)
  have mp : 0 < M := prod_pos (fun b hb => by have := pos b hb; omega)
  let slope (b : ℕ) := b * (M / (b-1))
  let A := insert M (B.image slope)
  have dvdM (b : ℕ) (hb : b∈B) : b-1∣M := dvd_prod_of_mem (fun j => j-1) hb
  have prodM (b : ℕ) (hb : b∈B) : M/(b-1)*(b-1)=M := Nat.div_mul_cancel (dvdM b hb)
  have qp (b : ℕ) (hb : b∈B) : 0 < M/(b-1) :=
    Nat.div_pos (Nat.le_of_dvd mp (dvdM b hb)) (by have := pos b hb;omega)
  have apos (a : ℕ) (h : a∈A) : 0 < a := by
    rcases mem_insert.mp h with eq|inside
    · simpa [eq] using mp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp inside
    exact Nat.mul_pos (by have := pos b hb;omega) (qp b hb)
  obtain ⟨t,large,prime⟩ := tuples A apos N
  let p := M*t+1
  have ple : t ≤ M*t := by simpa only [one_mul] using Nat.mul_le_mul_right t (show 1 ≤ M by omega)
  refine ⟨p,by dsimp [p];omega,prime M (mem_insert_self ..),?_⟩
  intro b hb
  let d := b-1
  let j := M/d
  have eq : j*d=M := prodM b hb
  have beq : d+1=b := Nat.sub_add_cancel (pos b hb).le
  have slope_eq : slope b=j*d+j := by change b*j=_;rw [←beq];ring
  have big : p ≤ slope b*t+1 := by
    rw [slope_eq]
    dsimp [p]
    rw [←eq,add_mul]
    omega
  have fac : b*p-1=d*(slope b*t+1) := by
    apply Nat.sub_eq_of_eq_add
    dsimp [p]
    rw [slope_eq,←eq,←beq]
    ring
  intro smooth
  have pp := prime (slope b) (mem_insert_of_mem (mem_image_of_mem slope hb))
  exact (Nat.not_lt.mpr big) (smooth _ pp (fac ▸ dvd_mul_left _ _))
end OMA.SmoothShifts

namespace OMA.R_mo_230473_R2
open OMA.SmoothShifts

/-- An intermediate divisor certifies smoothness. -/
def H1 : Prop := ∀ p k d : ℕ, 0<k → d∣2^k*p-1 → 2^k≤d → d<p →
  ∀ q : ℕ, q.Prime → q∣2^k*p-1 → q<p

/-- On primes for which every intermediate-divisor test fails, only large
exponents can still witness smoothness. Check the quotients for the finitely
many positive cofactors below the corresponding power of two. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 3<p →
  (∀ k d : ℕ, 0<k → 2^k≤d → d<p → ¬ d∣2^k*p-1) →
  ∃ k : ℕ, 0<k ∧ p < 2^k*2^k ∧ ∀ a : ℕ, 0<a → a<2^k → a∣2^k*p-1 →
    (2^k*p-1)/a < p ∨ ¬ ((2^k*p-1)/a).Prime

theorem divisor_certificate : H1 := by
  intro p k d kpos dv lo hi
  exact small_divisor (Nat.one_lt_pow (by omega) (by decide)) lo hi dv

theorem residual_necessary (h : type_of% @OMA.S_mo_230473.main) : H2 := by
  intro p pp large absent
  obtain ⟨k,kpos,ok⟩ := h p pp large
  have bp : 1<2^k := Nat.one_lt_pow (by omega) (by decide)
  refine ⟨k,kpos,?_,?_⟩
  · by_contra! gap
    obtain ⟨d,dv,lo,hi⟩ := (square_range_iff bp gap).mp ok
    exact absent k d kpos lo hi dv
  · intro a _ _ dv
    by_cases prime : ((2^k*p-1)/a).Prime
    · exact .inl (ok _ prime (Nat.div_dvd_of_dvd dv))
    · exact .inr prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_230473.main := by
  intro first residual p pp large
  by_cases existsD : ∃ k d : ℕ, 0<k ∧ d∣2^k*p-1 ∧ 2^k≤d ∧ d<p
  · obtain ⟨k,d,kp,dv,lo,hi⟩ := existsD
    exact ⟨k,kp,first p k d kp dv lo hi⟩
  have absent : ∀ k d : ℕ, 0<k → 2^k≤d → d<p → ¬d∣2^k*p-1 :=
    fun k d kp lo hi dv => existsD ⟨k,d,kp,dv,lo,hi⟩
  obtain ⟨k,kp,_,cof⟩ := residual p pp large absent
  refine ⟨k,kp,?_⟩
  by_contra bad
  obtain ⟨a,q,ap,small,pr,ge,eq⟩ :=
    (failure_iff (Nat.one_lt_pow (by omega : k≠0) (by decide : 1<2)) (by omega : 1<p)).mp bad
  have dv : a∣2^k*p-1 := ⟨q,eq⟩
  have quotient : (2^k*p-1)/a=q := by rw [eq,Nat.mul_div_cancel_left _ ap]
  rcases cof a ap small dv with lt|np
  · rw [quotient] at lt;omega
  · exact np (quotient.symm ▸ pr)
end OMA.R_mo_230473_R2
