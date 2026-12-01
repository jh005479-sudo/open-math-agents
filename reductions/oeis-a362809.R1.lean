import OMAStatements.S_oeis_a362809
import Mathlib

/-!
# Width of the first divisor-sum component

OEIS A362809 asks whether a particular connected component of a diagram built from the divisors of n must be one cell wide whenever its area is one third of the divisor sum. Hartmut F. W. Hoft identified the least-prime restriction in the OEIS entry. The arithmetic decomposition and proposed geometric bridge follow Air-crypto's project desk note 829441. This Lean submission formalizes the width count, the first divisor block, both directions of the conditional reduction and a bound on the prime support of an obstruction.

For n = 2^a q with q odd, the width at each legal index k counts the divisors d of q satisfying d ≤ k < 2^(a+1)d. Before the first zero, all widths are one exactly when every prime dividing q exceeds 2^(a+1). This proves the odd case without an area assumption. Growing the initial divisor block gives q = uv. If v > 1, the first zero is precisely 2^(a+1)u. If v = 1 there is no zero before the diagonal.

H1 is the geometric area identity for this block. Given H1, the original statement is equivalent to excluding a positive integer v coprime to 2310 with 2 sigma(v) = 3(v+1). Every such obstruction has at least eleven distinct prime factors, by comparison with the Euler factors of 13,17,19,23,29,31,37,41,43,47. Conversely any such v gives the explicit candidate n = 6v. The connected-component identity and the final divisor-sum exclusion are left open.

Source: https://oeis.org/A362809
Earlier decomposition: https://lefttosolve.com/api/desk/board?problem=oeis-a362809&since=829440
Related divisor-sum sequence: https://oeis.org/A063906
-/

namespace A362809Width
open OMA.S_oeis_a362809 Finset

theorem index_iff {k n : ℕ} : k ≤ rowLen n ↔ k*(k+1) ≤ 2*n := by
  unfold rowLen
  have hs : 1 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by omega)
  have hb : 2*k+1 ≤ Nat.sqrt (8*n+1) ↔ (2*k+1)*(2*k+1) ≤ 8*n+1 := Nat.le_sqrt
  constructor
  · intro h
    have h' := hb.mp (by omega)
    nlinarith
  · intro h
    have h' := hb.mpr (by nlinarith)
    omega

theorem odd_divisor_iff {j a q : ℕ} (hj : Odd j) :
    j ∣ 2^a*q ↔ j ∣ q := by
  constructor
  · exact fun h => (Nat.coprime_two_right.mpr hj |>.pow_right a).dvd_of_dvd_mul_left h
  · exact fun h => dvd_mul_of_dvd_right h _

theorem end_marker {a q j : ℕ} (hq : Odd q) (hj : j % 2 = 0)
    (hbound : j / 2 ≤ 2^a*q) :
    j ∣ 2^a*q - j/2 ↔ ∃ d ∈ q.divisors, (2*2^a)*d = j := by
  have hqpos : 0 < q := by obtain ⟨l,hl⟩ := hq; omega
  have hpow : 0 < 2^a := by positivity
  let b := j/2
  have heq : j = 2*b := by dsimp [b]; omega
  constructor
  · rintro ⟨t,ht⟩
    have hprod : 2^a*q = b*(2*t+1) := by
      have h' : 2^a*q-b=j*t := ht
      rw [heq] at h'
      change b ≤ 2^a*q at hbound
      nlinarith [Nat.sub_add_cancel hbound]
    have hodd : Odd (2*t+1) := ⟨t,rfl⟩
    have hdvd : 2^a ∣ b :=
      ((Nat.coprime_two_left.mpr hodd).pow_left a).dvd_of_dvd_mul_right
        (hprod ▸ dvd_mul_right (2^a) q)
    obtain ⟨d,hd⟩ := hdvd
    have hh : q = d*(2*t+1) := by
      apply Nat.eq_of_mul_eq_mul_left hpow
      rw [hprod,hd]; ring
    exact ⟨d,Nat.mem_divisors.mpr ⟨⟨_,hh⟩,hqpos.ne'⟩,by rw [heq,hd];ring⟩
  · rintro ⟨d,hd,he⟩
    obtain ⟨c,hc⟩ := (Nat.mem_divisors.mp hd).1
    have hoddc : Odd c := hq.of_dvd_nat (hc ▸ dvd_mul_left c d)
    obtain ⟨t,ht⟩ := hoddc
    refine ⟨t, ?_⟩
    have hb : b = 2^a*d := by nlinarith [heq,he]
    change 2^a*q-b=j*t
    rw [hc,ht,hb,← he]
    have H : 2^a*(d*(2*t+1)) = (2*2^a*d)*t+2^a*d := by ring
    omega

theorem marker_eq {a q j : ℕ} (hq : Odd q) (hj : 1 ≤ j)
    (hk : j ≤ rowLen (2^a*q)) :
    (-1 : ℤ)^(j+1) * A237048 (2^a*q) j =
      (if j ∈ q.divisors then (1:ℤ) else 0) -
      (if ∃ d ∈ q.divisors, (2*2^a)*d = j then 1 else 0) := by
  classical
  have hqpos : q ≠ 0 := by obtain ⟨c,h⟩ := hq; omega
  have hbound : j/2 ≤ 2^a*q := by
    have h := index_iff.mp hk
    nlinarith [Nat.div_mul_le_self j 2, Nat.mul_le_mul_left j hj]
  by_cases ho : Odd j
  · have hjm : j%2=1 := Nat.odd_iff.mp ho
    have hno : ¬ ∃ d ∈ q.divisors, (2*2^a)*d = j := by
      rintro ⟨d,_,h⟩
      rw [mul_assoc] at h
      omega
    have he : Even (j+1) := by simpa using ho.add_odd (by decide : Odd 1)
    rw [if_neg hno]
    simp [A237048, hjm, he.neg_one_pow, odd_divisor_iff ho, Nat.mem_divisors, hqpos]
  · have hjm : j%2=0 := by rw [Nat.odd_iff] at ho; omega
    have hnot : j ∉ q.divisors := fun h => ho (hq.of_dvd_nat (Nat.mem_divisors.mp h).1)
    have he : Odd (j+1) := by rw [Nat.odd_iff]; omega
    rw [if_neg hnot]
    by_cases hx : ∃ d ∈ q.divisors, (2*2^a)*d=j <;>
      simp only [A237048, hjm, Nat.zero_ne_one, if_false, he.neg_one_pow, end_marker hq hjm hbound, hx, if_true] <;> norm_num

theorem width_interval_count {a q k : ℕ} (hq : Odd q) (hk : k ≤ rowLen (2^a*q)) :
    A249223 (2^a*q) k =
      ((q.divisors.filter (fun d => d ≤ k ∧ k < (2*2^a)*d)).card : ℤ) := by
  classical
  let R := 2*2^a
  have hR : 1 < R := by
    have h : 0 < 2^a := by positivity
    dsimp [R]
    omega
  have step (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ rowLen (2^a*q)) :
      (-1:ℤ)^(j+1) * A237048 (2^a*q) j =
      ∑ d ∈ q.divisors, ((if d=j then (1:ℤ) else 0) - (if R*d=j then 1 else 0)) := by
    rw [marker_eq hq hj hj', Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq']
    congr 1
    by_cases he : ∃ d ∈ q.divisors, R*d=j
    · obtain ⟨d,hd,h⟩ := he
      have he' : ∃ d ∈ q.divisors, (2*2^a)*d=j := ⟨d,hd,h⟩
      rw [if_pos he',Finset.sum_eq_single d]
      · simp [h]
      · intro e _ hne
        exact if_neg (fun hh => hne (Nat.eq_of_mul_eq_mul_left (by omega : 0<R) (hh.trans h.symm)))
      · simp [hd]
    · rw [if_neg he,Finset.sum_eq_zero]
      intro d hd
      exact if_neg (fun h => he ⟨d,hd,h⟩)
  unfold A249223
  calc
    _ = ∑ j ∈ Icc 1 k, ∑ d ∈ q.divisors,
          ((if d=j then (1:ℤ) else 0) - (if R*d=j then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact step j (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans hk)
    _ = ∑ d ∈ q.divisors, ((if d ∈ Icc 1 k then (1:ℤ) else 0) -
          (if R*d ∈ Icc 1 k then 1 else 0)) := by
      rw [Finset.sum_comm]
      simp [Finset.sum_sub_distrib]
    _ = _ := by
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have hRd : d ≤ R*d := by nlinarith [Nat.mul_le_mul_right d hR.le]
      simp only [Finset.mem_Icc]
      dsimp [R] at *
      split_ifs <;> omega
end A362809Width

namespace A362809Width
open OMA.S_oeis_a362809 Finset

private def WidthOne (n : ℕ) : Prop :=
  ∀ k ∈ Icc 1 (rowLen n), (∀ j ∈ Icc 1 k, A249223 n j ≠ 0) → A249223 n k ≤ 1

theorem width_iff (a q : ℕ) (hq : Odd q) :
    WidthOne (2^a*q) ↔ ∀ p, p.Prime → p ∣ q → 2*2^a < p := by
  classical
  let R := 2*2^a
  have hpow : 0 < 2^a := by positivity
  have hR : 1 < R := by dsimp [R]; omega
  have hqpos : 0 < q := by obtain ⟨t,ht⟩ := hq; omega
  have hone : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hqpos.ne'⟩
  constructor
  · intro hw p hp hpq
    by_contra! hle
    have hod := hq.of_dvd_nat hpq
    have hlt : p < R := by
      have := Nat.odd_iff.mp hod
      dsimp [R]; omega
    have hpq' := Nat.le_of_dvd hqpos hpq
    have hleg : p ≤ rowLen (2^a*q) := by
      apply index_iff.mpr
      have hpp : p+1 ≤ 2*2^a := hlt
      calc p*(p+1) ≤ q*(2*2^a) := Nat.mul_le_mul hpq' hpp
           _ = 2*(2^a*q) := by ring
    have hall (j : ℕ) (hj : j ∈ Icc 1 p) : A249223 (2^a*q) j ≠ 0 := by
      obtain ⟨hj1,hjp⟩ := mem_Icc.mp hj
      rw [width_interval_count hq (hjp.trans hleg)]
      have : 1 ∈ q.divisors.filter (fun d => d ≤ j ∧ j < (2*2^a)*d) :=
        mem_filter.mpr ⟨hone,hj1,by simpa only [Nat.mul_one] using hjp.trans_lt hlt⟩
      exact_mod_cast (Finset.card_pos.mpr ⟨1,this⟩).ne'
    have hh := hw p (mem_Icc.mpr ⟨hp.pos,hleg⟩) hall
    rw [width_interval_count hq hleg] at hh
    have hbig : ({1,p} : Finset ℕ) ⊆ q.divisors.filter (fun d => d ≤ p ∧ p < (2*2^a)*d) := by
      intro d hd
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl
      · exact mem_filter.mpr ⟨hone,hp.pos,by simpa only [Nat.mul_one] using hlt⟩
      · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpq,hqpos.ne'⟩,le_rfl,by
          have H := Nat.mul_lt_mul_of_pos_right hR hp.pos
          simpa only [Nat.one_mul] using H⟩
    have hh' := Finset.card_le_card hbig
    have ht : ({1,p} : Finset ℕ).card = 2 := by simp [Ne.symm hp.ne_one]
    rw [ht] at hh'
    omega
  · intro hpr k hk hnon
    obtain ⟨hk1,hkr⟩ := mem_Icc.mp hk
    have small {d : ℕ} (hd : d ∈ q.divisors) (hdR : d ≤ R) : d = 1 := by
      by_contra hx
      have hprime := Nat.minFac_prime hx
      have hpd := Nat.minFac_dvd d
      have hlow := hpr _ hprime (hpd.trans (Nat.mem_divisors.mp hd).1)
      have hup := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hpd
      change R < _ at hlow
      omega
    have hkR : k < R := by
      by_contra! hr
      have hn := hnon R (mem_Icc.mpr ⟨hR.le,hr⟩)
      rw [width_interval_count hq (hr.trans hkr)] at hn
      have hempty : (q.divisors.filter (fun d => d ≤ R ∧ R < (2*2^a)*d)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp hd
        rw [small hm h₁,Nat.mul_one] at h₂
        exact (lt_irrefl R) h₂
      simp [hempty] at hn
    rw [width_interval_count hq hkr]
    have hsub : (q.divisors.filter (fun d => d ≤ k ∧ k < (2*2^a)*d)) ⊆ {1} := by
      intro d hd
      obtain ⟨hm,h₁,_⟩ := mem_filter.mp hd
      exact mem_singleton.mpr (small hm (h₁.trans hkR.le))
    have := Finset.card_le_card hsub
    simpa using (show ((q.divisors.filter (fun d => d ≤ k ∧ k < (2*2^a)*d)).card : ℤ) ≤
      (({1} : Finset ℕ).card : ℤ) by exact_mod_cast this)

theorem odd_width {n : ℕ} (hn : Odd n) : WidthOne n := by
  have h : WidthOne (2^0*n) := (width_iff 0 n hn).mpr (by
    intro p hp hpn
    have he := Nat.odd_iff.mp (hn.of_dvd_nat hpn)
    have := hp.two_le
    simp only [pow_zero,Nat.mul_one]
    omega)
  simpa using h
end A362809Width

namespace A362809Block
open Finset
/-- The intervals [d,Rd) for divisors of u cover [1,Ru). -/
private def Dense (R u : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k < R*u → ∃ d, d ∣ u ∧ d ≤ k ∧ k < R*d

theorem dense_one (R : ℕ) : Dense R 1 := by
  intro k hk hb
  exact ⟨1,dvd_refl _,hk,hb⟩

theorem dense_mul {R u p : ℕ} (h : Dense R u) (hp : 0<p) (hsmall : p ≤ R*u) :
    Dense R (u*p) := by
  intro k hk hb
  by_cases hk' : k < R*u
  · obtain ⟨d,hd,hl,hr⟩ := h k hk hk'
    exact ⟨d,dvd_mul_of_dvd_left hd _,hl,hr⟩
  · have hdiv : k/p < R*u := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa only [Nat.mul_assoc] using hb)
    have hpos : 1 ≤ k/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    obtain ⟨d,hd,hl,hr⟩ := h (k/p) hpos hdiv
    refine ⟨d*p,mul_dvd_mul_right hd p,(Nat.le_div_iff_mul_le hp).mp hl,?_⟩
    simpa only [Nat.mul_assoc] using (Nat.div_lt_iff_lt_mul hp).mp hr

theorem extend_to_gap (R : ℕ) (v : ℕ) (hv : 0<v) :
    ∀ u, 0<u → Dense R u →
    ∃ U V, U*V=u*v ∧ u ∣ U ∧ 0<U ∧ 0<V ∧ Dense R U ∧
      ∀ p, p.Prime → p ∣ V → R*U < p := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro u hu hd
    by_cases stop : ∀ p, p.Prime → p ∣ v → R*u < p
    · exact ⟨u,v,rfl,dvd_refl _,hu,hv,hd,stop⟩
    push Not at stop
    obtain ⟨p,hp,hpv,hle⟩ := stop
    obtain ⟨t,ht⟩ := hpv
    have ht0 : 0<t := by by_contra! hx; simp [show t=0 by omega] at ht; omega
    have htv : t<v := by rw [ht]; nlinarith [Nat.mul_le_mul_right t hp.two_le]
    obtain ⟨U,V,hUV,hU,hUpos,hVpos,hD,hgap⟩ :=
      ih t htv ht0 (u*p) (Nat.mul_pos hu hp.pos) (dense_mul hd hp.pos hle)
    exact ⟨U,V,by rw [hUV,ht,Nat.mul_assoc],(dvd_mul_right u p).trans hU,
      hUpos,hVpos,hD,hgap⟩

theorem initial_block (R q : ℕ) (hq : 0 < q) :
    ∃ u v, u*v=q ∧ 0<u ∧ 0<v ∧ Dense R u ∧
      ∀ p, p.Prime → p ∣ v → R*u < p := by
  obtain ⟨u,v,huv,_,hu,hv,hd,hg⟩ := extend_to_gap R q hq 1 (by decide) (dense_one R)
  exact ⟨u,v,by simpa using huv,hu,hv,hd,hg⟩

theorem coprime_gap {R u v : ℕ} (hR : 1 ≤ R) (hu : 0<u)
    (hg : ∀ p, p.Prime → p ∣ v → R*u < p) : u.Coprime v := by
  by_contra h
  obtain ⟨p,hp,hpu,hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have := hg p hp hpv
  have := Nat.le_of_dvd hu hpu
  nlinarith [Nat.mul_le_mul_right u hR]

theorem coprime_2310_of_gap {R u v : ℕ} (h : 11 ≤ R*u)
    (hg : ∀ p, p.Prime → p ∣ v → R*u < p) : v.Coprime 2310 := by
  by_contra hh
  obtain ⟨p,hp,hv,hp'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  have hpmax : p ≤ 11 := by
    have hfac : p ∈ (2310:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hp',by decide⟩
    have ht : (2310:ℕ).primeFactors = {2,3,5,7,11} := by decide +kernel
    rw [ht] at hfac
    simp only [Finset.mem_insert,Finset.mem_singleton] at hfac
    omega
  have := hg p hp hv
  omega
end A362809Block

namespace A362809Cut
open A362809Width A362809Block OMA.S_oeis_a362809 Finset

theorem divisor_before_cutoff {R u v d : ℕ} (hpos : 0<d) (hd : d ∣ u*v)
    (hsmall : d ≤ R*u) (hg : ∀ p, p.Prime → p ∣ v → R*u<p) : d ∣ u := by
  have hc : d.Coprime v := by
    by_contra h
    obtain ⟨p,hp,hpd,hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have := hg p hp hpv
    have := Nat.le_of_dvd hpos hpd
    omega
  exact hc.dvd_of_dvd_mul_right hd

theorem width_positive_before_cutoff {a q u v k : ℕ} (hq : Odd q) (huv : u*v=q)
    (hd : Dense (2*2^a) u) (hk : 1 ≤ k) (hl : k ≤ rowLen (2^a*q))
    (hb : k < 2*2^a*u) : 0 < A249223 (2^a*q) k := by
  obtain ⟨d,hdu,hd1,hd2⟩ := hd k hk hb
  have hq0 : q ≠ 0 := by obtain ⟨j,h⟩ := hq; omega
  rw [width_interval_count hq hl]
  have hm : d ∈ q.divisors.filter (fun t => t ≤ k ∧ k < (2*2^a)*t) :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨huv ▸ dvd_mul_of_dvd_left hdu v,hq0⟩,hd1,hd2⟩
  exact_mod_cast (Finset.card_pos.mpr ⟨d,hm⟩)

theorem first_zero {a q u v : ℕ} (hq : Odd q) (huv : u*v=q) (hu : 0<u)
    (hv : 1<v) (hg : ∀ p, p.Prime → p ∣ v → 2*2^a*u<p)
    (hd : Dense (2*2^a) u) :
    let K := 2*2^a*u
    K ≤ rowLen (2^a*q) ∧ A249223 (2^a*q) K = 0 ∧
    ∀ j ∈ Icc 1 (K-1), 0 < A249223 (2^a*q) j := by
  let K := 2*2^a*u
  have hv' := hg _ (Nat.minFac_prime (by omega : v≠1)) (Nat.minFac_dvd v)
  have hvbig : K < v := lt_of_lt_of_le hv' (Nat.le_of_dvd (by omega : 0<v) (Nat.minFac_dvd v))
  have hleg : K ≤ rowLen (2^a*q) := by
    apply index_iff.mpr
    calc K*(K+1) ≤ K*v := Nat.mul_le_mul_left _ hvbig
         _ = _ := by unfold K; rw [← huv]; ring
  refine ⟨hleg,?_,?_⟩
  · change A249223 (2^a*q) K = 0
    rw [width_interval_count hq hleg]
    have he : (q.divisors.filter (fun d => d ≤ K ∧ K < 2*2^a*d)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d h
      obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp h
      have hdq := (Nat.mem_divisors.mp hm).1
      rw [← huv] at hdq
      have hdu := divisor_before_cutoff (Nat.pos_of_mem_divisors hm) hdq h₁ hg
      exact (not_lt_of_ge (Nat.mul_le_mul_left (2*2^a) (Nat.le_of_dvd hu hdu))) h₂
    simp [he]
  · intro j hj
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    change j ≤ K-1 at hj2
    have hjK : j<K := by omega
    exact width_positive_before_cutoff hq huv hd hj1 (hjK.le.trans hleg) hjK

theorem unbroken_if_single_block {a q : ℕ} (hq : Odd q) (hd : Dense (2*2^a) q)
    {j : ℕ} (hj : j ∈ Icc 1 (rowLen (2^a*q))) : 0 < A249223 (2^a*q) j := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  apply width_positive_before_cutoff (v:=1) hq (Nat.mul_one _) hd h₁ h₂
  have ht := index_iff.mp h₂
  have h := Nat.mul_le_mul_left j (by omega : 2 ≤ j+1)
  rw [Nat.mul_assoc 2]
  omega
end A362809Cut

namespace A362809Obstruction
open ArithmeticFunction Finset

-- Elementary geometric-series bound reused from our OEIS A392498 formalization.
lemma geom' (c : ℕ) : ∀ i : ℕ, (∑ k ∈ range (i + 1), (c + 1) ^ k) * c + 1 = (c + 1) ^ (i + 1) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have e : (c + 1) ^ (i + 1 + 1) = (c + 1) ^ (i + 1) * (c + 1) := pow_succ _ _
    rw [Finset.sum_range_succ, e]
    nlinarith [ih]

lemma geom (p : ℕ) (hp : 1 ≤ p) (i : ℕ) : (∑ k ∈ range (i + 1), p ^ k) * (p - 1) + 1 = p ^ (i + 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
  simpa using geom' c i

/-- The abundancy bound: `σ(n) * ∏ (p - 1) ≤ n * ∏ p` over the primes dividing `n`. -/
lemma sigma_bound (n : ℕ) :
    sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) ≤ n * ∏ p ∈ n.primeFactors, p := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton, Finset.prod_singleton,
      sigma_one_apply_prime_pow hp]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := geom p hp.one_lt.le (j + 1)
    have h2 : p ^ (j + 1 + 1) = p ^ (j + 1) * p := pow_succ p (j + 1)
    omega
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, hab.primeFactors_mul,
      Finset.prod_union hab.disjoint_primeFactors, Finset.prod_union hab.disjoint_primeFactors]
    calc sigma 1 a * sigma 1 b * ((∏ p ∈ a.primeFactors, (p - 1)) * ∏ p ∈ b.primeFactors, (p - 1))
        = (sigma 1 a * ∏ p ∈ a.primeFactors, (p - 1)) *
            (sigma 1 b * ∏ p ∈ b.primeFactors, (p - 1)) := by ring
      _ ≤ (a * ∏ p ∈ a.primeFactors, p) * (b * ∏ p ∈ b.primeFactors, p) :=
          Nat.mul_le_mul iha ihb
      _ = a * b * ((∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p) := by ring

private def small : Finset ℕ := {13,17,19,23,29,31,37,41,43,47}
private def ratio (p : ℕ) : ℚ := (p:ℚ)/(p-1)

theorem large_support (v : ℕ) (hv : 0<v) (hc : v.Coprime 2310)
    (heq : 2*sigma 1 v = 3*(v+1)) : 11 ≤ v.primeFactors.card := by
  classical
  by_contra! hf
  let s := v.primeFactors
  let B : ℚ := 47/46
  have hsmall (p : ℕ) (hp : p ∈ s) : p ∈ small ∨ 47 < p := by
    by_cases h : 47 < p
    · exact Or.inr h
    left
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpv := Nat.dvd_of_mem_primeFactors hp
    have hcop : p.Coprime 2310 := hc.coprime_dvd_left hpv
    have check : ∀ j : Fin 48, j.val.Prime → j.val.Coprime 2310 → j.val ∈ small := by decide +kernel
    exact check ⟨p,by omega⟩ hp' hcop
  have hpos (p : ℕ) (hp : p ∈ s) : 0 < (p:ℚ)-1 := by
    have h := (Nat.prime_of_mem_primeFactors hp).one_lt
    exact sub_pos.mpr (by exact_mod_cast h)
  have hlow (p : ℕ) (hp : p ∈ small) : 1 ≤ ratio p / B := by
    have check : ∀ j : Fin 48, j.val ∈ small → (1:ℚ) ≤ ratio j.val /(47/46) := by decide +kernel
    have hplt : p<48 := by
      simp only [small,Finset.mem_insert,Finset.mem_singleton] at hp
      omega
    exact check ⟨p,hplt⟩ hp
  have hprod : ∏ p ∈ s, ratio p ≤ B^10 * ∏ p ∈ small, (ratio p / B) := by
    calc
      _ ≤ ∏ p ∈ s, B * (if p ∈ small then ratio p/B else 1) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact div_nonneg (by positivity) (hpos p hp).le
        · intro p hp
          by_cases h : p ∈ small
          · rw [if_pos h]
            dsimp [B]; ring_nf; exact le_rfl
          · rw [if_neg h,mul_one]
            have hp47 := (hsmall p hp).resolve_left h
            have hp47' : (47:ℚ) < p := by exact_mod_cast hp47
            apply (div_le_iff₀ (hpos p hp)).mpr
            dsimp [B]; linarith
      _ = B^s.card * ∏ p ∈ s ∩ small, (ratio p/B) := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_ite_mem]
      _ ≤ _ := by
        apply mul_le_mul
        · exact pow_le_pow_right₀ (by norm_num [B]) (show s.card ≤ 10 by change v.primeFactors.card ≤ 10; omega)
        · exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
            (fun p hp => (zero_le_one.trans (hlow p (Finset.mem_inter.mp hp).2)))
            (fun p hp _ => hlow p hp)
        · exact Finset.prod_nonneg fun p hp => zero_le_one.trans (hlow p (Finset.mem_inter.mp hp).2)
        · positivity
  have hnum : B^10 * ∏ p ∈ small, (ratio p/B) < 3/2 := by decide +kernel
  have hs : (sigma 1 v : ℚ) * (∏ p ∈ s, ((p-1:ℕ):ℚ)) ≤ (v:ℚ) * ∏ p ∈ s, (p:ℚ) := by
    have hh : ((sigma 1 v * ∏ p ∈ s, (p-1) : ℕ) : ℚ) ≤ ((v * ∏ p ∈ s, p : ℕ) : ℚ) := by
      exact_mod_cast sigma_bound v
    push_cast at hh
    exact hh
  have hden : 0 < ∏ p ∈ s, ((p-1:ℕ):ℚ) := Finset.prod_pos fun p hp => by
    have hh := (Nat.prime_of_mem_primeFactors hp).one_lt
    exact_mod_cast (show 0 < p-1 by omega)
  have hratio : (∏ p ∈ s, ratio p) = (∏ p ∈ s, (p:ℚ)) / (∏ p ∈ s, ((p-1:ℕ):ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have h := (Nat.prime_of_mem_primeFactors hp).two_le
    simp [ratio,Nat.cast_sub (by omega : 1 ≤ p)]
  have hfinal := lt_of_le_of_lt hprod hnum
  rw [hratio, div_lt_iff₀ hden] at hfinal
  have hv' : (0:ℚ) < v := by exact_mod_cast hv
  have he : 2*(sigma 1 v:ℚ) = 3*((v:ℚ)+1) := by exact_mod_cast heq
  have hscale := congrArg (fun t : ℚ => t * (∏ p ∈ s, ((p-1:ℕ):ℚ))) he
  nlinarith [mul_lt_mul_of_pos_left hfinal hv']
end A362809Obstruction

namespace OMA.R_oeis_a362809_R1
open OMA.S_oeis_a362809 ArithmeticFunction A362809Block A362809Width

/-- Area of the connected component cut off by the first multiplicative gap
in the odd divisors. The width profile up to this gap is proved above. -/
def H1 : Prop := ∀ a u v : ℕ, 0<u → 0<v → Odd (u*v) →
    (∀ k, 1 ≤ k → k < 2*2^a*u → ∃ d, d ∣ u ∧ d ≤ k ∧ k < 2*2^a*d) →
    (∀ p, p.Prime → p ∣ v → 2*2^a*u < p) →
    2*(firstPart (2^a*(u*v))).ncard = (v+1)*sigma 1 (2^a*u)

/-- The remaining odd divisor-sum obstruction with small primes excluded.
The lower bound of eleven on the number of distinct prime factors is unconditional. -/
def H2 : Prop := ∀ v : ℕ, 0<v → v.Coprime 2310 → 11 ≤ v.primeFactors.card →
    2*sigma 1 v ≠ 3*(v+1)

theorem no_rough_solution (h : H2) {v : ℕ} (hv : 0<v) (hc : v.Coprime 2310) :
    2*sigma 1 v ≠ 3*(v+1) :=
  fun eqn => h v hv hc (A362809Obstruction.large_support v hv hc eqn) eqn

theorem sigma_gap {a u v : ℕ} (hu : 0<u) (ho : Odd (u*v))
    (hg : ∀ p, p.Prime → p ∣ v → 2*2^a*u < p) :
    sigma 1 (2^a*(u*v)) = sigma 1 (2^a*u) * sigma 1 v := by
  have h2v := (ho.of_dvd_nat (dvd_mul_left v u)).coprime_two_left
  have hR : 1 ≤ 2*2^a := by
    have : 0<2^a := by positivity
    omega
  rw [← Nat.mul_assoc, isMultiplicative_sigma.map_mul_of_coprime
    ((h2v.pow_left a).mul_left (coprime_gap hR hu hg))]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362809.main := by
  intro h1 h2 n hn harea
  obtain ⟨a,q,hq,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n≠0)
  have hqpos : 0 < q := by obtain ⟨l,hl⟩ := hq; omega
  obtain ⟨u,v,huv,hu,hv,hd,hg⟩ := initial_block (2*2^a) q hqpos
  apply (width_iff a q hq).mpr
  intro p hp hpq
  by_contra! hsmall
  have hlu : p ∣ u := by
    rw [← huv] at hpq
    rcases hp.dvd_mul.mp hpq with h|h
    · exact h
    · have hg' := hg p hp h
      have h := Nat.mul_le_mul_left (2*2^a) hu
      simp only [Nat.mul_one] at h
      omega
  have hodd := Nat.odd_iff.mp (hq.of_dvd_nat hpq)
  have hleast := hp.two_le
  have hp3 : 3 ≤ p := by omega
  have hRp : p < 2*2^a := by omega
  have hRu : 11 ≤ 2*2^a*u := by
    have pp := Nat.le_of_dvd hu hlu
    have H : 4 ≤ 2*2^a := by omega
    exact (by nlinarith [Nat.mul_le_mul H (hp3.trans pp)])
  have hc := coprime_2310_of_gap hRu hg
  have H := h1 a u v hu hv (huv ▸ hq) hd hg
  rw [← huv] at harea
  rw [sigma_gap hu (huv ▸ hq) hg] at harea
  have hσ := sigma_pos 1 (2^a*u) (by positivity)
  apply no_rough_solution h2 hv hc
  apply Nat.eq_of_mul_eq_mul_left hσ
  nlinarith [H,harea]

/-- Conversely each rough divisor-sum solution gives a concrete obstruction
at n = 6v, assuming the same geometric area identity. -/
theorem converse (h1 : H1) (hmain : type_of% @OMA.S_oeis_a362809.main) : H2 := by
  intro v hv hc _ heq
  have small (p : ℕ) (hp : p.Prime) (hpv : p ∣ v) : 12 < p := by
    by_contra! h
    have check : ∀ j : Fin 13, j.val.Prime → j.val ∣ 2310 := by decide +kernel
    have hpd := check ⟨p,by omega⟩ hp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpv,hpd⟩) hc
  have ho : Odd v := Nat.coprime_two_right.mp
    (hc.coprime_dvd_right (by decide : 2 ∣ 2310))
  have ho3 : Odd (3*v) := (by decide : Odd 3).mul ho
  have hd : Dense (2*2^1) 3 := by
    simpa using dense_mul (dense_one (2*2^1)) (by decide : 0 < 3) (by decide : 3≤(2*2^1)*1)
  have hg : ∀ p, p.Prime → p ∣ v → 2*2^1*3 < p := small
  have H := h1 1 3 v (by decide) hv ho3 hd hg
  have hm := sigma_gap (a:=1) (by decide : 0<3) ho3 hg
  have surface : 3 * (firstPart (2^1*(3*v))).ncard = sigma 1 (2^1*(3*v)) := by
    rw [hm]
    nlinarith [congrArg (fun t => sigma 1 (2^1*3)*t) heq]
  have width := hmain (2^1*(3*v)) (by simp only [pow_one]; omega) surface
  have hp := (width_iff 1 (3*v) ho3).mp width 3 (by decide) (dvd_mul_right _ _)
  omega

theorem exact_obstruction (h1 : H1) : (type_of% @OMA.S_oeis_a362809.main) ↔ H2 :=
  ⟨converse h1,main h1⟩
end OMA.R_oeis_a362809_R1
