import OMAStatements.S_oeis_a327295

/-!
# A finite prime-factor search for the totient congruence

Thomas Ordowski asks whether a composite integer n greater than 4 can be congruent to the largest exponent in its prime factorization modulo Euler’s totient φ(n). If n is squarefree, its largest exponent is 1. The remaining existence question is Lehmer’s totient problem. The earlier closed reduction by @kaitsbox37-pixel already gave the squarefree reduction. This submission develops a terminating prime-factor search with an exact converse and quantitative pruning. [OEIS entry](https://oeis.org/A327295) · [Earlier Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/145820)

Write U for the product of the primes chosen so far, V for the product of their predecessors, and k for (n−1)/φ(n). If r prime factors remain, the next prime q satisfies q < r(U+1). For a specified factor count r, the quotient k is an integer in [2,2^r), so there are finitely many choices and every branch terminates. With one prime left, its value is forced. With two left, a positive factorization gives a divisor test. Conversely, each successful root search with more than ten distinct primes reconstructs an actual composite counterexample.

Exact rational bounds on the product of p/(p−1) show that every counterexample has at least eleven distinct prime factors, and one divisible by 3 has at least fifty-four. Lean verifies these numerical bounds as well as the search characterization. Stronger lower bounds for Lehmer numbers are known in the literature. The open obligation is to rule out successes uniformly across all remaining factor counts. [R. Pinch on Lehmer numbers](https://antsmath.org/ANTSVII/Poster/Pinch_Poster3.pdf)
-/

namespace OMA.A327295
open OMA.S_oeis_a327295

theorem squarefree_exponent {n : ℕ} (hn : 1<n) (sf : Squarefree n) : e n=1 := by
  have nz : n≠0 := by omega
  apply le_antisymm
  · exact Finset.sup_le (fun p _ => sf.natFactorization_le_one p)
  · have pr := Nat.minFac_prime hn.ne'
    have mem := Nat.mem_primeFactors.mpr ⟨pr,Nat.minFac_dvd n,nz⟩
    exact (pr.factorization_pos_of_dvd nz (Nat.minFac_dvd n)).trans_le (Finset.le_sup mem)

theorem pow_gap (p t : ℕ) (hp : 2≤p) : t+3 < p^(t+2) := by
  induction t with
  | zero => simp only [Nat.zero_add]; nlinarith
  | succ t ih =>
    rw [show t+1+2=(t+2)+1 by omega,pow_succ]
    nlinarith

theorem four_dvd_totient {n : ℕ} (hn : 4<n) (h4 : 4∣n) : 4∣n.totient := by
  obtain ⟨m,rfl⟩ := h4
  by_cases hm : 2∣m
  · have h8 : 8∣4*m := by obtain ⟨k,rfl⟩ := hm;exact ⟨k,by ring⟩
    exact (show Nat.totient 8=4 by decide) ▸ Nat.totient_dvd_of_dvd h8
  · have mo : Odd m := Nat.odd_iff.mpr (by omega)
    have cop : Nat.Coprime 4 m := by simpa using (mo.coprime_two_left.pow_left 2)
    rw [Nat.totient_mul cop,show Nat.totient 4=2 by decide]
    obtain ⟨a,ha⟩ := Nat.totient_even (by omega : 2 < m)
    exact ⟨a,by omega⟩

theorem nonsquarefree_impossible {n : ℕ} (hn : 4<n) (cong : n ≡ e n [MOD n.totient]) :
    Squarefree n := by
  have nz : n≠0 := by omega
  by_contra non
  have high : 2≤e n := by
    by_contra! low
    apply non
    apply Nat.squarefree_of_factorization_le_one nz
    intro p
    by_cases mem : p∈n.primeFactors
    · have le : n.factorization p ≤ e n := Finset.le_sup mem
      omega
    · by_contra! pos
      apply mem
      exact show p ∈ n.factorization.support from (Finsupp.mem_support_iff.mpr (by omega))
  obtain ⟨p,mem,le⟩ := (Finset.le_sup_iff (f:=n.factorization) (s:=n.primeFactors)
    (show ⊥<e n by change 0<e n;omega)).mp (le_refl (e n))
  have eq : n.factorization p=e n := le_antisymm (Finset.le_sup mem) le
  have pr := Nat.prime_of_mem_primeFactors mem
  let t := e n-1
  have E : e n=t+1 := by dsimp [t];omega
  have div : p^(t+1)∣n := by simpa only [←E,←eq] using Nat.ordProj_dvd n p
  have dp : p^t ∣ n.totient := (dvd_mul_right _ (p-1)).trans
    ((Nat.totient_prime_pow_succ pr t) ▸ Nat.totient_dvd_of_dvd div)
  have ediv := (cong.dvd_iff dp).mp ((pow_dvd_pow p (Nat.le_succ t)).trans div)
  have bound := Nat.le_of_dvd (by omega : 0<e n) ediv
  have ht : t=1 := by
    by_contra ne
    obtain ⟨k,hk⟩ : ∃ k, t=k+2 := ⟨t-2,by omega⟩
    have gap := pow_gap p k pr.two_le
    rw [hk] at bound
    omega
  have hp : p=2 := by rw [ht,pow_one] at bound;have := pr.two_le;omega
  have four : 4∣n := by simpa [hp,ht] using div
  have bad := (cong.dvd_iff (four_dvd_totient hn four)).mp four
  omega

end OMA.A327295

namespace OMA.A327295
open Finset
private def numerator (s : Finset ℕ) := ∏ p ∈ s,p
private def denominator (s : Finset ℕ) := ∏ p ∈ s,(p-1)

theorem denominator_le (s : Finset ℕ) : denominator s ≤ numerator s :=
  Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1)

theorem denominator_lt {s : Finset ℕ} (ne : s.Nonempty) (pos : ∀ p∈s,2≤p) :
    denominator s < numerator s := by
  obtain ⟨p,hp⟩ := ne
  exact Finset.prod_lt_prod (fun q h => by have := pos q h;omega)
    (fun q _ => Nat.sub_le q 1) ⟨p,hp,by have := pos p hp;omega⟩

theorem tail_product (s : Finset ℕ) (q : ℕ) (lower : ∀ p∈s, q≤p) :
    q*numerator s ≤ q*denominator s+s.card*numerator s := by
  induction s using Finset.induction_on with
  | empty => simp [numerator,denominator]
  | @insert p s h ih =>
    have lo := lower p (mem_insert_self ..)
    have prev := ih (fun r hr => lower r (mem_insert_of_mem hr))
    rw [numerator,denominator,Finset.prod_insert h,Finset.prod_insert h,card_insert_of_notMem h]
    change q*(p*numerator s) ≤ q*((p-1)*denominator s)+(s.card+1)*(p*numerator s)
    have d := denominator_le s
    by_cases hp : p=0
    · have : q=0 := by omega
      simp [hp,this]
    · have P : p-1+1=p := by omega
      have c := Nat.mul_le_mul lo d
      have M := Nat.mul_le_mul_left p prev
      nlinarith only [c,M,congrArg (fun z => q*z*denominator s) P]

theorem next_factor {s : Finset ℕ} {a b k q : ℕ} (ne : s.Nonempty) (pos : ∀ p∈s,2≤p)
    (first : ∀ p∈s,q≤p) (_ha : 0<a) (hb : 0<b) (hk : 2≤k)
    (eq : a*numerator s=k*b*denominator s+1) :
    a<k*b ∧ q*(k*b-a)<s.card*(k*b) ∧ q<s.card*(a+1) := by
  have D := denominator_lt ne pos
  have nz : 0<numerator s := by omega
  have big : 2≤k*b := by nlinarith
  have gap : a<k*b := by
    by_contra! rev
    have c := Nat.mul_le_mul_right (denominator s) rev
    have d := Nat.mul_le_mul_left a (show denominator s+1≤numerator s by omega)
    nlinarith
  have L := Nat.mul_le_mul_left (k*b) (tail_product s q first)
  have add : k*b-a+a=k*b := Nat.sub_add_cancel gap.le
  have sharp : q*(k*b-a)<s.card*(k*b) := by
    by_contra! rev
    have c := Nat.mul_le_mul_right (numerator s) rev
    have delta := congrArg (fun z => q*z*numerator s) add
    have eq' := congrArg (fun z => q*z) eq
    by_cases z : q=0
    · have sc := Finset.card_pos.mpr ne
      nlinarith
    · nlinarith only [c,delta,eq',L, Nat.pos_of_ne_zero z]
  have gpos : 1≤k*b-a := by omega
  have gain := Nat.mul_le_mul_left a gpos
  have qb : q<s.card*(a+1) := by
    by_contra! rev
    have c := Nat.mul_le_mul_right (k*b-a) rev
    have step : k*b ≤ (a+1)*(k*b-a) := by nlinarith
    have d := Nat.mul_le_mul_left s.card step
    nlinarith only [d,c,sharp]
  exact ⟨gap,sharp,qb⟩

/-- An explicit upper bound when there are r prime factors still to choose. -/
private def searchBound : ℕ → ℕ → ℕ
  | 0, A => A
  | r+1, A => searchBound r ((r+1)*A*(A+1))

theorem prefix_bound (s : Finset ℕ) (a b k A : ℕ) (ha : 0<a) (hb : 0<b)
    (hk : 2≤k) (hA : a≤A) (pos : ∀ p∈s,2≤p)
    (eq : a*numerator s=k*b*denominator s+1) :
    a*numerator s ≤ searchBound s.card A := by
  induction s using Finset.strongInductionOn generalizing a b A with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · let q := s.min' ne
      have mem := s.min'_mem ne
      have minimal (p) (h : p∈s) : q≤p := s.min'_le _ h
      have bound := (next_factor ne pos minimal ha hb hk eq).2.2
      have qpos := pos _ mem
      let tail := s.erase q
      have u : numerator s=q*numerator tail := by
        exact (Finset.mul_prod_erase s id mem).symm
      have v : denominator s=(q-1)*denominator tail := by
        exact (Finset.mul_prod_erase s (fun p => p-1) mem).symm
      have ce : tail.card+1=s.card := Finset.card_erase_add_one mem
      have step := ih tail (Finset.erase_ssubset mem) (a*q) (b*(q-1))
        (s.card*A*(A+1)) (Nat.mul_pos ha (by omega)) (Nat.mul_pos hb (by omega))
        (by have hu := Nat.mul_le_mul hA bound.le;have hv := Nat.mul_le_mul_left s.card (Nat.add_le_add_right hA 1)
            have hw := Nat.mul_le_mul_left A hv;nlinarith only [hu,hw])
        (fun p hp => pos p (Finset.mem_of_mem_erase hp))
        (by rw [u,v] at eq; nlinarith only [eq])
      rw [u,←ce,searchBound]
      rw [ce]
      simpa only [Nat.mul_assoc] using step
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne];simpa [numerator,searchBound] using hA

end OMA.A327295

namespace OMA.A327295
open OMA.S_oeis_a327295 Finset

private def bad (n : ℕ) : Prop := 4<n ∧ ¬n.Prime ∧ n ≡ e n [MOD n.totient]

theorem index_data {n : ℕ} (h : bad n) : ∃ k : ℕ, 2≤k ∧ n=k*n.totient+1 := by
  have sf := nonsquarefree_impossible h.1 h.2.2
  have E := squarefree_exponent (by have := h.1;omega : 1<n) sf
  have C := h.2.2
  rw [E] at C
  have d := (Nat.modEq_iff_dvd' (by have := h.1;omega : 1≤n)).mp C.symm
  obtain ⟨k,e⟩ := d
  have pos := h.1
  have eq : n=k*n.totient+1 := by rw [Nat.mul_comm] at e;omega
  refine ⟨k,?_,eq⟩
  by_contra! sm
  interval_cases k
  · simp at eq;omega
  · have ht : n.totient=n-1 := by simpa using (show n.totient=n-1 by simpa using e.symm)
    exact h.2.1 ((Nat.totient_eq_iff_prime (by omega)).mp ht)

theorem pf_equation {n : ℕ} (h : bad n) : ∃ k : ℕ, 2≤k ∧
    numerator n.primeFactors = k*denominator n.primeFactors+1 ∧ numerator n.primeFactors=n := by
  have sf := nonsquarefree_impossible h.1 h.2.2
  have nu := Nat.prod_primeFactors_of_squarefree sf
  obtain ⟨k,hk,eq⟩ := index_data h
  have hd : n.totient=denominator n.primeFactors := by
    rw [Nat.totient_eq_div_primeFactors_mul,nu,Nat.div_self (by have := h.1;omega),one_mul]
    rfl
  exact ⟨k,hk,by change (∏ p ∈ n.primeFactors,p)=_;rwa [nu,← hd],nu⟩

theorem independent_primes {n p q : ℕ} (h : bad n) (hp : p∈n.primeFactors) (hq : q∈n.primeFactors) :
    ¬q ∣ p-1 := by
  obtain ⟨k,_,eq⟩ := index_data h
  have pr := Nat.prime_of_mem_primeFactors hp
  have qr := Nat.prime_of_mem_primeFactors hq
  have dt := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.totient_prime pr] at dt
  intro d
  have v := dvd_mul_of_dvd_right (d.trans dt) k
  have u := Nat.dvd_of_mem_primeFactors hq
  rw [eq] at u
  exact qr.not_dvd_one ((Nat.dvd_add_right v).mp u)

theorem odd_primes {n : ℕ} (h : bad n) : 2∉n.primeFactors := by
  obtain ⟨k,_,eq⟩ := index_data h
  obtain ⟨t,ht⟩ := Nat.totient_even (by have := h.1;omega : 2 < n)
  intro mem
  have dv := Nat.dvd_of_mem_primeFactors mem
  have eq' : n=2*(k*t)+1 := by rw [eq,ht];ring
  omega

theorem index_mod_three {n k : ℕ} (h : bad n) (three : 3∈n.primeFactors)
    (eq : n=k*denominator n.primeFactors+1) : k%3=1 := by
  let tail := n.primeFactors.erase 3
  have part : denominator n.primeFactors=2*denominator tail := by
    exact (Finset.mul_prod_erase n.primeFactors (fun p => p-1) three).symm
  have one : denominator tail ≡ 1 [MOD 3] := by
    unfold denominator
    have lg (p : ℕ) (hp : p∈tail) : p-1 ≡ 1 [MOD 3] := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
      have P := Nat.prime_of_mem_primeFactors mem
      have a := independent_primes h mem three
      have b : ¬3∣p := by intro d;exact ne ((Nat.prime_dvd_prime_iff_eq (by decide) P).mp d).symm
      change (p-1)%3=1%3;have := P.two_le;omega
    simpa using Nat.ModEq.prod lg
  have zero := Nat.dvd_of_mem_primeFactors three
  rw [part] at eq
  have red := ((one.mul_left 2).mul_left k).add_right 1
  rw [←eq] at red
  have z := (Nat.modEq_zero_iff_dvd.mpr zero).symm.trans red
  change 0%3=(k*(2*1)+1)%3 at z
  simp only [mul_one] at z
  omega

end OMA.A327295

namespace OMA.A327295

theorem forced_last {a b k q : ℕ} (ha : 0<a) (hb : 0<b) (hk : 2≤k) (hq : 2≤q)
    (eq : a*q=k*b*(q-1)+1) : 0<k*b-a ∧ (q-1)*(k*b-a)=a-1 ∧
    q=(a-1)/(k*b-a)+1 ∧ q-1∣a-1 := by
  have eff : a*numerator {q}=k*b*denominator {q}+1 := by simpa [numerator,denominator] using eq
  have cond := (next_factor (s:={q}) (q:=q) (by simp) (by simpa) (by simp) ha hb hk eff).1
  have pos : 0<k*b-a := by omega
  have ex : (q-1)*(k*b-a)=a-1 := by
    have eq₁ : (q-1)+1=q := by omega
    have eq₂ : (k*b-a)+a=k*b := by omega
    have eq₃ : (a-1)+1=a := by omega
    nlinarith only [eq,eq₃,congrArg (fun z => a*z) eq₁,congrArg (fun z => (q-1)*z) eq₂]
  exact ⟨pos,ex,by rw [←ex,Nat.mul_div_left _ pos];omega,⟨k*b-a,ex.symm⟩⟩

/-- When two primes remain, both shifted factors are positive divisors of one explicit number. -/
theorem last_pair {a b k p q : ℕ} (ha : 0<a) (hb : 0<b) (hk : 2≤k) (hp : 2≤p) (hq : 2≤q)
    (eq : a*p*q=k*b*((p-1)*(q-1))+1) :
    let d := k*b-a
    0<d ∧ k*b<d*p ∧ k*b<d*q ∧
    (d*p-k*b)*(d*q-k*b)=k*b*(a-1)+a := by
  dsimp only
  have ep : a*p*q=k*(b*(p-1))*(q-1)+1 := by nlinarith only [eq]
  have eq' : a*q*p=k*(b*(q-1))*(p-1)+1 := by nlinarith only [eq]
  have P := (forced_last (a:=a*p) (b:=b*(p-1)) (Nat.mul_pos ha (by omega))
    (Nat.mul_pos hb (by omega)) hk hq ep).1
  have Q := (forced_last (a:=a*q) (b:=b*(q-1)) (Nat.mul_pos ha (by omega))
    (Nat.mul_pos hb (by omega)) hk hp eq').1
  have pl : a*p<k*(b*(p-1)) := by omega
  have ql : a*q<k*(b*(q-1)) := by omega
  have E : p-1+1=p := by omega
  have F : q-1+1=q := by omega
  have d : a<k*b := by
    by_contra! rev
    have V := Nat.mul_le_mul_right p rev
    nlinarith only [V,pl,congrArg (fun t => k*b*t) E]
  have G : k*b-a+a=k*b := Nat.sub_add_cancel d.le
  have shift (x : ℕ) (hh : x-1+1=x) (hm : a*x<k*(b*(x-1))) : k*b<(k*b-a)*x := by
    nlinarith only [congrArg (fun t => k*b*t) hh,congrArg (fun t => t*x) G,hm]
  have Bp := shift p E pl
  have Bq := shift q F ql
  refine ⟨by omega,Bp,Bq,?_⟩
  zify [show 1≤a by omega,hp.trans' (by decide : 1≤2),hq.trans' (by decide : 1≤2),d.le,Bp.le,Bq.le] at eq ⊢
  linear_combination -((k:ℤ)*b-a)*eq

theorem factor_count_search {n : ℕ} (h : OMA.A327295.bad n) :
    n ≤ searchBound n.primeFactors.card 1 := by
  obtain ⟨k,hk,eq,nu⟩ := pf_equation h
  have u := prefix_bound n.primeFactors 1 1 k 1 (by decide) (by decide) hk le_rfl
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le) (by simpa using eq)
  simpa [nu] using u

end OMA.A327295

namespace OMA.A327295
open Finset

private def weight (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)

theorem one_le_weight {p : ℕ} (hp : 2≤p) : 1≤weight p := by
  have h : (2:ℚ)≤p := by exact_mod_cast hp
  unfold weight;apply (le_div_iff₀ (by linarith)).mpr;linarith

theorem weight_antitone {p q : ℕ} (hp : 2≤p) (hpq : p≤q) : weight q≤weight p := by
  have h : (2:ℚ)≤p := by exact_mod_cast hp
  have le : (p:ℚ)≤q := by exact_mod_cast hpq
  unfold weight
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private def allowed (yes no : List ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ p∉no ∧ ∀ q∈yes, ¬q∣p-1

private instance decideAllowed (yes no : List ℕ) (p : ℕ) : Decidable (allowed yes no p) := by
  unfold allowed;infer_instance

private def pool (T : ℕ) (yes no : List ℕ) : Finset ℕ :=
  (range (T+1)).filter (allowed yes no)

private def envelope (r T : ℕ) (yes no : List ℕ) : ℚ :=
  weight T^r * ∏ p ∈ pool T yes no, (weight p/weight T)

theorem envelope_valid {s : Finset ℕ} {r T : ℕ} {yes no : List ℕ}
    (ht : 2≤T) (hr : s.card≤r) (ok : ∀p∈s,allowed yes no p) :
    ∏ p ∈ s, weight p ≤ envelope r T yes no := by
  let t := pool T yes no
  let f (p : ℕ) := if p ∈ t then weight p/weight T else 1
  have B := one_le_weight ht
  have posB : 0<weight T := by linarith
  have member (p : ℕ) (hp : p∈t) : p≤T ∧ 2≤p := by
    obtain ⟨bound,a⟩ := Finset.mem_filter.mp hp
    exact ⟨by simpa using mem_range.mp bound,a.1.two_le⟩
  have big (p : ℕ) : 1≤f p := by
    dsimp [f]
    split_ifs with h
    · have m := member p h
      exact (one_le_div posB).mpr (weight_antitone m.2 m.1)
    · exact le_rfl
  have point (p : ℕ) (hp : p∈s) : weight p ≤ weight T*f p := by
    dsimp [f]
    split_ifs with h
    · field_simp;exact le_rfl
    · rw [mul_one]
      apply weight_antitone ht
      by_contra! lt
      exact h (Finset.mem_filter.mpr ⟨mem_range.mpr (by omega),ok _ hp⟩)
  have ds : ∏ p ∈ s, f p = ∏ p ∈ s∩t, f p := by
    symm
    apply Finset.prod_subset (Finset.inter_subset_left ..)
    intro p hp hn
    have nt : p∉t := fun h => hn (Finset.mem_inter.mpr ⟨hp,h⟩)
    simp [f,nt]
  have sub : ∏ p ∈ s∩t,f p ≤ ∏ p ∈ t,f p :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.inter_subset_right ..)
      (fun p _ => (by linarith [big p])) (fun p _ _ => big p)
  calc
    _ ≤ ∏ p ∈ s, (weight T*f p) := Finset.prod_le_prod
      (fun p hp => by linarith [one_le_weight (ok _ hp).1.two_le]) point
    _ = weight T^s.card * ∏ p ∈ s∩t,f p := by rw [Finset.prod_mul_distrib,Finset.prod_const,ds]
    _ ≤ weight T^r * ∏ p ∈ t,f p := mul_le_mul (pow_le_pow_right₀ B hr) sub
      (Finset.prod_nonneg fun p _ => by linarith [big p]) (by positivity)
    _ = _ := by unfold envelope;congr 1;apply Finset.prod_congr rfl;intro p hp;simp [f,t] at hp ⊢;simp_all

theorem ratio_bound {s : Finset ℕ} {k : ℕ} (pos : ∀p∈s,2≤p)
    (eq : numerator s=k*denominator s+1) : (k:ℚ)<∏p∈s,weight p := by
  have D : 0<denominator s := Finset.prod_pos (fun p hp => by have := pos p hp;omega)
  have R : (∏p∈s,weight p)=(numerator s:ℚ)/(denominator s:ℚ) := by
    unfold numerator denominator weight
    push_cast
    rw [Finset.prod_div_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (by have := pos p hp;omega),Nat.cast_one]
  rw [R]
  apply (lt_div_iff₀ (by exact_mod_cast D)).mpr
  exact_mod_cast (show k*denominator s<numerator s by omega)

end OMA.A327295

namespace OMA.A327295
open Finset

private theorem enumerated_0 : pool 73 [5, 7, 13, 23] [2, 3] = {5, 7, 13, 17, 19, 23, 37, 59, 67, 73} := by decide +kernel

theorem bound_0 : envelope 10 73 [5, 7, 13, 23] [2, 3] < 2 := by
  norm_num [envelope, enumerated_0, weight, Finset.prod_insert]

private theorem enumerated_1 : pool 73 [5, 7, 13] [2, 3, 23] = {5, 7, 13, 17, 19, 37, 47, 59, 67, 73} := by decide +kernel

theorem bound_1 : envelope 10 73 [5, 7, 13] [2, 3, 23] < 2 := by
  norm_num [envelope, enumerated_1, weight, Finset.prod_insert]

private theorem enumerated_2 : pool 67 [5, 7] [2, 3, 13] = {5, 7, 17, 19, 23, 37, 47, 53, 59, 67} := by decide +kernel

theorem bound_2 : envelope 10 67 [5, 7] [2, 3, 13] < 2 := by
  norm_num [envelope, enumerated_2, weight, Finset.prod_insert]

private theorem enumerated_3 : pool 53 [5] [2, 3, 7] = {5, 13, 17, 19, 23, 29, 37, 43, 47, 53} := by decide +kernel

theorem bound_3 : envelope 10 53 [5] [2, 3, 7] < 2 := by
  norm_num [envelope, enumerated_3, weight, Finset.prod_insert]

private theorem enumerated_4 : pool 41 [] [2, 3, 5] = {7, 11, 13, 17, 19, 23, 29, 31, 37, 41} := by decide +kernel

theorem bound_4 : envelope 10 41 [] [2, 3, 5] < 2 := by
  norm_num [envelope, enumerated_4, weight, Finset.prod_insert]

private theorem enumerated_5 : pool 100 [3] [2] = {3, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89} := by decide +kernel

theorem bound_5 : envelope 53 100 [3] [2] < 4 := by
  norm_num [envelope, enumerated_5, weight, Finset.prod_insert]

theorem certificates :
    envelope 10 73 [5, 7, 13, 23] [2, 3] < 2 ∧
    envelope 10 73 [5, 7, 13] [2, 3, 23] < 2 ∧
    envelope 10 67 [5, 7] [2, 3, 13] < 2 ∧
    envelope 10 53 [5] [2, 3, 7] < 2 ∧
    envelope 10 41 [] [2, 3, 5] < 2 ∧
    envelope 53 100 [3] [2] < 4 :=
  ⟨bound_0, bound_1, bound_2, bound_3, bound_4, bound_5⟩

theorem compare {n k r T : ℕ} {yes no : List ℕ} (h : bad n)
    (eq : numerator n.primeFactors=k*denominator n.primeFactors+1)
    (bound : n.primeFactors.card≤r) (ht : 2≤T)
    (inside : ∀q∈yes,q∈n.primeFactors) (outside : ∀q∈no,q∉n.primeFactors) :
    (k:ℚ)<envelope r T yes no := by
  apply (ratio_bound (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le) eq).trans_le
  apply envelope_valid ht bound
  intro p hp
  exact ⟨Nat.prime_of_mem_primeFactors hp,fun hn => outside _ hn hp,
    fun q hq => independent_primes h hp (inside _ hq)⟩

theorem three_case {n : ℕ} (h : bad n) (three : 3∈n.primeFactors) : 53<n.primeFactors.card := by
  by_contra! cap
  obtain ⟨k,hk,eq,nu⟩ := pf_equation h
  have mod := index_mod_three h three (nu ▸ eq)
  have low : 4≤k := by omega
  have est := compare (T:=100) (yes:=[3]) (no:=[2]) h eq cap (by decide)
    (by simpa using three) (by simpa using odd_primes h)
  have u := certificates.2.2.2.2.2
  have lo : (4:ℚ)≤k := by exact_mod_cast low
  linarith

theorem ten_factors {n : ℕ} (h : bad n) : 10<n.primeFactors.card := by
  by_contra! cap
  obtain ⟨k,hk,eq,nu⟩ := pf_equation h
  have lo : (2:ℚ)≤k := by exact_mod_cast hk
  have two := odd_primes h
  have three : 3∉n.primeFactors := by intro h3;have := three_case h h3;omega
  obtain ⟨a,b,c,d,e,_⟩ := certificates
  by_cases f : 5∈n.primeFactors
  · by_cases g : 7∈n.primeFactors
    · by_cases j : 13∈n.primeFactors
      · by_cases l : 23∈n.primeFactors
        · have H := compare (T:=73) (yes:=[5,7,13,23]) (no:=[2,3]) h eq cap (by decide)
            (by intro z m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl|rfl|rfl|rfl <;> assumption) (by intro z m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl|rfl <;> assumption)
          linarith
        · have H := compare (T:=73) (yes:=[5,7,13]) (no:=[2,3,23]) h eq cap (by decide)
            (by intro z m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl|rfl|rfl <;> assumption) (by intro z m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl|rfl|rfl <;> assumption)
          linarith
      · have H := compare (T:=67) (yes:=[5,7]) (no:=[2,3,13]) h eq cap (by decide)
          (by intro z m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl|rfl <;> assumption) (by intro z m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl|rfl|rfl <;> assumption)
        linarith
    · have H := compare (T:=53) (yes:=[5]) (no:=[2,3,7]) h eq cap (by decide)
        (by intro z m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl <;> assumption) (by intro z m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl|rfl|rfl <;> assumption)
      linarith
  · have H := compare (T:=41) (yes:=[]) (no:=[2,3,5]) h eq cap (by decide)
      (by simp) (by intro z m; simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl|rfl|rfl <;> assumption)
    linarith

end OMA.A327295

namespace OMA.A327295
open Finset

/-- Test all increasing prime completions. The remaining count decreases at every call. -/
private def findCompletion (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,a,b,_ => decide (a=k*b+1)
  | r+1,a,b,L => (List.range ((r+1)*(a+1))).any fun q =>
    decide (L<q ∧ q.Prime) && findCompletion k r (a*q) (b*(q-1)) q

theorem complete_iff {k : ℕ} (hk : 2≤k) (r a b L : ℕ) (ha : 0<a) (hb : 0<b) :
    findCompletion k r a b L = true ↔
    ∃ s : Finset ℕ, s.card=r ∧ (∀p∈s, p.Prime ∧ L<p) ∧ a*numerator s=k*b*denominator s+1 := by
  induction r generalizing a b L with
  | zero =>
    simp [findCompletion,numerator,denominator]
  | succ r ih =>
    simp only [findCompletion,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨q,_,⟨lo,pr⟩,success⟩
      obtain ⟨s,sz,ok,eq⟩ := (ih (a*q) (b*(q-1)) q (Nat.mul_pos ha pr.pos)
        (Nat.mul_pos hb (by have := pr.two_le;omega))).mp success
      have nq : q∉s := fun m => (ok q m).2.false
      refine ⟨insert q s,by simp [nq,sz],?_,?_⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl|m
        · exact ⟨pr,lo⟩
        · exact ⟨(ok p m).1,lo.trans (ok p m).2⟩
      · simp only [numerator,denominator,prod_insert nq] at ⊢
        unfold numerator denominator at eq
        nlinarith only [eq]
    · rintro ⟨s,sz,ok,eq⟩
      have ne : s.Nonempty := Finset.card_pos.mp (by omega)
      let q := s.min' ne
      have mem : q∈s := s.min'_mem ne
      have good := ok q mem
      have minimal (p : ℕ) (hp : p∈s) : q≤p := s.min'_le _ hp
      have bound := (next_factor ne (fun p m => (ok p m).1.two_le) minimal ha hb hk eq).2.2
      rw [sz] at bound
      refine ⟨q,bound,⟨good.2,good.1⟩, (ih _ _ _ (Nat.mul_pos ha good.1.pos)
        (Nat.mul_pos hb (by have := good.1.two_le;omega))).mpr ?_⟩
      let tail := s.erase q
      have ce : tail.card+1=s.card := Finset.card_erase_add_one mem
      have u : numerator s=q*numerator tail := (Finset.mul_prod_erase s id mem).symm
      have v : denominator s=(q-1)*denominator tail := (Finset.mul_prod_erase s _ mem).symm
      refine ⟨tail,by omega,?_,?_⟩
      · intro p m
        obtain ⟨nq,hs⟩ := Finset.mem_erase.mp m
        exact ⟨(ok p hs).1,lt_of_le_of_ne (minimal p hs) nq.symm⟩
      · rw [u,v] at eq;nlinarith only [eq]

theorem index_bound {s : Finset ℕ} {k : ℕ} (pos : ∀p∈s,2≤p)
    (eq : numerator s=k*denominator s+1) : k<2^s.card := by
  have est : numerator s ≤ ∏p∈s, (2*(p-1)) := Finset.prod_le_prod' (fun p hp => by have := pos p hp;omega)
  rw [Finset.prod_mul_distrib,Finset.prod_const] at est
  change numerator s≤2^s.card*denominator s at est
  by_contra! rev
  have lim := Nat.mul_le_mul_right (denominator s) rev
  omega

end OMA.A327295

namespace OMA.R_oeis_a327295_R2
open OMA.A327295 OMA.S_oeis_a327295 Finset

/-- Necessary factor-count restrictions for a counterexample. -/
def H1 : Prop := ∀ n : ℕ, bad n →
    10<n.primeFactors.card ∧ (3∈n.primeFactors → 53<n.primeFactors.card)

/-- Each specified number of factors and quotient gives a terminating finite search. -/
def H2 : Prop := ∀ r k : ℕ, 10<r → 2≤k → k<2^r → findCompletion k r 1 1 1 = false

theorem first_hypothesis : H1 := fun _ h => ⟨ten_factors h, three_case h⟩

theorem reconstruct {s : Finset ℕ} {k : ℕ}
    (pr : ∀ p ∈ s, p.Prime) (many : 10<s.card)
    (eq : numerator s = k * denominator s + 1) : bad (numerator s) := by
  let n := numerator s
  have factors : n.primeFactors=s := Nat.primeFactors_prod pr
  have sf : Squarefree n := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun p hp => (pr p hp).squarefree)
    intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr ne)
  have size : s.card≤n+1 := by
    have sub : s⊆Finset.range (n+1) := by
      intro p hp
      have m : p∈n.primeFactors := factors ▸ hp
      exact Finset.mem_range.mpr (by have := Nat.le_of_dvd (Nat.pos_of_ne_zero sf.ne_zero)
                                              (Nat.dvd_of_mem_primeFactors m);omega)
    simpa using Finset.card_le_card sub
  have gt : 4<n := by omega
  have np : ¬ n.Prime := by
    intro prime
    rw [prime.primeFactors] at factors
    have C := congrArg Finset.card factors
    simp at C
    omega
  have tot : n.totient=denominator s := by
    rw [Nat.totient_eq_div_primeFactors_mul,factors]
    change n/n*denominator s=denominator s
    rw [Nat.div_self (by omega : 0<n),one_mul]
  have E := squarefree_exponent (by omega : 1<n) sf
  change bad n
  refine ⟨gt,np,?_⟩
  rw [E,tot]
  change n = k*denominator s+1 at eq
  rw [eq,Nat.mul_modulus_add_modEq_iff]

theorem necessary (valid : type_of% @OMA.S_oeis_a327295.main) : H2 := by
  intro r k many hk _
  by_contra wrong
  have found : findCompletion k r 1 1 1 = true := by
    cases h : findCompletion k r 1 1 1 <;> simp_all
  obtain ⟨s,sz,pr,eq⟩ := (complete_iff hk r 1 1 1 (by decide) (by decide)).mp found
  have h := reconstruct (fun p hp => (pr p hp).1) (sz ▸ many) (by simpa using eq)
  exact valid _ h.1 h.2.1 h.2.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327295.main := by
  intro small empty n gt composite cong
  have h : bad n := ⟨gt,composite,cong⟩
  obtain ⟨k,hk,eq,_⟩ := pf_equation h
  have primes := fun p (hp : p∈n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  have bound := index_bound (fun p hp => (primes p hp).two_le) eq
  have yes := (complete_iff hk n.primeFactors.card 1 1 1 (by decide) (by decide)).mpr
    ⟨n.primeFactors,rfl,fun p hp => ⟨primes p hp,(primes p hp).one_lt⟩,by simpa using eq⟩
  rw [empty _ _ (small n h).1 hk bound] at yes
  contradiction

end OMA.R_oeis_a327295_R2
