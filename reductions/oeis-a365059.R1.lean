import OMAStatements.S_oeis_a365059

/-!
# Recurrent divisor sums and divisibility blocks in OEIS A365059

Scott R. Shannon asks whether the greedy sequence starting from 2 that
takes the least unused positive multiple of the sum of the distinct
prime divisors of the previous term is a permutation of the integers
at least 2. Source: https://oeis.org/A365059. The registered Lean
statement is due to Sudharsan Rajendiran. The observation that a
recurrent divisor sum supplies all its multiples extends the
least-unused-multiple observation posted by @perturbedmuffin on the desk.

We prove the full conjecture is equivalent to recurrence of a single
divisor sum. It is also equivalent to the divisor sums failing to tend
to infinity. Independently of that open recurrence, every integer
divides infinitely many terms. More strongly, every finite initial
segment of the multiplication table occurs at arbitrarily large scales:
for each K and B there is d> B such that d, 2d, ..., Kd all occur after B.

If d recurs, all its multiples occur. For any finite prime set S that
contains the support of d, arbitrarily large multiples of d have exact
support S. Hence the sum of S recurs. Applying this to the prime support
of d decreases a composite d, until a prime p recurs. Bertrand's
postulate and a finite seed of odd-prime subset sums show that a power
of two can be written as a sum of distinct primes including p. This
forces 2 to recur. Every integer at least 10 has an odd-prime subset
sum, so every prime q is reached by representing q^4-2 and adjoining 2.
This handles all integers at least 2.

To prove the unconditional block theorem, write the next term as d*k,
where d is the present divisor sum. If k is eventually bounded by K,
the next divisor sum is at most sopf(d)+K. Composite d satisfy
2*sopf(d) <= d+4. A factorial supplies K consecutive composite integers
above the starting value, and this interval bounds all subsequent divisor
sums. Thus an eventually bounded multiplier already forces the whole
permutation. Otherwise, when divisor sums tend to infinity, an arbitrarily
late multiplier exceeds K. Greedy minimality puts the first K multiples
of its divisor sum among earlier terms. Their size pushes them past any
given initial segment.

The remaining steps ask whether prime-power terms occur arbitrarily late
and whether sufficiently late prime-power terms can always be followed
(at the same or a later index) by a prime power with uniformly bounded
base. Both hold in a permutation and together they force a recurrent sum.
-/

namespace ParallelSopf
open OMA.S_oeis_a365059 Nat Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem arithmetic_of_divisor_sums :
    ((∀n:ℕ,2≤(a (n+1))) ∧ Function.Injective (fun n:ℕ => (a (n+1)))) ∧
    (∀d:ℕ,(∀B:ℕ,∃i≥ B,sopf (a (i+1))=d) → ∀S:Finset ℕ,(∀q∈S,q.Prime) → d.primeFactors⊆S → (∀B:ℕ,∃i≥ B,sopf (a (i+1))=(∑q∈S,q))) ∧
    (∀d:ℕ,(∀B:ℕ,∃i≥ B,sopf (a (i+1))=d) → ∀q:ℕ,q.Prime → (∀B:ℕ,∃i≥ B,sopf (a (i+1))=q)) ∧
    ((type_of% @OMA.S_oeis_a365059.main) ↔ ∃d:ℕ,(∀B:ℕ,∃i≥ B,sopf (a (i+1))=d)) ∧
    ((type_of% @OMA.S_oeis_a365059.main) ↔ ∃M:ℕ,∀B:ℕ,∃i≥ B,sopf (a (i+1))≤ M) ∧
    (∀B K:ℕ,(∀i≥ B,(a (i+1+1))≤ sopf (a (i+1))*K) → (type_of% @OMA.S_oeis_a365059.main)) ∧
    (∀K B:ℕ,∃d:ℕ,B< d ∧ ∀k:ℕ,0< k → k≤ K → ∃i≥ B,(a (i+1))=d*k) ∧
    (∀m:ℕ,0< m → ∀B:ℕ,∃i≥ B,m∣(a (i+1))) ∧
    ((type_of% @OMA.S_oeis_a365059.main) ↔ (∀B:ℕ,∃i≥ B,∃p e:ℕ,p.Prime ∧ 0< e ∧ (a (i+1))=p^e) ∧ (∃C:ℕ,∀i p e:ℕ,p.Prime → 0< e → (a (i+1))=p^e → ∃j≥ i,∃q≤ C,∃f:ℕ,q.Prime ∧ 0< f ∧ (a (j+1))=q^f)) := by
  let rep (bound n:ℕ) : Prop :=
    ∃S:Finset ℕ, (∀q∈S,q.Prime ∧ 2< q ∧ q≤ bound) ∧ (∑q∈S,q)=n

  have rep_seed : ∀n:ℕ,10≤ n → n≤58 → rep 19 n := by
    let pool : Finset ℕ := {3,5,7,11,13,17,19}
    have primes (q:ℕ) (h:q∈pool) : q.Prime ∧ 2< q ∧ q≤19 := by
      simp only [pool,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    let witnesses : List (Finset ℕ) := [
      {3,7}, {11}, {5,7}, {13}, {3,11}, {3,5,7}, {5,11},
      {17}, {7,11}, {3,5,11}, {7,13}, {3,7,11}, {5,17}, {5,7,11},
      {11,13}, {5,7,13}, {3,5,7,11}, {3,11,13}, {3,5,7,13}, {5,11,13}, {13,17},
      {7,11,13}, {3,5,11,13}, {5,11,17}, {3,7,11,13}, {7,11,17}, {5,7,11,13}, {7,13,17},
      {3,7,11,17}, {3,5,7,11,13}, {5,7,11,17}, {11,13,17}, {5,7,13,17}, {3,5,7,11,17}, {3,11,13,17},
      {3,5,7,13,17}, {5,11,13,17}, {3,5,7,13,19}, {7,11,13,17}, {3,5,11,13,17}, {7,11,13,19}, {3,7,11,13,17},
      {5,11,17,19}, {5,7,11,13,17}, {7,11,17,19}, {5,7,11,13,19}, {3,5,7,11,13,17}, {3,7,11,17,19}, {3,5,7,11,13,19}]
    have table : ∀i:Fin 49, witnesses[i.val]! ⊆ pool ∧ (∑q∈witnesses[i.val]!,q)=10+i.val := by decide
    intro n lo hi
    let i : Fin 49 := ⟨n-10,by omega⟩
    have ans:=table i
    exact ⟨witnesses[i.val]!,fun q h => primes q (ans.1 h),ans.2.trans (by dsimp [i];omega)⟩

  have rep_extend {P Q n:ℕ} (hP:P< Q) (prime:Q.Prime) (odd:2< Q)
      (ber:Q≤2*P) (prev:∀x:ℕ,10≤ x → x≤20+2*P → rep P x)
      (lo:10≤ n) (hi:n≤20+2*Q) : rep Q n := by
    by_cases old:n≤20+2*P
    · obtain ⟨S,hS,total⟩:=prev n lo old
      exact ⟨S,fun q h => ⟨(hS q h).1,(hS q h).2.1,(hS q h).2.2.trans hP.le⟩,total⟩
    · obtain ⟨S,hS,total⟩:=prev (n-Q) (by omega) (by omega)
      have fresh:Q∉S := fun h => (hS Q h).2.2.not_gt hP
      refine ⟨insert Q S,?_,?_⟩
      · intro q h
        rcases Finset.mem_insert.mp h with rfl|hs
        · exact ⟨prime,odd,le_rfl⟩
        · exact ⟨(hS q hs).1,(hS q hs).2.1,(hS q hs).2.2.trans hP.le⟩
      · rw [Finset.sum_insert fresh,total]
        omega

  have prime_intervals :
      ∀j:ℕ,Nat.count Nat.Prime 19≤ j → ∀n:ℕ,10≤ n → n≤20+2*Nat.nth Nat.Prime j →
        rep (Nat.nth Nat.Prime j) n := by
    let f:=Nat.nth Nat.Prime
    have inc : StrictMono f := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    let start:=Nat.count Nat.Prime 19
    have initial : f start=19 := Nat.nth_count (by decide : Nat.Prime 19)
    intro j hj
    change start≤ j at hj
    induction j,hj using Nat.le_induction with
    | base => change ∀n:ℕ,10≤ n → n≤20+2*(f start) → rep (f start) n
              rw [initial]
              exact rep_seed
    | succ j hj ih =>
      intro n lo hi
      have prime: (f j).Prime := Nat.prime_nth_prime j
      obtain ⟨r,rr,gt,le⟩:=Nat.exists_prime_lt_and_le_two_mul (f j) prime.ne_zero
      have hr : f (Nat.count Nat.Prime r)=r := Nat.nth_count rr
      have jk : j< Nat.count Nat.Prime r := inc.lt_iff_lt.mp (hr.symm ▸ gt)
      have qb : f (j+1)≤2*(f j) := (inc.monotone (show j+1≤ Nat.count Nat.Prime r by omega)).trans (hr.symm ▸ le)
      have big:f start≤ f j := inc.monotone hj
      have strictly:=inc (Nat.lt_succ_self j)
      apply rep_extend strictly (Nat.prime_nth_prime (j+1)) (by rw [initial] at big;omega) qb ih lo hi

  have odd_sum (n:ℕ) (hn:10≤ n) : ∃S:Finset ℕ, (∀q∈S,q.Prime ∧ 2< q) ∧ (∑q∈S,q)=n := by
    obtain ⟨r,hr,pr⟩:=Nat.exists_infinite_primes (n+19)
    have closed:Nat.nth Nat.Prime (Nat.count Nat.Prime r)=r := Nat.nth_count pr
    have initial:Nat.nth Nat.Prime (Nat.count Nat.Prime 19)=19 := Nat.nth_count (by decide : Nat.Prime 19)
    have inc : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have above:Nat.count Nat.Prime 19≤ Nat.count Nat.Prime r := inc.le_iff_le.mp (by rw [closed,initial];omega)
    obtain ⟨S,hS,sum⟩ := prime_intervals (Nat.count Nat.Prime r) above n hn (by rw [closed];omega)
    exact ⟨S,fun q h => ⟨(hS q h).1,(hS q h).2.1⟩,sum⟩

  have set_power_two (p:ℕ) (hp:p.Prime) : ∃e:ℕ,0< e ∧ ∃S:Finset ℕ,
      p∈S ∧ (∀q∈S,q.Prime) ∧ (∑q∈S,q)=2^e := by
    by_cases small:p≤19
    · have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 := by
        interval_cases p <;> norm_num at *
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · refine ⟨1,by decide,{2},by decide,?_,by decide⟩
        intro x hx; simp only [Finset.mem_singleton] at hx
        subst x;decide
      · refine ⟨3,by decide,{3,5},by decide,?_,by decide⟩
        intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> decide
      · refine ⟨3,by decide,{3,5},by decide,?_,by decide⟩
        intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> decide
      · refine ⟨5,by decide,{2,7,23},by decide,?_,by decide⟩
        intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> decide
      · refine ⟨4,by decide,{5,11},by decide,?_,by decide⟩
        intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> decide
      · refine ⟨4,by decide,{3,13},by decide,?_,by decide⟩
        intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> decide
      · refine ⟨5,by decide,{2,13,17},by decide,?_,by decide⟩
        intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> decide
      · refine ⟨5,by decide,{13,19},by decide,?_,by decide⟩
        intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> decide
    let f:=Nat.nth Nat.Prime
    have inc : StrictMono f := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    let k:=Nat.count Nat.Prime p
    let start:=Nat.count Nat.Prime 19
    have ini:f start=19 := Nat.nth_count (by decide : Nat.Prime 19)
    have endp:f k=p := Nat.nth_count hp
    have st:start< k := inc.lt_iff_lt.mp (by rw [ini,endp];omega)
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have bounds : f j< p ∧ p≤2*(f j) := by
      have pr : (f j).Prime := Nat.prime_nth_prime j
      obtain ⟨r,rr,gt,le⟩:=Nat.exists_prime_lt_and_le_two_mul (f j) pr.ne_zero
      have hr : f (Nat.count Nat.Prime r)=r := Nat.nth_count rr
      have jk : j< Nat.count Nat.Prime r := inc.lt_iff_lt.mp (hr.symm ▸ gt)
      constructor
      · rw [←endp,hj];exact inc (Nat.lt_succ_self j)
      · calc p = f k := endp.symm
             _ ≤ f (Nat.count Nat.Prime r) := inc.monotone (by omega)
             _ ≤ 2*(f j) := hr.symm ▸ le
    let e:=Nat.log 2 (p+10)+1
    have below:p+10<2^e := Nat.lt_pow_succ_log_self (by decide : 1<2) _
    have above:2^e≤2*(p+10) := by
      have h:=Nat.pow_log_le_self 2 (by omega : p+10≠0)
      change 2^(Nat.log 2 (p+10)+1)≤_
      rw [pow_succ];omega
    obtain ⟨S,hS,total⟩:=prime_intervals j (by change start≤ j;omega) (2^e-p) (by omega) (by change _ ≤ 20+2*(f j);omega)
    have fresh:p∉S := fun h => (hS p h).2.2.not_gt bounds.1
    refine ⟨e,by dsimp [e]; omega,insert p S,Finset.mem_insert_self ..,?_,?_⟩
    · intro q h;rcases Finset.mem_insert.mp h with rfl|hs
      · exact hp
      · exact (hS q hs).1
    · rw [Finset.sum_insert fresh,total];omega

  let value (n:ℕ) := (terms n).headD 0

  have hist_len (n:ℕ) : (terms n).length=n+1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [terms,List.length_cons,ih]

  have a_value (n:ℕ) : a (n+1)=value n := by
    unfold a
    rw [Nat.add_sub_cancel,List.getD_reverse n (by rw [hist_len];omega),hist_len]
    rw [show n+1+1-1-n=1 by omega]
    change (OMA.S_oeis_a365059.next (terms n)::terms n).getD 1 0=(terms n).headD 0
    cases terms n <;> rfl

  have hist_mem (n x:ℕ) : x∈terms n ↔ ∃i≤ n,value i=x := by
    induction n with
    | zero => simp [terms,value,eq_comm]
    | succ n ih =>
      change x∈value (n+1)::terms n ↔ _
      rw [List.mem_cons,ih]
      constructor
      · rintro (eq|⟨i,hi,e⟩)
        · exact ⟨n+1,le_rfl,eq.symm⟩
        · exact ⟨i,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        by_cases h:i=n+1
        · subst i;exact Or.inl e.symm
        · exact Or.inr ⟨i,by omega,e⟩

  have sopf_two {x:ℕ} (hx:1< x) : 2≤ sopf x := by
    obtain ⟨p,hp⟩:=Nat.nonempty_primeFactors.mpr hx
    exact (Nat.prime_of_mem_primeFactors hp).two_le.trans
      (Finset.single_le_sum (f:=fun n:ℕ=> n) (fun k _ => Nat.zero_le k) hp)

  have valid (n:ℕ) : 2≤ value n ∧ (0< value (n+1) ∧ value (n+1)∉terms n ∧ sopf (value n)∣value (n+1)) := by
    induction n with
    | zero =>
      have a0:value 0=2 := rfl
      have d:sopf 2=2 := by simp [sopf,Nat.prime_two]
      have e : ∃x,0< x ∧ x∉terms 0 ∧ sopf (value 0)∣x := ⟨4,by decide,by decide,by rw [a0,d];decide⟩
      exact ⟨by rw [a0],Nat.sInf_mem e⟩
    | succ n ih =>
      have lo:= (sopf_two ih.1).trans (Nat.le_of_dvd ih.2.1 ih.2.2.2)
      let d:=sopf (value (n+1))
      have dp:0< d := by have:=sopf_two lo;change 0< sopf (value (n+1));omega
      let B:=(terms (n+1)).sum+1
      have beyond:(terms (n+1)).sum< d*B := by have h:=Nat.le_mul_of_pos_left B dp;dsimp [B] at *;omega
      have e: ∃x,0< x ∧ x∉terms (n+1) ∧ d∣x :=
        ⟨d*B,by omega,fun h => beyond.not_ge (List.le_sum_of_mem h),dvd_mul_right ..⟩
      exact ⟨lo,Nat.sInf_mem e⟩

  have distinct : Function.Injective value := by
    intro i j eq
    rcases lt_trichotomy i j with lt|same|lt
    · obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      exact ((valid k).2.2.1 ((hist_mem ..).mpr ⟨i,by omega,eq⟩)).elim
    · exact same
    · obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
      exact ((valid k).2.2.1 ((hist_mem ..).mpr ⟨j,by omega,eq.symm⟩)).elim

  have large_values (x:ℕ) : ∃N:ℕ,∀i≥ N,x< value i := by
    classical
    have f : {i:ℕ|value i≤ x}.Finite := (Set.finite_Iic x).preimage distinct.injOn
    let k:=f.toFinset.sup id
    refine ⟨k+1,?_⟩;intro i hi;by_contra! small
    have mem:=f.mem_toFinset.mpr (show value i≤ x from small)
    have le:i≤ k := Finset.le_sup (f:=id) mem
    omega

  let active (d:ℕ) := ∀B:ℕ,∃i≥ B,sopf (value i)=d

  have cover {d:ℕ} (hd:active d) (x:ℕ) (hx:0< x) (div:d∣x) : ∃i,value i=x := by
    by_contra! absent
    obtain ⟨B,large⟩:=large_values x
    obtain ⟨i,hi,eq⟩:=hd B
    have fresh:x∉terms i := fun h => by obtain ⟨j,_,e⟩:=(hist_mem ..).mp h;exact absent j e
    have sel : value (i+1)≤ x := Nat.sInf_le (show 0< x ∧ x∉terms i ∧ sopf (value i)∣x from ⟨hx,fresh,eq.symm ▸ div⟩)
    exact (large (i+1) (by omega)).not_ge sel

  have active_two {d:ℕ} (h:active d) : 2≤ d := by
    obtain ⟨i,_,e⟩:=h 0
    exact e ▸ sopf_two (valid i).1

  have propagate {d:ℕ} (hd:active d) (S:Finset ℕ) (pr:∀q∈S,q.Prime)
      (sub:d.primeFactors⊆S) : active (∑q∈S,q) := by
    intro B
    have dl:=active_two hd
    obtain ⟨q,hq⟩:=Nat.nonempty_primeFactors.mpr dl
    let t:=∏r∈S,r
    have tp:0< t := Finset.prod_pos (fun p hp => (pr p hp).pos)
    have fact:q∣t := Finset.dvd_prod_of_mem (fun k:ℕ => k) (sub hq)
    have big:2≤ t := (pr q (sub hq)).two_le.trans (Nat.le_of_dvd tp fact)
    let M:=(terms B).sum
    let x:=d*t^(M+1)
    have xp:0< x := Nat.mul_pos (by omega) (pow_pos tp _)
    have beyond:M< x := by
      have L : M+1<2^(M+1) := Nat.lt_two_pow_self
      have K : 2^(M+1)≤ t^(M+1) := Nat.pow_le_pow_left big _
      have J : t^(M+1)≤ x := Nat.le_mul_of_pos_left _ (by omega)
      omega
    obtain ⟨i,ei⟩:=cover hd x xp (dvd_mul_right ..)
    have late:B< i := by
      by_contra! le
      have h:=List.le_sum_of_mem ((hist_mem B x).mpr ⟨i,le,ei⟩)
      exact beyond.not_ge h
    refine ⟨i,by omega,?_⟩
    rw [ei]
    have ts:t.primeFactors=S := Nat.primeFactors_prod pr
    have xs:x.primeFactors=S := by
      change (d*t^(M+1)).primeFactors=S
      rw [Nat.primeFactors_mul (by omega) (pow_ne_zero _ tp.ne'),Nat.primeFactors_pow_succ,ts]
      exact Finset.union_eq_right.mpr sub
    simp only [sopf,xs]

  have active_image {d:ℕ} (hd:active d) : active (sopf d) :=
    propagate hd d.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h) (fun _ h => h)

  have sopf_mul_le {a b:ℕ} (ap:0< a) (bp:0< b) : sopf (a*b)≤ sopf a+sopf b := by
    have eq :(∑q∈a.primeFactors∪b.primeFactors,q)+(∑q∈a.primeFactors∩b.primeFactors,q)
        =sopf a+sopf b := Finset.sum_union_inter
    unfold sopf
    rw [Nat.primeFactors_mul ap.ne' bp.ne']
    unfold sopf at eq
    omega

  have factor_decrease (n:ℕ) (hn:2≤ n) :
      sopf n≤ n ∧ (¬n.Prime → 2*sopf n≤ n+4 ∧ sopf n< n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases pr:n.Prime
      · simp [sopf,pr]
      obtain ⟨a,b,al,bl,ab⟩:=(Nat.not_prime_iff_exists_mul_eq hn).mp pr
      have aa:2≤ a := by by_contra! h;interval_cases a <;> simp_all
      have bb:2≤ b := by by_contra! h;interval_cases b <;> simp_all
      have la:=(ih a al aa).1
      have lb:=(ih b bl bb).1
      have ub:=sopf_mul_le (by omega : 0< a) (by omega : 0< b)
      rw [ab] at ub
      obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le aa
      obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le bb
      have bound:2*sopf n≤ n+4 := by nlinarith [Nat.zero_le (u*v)]
      have strict:sopf n< n := by
        by_cases four:n=4
        · rw [four];change sopf (2^2)<4
          change (∑p∈((2:ℕ)^2).primeFactors,p)<4
          rw [Nat.primeFactors_prime_pow (by decide : 2≠0) Nat.prime_two, Finset.sum_singleton]
          decide
        · have initial:4≤ n := by nlinarith [Nat.zero_le (u*v)]
          omega
      exact ⟨strict.le,fun _=>⟨bound,strict⟩⟩

  have sopf_le (n:ℕ) : sopf n≤ n := by
    by_cases h:2≤ n
    · exact (factor_decrease n h).1
    · interval_cases n <;> simp [sopf]

  have prime_descendant (d:ℕ) (hd:active d) : ∃p:ℕ,p.Prime ∧ active p := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases prime:d.Prime
      · exact ⟨d,prime,hd⟩
      · exact ih (sopf d) (((factor_decrease d (active_two hd)).2 prime).2) (active_image hd)

  have prime_sets {p:ℕ} (pr:p.Prime) (hd:active p) (S:Finset ℕ) (mem:p∈S) (all:∀r∈S,r.Prime) :
      active (∑r∈S,r) := by
    apply propagate hd S all
    rw [pr.primeFactors]
    exact Finset.singleton_subset_iff.mpr mem

  have root_prime {p e:ℕ} (pr:p.Prime) (ep:0< e) (h:active (p^e)) : active p := by
    have h':=active_image h
    simpa [sopf,Nat.primeFactors_prime_pow ep.ne' pr] using h'

  have all_active {d:ℕ} (hd:active d) : ∀q:ℕ,q.Prime → active q := by
    obtain ⟨p,pr,ha⟩:=prime_descendant d hd
    obtain ⟨e,ep,S,hs,hpr,total⟩:=set_power_two p pr
    have t:=prime_sets pr ha S hs hpr
    rw [total] at t
    have two:=root_prime Nat.prime_two ep t
    intro q qp
    have big:16≤ q^4 := Nat.pow_le_pow_left qp.two_le 4
    obtain ⟨T,hT,sumT⟩:=odd_sum (q^4-2) (by omega)
    have fresh:2∉T := fun h => (lt_irrefl 2) (hT 2 h).2
    have all : ∀r∈insert 2 T,r.Prime := by
      intro r hr;rcases Finset.mem_insert.mp hr with rfl|mem
      · exact Nat.prime_two
      · exact (hT _ mem).1
    have step:=prime_sets Nat.prime_two two (insert 2 T) (Finset.mem_insert_self ..) all
    have sum : (∑r∈insert 2 T,r)=q^4 := by rw [Finset.sum_insert fresh,sumT];omega
    rw [sum] at step
    exact root_prime qp (by decide : 0<4) step

  have finite_recurrence (P:ℕ→ℕ→Prop) (M:ℕ)
      (often:∀B:ℕ,∃n≥ B,∃d≤ M,P n d) : ∃d≤ M,∀B:ℕ,∃n≥ B,P n d := by
    classical
    by_contra! no
    have last (d:ℕ) : ∃B:ℕ, d≤ M → ∀n≥ B,¬P n d := by
      by_cases le:d≤ M
      · obtain ⟨B,bound⟩:=no d le;exact ⟨B,fun _ => bound⟩
      · exact ⟨0,fun h => (le h).elim⟩
    choose b stop using last
    let N:=(Finset.range (M+1)).sup b
    obtain ⟨n,hn,d,hd,h⟩:=often N
    have bound:b d≤ N := Finset.le_sup (f:=b) (Finset.mem_range.mpr (by omega))
    exact stop d hd n (by omega) h

  have bounded_recurs (M:ℕ) (often:∀B:ℕ,∃n≥ B,sopf (value n)≤ M) : ∃d:ℕ,active d := by
    obtain ⟨d,_,hd⟩:=finite_recurrence (fun n d => sopf (value n)=d) M (fun B => by
      obtain ⟨n,h,le⟩:=often B;exact ⟨n,h,sopf (value n),le,rfl⟩)
    exact ⟨d,hd⟩

  have selected_le (i x:ℕ) (xp:0< x) (fresh:x∉terms i) (div:sopf (value i)∣x) : value (i+1)≤ x :=
    Nat.sInf_le (show 0< x ∧ x∉terms i ∧ sopf (value i)∣x from ⟨xp,fresh,div⟩)

  have multiplier_barrier (B K:ℕ) (bounded:∀i≥ B,value (i+1)≤ sopf (value i)*K) : ∃d:ℕ,active d := by
    let D:=fun n=> sopf (value n)
    let F:=Nat.factorial (D B+2*K+8)
    have tall:D B+2*K+8≤ F := Nat.self_le_factorial _
    have change_sum (i:ℕ) (late:B≤ i) : D (i+1)≤ sopf (D i)+K := by
      obtain ⟨k,eq⟩:=(valid i).2.2.2
      have xp:0< value (i+1) := (valid i).2.1
      have dp:0< D i := by have:=sopf_two (valid i).1;change 0< sopf (value i);omega
      change value (i+1)=D i*k at eq
      have kp:0< k := by by_contra! z;have z':k=0 := by omega
                         rw [z',Nat.mul_zero] at eq;omega
      have mul_le:=bounded i late
      change value (i+1)≤ D i*K at mul_le
      rw [eq] at mul_le
      have kle:k≤ K := Nat.le_of_mul_le_mul_left mul_le dp
      change sopf (value (i+1))≤ sopf (D i)+K
      rw [eq]
      exact (sopf_mul_le dp kp).trans (Nat.add_le_add_left ((sopf_le k).trans kle) _)
    have nonprime (d:ℕ) (lo:F+2≤ d) (hi:d≤ F+K+1) : ¬d.Prime := by
      let k:=d-F
      have kl:2≤ k := by dsimp [k];omega
      have ku:k≤ D B+2*K+8 := by dsimp [k];omega
      have eq:F+k=d := by dsimp [k];omega
      have div:k∣d := eq ▸ dvd_add (Nat.dvd_factorial (by omega) ku) (dvd_refl k)
      exact Nat.not_prime_of_dvd_of_lt div kl (by omega)
    have capped (n:ℕ) (hn:B≤ n) : D n≤ F+K+1 := by
      induction n,hn using Nat.le_induction with
      | base => omega
      | succ i hi ih =>
        have step:=change_sum i hi
        by_cases lo:F+2≤ D i
        · have drop:=((factor_decrease (D i) (by omega)).2 (nonprime _ lo ih)).1
          omega
        · have s:=sopf_le (D i)
          omega
    apply bounded_recurs (F+K+1)
    intro n;exact ⟨max n B,le_max_left ..,capped _ (le_max_right ..)⟩

  have large_sums (h:¬∃d:ℕ,active d) (x:ℕ) : ∃N:ℕ,∀i≥ N,x< sopf (value i) := by
    by_contra! no
    exact h (bounded_recurs x no)

  have onto_active {d:ℕ} (h:active d) (m:ℕ) (hm:2≤ m) : ∃i,value i=m := by
    obtain ⟨p,pr,pm⟩:=Nat.exists_prime_and_dvd (by omega : m≠1)
    exact cover (all_active h p pr) m (by omega) pm

  have multiple_blocks (K B:ℕ) : ∃d:ℕ,B< d ∧ ∀k:ℕ,0< k → k≤ K → ∃i≥ B,value i=d*k := by
    let M:=(terms B).sum+B
    have high {d:ℕ} (hd:M< d) {k i:ℕ} (hk:0< k) (eq:value i=d*k) : B≤ i := by
      by_contra! lo
      have bound:=List.le_sum_of_mem ((hist_mem B _).mpr ⟨i,lo.le,eq⟩)
      have bd:d≤ d*k := Nat.le_mul_of_pos_right _ hk
      dsimp [M] at hd;omega
    by_cases any:∃d:ℕ,active d
    · obtain ⟨s,hs⟩:=any
      refine ⟨M+2,by dsimp [M];omega,?_⟩
      intro k hk _
      have size:M+2≤(M+2)*k := Nat.le_mul_of_pos_right _ hk
      obtain ⟨i,eq⟩:=onto_active hs ((M+2)*k) (by omega)
      exact ⟨i,high (by omega) hk eq,eq⟩
    · obtain ⟨N,late⟩:=large_sums any M
      have unbounded:¬∀i≥ N,value (i+1)≤ sopf (value i)*K := fun bounded => any (multiplier_barrier N K bounded)
      push Not at unbounded
      obtain ⟨i,hin,far⟩:=unbounded
      let d:=sopf (value i)
      have bd:M< d := late i hin
      refine ⟨d,by dsimp [M] at bd;omega,?_⟩
      intro k kp kl
      have dk:0< d*k := Nat.mul_pos (by omega) kp
      have small:d*k< value (i+1) := (Nat.mul_le_mul_left d kl).trans_lt far
      have mem:d*k∈terms i := by
        by_contra fresh
        exact small.not_ge (selected_le i _ dk fresh (dvd_mul_right ..))
      obtain ⟨j,_,eq⟩:=(hist_mem ..).mp mem
      exact ⟨j,high bd kp eq,eq⟩

  have multiples_often (m:ℕ) (hm:0< m) (B:ℕ) : ∃i≥ B,m∣value i := by
    obtain ⟨d,_,block⟩:=multiple_blocks m B
    obtain ⟨i,hi,eq⟩:=block m hm le_rfl
    exact ⟨i,hi,eq ▸ dvd_mul_left m d⟩

  have bij_iff : (type_of% @OMA.S_oeis_a365059.main) ↔ ∃d:ℕ,active d := by
    constructor
    · intro bij
      refine ⟨2,?_⟩
      intro B
      let e:=(terms B).sum+1
      have ep:0< e := by dsimp [e];omega
      have beyond:(terms B).sum<2^e := by have h:e<2^e := Nat.lt_two_pow_self;dsimp [e] at *;omega
      have pos:2≤2^e := Nat.le_self_pow ep.ne' 2
      obtain ⟨n,hn,eq⟩:=bij.surjOn (show 2^e∈{x:ℕ|2≤ x} from pos)
      change 1≤ n at hn
      obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      rw [a_value] at eq
      have late:B≤ i := by
        by_contra! lo
        exact beyond.not_ge (List.le_sum_of_mem ((hist_mem B _).mpr ⟨i,lo.le,eq⟩))
      exact ⟨i,late,by rw [eq];simp [sopf,Nat.primeFactors_prime_pow ep.ne' Nat.prime_two]⟩
    · rintro ⟨d,hd⟩
      refine ⟨?_,?_,?_⟩
      · intro n hn;change 1≤ n at hn
        obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
        rw [a_value];exact (valid i).1
      · intro m hm n hn eq
        change 1≤ m at hm;change 1≤ n at hn
        obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
        obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
        rw [a_value,a_value] at eq
        exact congrArg Nat.succ (distinct eq)
      · intro m hm
        obtain ⟨i,eq⟩:=onto_active hd m hm
        exact ⟨i+1,by change 1≤ i+1;omega,(a_value i).trans eq⟩

  have bij_iff_bounded : (type_of% @OMA.S_oeis_a365059.main) ↔ ∃M:ℕ,∀B:ℕ,∃i≥ B,sopf (value i)≤ M := by
    rw [bij_iff]
    constructor
    · rintro ⟨d,hd⟩;refine ⟨d,?_⟩;intro B;obtain ⟨i,hi,e⟩:=hd B;exact ⟨i,hi,e.le⟩
    · rintro ⟨M,h⟩;exact bounded_recurs M h

  have two_powers {d:ℕ} (h:active d) (B:ℕ) : ∃i≥ B,∃e:ℕ,0< e ∧ value i=2^e := by
    let e:=(terms B).sum+1
    have ep:0< e := by dsimp [e];omega
    have beyond:(terms B).sum<2^e := by have h:e<2^e := Nat.lt_two_pow_self;dsimp [e] at *;omega
    obtain ⟨i,eq⟩:=onto_active h (2^e) (Nat.le_self_pow ep.ne' 2)
    have late:B≤ i := by
      by_contra! lo
      exact beyond.not_ge (List.le_sum_of_mem ((hist_mem B _).mpr ⟨i,lo.le,eq⟩))
    exact ⟨i,late,e,ep,eq⟩

  have split_iff : (type_of% @OMA.S_oeis_a365059.main) ↔
      (∀B:ℕ,∃i≥ B,∃p e:ℕ,p.Prime ∧ 0< e ∧ value i=p^e) ∧
      (∃C:ℕ,∀i p e:ℕ,p.Prime → 0< e → value i=p^e →
        ∃j≥ i,∃q≤ C,∃f:ℕ,q.Prime ∧ 0< f ∧ value j=q^f) := by
    constructor
    · intro bij
      obtain ⟨d,hd⟩:=bij_iff.mp bij
      constructor
      · intro B;obtain ⟨i,hi,e,ep,eq⟩:=two_powers hd B
        exact ⟨i,hi,2,e,Nat.prime_two,ep,eq⟩
      · refine ⟨2,?_⟩;intro i _ _ _ _ _
        obtain ⟨j,hj,e,ep,eq⟩:=two_powers hd i
        exact ⟨j,hj,2,le_rfl,e,Nat.prime_two,ep,eq⟩
    · rintro ⟨often,C,bases⟩
      apply bij_iff_bounded.mpr
      refine ⟨C,?_⟩;intro B
      obtain ⟨i,hi,p,e,pr,ep,ei⟩:=often B
      obtain ⟨j,hj,q,le,f,qr,fp,eq⟩:=bases i p e pr ep ei
      refine ⟨j,by omega,?_⟩
      simpa [eq,sopf,Nat.primeFactors_prime_pow fp.ne' qr] using le

  simp only [a_value]
  exact ⟨⟨fun i => (valid i).1,distinct⟩,fun _ h => propagate h,fun _ h => all_active h,bij_iff,bij_iff_bounded,fun B K h => bij_iff.mpr (multiplier_barrier B K h),multiple_blocks,multiples_often,split_iff⟩

theorem positive_injective : (∀n:ℕ,2≤(a (n+1))) ∧ Function.Injective (fun n:ℕ => (a (n+1))) :=
  arithmetic_of_divisor_sums.1

theorem recurrent_sums_propagate : ∀d:ℕ,(∀B:ℕ,∃i≥ B,sopf (a (i+1))=d) → ∀S:Finset ℕ,(∀q∈S,q.Prime) → d.primeFactors⊆S → (∀B:ℕ,∃i≥ B,sopf (a (i+1))=(∑q∈S,q)) :=
  arithmetic_of_divisor_sums.2.1

theorem recurrent_sums_reach_primes : ∀d:ℕ,(∀B:ℕ,∃i≥ B,sopf (a (i+1))=d) → ∀q:ℕ,q.Prime → (∀B:ℕ,∃i≥ B,sopf (a (i+1))=q) :=
  arithmetic_of_divisor_sums.2.2.1

theorem permutation_iff_recurrent_sum : (type_of% @OMA.S_oeis_a365059.main) ↔ ∃d:ℕ,(∀B:ℕ,∃i≥ B,sopf (a (i+1))=d) :=
  arithmetic_of_divisor_sums.2.2.2.1

theorem permutation_iff_bounded_subsequence : (type_of% @OMA.S_oeis_a365059.main) ↔ ∃M:ℕ,∀B:ℕ,∃i≥ B,sopf (a (i+1))≤ M :=
  arithmetic_of_divisor_sums.2.2.2.2.1

theorem bounded_multipliers_force_permutation : ∀B K:ℕ,(∀i≥ B,(a (i+1+1))≤ sopf (a (i+1))*K) → (type_of% @OMA.S_oeis_a365059.main) :=
  arithmetic_of_divisor_sums.2.2.2.2.2.1

theorem arbitrarily_late_multiplication_blocks : ∀K B:ℕ,∃d:ℕ,B< d ∧ ∀k:ℕ,0< k → k≤ K → ∃i≥ B,(a (i+1))=d*k :=
  arithmetic_of_divisor_sums.2.2.2.2.2.2.1

theorem every_integer_divides_infinitely_many_terms : ∀m:ℕ,0< m → ∀B:ℕ,∃i≥ B,m∣(a (i+1)) :=
  arithmetic_of_divisor_sums.2.2.2.2.2.2.2.1

theorem exact_reduction : (type_of% @OMA.S_oeis_a365059.main) ↔ (∀B:ℕ,∃i≥ B,∃p e:ℕ,p.Prime ∧ 0< e ∧ (a (i+1))=p^e) ∧ (∃C:ℕ,∀i p e:ℕ,p.Prime → 0< e → (a (i+1))=p^e → ∃j≥ i,∃q≤ C,∃f:ℕ,q.Prime ∧ 0< f ∧ (a (j+1))=q^f) :=
  arithmetic_of_divisor_sums.2.2.2.2.2.2.2.2

end ParallelSopf

namespace OMA.R_oeis_a365059_R1
open OMA.S_oeis_a365059 Nat Finset

/-- Prime-power terms occur arbitrarily late. -/
def H1 : Prop := ∀B:ℕ,∃i≥ B,∃p e:ℕ,p.Prime ∧ 0< e ∧ (a (i+1))=p^e

/-- From each prime-power term one can reach a prime power with uniformly bounded base. -/
def H2 : Prop := ∃C:ℕ,∀i p e:ℕ,p.Prime → 0< e → (a (i+1))=p^e → ∃j≥ i,∃q≤ C,∃f:ℕ,q.Prime ∧ 0< f ∧ (a (j+1))=q^f

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365059.main := fun h₁ h₂ => ParallelSopf.exact_reduction.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a365059_R1
