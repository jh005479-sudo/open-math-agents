import OMAStatements.S_oeis_a160218

/-!
# The prime factors in Quet's greedy sequence

A160218 records the position of each prime in Leroy Quet's sequence A160256.
For consecutive values x,y, the next value z is the least unused positive
integer such that x divides zy. Thomas Ordowski observed that this is the
least unused positive multiple of d=x/gcd(x,y). M. F. Hasler conjectured
ordering and coverage of prime terms and two assertions about the least unused
integer. Alois P. Heinz supplied an extended computation. See
https://oeis.org/A160218 and https://oeis.org/A160256, and Sudharsan
Rajendiran's project statement in PR #68500.

This file proves that prime factors are introduced individually in increasing
order. At the first occurrence of a factor q the new term must be d*q:
otherwise either q was in d already, or the smaller multiple d*q was used.
A first appearance of q as a factor that is itself the pure term q must be
the least missing positive value. All earlier multiples d,2d,...,(q-1)d have therefore been used. Moreover,
the support of each adjacent product equals that of its whole prefix, by
x | zy. That support is exactly all primes through its greatest member Q.
In particular primorial(Q) divides the product, and on each side of a pure
prime term q stands a multiple of primorial(q-1). Two adjacent prime terms
are possible only at positions 2 and 3.

The reduction characterizes the four catalog conjectures by three conditions
on the admissible factor d and coverage of composites. It also proves that
if the pure prime terms occur arbitrarily late and equal the least unused
integer at each occurrence, the entire sequence is a permutation of the
positive integers. For any omitted m, at most m-1 stages can have d | m.
The infinitary conditions in the reduction are open.
-/

namespace ParallelQuet
open OMA.S_oeis_a160218 Nat Finset

set_option maxHeartbeats 4000000 in
theorem prime_facts :
    (∀i j:ℕ,1≤ i → 1≤ j → b i=b j → i=j) ∧
    (∀p n:ℕ,p.Prime → p∣b (n+2+1) → (∀i< n+2,¬p∣b (i+1)) → let d:=(b (n+1)/(Nat.gcd (b (n+1)) (b (n+1+1)))); b (n+2+1)=d*p ∧ (∀k:ℕ,1≤ k → k< p → d*k∈terms n) ∧ p≤ n+3) ∧
    (∀n p k:ℕ,p.Prime → p≤ k → b (n+2+1)=(b (n+1)/(Nat.gcd (b (n+1)) (b (n+1+1))))*k → ∃i≤ n+2,p∣b (i+1)) ∧
    (∀n q:ℕ,q.Prime → b (n+2+1)=q → (∀i< n+2,¬q∣b (i+1)) → q=mex (n+2)) ∧
    (∀n p q:ℕ,p.Prime → q.Prime → p∣b (n+2+1) → q∣b (n+2+1) → (∀i< n+2,¬p∣b (i+1)) → (∀i< n+2,¬q∣b (i+1)) → p=q) ∧
    (∀q p j:ℕ,q.Prime → p.Prime → p< q → q∣b (j+1) → ∃i< j,p∣b (i+1)) ∧
    (∀p j:ℕ,p.Prime → (p∣(b (j+1)*b (j+1+1)) ↔ ∃i≤ j+1,p∣b (i+1))) ∧
    (∀j:ℕ,∃q:ℕ,q.Prime ∧ (b (j+1)*b (j+1+1)).primeFactors=q.primesLE ∧ primorial q∣(b (j+1)*b (j+1+1))) ∧
    (∀q j:ℕ,q.Prime → b (j+1+1)=q → primorial (q-1)∣b (j+1) ∧ primorial (q-1)∣b (j+2+1)) ∧
    (∀j:ℕ,(b (j+1)).Prime → (b (j+1+1)).Prime → j=1) ∧
    (∀p j:ℕ,p.Prime → p∣b (j+1) → p≤ j+1) ∧
    (∀m:ℕ,0< m → (∀i:ℕ,b (i+1)≠m) → ∀S:Finset ℕ,(∀n∈S,(b (n+1)/(Nat.gcd (b (n+1)) (b (n+1+1))))∣m) → S.card≤ m-1) ∧
    ((∀B:ℕ,∃n≥ B,(b (n+2+1)).Prime) → (∀i:ℕ,1≤ i → (b i).Prime → b i=mex (i-1)) → ∀m:ℕ,0< m → ∃i:ℕ,1≤ i ∧ b i=m) ∧
    ((type_of% @OMA.S_oeis_a160218.main) ↔ (∀B:ℕ,∃n≥ B,let d:=(b (n+1)/(Nat.gcd (b (n+1)) (b (n+1+1)))); d=1 ∨ (d.Prime ∧ d∉terms n)) ∧ (∀n c:ℕ,2≤ n → 4< c → ¬c.Prime → (∀p< c,p.Prime→p∈terms n) → c∈terms n) ∧ (∀n p q:ℕ,p.Prime → q.Prime → p< q → (b (n+1)/(Nat.gcd (b (n+1)) (b (n+1+1))))=q → q∉terms n → p∈terms n)) := by
  let term : ℕ → ℕ := fun
    | 0 => 1
    | 1 => 2
    | n+2 => OMA.S_oeis_a160218.next (terms n)

  have sequence_trace (n:ℕ) : (terms n).reverse=(List.range (n+2)).map term := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (OMA.S_oeis_a160218.next (terms n)::terms n).reverse=_
      rw [List.reverse_cons,ih,List.range_succ (n:=n+2),List.map_append]
      rfl

  have index_eq (n:ℕ) : b (n+1)=term n := by
    change (terms (n+1)).reverse.getD (n+1-1) 0=term n
    rw [sequence_trace,Nat.add_sub_cancel,List.getD_eq_getElem _ _ (by simp;omega)]
    simp

  have mem_history (n x:ℕ) : x∈terms n ↔ ∃i< n+2,term i=x := by
    rw [←List.mem_reverse,sequence_trace,List.mem_map]
    simp

  have head_history (n:ℕ) : (terms n).getD 0 0=term (n+1) := by cases n <;> rfl

  have prev_history (n:ℕ) : (terms n).getD 1 0=term n := by
    cases n with
    | zero => rfl
    | succ n => exact head_history n

  have choice (n:ℕ) (vp:0< term n) : 0< term (n+2) ∧ term (n+2)∉terms n ∧
      term n∣term (n+2)*term (n+1) := by
    let v := term n*((terms n).sum+1)
    have vp' : 0< v := Nat.mul_pos vp (by omega)
    have big : (terms n).sum< v := by
      have h:=Nat.le_mul_of_pos_left ((terms n).sum+1) vp;dsimp [v];omega
    have unseen : v∉terms n := fun member => big.not_ge (List.single_le_sum (fun _ _ => Nat.zero_le _) v member)
    let P := fun m:ℕ => 1≤ m ∧ m∉terms n ∧ (terms n).getD 1 0∣m*(terms n).getD 0 0
    have admiss : P v := ⟨vp',unseen,by rw [prev_history];exact (dvd_mul_right ..).trans (dvd_mul_right ..)⟩
    have nextgood : P (term (n+2)) := Nat.sInf_mem (s:={m:ℕ|P m}) ⟨v,admiss⟩
    exact ⟨nextgood.1,nextgood.2.1,by simpa only [prev_history,head_history] using nextgood.2.2⟩

  have pos (n:ℕ) : 0< term n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => decide
      | 1 => decide
      | n+2 => exact (choice n (ih n (by omega))).1

  have valid (n:ℕ) : term n∣term (n+2)*term (n+1) := (choice _ (pos _)).2.2

  have distinct : Function.Injective term := by
    have apart {i j:ℕ} (lt:i< j) : term i≠term j := by
      match j with
      | 0 => omega
      | 1 =>
        have iz : i=0 := by omega
        subst i
        decide
      | n+2 =>
        intro e;exact (choice n (pos n)).2.1 ((mem_history ..).mpr ⟨i,lt,e⟩)
    intro i j eqn
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (apart lt eqn).elim
    · exact eq
    · exact (apart gt eqn.symm).elim

  have least {n v:ℕ} (vp:0< v) (fresh:v∉terms n) (div:term n∣v*term (n+1)) : term (n+2)≤ v := by
    apply Nat.sInf_le (s:={m:ℕ | 1≤ m ∧ m∉terms n ∧ (terms n).getD 1 0∣m*(terms n).getD 0 0})
    exact ⟨vp,fresh,by simpa only [prev_history,head_history] using div⟩

  let denominator (a b:ℕ) := a/a.gcd b

  have denom_rule {x y:ℕ} (xp:0< x) (v:ℕ) : x∣v*y ↔ denominator x y∣v := by
    let g := x.gcd y
    have gp : 0< g := Nat.gcd_pos_of_pos_left _ xp
    have ax : denominator x y*g=x := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    have ay : y/g*g=y := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
    have cop : (denominator x y).Coprime (y/g) := Nat.coprime_div_gcd_div_gcd gp
    have equiv : x∣v*y ↔ denominator x y∣v*(y/g) := by
      rw [←mul_dvd_mul_iff_right gp.ne' (a:=denominator x y) (b:=v*(y/g)),ax,Nat.mul_assoc,ay]
    exact equiv.trans ⟨fun h => cop.dvd_of_dvd_mul_right h,fun d => d.trans (dvd_mul_right ..)⟩

  have denom_pos (n:ℕ) : 0< denominator (term n) (term (n+1)) := by
    apply Nat.div_pos (Nat.le_of_dvd (pos _) (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ (pos _))

  have multiplier (n:ℕ) :
      let d := denominator (term n) (term (n+1))
      ∃k:ℕ,0< k ∧ term (n+2)=d*k ∧ (∀i:ℕ,1≤ i → i< k → d*i∈terms n) ∧ k≤ n+3 := by
    let d := denominator (term n) (term (n+1))
    have dp := denom_pos n
    obtain ⟨k,eqn⟩ := (denom_rule (pos n) _).mp (valid n)
    have kp : 0< k := by
      by_contra! h
      have iz:k=0 := by omega
      rw [iz,mul_zero] at eqn
      have := pos (n+2)
      omega
    have smaller (i:ℕ) (ip:1≤ i) (ik:i< k) : d*i∈terms n := by
      by_contra fresh
      have dvd : term n∣(d*i)*term (n+1) := (denom_rule (pos n) _).mpr (dvd_mul_right ..)
      have up := least (Nat.mul_pos dp ip) fresh dvd
      have strict : d*i< d*k := Nat.mul_lt_mul_of_pos_left ik dp
      exact strict.not_ge (eqn ▸ up)
    have size : k≤ n+3 := by
      let f (i:ℕ) := d*(i+1)
      have maps (i:ℕ) (hi:i∈range (k-1)) : f i ∈ (terms n).toFinset :=
        List.mem_toFinset.mpr (smaller _ (by omega) (by have := mem_range.mp hi;omega))
      have inject : Function.Injective f := by
        intro i j eqn
        have h := Nat.eq_of_mul_eq_mul_left dp eqn;omega
      have lim := Finset.card_le_card_of_injOn f maps inject.injOn
      have len := congrArg List.length (sequence_trace n)
      have dl := (terms n).toFinset_card_le
      simp only [card_range] at lim
      simp at len
      omega
    exact ⟨k,kp,eqn,smaller,size⟩

  have threshold {n p k:ℕ} (pp:p.Prime) (pk:p≤ k)
      (step:term (n+2)=denominator (term n) (term (n+1))*k) : ∃i≤ n+2,p∣term i := by
    obtain ⟨a,_,ae,smaller,_⟩ := multiplier n
    have ak:a=k:=Nat.eq_of_mul_eq_mul_left (denom_pos n) (ae.symm.trans step)
    subst a
    rcases lt_or_eq_of_le pk with lt|eqn
    · obtain ⟨i,ib,ei⟩ := (mem_history ..).mp (smaller p pp.pos lt)
      exact ⟨i,ib.le,ei ▸ dvd_mul_left p _⟩
    · exact ⟨n+2,le_rfl,by rw [step,←eqn];exact dvd_mul_left ..⟩

  have factor_birth {p n:ℕ} (pp:p.Prime) (pn:p∣term (n+2))
      (newp:∀i< n+2,¬p∣term i) :
      let d := denominator (term n) (term (n+1))
      term (n+2)=d*p ∧ (∀k:ℕ,1≤ k → k< p → d*k∈terms n) ∧ p≤ n+3 := by
    let d := denominator (term n) (term (n+1))
    obtain ⟨k,nz,eqn,smaller,ub⟩ := multiplier n
    have nd : ¬p∣d := by
      intro h
      exact newp n (by omega) (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))
    rw [eqn] at pn
    have pk := (pp.dvd_mul.mp pn).resolve_left nd
    have kp : k=p := by
      have le := Nat.le_of_dvd nz pk
      by_contra! ne
      obtain ⟨i,ib,iv⟩ := (mem_history ..).mp (smaller p pp.pos (by omega))
      exact newp i ib (iv ▸ dvd_mul_left p d)
    exact ⟨kp ▸ eqn,kp ▸ smaller,kp ▸ ub⟩

  have factors_order {q p j:ℕ} (qp:q.Prime) (pp:p.Prime) (pq:p< q) (qj:q∣term j) :
      ∃i< j,p∣term i := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases old:∃i< j,q∣term i
      · obtain ⟨i,ib,qi⟩ := old
        obtain ⟨t,tb,pt⟩ := ih i ib qi
        exact ⟨t,tb.trans ib,pt⟩
      · match j with
        | 0 =>
          change q∣1 at qj
          have e := Nat.dvd_one.mp qj;exact (qp.ne_one e).elim
        | 1 =>
          change q∣2 at qj
          have up := Nat.le_of_dvd (by decide : 0<2) qj
          have := pp.two_le;omega
        | n+2 =>
          have fresh (i:ℕ) (ib:i< n+2) (div:q∣term i) : False := old ⟨i,ib,div⟩
          obtain ⟨_,smaller,_⟩ := factor_birth qp qj fresh
          obtain ⟨i,ib,iv⟩ := (mem_history ..).mp (smaller p pp.pos pq)
          exact ⟨i,ib,iv ▸ dvd_mul_left p _⟩

  have factor_persists {p i:ℕ} (pp:p.Prime) (pi:p∣term i) {j:ℕ} (le:i≤ j) :
      p∣term j*term (j+1) := by
    induction j,le using Nat.le_induction with
    | base => exact pi.trans (dvd_mul_right ..)
    | succ j _ ih =>
      rcases pp.dvd_mul.mp ih with left|right
      · simpa only [Nat.mul_comm (term (j+2)) (term (j+1))] using left.trans (valid j)
      · exact right.trans (dvd_mul_right ..)

  have pair_support {p j:ℕ} (pp:p.Prime) : p∣term j*term (j+1) ↔ ∃i≤ j+1,p∣term i := by
    constructor
    · intro h;rcases pp.dvd_mul.mp h with a|b
      · exact ⟨j,by omega,a⟩
      · exact ⟨j+1,le_rfl,b⟩
    · rintro ⟨i,ib,h⟩
      by_cases eqn:i=j+1
      · exact (eqn ▸ h).trans (dvd_mul_left ..)
      · exact factor_persists pp h (by omega)

  have support_closed {p q j:ℕ} (pp:p.Prime) (qp:q.Prime) (le:p≤ q)
      (seen:q∣term j*term (j+1)) : p∣term j*term (j+1) := by
    rcases lt_or_eq_of_le le with lt|eqn
    · obtain ⟨i,ib,qi⟩ := (pair_support qp).mp seen
      obtain ⟨t,tb,pt⟩ := factors_order qp pp lt qi
      exact (pair_support pp).mpr ⟨t,tb.le.trans ib,pt⟩
    · exact eqn ▸ seen

  have all_primes_product {m x:ℕ} (xp:0< x) (all:∀p≤ m,p.Prime→p∣x) : primorial m∣x := by
    rw [←Nat.prod_primeFactors_of_squarefree (squarefree_primorial m)]
    apply (Nat.prod_primeFactors_dvd_iff xp.ne').mpr
    intro p h
    rw [primeFactors_primorial] at h
    obtain ⟨bound,pr⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primeFactors.mpr ⟨pr,all p bound pr,xp.ne'⟩

  have neighbors {q j:ℕ} (qp:q.Prime) (atq:term (j+1)=q) :
      primorial (q-1)∣term j ∧ primorial (q-1)∣term (j+2) := by
    have qfirst : q∣term j*term (j+1) := atq ▸ dvd_mul_left _ _
    have qsecond : q∣term (j+1)*term (j+2) := atq ▸ dvd_mul_right _ _
    have qnd {p:ℕ} (pp:p.Prime) (pb:p≤ q-1) : ¬p∣term (j+1) := by
      rw [atq]
      intro div
      have := (qp.dvd_iff_eq pp.ne_one).mp div
      have := qp.pos;omega
    constructor
    · apply all_primes_product (m:=q-1) (x:=term j) (pos j)
      intro p pb pp
      exact (pp.dvd_mul.mp (support_closed pp qp (by omega) qfirst)).resolve_right (qnd pp pb)
    · apply all_primes_product (m:=q-1) (x:=term (j+2)) (pos (j+2))
      intro p pb pp
      exact (pp.dvd_mul.mp (support_closed pp qp (by omega) qsecond)).resolve_left (qnd pp pb)

  have adjacent_primes {j:ℕ} (left:(term j).Prime) (right:(term (j+1)).Prime) : j=1 := by
    have even : 2∣term j*term (j+1) := (pair_support Nat.prime_two).mpr ⟨1,by omega,by decide⟩
    have first : term 1=2 := rfl
    rcases Nat.prime_two.dvd_mul.mp even with lt|rt
    · exact distinct (((left.dvd_iff_eq (by decide : 2≠1)).mp lt).trans first.symm)
    · have eqn : j+1=1 := @distinct (j+1) 1 (((right.dvd_iff_eq (by decide : 2≠1)).mp rt).trans first.symm)
      have zero:j=0 := by omega
      subst j;exact (Nat.not_prime_one left).elim

  have pair_primorial {q j:ℕ} (qp:q.Prime) (seen:q∣term j*term (j+1)) :
      primorial q∣term j*term (j+1) :=
    all_primes_product (Nat.mul_pos (pos _) (pos _)) (fun _ le pp => support_closed pp qp le seen)

  have strict_prime_support {p j:ℕ} (pr:p.Prime) (pv:p∣term j) : p≤ j+1 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases old:∃i< j,p∣term i
      · obtain ⟨i,ib,pi⟩ := old
        have := ih i ib pi;omega
      · match j with
        | 0 => exact Nat.le_of_dvd (by decide : 0<1) pv
        | 1 => exact Nat.le_of_dvd (by decide : 0<2) pv
        | n+2 => exact (factor_birth pr pv (fun i ib pi => old ⟨i,ib,pi⟩)).2.2

  have exact_prime_support (j:ℕ) :
      ∃q:ℕ,q.Prime ∧ (term j*term (j+1)).primeFactors=q.primesLE ∧
        primorial q∣term j*term (j+1) := by
    let m:=term j*term (j+1)
    have posm:0< m:=Nat.mul_pos (pos _) (pos _)
    have two:2∣m := (pair_support Nat.prime_two).mpr ⟨1,by omega,by decide⟩
    have nonempty:m.primeFactors.Nonempty := ⟨2,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,posm.ne'⟩⟩
    let q:=m.primeFactors.max' nonempty
    have member:q∈m.primeFactors:=m.primeFactors.max'_mem _
    obtain ⟨qp,divq,_⟩ := Nat.mem_primeFactors.mp member
    refine ⟨q,qp,?_,pair_primorial qp divq⟩
    ext p
    constructor
    · intro hp
      exact Nat.mem_primesLE.mpr ⟨m.primeFactors.le_max' p hp,(Nat.mem_primeFactors.mp hp).1⟩
    · intro hp
      obtain ⟨pq,pp⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pp,support_closed pp qp pq divq,posm.ne'⟩

  have one_new_prime {n p q:ℕ} (pp:p.Prime) (qp:q.Prime) (dp:p∣term (n+2)) (dq:q∣term (n+2))
      (np:∀i< n+2,¬p∣term i) (nq:∀i< n+2,¬q∣term i) : p=q := by
    have a:=(factor_birth pp dp np).1
    have b:=(factor_birth qp dq nq).1
    exact Nat.eq_of_mul_eq_mul_left (denom_pos n) (a.symm.trans b)

  have site_mem (n x:ℕ) : x∈terms n ↔ ∃j:ℕ,1≤ j ∧ j≤ n+2 ∧ b j=x := by
    rw [mem_history];constructor
    · rintro ⟨i,ib,e⟩;exact ⟨i+1,by omega,by omega,(index_eq i).trans e⟩
    · rintro ⟨j,jp,jb,e⟩;refine ⟨j-1,by omega,?_⟩
      rw [←index_eq,Nat.sub_add_cancel jp,e]

  have missing (N:ℕ) : 1≤ mex N ∧ ∀j,1≤ j → j≤ N → b j≠mex N := by
    let v := (∑i∈range (N+1),b i)+1
    have big (j:ℕ) (jb:j≤ N) : b j< v := by
      have := Finset.single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : j< N+1))
      dsimp [v];omega
    apply Nat.sInf_mem (s:={m:ℕ | 1≤ m ∧ ∀j,1≤ j → j≤ N → b j≠m})
    exact ⟨v,by dsimp [v];omega,fun j _ h => (big j h).ne⟩

  have mex_le {N x:ℕ} (xp:0< x) (abs:∀j,1≤ j → j≤ N → b j≠x) : mex N≤ x :=
    Nat.sInf_le (s:={m:ℕ | 1≤ m ∧ ∀j,1≤ j → j≤ N → b j≠m}) ⟨xp,abs⟩

  have before_mex {N x:ℕ} (xp:0< x) (small:x< mex N) : ∃i:ℕ,1≤ i ∧ i≤ N ∧ b i=x := by
    by_contra! absent
    exact small.not_ge (mex_le xp absent)

  have min_history {n x:ℕ} (xp:0< x) (free:x∉terms n) : mex (n+2)≤ x :=
    mex_le xp (fun j jp jb eqn => free ((site_mem n x).mpr ⟨j,jp,jb,eqn⟩))

  have free_mex (n:ℕ) : mex (n+2)∉terms n := by
    intro seen;obtain ⟨j,jp,jb,e⟩ := (site_mem ..).mp seen
    exact (missing _).2 j jp jb e

  have free_step {n:ℕ} (d:denominator (term n) (term (n+1))=1) : term (n+2)=mex (n+2) := by
    have lo := min_history (pos (n+2)) (choice n (pos n)).2.1
    have dvd : term n∣mex (n+2)*term (n+1) := (denom_rule (y:=term (n+1)) (pos n) _).mpr (by rw [d];exact one_dvd _)
    exact Nat.le_antisymm (least (missing _).1 (free_mex n) dvd) lo

  have forced_prime {n q:ℕ} (d:denominator (term n) (term (n+1))=q) (qp:q.Prime)
      (fresh:q∉terms n) : term (n+2)=q := by
    have dvd := (denom_rule (y:=term (n+1)) (pos n) q).mpr (by rw [d])
    have up := least qp.pos fresh dvd
    have div := (denom_rule (pos n) _).mp (valid n)
    rw [d] at div
    exact le_antisymm up (Nat.le_of_dvd (pos (n+2)) div)

  have initial : term 0=1 ∧ term 1=2 ∧ term 2=3 ∧ term 3=4 := by
    have a0 : term 0=1 := rfl
    have a1 : term 1=2 := rfl
    have u2 : term 2≤3 := least (n:=0) (by decide) (by decide) (by decide)
    have n2 := (choice 0 (pos 0)).2.1
    change term 2∉[2,1] at n2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at n2
    have p2:=pos 2
    have two:term 2=3 := by omega
    have list : terms 1=[3,2,1] := by change term 2::[2,1]=_;rw [two]
    have u3 : term 3≤4 := least (n:=1) (by decide) (by rw [list];decide)
      (by rw [a1,two];decide)
    have n3 := (choice 1 (pos 1)).2.1
    rw [list] at n3
    change term 3∉[3,2,1] at n3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at n3
    have p3:=pos 3
    exact ⟨a0,a1,two,by omega⟩

  have early : b 1=1 ∧ b 2=2 ∧ b 3=3 ∧ b 4=4 := by
    obtain ⟨e0,e1,e2,e3⟩ := initial
    exact ⟨(index_eq 0).trans e0,(index_eq 1).trans e1,(index_eq 2).trans e2,(index_eq 3).trans e3⟩

  have small_mex : mex 0=1 ∧ mex 1=2 ∧ mex 2=3 := by
    obtain ⟨one,two,_,_⟩ := early
    have u0 : mex 0≤1 := mex_le (by decide) (by omega)
    have u1 : mex 1≤2 := mex_le (by decide) (by intro j jp jb;rw [show j=1 by omega,one];decide)
    have u2 : mex 2≤3 := mex_le (by decide) (by
      intro j jp jb;rcases (by omega : j=1 ∨ j=2) with h|h <;> simp [h,one,two])
    have f0 := (missing 0).1
    have f1 := (missing 1).1
    have f2 := (missing 2).1
    have n1 := (missing 1).2 1 (by decide) (by decide)
    have n2 := (missing 2).2 1 (by decide) (by decide)
    have n3 := (missing 2).2 2 (by decide) (by decide)
    omega

  have early_prefix {n v:ℕ} (n2:2≤ n) (vp:0< v) (v4:v≤4) : v∈terms n := by
    apply (site_mem n v).mpr
    obtain ⟨a,b,c,d⟩ := early
    refine ⟨v,vp,by omega,?_⟩
    rcases (by omega : v=1 ∨ v=2 ∨ v=3 ∨ v=4) with h|h|h|h <;> subst v <;> assumption

  have frontier_equiv :
      (∀N:ℕ,1≤ N → N≠3 → (mex N).Prime) ↔
      ∀n c:ℕ,2≤ n → 4< c → ¬c.Prime → (∀p< c,p.Prime→p∈terms n) → c∈terms n := by
    constructor
    · intro h n c n2 c4 np prior
      by_contra absent
      have pm := h (n+2) (by omega) (by omega)
      have le := min_history (by omega : 0< c) absent
      have lt : mex (n+2)< c := by
        apply lt_of_le_of_ne le
        intro eqn;exact np (eqn ▸ pm)
      exact free_mex n (prior _ lt pm)
    · intro h N N1 N3
      obtain ⟨_,m1,m2⟩ := small_mex
      by_cases low:N<4
      · rcases (by omega : N=1 ∨ N=2) with e|e
        · simpa only [e,m1] using Nat.prime_two
        · simpa only [e,m2] using Nat.prime_three
      · obtain ⟨n,rfl⟩ : ∃n:ℕ,N=n+2 := ⟨N-2,by omega⟩
        by_contra np
        have mp:0< mex (n+2) := (missing _).1
        have gt : 4< mex (n+2) := by
          by_contra! small;exact free_mex n (early_prefix (by omega) mp small)
        apply free_mex n (h n _ (by omega) gt np ?_)
        intro p pl pp
        exact (site_mem ..).mpr (before_mex pp.pos pl)

  have prime_choice {n:ℕ} (pr:(term (n+2)).Prime) :
      let d:=denominator (term n) (term (n+1))
      d=1 ∨ (d=term (n+2) ∧ d∉terms n) := by
    have dv := (denom_rule (pos n) _).mp (valid n)
    rcases (Nat.dvd_prime pr).mp dv with one|eqn
    · exact Or.inl one
    · exact Or.inr ⟨eqn,eqn ▸ (choice n (pos n)).2.1⟩

  have prime_good_iff (n:ℕ) (_low:2≤ n) (pm:(mex (n+2)).Prime) :
      (term (n+2)).Prime ↔
      let d:=denominator (term n) (term (n+1))
      d=1 ∨ (d.Prime ∧ d∉terms n) := by
    constructor
    · intro pp
      rcases prime_choice pp with one|⟨e,f⟩
      · exact Or.inl one
      · exact Or.inr ⟨e ▸ pp,f⟩
    · intro h
      rcases h with free|⟨prime,absent⟩
      · rw [free_step free];exact pm
      · rw [forced_prime rfl prime absent];exact prime

  have first_pure_is_mex {n q:ℕ} (qp:q.Prime) (eqn:term (n+2)=q)
      (newp:∀i< n+2,¬q∣term i) : q=mex (n+2) := by
    obtain ⟨mult,_,_⟩:=factor_birth qp (by rw [eqn]) newp
    rw [eqn] at mult
    have pair : denominator (term n) (term (n+1))*q=1*q := by simpa only [one_mul] using mult.symm
    have one : denominator (term n) (term (n+1))=1 := Nat.eq_of_mul_eq_mul_right qp.pos pair
    exact eqn.symm.trans (free_step one)

  have positive_injective {i j:ℕ} (ip:1≤ i) (jp:1≤ j) (same:b i=b j) : i=j := by
    have e : term (i-1)=term (j-1) := by
      rw [←index_eq,←index_eq,Nat.sub_add_cancel ip,Nat.sub_add_cancel jp,same]
    have := distinct e;omega

  have ordered_from_mex (all:∀i:ℕ,1≤ i → (b i).Prime → b i=mex (i-1)) :
      ∀i j:ℕ,1≤ i → i< j → (b i).Prime → (b j).Prime → b i< b j := by
    intro i j ip ij pi pj
    by_contra! bad
    rcases lt_or_eq_of_le bad with lt|eqn
    · have small:b j< mex (i-1) := by simpa only [←all i ip pi] using lt
      obtain ⟨k,kp,ki,ke⟩ := before_mex pj.pos small
      have := positive_injective kp (by omega : 1≤ j) ke;omega
    · have := positive_injective (by omega : 1≤ j) ip eqn;omega

  have forced_iff_mex (pm:∀N:ℕ,1≤ N → N≠3 → (mex N).Prime) :
      (∀i:ℕ,1≤ i → (b i).Prime → b i=mex (i-1)) ↔
      ∀n p q:ℕ,p.Prime → q.Prime → p< q → denominator (term n) (term (n+1))=q →
        q∉terms n → p∈terms n := by
    constructor
    · intro all n p q pp qp pq de fresh
      have et := forced_prime de qp fresh
      have eb : b (n+3)=q := (index_eq (n+2)).trans et
      have qm : q=mex (n+2) := by simpa only [eb,show n+3-1=n+2 by omega] using all (n+3) (by omega) (eb ▸ qp)
      exact (site_mem ..).mpr (before_mex pp.pos (qm ▸ pq))
    · intro forced i ip pi
      obtain ⟨a1,a2,a3,a4⟩ := early
      obtain ⟨_,m1,m2⟩ := small_mex
      by_cases lo:i≤4
      · rcases (by omega : i=1 ∨ i=2 ∨ i=3 ∨ i=4) with h|h|h|h
        · exact (Nat.not_prime_one (by simpa only [h,a1] using pi)).elim
        · simpa only [h,a2] using m1.symm
        · simpa only [h,a3] using m2.symm
        · exact ((by decide : ¬Nat.Prime 4) (by simpa only [h,a4] using pi)).elim
      · obtain ⟨n,rfl⟩ : ∃n:ℕ,i=n+3 := ⟨i-3,by omega⟩
        rw [show n+3-1=n+2 by omega,index_eq (n+2)]
        rw [index_eq (n+2)] at pi
        rcases prime_choice pi with free|⟨eqn,fresh⟩
        · exact free_step free
        · have up:=min_history (pos (n+2)) (choice n (pos n)).2.1
          apply le_antisymm _ up
          by_contra! small
          apply free_mex n (forced n _ _ (pm _ (by omega) (by omega)) pi small eqn _)
          simpa only [eqn] using fresh

  have escape (B:ℕ) : ∃T:ℕ,∀j≥ T,B< term j := by
    induction B with
    | zero => exact ⟨0,fun j _ => pos j⟩
    | succ B ih =>
      obtain ⟨T,past⟩ := ih
      by_cases seen:∃j:ℕ,term j=B+1
      · obtain ⟨k,hit⟩ := seen
        refine ⟨max T (k+1),?_⟩
        intro j jb
        have gt:=past j (le_trans (le_max_left ..) jb)
        have diff:term j≠B+1 := fun e => (by omega : j≠k) (distinct (e.trans hit.symm))
        omega
      · exact ⟨T,fun j jb => by have := past j jb;have ne:term j≠B+1:=fun e=> seen ⟨j,e⟩;omega⟩

  have prime_indices_equiv (pm:∀N:ℕ,1≤ N → N≠3 → (mex N).Prime) :
      (∀B:ℕ,∃n≥ B,(term (n+2)).Prime) ↔
      ∀B:ℕ,∃n≥ B,let d:=denominator (term n) (term (n+1)); d=1 ∨ (d.Prime ∧ d∉terms n) := by
    constructor <;> intro a B
    · obtain ⟨n,nb,pr⟩ := a (max B 2)
      have bl:=le_max_left B 2;have br:=le_max_right B 2
      exact ⟨n,by omega,(prime_good_iff n (by omega) (pm _ (by omega) (by omega))).mp pr⟩
    · obtain ⟨n,nb,ad⟩ := a (max B 2)
      have bl:=le_max_left B 2;have br:=le_max_right B 2
      exact ⟨n,by omega,(prime_good_iff n (by omega) (pm _ (by omega) (by omega))).mpr ad⟩

  have unbounded_from_coverage (all:∀p:ℕ,p.Prime → ∃i:ℕ,1≤ i ∧ b i=p) :
      ∀B:ℕ,∃n≥ B,(term (n+2)).Prime := by
    intro B
    obtain ⟨q,bq,qp⟩ := Nat.exists_infinite_primes (B+5)
    obtain ⟨i,ip,iq⟩ := all q qp
    have ti : term (i-1)=q := by rw [←index_eq,Nat.sub_add_cancel ip,iq]
    have div:q∣term (i-1) := ti ▸ dvd_refl q
    have lim:=strict_prime_support qp div
    refine ⟨i-3,by omega,?_⟩
    rwa [show i-3+2=i-1 by omega,ti]

  have permutation_from_primes (inf:∀B:ℕ,∃n≥ B,(term (n+2)).Prime)
      (minimum:∀i:ℕ,1≤ i → (b i).Prime → b i=mex (i-1)) :
      ∀m:ℕ,0< m → ∃i:ℕ,1≤ i ∧ b i=m := by
    intro m mp
    obtain ⟨T,past⟩ := escape m
    obtain ⟨n,nb,p⟩ := inf T
    have big:=past (n+2) (by omega)
    have pr:(b (n+3)).Prime := by rw [index_eq (n+2)];exact p
    have eqn:=minimum (n+3) (by omega) pr
    rw [index_eq (n+2)] at eqn
    have small:m< mex (n+3-1) := eqn ▸ big
    obtain ⟨i,ip,_,ei⟩ := before_mex mp small
    exact ⟨i,ip,ei⟩

  have omission_opportunities {m:ℕ} (mp:0< m) (absent:∀i:ℕ,term i≠m) (S:Finset ℕ)
      (opportunity:∀n∈S,denominator (term n) (term (n+1))∣m) : S.card≤ m-1 := by
    let f (n:ℕ) := term (n+2)
    have map (n:ℕ) (ns:n∈S) : f n∈Ico 1 m := by
      have fresh:m∉terms n := by intro seen;obtain ⟨i,_,h⟩ := (mem_history ..).mp seen;exact absent i h
      have le:=least mp fresh ((denom_rule (pos n) m).mpr (opportunity n ns))
      exact mem_Ico.mpr ⟨pos (n+2),lt_of_le_of_ne le (absent (n+2))⟩
    have inj:Function.Injective f := by intro i j e;have same:=@distinct (i+2) (j+2) e;omega
    simpa only [Nat.card_Ico] using Finset.card_le_card_of_injOn f map inj.injOn

  have equivalent : (type_of% @OMA.S_oeis_a160218.main) ↔
      (∀B:ℕ,∃n≥ B,let d:=denominator (term n) (term (n+1)); d=1 ∨ (d.Prime ∧ d∉terms n)) ∧
      (∀n c:ℕ,2≤ n → 4< c → ¬c.Prime → (∀p< c,p.Prime→p∈terms n) → c∈terms n) ∧
      (∀n p q:ℕ,p.Prime → q.Prime → p< q → denominator (term n) (term (n+1))=q →
        q∉terms n → p∈terms n) := by
    constructor
    · rintro ⟨_,cover,pm,pick⟩
      exact ⟨(prime_indices_equiv pm).mp (unbounded_from_coverage cover),frontier_equiv.mp pm,(forced_iff_mex pm).mp pick⟩
    · rintro ⟨inf,frontier,forced⟩
      have pm:=frontier_equiv.mpr frontier
      have pick:=(forced_iff_mex pm).mpr forced
      have surj:=permutation_from_primes ((prime_indices_equiv pm).mpr inf) pick
      exact ⟨ordered_from_mex pick,fun p pp => surj p pp.pos,pm,pick⟩

  simp only [index_eq]
  exact ⟨fun _ _ => positive_injective,fun _ _ => factor_birth,fun _ _ _ => threshold,fun _ _ => first_pure_is_mex,fun _ _ _ => one_new_prime,fun _ _ _ => factors_order,fun _ _ => pair_support,exact_prime_support,fun _ _ => neighbors,fun _ => adjacent_primes,fun _ _ => strict_prime_support,fun _ => omission_opportunities,permutation_from_primes,equivalent⟩

theorem positive_index_injectivity : ∀i j:ℕ,1≤ i → 1≤ j → b i=b j → i=j :=
  prime_facts.1

theorem first_prime_factor : ∀p n:ℕ,p.Prime → p∣b (n+2+1) → (∀i< n+2,¬p∣b (i+1)) → let d:=(b (n+1)/(Nat.gcd (b (n+1)) (b (n+1+1)))); b (n+2+1)=d*p ∧ (∀k:ℕ,1≤ k → k< p → d*k∈terms n) ∧ p≤ n+3 :=
  prime_facts.2.1

theorem multiplier_threshold : ∀n p k:ℕ,p.Prime → p≤ k → b (n+2+1)=(b (n+1)/(Nat.gcd (b (n+1)) (b (n+1+1))))*k → ∃i≤ n+2,p∣b (i+1) :=
  prime_facts.2.2.1

theorem first_pure_is_minimum : ∀n q:ℕ,q.Prime → b (n+2+1)=q → (∀i< n+2,¬q∣b (i+1)) → q=mex (n+2) :=
  prime_facts.2.2.2.1

theorem one_prime_introduced : ∀n p q:ℕ,p.Prime → q.Prime → p∣b (n+2+1) → q∣b (n+2+1) → (∀i< n+2,¬p∣b (i+1)) → (∀i< n+2,¬q∣b (i+1)) → p=q :=
  prime_facts.2.2.2.2.1

theorem factor_order : ∀q p j:ℕ,q.Prime → p.Prime → p< q → q∣b (j+1) → ∃i< j,p∣b (i+1) :=
  prime_facts.2.2.2.2.2.1

theorem pair_support_history : ∀p j:ℕ,p.Prime → (p∣(b (j+1)*b (j+1+1)) ↔ ∃i≤ j+1,p∣b (i+1)) :=
  prime_facts.2.2.2.2.2.2.1

theorem exact_pair_support : ∀j:ℕ,∃q:ℕ,q.Prime ∧ (b (j+1)*b (j+1+1)).primeFactors=q.primesLE ∧ primorial q∣(b (j+1)*b (j+1+1)) :=
  prime_facts.2.2.2.2.2.2.2.1

theorem prime_neighbors : ∀q j:ℕ,q.Prime → b (j+1+1)=q → primorial (q-1)∣b (j+1) ∧ primorial (q-1)∣b (j+2+1) :=
  prime_facts.2.2.2.2.2.2.2.2.1

theorem consecutive_primes : ∀j:ℕ,(b (j+1)).Prime → (b (j+1+1)).Prime → j=1 :=
  prime_facts.2.2.2.2.2.2.2.2.2.1

theorem prime_factor_index_bound : ∀p j:ℕ,p.Prime → p∣b (j+1) → p≤ j+1 :=
  prime_facts.2.2.2.2.2.2.2.2.2.2.1

theorem omitted_value_bound : ∀m:ℕ,0< m → (∀i:ℕ,b (i+1)≠m) → ∀S:Finset ℕ,(∀n∈S,(b (n+1)/(Nat.gcd (b (n+1)) (b (n+1+1))))∣m) → S.card≤ m-1 :=
  prime_facts.2.2.2.2.2.2.2.2.2.2.2.1

theorem integer_coverage : (∀B:ℕ,∃n≥ B,(b (n+2+1)).Prime) → (∀i:ℕ,1≤ i → (b i).Prime → b i=mex (i-1)) → ∀m:ℕ,0< m → ∃i:ℕ,1≤ i ∧ b i=m :=
  prime_facts.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem sufficient_and_necessary : (type_of% @OMA.S_oeis_a160218.main) ↔ (∀B:ℕ,∃n≥ B,let d:=(b (n+1)/(Nat.gcd (b (n+1)) (b (n+1+1)))); d=1 ∨ (d.Prime ∧ d∉terms n)) ∧ (∀n c:ℕ,2≤ n → 4< c → ¬c.Prime → (∀p< c,p.Prime→p∈terms n) → c∈terms n) ∧ (∀n p q:ℕ,p.Prime → q.Prime → p< q → (b (n+1)/(Nat.gcd (b (n+1)) (b (n+1+1))))=q → q∉terms n → p∈terms n) :=
  prime_facts.2.2.2.2.2.2.2.2.2.2.2.2.2

end ParallelQuet

namespace OMA.R_oeis_a160218_R1
open OMA.S_oeis_a160218 Nat Finset

/-- Arbitrarily late steps admit all unused integers or are forced by an unused prime. -/
def H1 : Prop := ∀B:ℕ,∃n≥ B,let d:=(b (n+1)/(Nat.gcd (b (n+1)) (b (n+1+1)))); d=1 ∨ (d.Prime ∧ d∉terms n)

/-- A composite above four has occurred when all smaller primes occur in the prefix. -/
def H2 : Prop := ∀n c:ℕ,2≤ n → 4< c → ¬c.Prime → (∀p< c,p.Prime→p∈terms n) → c∈terms n

/-- The first eligible multiple of an unused prime never skips an unseen smaller prime. -/
def H3 : Prop := ∀n p q:ℕ,p.Prime → q.Prime → p< q → (b (n+1)/(Nat.gcd (b (n+1)) (b (n+1+1))))=q → q∉terms n → p∈terms n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a160218.main :=
  fun h1 h2 h3 => ParallelQuet.sufficient_and_necessary.mpr ⟨h1,h2,h3⟩

end OMA.R_oeis_a160218_R1
