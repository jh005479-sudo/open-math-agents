import OMAStatements.S_oeis_a354732

/-!
# Prime powers in the one-pair four-term sequence

A354732 is the earliest sequence of distinct positive integers for which
each four-term window contains exactly one non-coprime pair. Scott R.
Shannon asks whether this is a permutation and whether its prime *terms*
are increasing. Source: https://oeis.org/A354732. The exact registered
statement is due to Sudharsan Rajendiran. The large-prime extension
argument for well-definedness was also noted by @perturbedmuffin on the
project desk.

We prove that every prime power occurs, and the primes appear in increasing
order as *divisors at their first introduction*. These statements concern
two different features of the sequence. The requested ordering of the
indices occupied by prime values is an additional conjecture.

The old triple contains zero or one non-coprime pair. When it contains one,
a fresh large prime extends the sequence. Otherwise multiply a fresh prime
by a prime factor of one previous term; the other two are coprime to it.
If all prime divisors of all terms were bounded, this construction would
give a fixed upper bound on every term, contradicting injectivity.

Suppose p divides no terms after some time. Choose a fixed power T of p
larger than all early terms, then a still larger prime q which occurs for
the first time in a term q*u. Replacing q*u by T*u preserves each of its
three gcd incidences because both T and q are coprime to the old triple.
The replacement is unused, and it is smaller. Hence multiples of every
prime recur. The same replacement with a missing smaller prime shows that
primes first enter the support in order.

For a proposed prime power p^e mark the terms divisible by p. Record the
three marks in the old triple and its three non-coprime pairs as six bits.
Two marked vertices always form a pair. A prime power is locally eligible
exactly when the number of old pairs plus the number of marks is one.
The finite transition check below assigns a rank between zero and four
which cannot increase along a step when the proposed power is ineligible
at both ends. It decreases strictly if the oldest vertex is marked. If a
power were omitted, every sufficiently late term would exceed it, so the
power would be ineligible thereafter. Recurrent multiples of p contradict
eventual nonincrease of the rank. Thus every prime power occurs.

Numbers with identical prime supports have identical eligibility in every
window, so each support class occurs in numerical order without skips.
The remaining hypotheses ask for unbounded recurrence of each mixed
support class and the correct ordering of successive prime values.
-/

namespace ParallelOnePair
open OMA.S_oeis_a354732 Nat Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem arithmetic_of_windows :
    (∀n:ℕ,0<(a (n+1))) ∧
    (Function.Injective (fun n:ℕ => (a (n+1)))) ∧
    (∀B:ℕ,∃q> B,q.Prime ∧ ∃n:ℕ,q∣(a (n+1))) ∧
    (∀p:ℕ,p.Prime → ∀B:ℕ,∃n≥ B,p∣(a (n+1))) ∧
    (∀p e:ℕ,p.Prime → 0< e → ∃n:ℕ,(a (n+1))=p^e) ∧
    (∀n p q:ℕ,p.Prime → q.Prime → p< q → q∣(a (n+1)) → ∃i< n,p∣(a (i+1))) ∧
    (∀i m:ℕ,0< m → (∀r:ℕ,r.Prime → (r∣m ↔ r∣(a (i+1)))) → m<(a (i+1)) → ∃j< i,(a (j+1))=m) ∧
    (∀m:ℕ,1< m → ((∀B:ℕ,∃i≥ B,(∀r:ℕ,r.Prime → (r∣m ↔ r∣(a (i+1))))) ↔ (∀x:ℕ,0< x → (∀r:ℕ,r.Prime → (r∣m ↔ r∣x)) → ∃i:ℕ,(a (i+1))=x))) ∧
    ((type_of% @OMA.S_oeis_a354732.main) ↔ (∀m:ℕ,1< m → (¬∃p e:ℕ,p.Prime ∧ 0< e ∧ m=p^e) → ∀B:ℕ,∃i≥ B,(∀r:ℕ,r.Prime → (r∣m ↔ r∣(a (i+1))))) ∧ (∀k:ℕ,∃i j:ℕ,i< j ∧ (a (i+1))=Nat.nth Nat.Prime k ∧ (a (j+1))=Nat.nth Nat.Prime (k+1))) := by
  classical
  let edge (x y : ℕ) : ℕ := if 1< x.gcd y then 1 else 0

  let tri (a b c : ℕ) : ℕ := edge a b+edge a c+edge b c

  let quad (a b c d : ℕ) : ℕ := tri a b c+edge a d+edge b d+edge c d

  have sym_edge (x y : ℕ) : edge x y=edge y x := by simp only [edge,Nat.gcd_comm]

  have edge_bound (x y : ℕ) : edge x y≤1 := by
    dsimp [edge]
    split <;> omega

  have cop_edge {x y : ℕ} (h : x.Coprime y) : edge x y=0 := by
    simp [edge,Nat.Coprime.gcd_eq_one h]

  have edge_cop {x y : ℕ} (hx : 0< x) (h : edge x y=0) : x.Coprime y := by
    have hg := Nat.gcd_pos_of_pos_left y hx
    change x.gcd y=1
    by_contra ne
    have hh : 1< x.gcd y := by omega
    simp [edge,hh] at h

  have prime_edge (p y:ℕ) (hp:p.Prime) :
      edge p y=if p∣y then 1 else 0 := by
    by_cases h : p∣y
    · rw [if_pos h]
      simp [edge,Nat.gcd_eq_left h,hp.one_lt]
    · rw [if_neg h]
      exact cop_edge (hp.coprime_iff_not_dvd.mpr h)

  have rm_edge {q x y : ℕ} (hq : q.Coprime y) (hy : 0< y) :
      edge (q*x) y=edge x y := by
    by_cases h:x.Coprime y
    · rw [cop_edge h,cop_edge (Nat.coprime_mul_iff_left.mpr ⟨hq,h⟩)]
    · have ne : (q*x).gcd y≠1 := fun hh => h (Nat.coprime_mul_iff_left.mp hh).2
      have ne' : x.gcd y≠1 := h
      have h₁ := Nat.gcd_pos_of_pos_right (q*x) hy
      have h₂ := Nat.gcd_pos_of_pos_right x hy
      simp only [edge,if_pos (show 1<(q*x).gcd y by omega),if_pos (show 1< x.gcd y by omega)]

  have quad_window (a b c d : ℕ) : badPairs [d,c,b,a]=quad a b c d := by
    classical
    unfold badPairs
    let pred := fun p:Fin 4×Fin 4 => p.1< p.2 ∧ 1<([d,c,b,a].getD p.1 0).gcd ([d,c,b,a].getD p.2 0)
    have s : (Finset.univ.filter pred).card=∑p,if pred p then 1 else 0 := Finset.natCast_card_filter (R:=ℕ) pred univ
    rw [show ((Finset.univ : Finset (Fin 4×Fin 4)).filter pred).card = _ from s]
    rw [Fintype.sum_prod_type]
    let ds := [d,c,b,a]
    have one (i j:Fin 4) : (if pred (i,j) then (1:ℕ) else 0)=
        if i< j then edge (ds.getD i 0) (ds.getD j 0) else 0 := by
      by_cases h:i< j <;> simp [pred,ds,edge,h]
    simp_rw [one]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (0+(edge d c+(edge d b+edge d a)))+
      ((0+(0+(edge c b+edge c a)))+((0+(0+(0+edge b a)))+0))=_
    rw [sym_edge d c,sym_edge d b,sym_edge d a,sym_edge c b,sym_edge c a,sym_edge b a]
    unfold quad tri
    omega

  have uniform_candidate {a b c T : ℕ}
      (ha:0< a) (hb:0< b) (hc:0< c) (ab:a≠b)
      (bound:tri a b c≤1) (safe:T.Coprime a ∧ T.Coprime b ∧ T.Coprime c) (_tpos:0< T) :
      ∃x:ℕ,T∣x ∧ T≤ x ∧ quad a b c x=1 ∧
        (x=T ∨ ∃r:ℕ,r.Prime ∧ (r∣a ∨ r∣b) ∧ x=T*r) := by
    classical
    have repl (u z:ℕ) (hzp:0< z) (hz:T.Coprime z) : edge z (T*u)=edge u z := by
      rw [sym_edge,rm_edge hz hzp]
    by_cases full:tri a b c=1
    · refine ⟨T,dvd_refl _,le_rfl,?_,Or.inl rfl⟩
      change tri a b c + edge a T + edge b T + edge c T = 1
      rw [full,sym_edge a T,sym_edge b T,sym_edge c T,cop_edge safe.1,cop_edge safe.2.1,cop_edge safe.2.2]
    · have nil:tri a b c=0 := by omega
      have ea : edge a b=0 ∧ edge a c=0 ∧ edge b c=0 := by unfold tri at nil;omega
      have mk (r:ℕ) (pr:r.Prime) (which:r∣a ∨ r∣b) (e:edge r a+edge r b+edge r c=1) :
          ∃x:ℕ,T∣x ∧ T≤ x ∧ quad a b c x=1 ∧ (x=T ∨ ∃r:ℕ,r.Prime ∧ (r∣a ∨ r∣b) ∧ x=T*r) := by
        refine ⟨T*r,dvd_mul_right ..,by nlinarith [pr.pos],?_,Or.inr ⟨r,pr,which,rfl⟩⟩
        change tri a b c + edge a (T*r) + edge b (T*r) + edge c (T*r) = 1
        rw [nil,repl _ _ ha safe.1,repl _ _ hb safe.2.1,repl _ _ hc safe.2.2]
        simpa using e
      by_cases one:a=1
      · have bne:b≠1 := by omega
        obtain ⟨r,hr,rb⟩ := Nat.exists_prime_and_dvd bne
        have ra : ¬r∣a := by rw [one];exact hr.not_dvd_one
        have rc : ¬r∣c := hr.coprime_iff_not_dvd.mp ((edge_cop hb ea.2.2).coprime_dvd_left rb)
        apply mk r hr (Or.inr rb)
        simp [prime_edge _ _ hr,ra,rb,rc]
      · obtain ⟨r,hr,ra⟩ := Nat.exists_prime_and_dvd one
        have rb : ¬r∣b := hr.coprime_iff_not_dvd.mp ((edge_cop ha ea.1).coprime_dvd_left ra)
        have rc : ¬r∣c := hr.coprime_iff_not_dvd.mp ((edge_cop ha ea.2.1).coprime_dvd_left ra)
        apply mk r hr (Or.inl ra)
        simp [prime_edge _ _ hr,ra,rb,rc]

  let val (n:ℕ) := a (n+1)

  let eligible (l:List ℕ) (x:ℕ) := 0< x ∧ x∉l ∧ (3≤ l.length → badPairs (x::l.take 3)=1)

  have hist_step (n:ℕ) : terms (n+1)=val n::terms n := rfl

  have hist_len (n:ℕ) : (terms n).length=n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hist_step,List.length_cons,ih]

  have hist_mem (n x:ℕ) : x∈terms n ↔ ∃i< n,val i=x := by
    induction n with
    | zero => simp [terms]
    | succ n ih =>
      rw [hist_step,List.mem_cons,ih]
      constructor
      · rintro (eq|⟨i,hi,e⟩)
        · exact ⟨n,by omega,eq.symm⟩
        · exact ⟨i,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        by_cases h:i=n
        · subst i;exact Or.inl e.symm
        · exact Or.inr ⟨i,by omega,e⟩

  have selected {n:ℕ} (h:∃x,eligible (terms n) x) : eligible (terms n) (val n) :=
    Nat.sInf_mem h

  have selected_le {n x:ℕ} (h:eligible (terms n) x) : val n≤ x := Nat.sInf_le h

  have elig_three (k x:ℕ) : eligible (terms (k+3)) x ↔
      0< x ∧ x∉terms (k+3) ∧ quad (val k) (val (k+1)) (val (k+2)) x=1 := by
    unfold eligible
    rw [hist_len]
    simp only [show 3≤ k+3 by omega, true_implies]
    rw [show terms (k+3)=val (k+2)::val (k+1)::val k::terms k from rfl]
    simp only [List.take_succ_cons,List.take_zero,quad_window]

  have initial : val 0=1 ∧ val 1=2 ∧ val 2=3 := by
    classical
    have e₁:eligible (terms 0) 1 := by simp [eligible,terms]
    have z:val 0=1 := by have := (selected (n:=0) ⟨1,e₁⟩).1;have := selected_le e₁;omega
    have e₂:eligible (terms 1) 2 := by rw [show terms 1=[val 0] from rfl,z];simp [eligible]
    have o:val 1=2 := by
      have h := selected (n:=1) ⟨2,e₂⟩
      have m:=selected_le e₂
      have ne : val 1≠1 := fun eq => h.2.1 (by rw [hist_step,z,eq];simp)
      have := h.1
      omega
    have e₃:eligible (terms 2) 3 := by
      rw [show terms 2=val 1::val 0::[] from rfl,o,z]
      simp [eligible]
    have t:val 2=3 := by
      have h := selected (n:=2) ⟨3,e₃⟩
      have m:=selected_le e₃
      have ne : val 2≠1 ∧ val 2≠2 := by
        have := h.2.1
        simpa [show terms 2=val 1::val 0::[] from rfl,o,z,and_comm] using this
      have := h.1
      omega
    exact ⟨z,o,t⟩

  have ensure (n:ℕ) : eligible (terms n) (val n) := by
    classical
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · rw [initial.1];simp [eligible,terms]
      rcases n with _|n
      · rw [initial.2.1,show terms 1=[val 0] from rfl,initial.1];simp [eligible]
      rcases n with _|k
      · rw [initial.2.2,show terms 2=val 1::val 0::[] from rfl,initial.1,initial.2.1];simp [eligible]
      have pa:0< val k := (ih k (by omega)).1
      have pb:0< val (k+1) := (ih (k+1) (by omega)).1
      have pc:0< val (k+2) := (ih (k+2) (by omega)).1
      have ne : val k≠val (k+1) := by
        intro e
        exact (ih (k+1) (by omega)).2.1 ((hist_mem ..).mpr ⟨k,by omega,e⟩)
      have small : tri (val k) (val (k+1)) (val (k+2))≤1 := by
        cases k with
        | zero => rw [initial.1,initial.2.1,initial.2.2];decide
        | succ j =>
          have last := ((elig_three j (val (j+3))).mp (ih (j+3) (by omega))).2.2
          change tri (val (j+1)) (val (j+2)) (val (j+3))≤1
          simp only [quad,tri] at last ⊢
          omega
      obtain ⟨T,bT,pT⟩ := Nat.exists_infinite_primes ((terms (k+3)).sum+1)
      have cop (y:ℕ) (hy:y∈terms (k+3)) (yp:0< y) : T.Coprime y := pT.coprime_iff_not_dvd.mpr (fun d => by
        have u:=Nat.le_of_dvd yp d
        have v:=List.le_sum_of_mem hy
        omega)
      obtain ⟨x,_,xl,xq,_⟩ := uniform_candidate pa pb pc ne small
        ⟨cop _ ((hist_mem ..).mpr ⟨k,by omega,rfl⟩) pa,
         cop _ ((hist_mem ..).mpr ⟨k+1,by omega,rfl⟩) pb,
         cop _ ((hist_mem ..).mpr ⟨k+2,by omega,rfl⟩) pc⟩ pT.pos
      apply selected
      refine ⟨x,(elig_three k x).mpr ⟨by have := pT.pos;omega,?_,xq⟩⟩
      intro hx
      have := List.le_sum_of_mem hx
      omega

  have pos (n:ℕ) : 0< val n := (ensure n).1

  have distinct : Function.Injective val := by
    intro i j he
    by_contra ne
    rcases lt_or_gt_of_ne ne with hl|hl
    · exact (ensure j).2.1 ((hist_mem ..).mpr ⟨i,hl,he⟩)
    · exact (ensure i).2.1 ((hist_mem ..).mpr ⟨j,hl,he.symm⟩)

  have window (n:ℕ) : quad (val n) (val (n+1)) (val (n+2)) (val (n+3))=1 :=
    ((elig_three ..).mp (ensure _)).2.2

  have selection {n x:ℕ} (xp:0< x) (nu:∀i< n+3,val i≠x)
      (rule:quad (val n) (val (n+1)) (val (n+2)) x=1) : val (n+3)≤ x :=
    selected_le ((elig_three ..).mpr ⟨xp,fun h => by obtain ⟨i,hi,e⟩ := (hist_mem ..).mp h;exact nu i hi e,rule⟩)

  have eventually_large (B:ℕ) : ∃N,∀n≥ N,B< val n := by
    classical
    let prior := fun r => if h:∃i,val i=r then Nat.find h else 0
    refine ⟨(range (B+1)).sup prior+1,?_⟩
    intro n hn
    by_contra! small
    have seen : ∃i,val i=val n := ⟨n,rfl⟩
    have e : val (prior (val n))=val n := by
      dsimp only [prior]
      rw [dif_pos seen]
      exact Nat.find_spec seen
    have same := distinct e
    have hb : prior (val n)≤(range (B+1)).sup prior := le_sup (mem_range.mpr (by omega))
    omega

  have unbounded_factors (B:ℕ) : ∃q> B,q.Prime ∧ ∃n,q∣val n := by
    classical
    by_contra! bounded
    obtain ⟨T,hT,pT⟩ := Nat.exists_infinite_primes (B+1)
    have gt:B< T := by omega
    have fresh (n:ℕ) : ¬T∣val n := bounded T gt pT n
    have safe (n:ℕ) : T.Coprime (val n) := pT.coprime_iff_not_dvd.mpr (fresh n)
    obtain ⟨N,hN⟩ := eventually_large (T*(B+1))
    have w := window N
    have htri : tri (val N) (val (N+1)) (val (N+2))≤1 := by unfold quad at w;omega
    obtain ⟨x,dx,lo,rule,kind⟩ := uniform_candidate (pos N) (pos (N+1)) (pos (N+2))
      (fun eq => by have := distinct eq;omega) htri ⟨safe N,safe (N+1),safe (N+2)⟩ pT.pos
    have hi : x≤ T*(B+1) := by
      rcases kind with rfl|⟨r,pr,hit,rfl⟩
      · nlinarith
      · have rb:r≤ B := by
          by_contra! ng
          rcases hit with u|u
          · exact bounded r ng pr N u
          · exact bounded r ng pr (N+1) u
        exact Nat.mul_le_mul_left _ (by omega)
    have sel := selection (n:=N) (x:=x) (lt_of_lt_of_le pT.pos lo)
      (fun i _ e => fresh i (e ▸ dx)) rule
    have high := hN (N+3) (by omega)
    omega

  have recurrent_multiples (p:ℕ) (hp:p.Prime) (B:ℕ) : ∃n≥ B,p∣val n := by
    classical
    by_contra! no
    let U := (terms (B+3)).sum+1
    let T := p^(U+1)
    have big : (terms (B+3)).sum< T := by
      have e := Nat.lt_pow_self hp.one_lt (n:=U+1)
      dsimp only [U,T]
      dsimp only [U] at e
      omega
    have pt:p∣T := dvd_pow_self p (Nat.succ_ne_zero U)
    have tp : 0< T := pow_pos hp.pos _
    have safe (n:ℕ) (nh:B≤ n) : T.Coprime (val n) := (hp.coprime_iff_not_dvd.mpr (no n nh)).pow_left _
    have absent (i:ℕ) : ¬T∣val i := by
      intro hi
      by_cases small:i< B+3
      · have hsum:=List.le_sum_of_mem ((hist_mem (B+3) (val i)).mpr ⟨i,small,rfl⟩)
        have hl:=Nat.le_of_dvd (pos i) hi
        omega
      · exact no i (by omega) (pt.trans hi)
    obtain ⟨q,qt,pq,seen⟩ := unbounded_factors T
    let j := Nat.find seen
    have hit : q∣val j := Nat.find_spec seen
    have earlier (i:ℕ) (ij:i< j) : ¬q∣val i := Nat.find_min seen ij
    have late : B+3≤ j := by
      by_contra! small
      have hsum:=List.le_sum_of_mem ((hist_mem (B+3) (val j)).mpr ⟨j,small,rfl⟩)
      have hl:=Nat.le_of_dvd (pos j) hit
      omega
    let n := j-3
    have ej : n+3=j := by dsimp [n];omega
    obtain ⟨u,eu⟩ := hit
    have up : 0< u := by
      have hz:=pos j
      rw [eu] at hz
      by_contra! hu
      have hzero : u=0 := by omega
      rw [hzero,Nat.mul_zero] at hz
      omega
    have same (i:ℕ) (ib:B≤ i) (ij:i< j) : edge (val i) (T*u)=edge (val i) (val j) := by
      rw [eu,sym_edge (val i) (T*u),sym_edge (val i) (q*u),rm_edge (safe i ib) (pos i),
        rm_edge (pq.coprime_iff_not_dvd.mpr (earlier i ij)) (pos i)]
    have rule : quad (val n) (val (n+1)) (val (n+2)) (T*u)=1 := by
      have w:=window n
      rw [ej] at w
      unfold quad at w ⊢
      rw [same n (by omega) (by omega),same (n+1) (by omega) (by omega),same (n+2) (by omega) (by omega)]
      exact w
    have sel := selection (n:=n) (x:=T*u) (Nat.mul_pos tp up) (fun i _ e => absent i (e ▸ dvd_mul_right ..)) rule
    rw [ej,eu] at sel
    exact (Nat.mul_lt_mul_of_pos_right qt up).not_ge sel

  let mark (p x:ℕ) : Bool := decide (p∣x)

  let bit (x y:ℕ) : Bool := decide (1< x.gcd y)

  have bit_value (x y:ℕ) : (bit x y).toNat=edge x y := by
    by_cases h:1< x.gcd y <;> simp [bit,edge,h]

  have both_marked {p x y:ℕ} (hp:p.Prime) (hx:0< x) :
      mark p x → mark p y → bit x y := by
    simp only [mark,bit,decide_eq_true_eq]
    intro xd yd
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd xd yd))

  have power_edge (p e y:ℕ) (hp:p.Prime) (ep:0< e) (yp:0< y) :
      edge y (p^e)=(mark p y).toNat := by
    by_cases h:p∣y
    · have d := Nat.dvd_gcd h (dvd_pow_self p (by omega : e≠0))
      have hg := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ yp) d)
      simp [edge,mark,h,hg]
    · have c := ((hp.coprime_iff_not_dvd.mpr h).pow_left e).symm
      simp [cop_edge c,mark,h]

  let rank (a b c i j k:Bool) : ℕ :=
    if !a && b && !c && k then 4
    else if a && !b && !c && (i||j) then 3
    else if !(a||b||c||i||j||k) then 2
    else if !a && c && k then 1 else 0

  have transitions : ∀a b c d i j k u v w:Bool,
      (a → b → i) → (a → c → j) → (b → c → k) →
      (a → d → u) → (b → d → v) → (c → d → w) →
      i.toNat+j.toNat+k.toNat+u.toNat+v.toNat+w.toNat=1 →
      i.toNat+j.toNat+k.toNat+a.toNat+b.toNat+c.toNat≠1 →
      k.toNat+v.toNat+w.toNat+b.toNat+c.toNat+d.toNat≠1 →
      rank b c d k v w≤ rank a b c i j k ∧ (a → rank b c d k v w< rank a b c i j k) := by
    have check : ∀a b c d i j k u v w:Bool,
        (!((!a || !b || i) && (!a || !c || j) && (!b || !c || k) && (!a || !d || u) && (!b || !d || v) && (!c || !d || w) && (i.toNat+j.toNat+k.toNat+u.toNat+v.toNat+w.toNat == 1) && !(i.toNat+j.toNat+k.toNat+a.toNat+b.toNat+c.toNat == 1) && !(k.toNat+v.toNat+w.toNat+b.toNat+c.toNat+d.toNat == 1)) ||
         (decide (rank b c d k v w≤ rank a b c i j k) && (!a || decide (rank b c d k v w< rank a b c i j k)))) = true := by decide
    intro a b c d i j k u v w h₁ h₂ h₃ h₄ h₅ h₆ he hA hB
    have ok := check a b c d i j k u v w
    have impl (x y z:Bool) (h:x → y → z) : (!x || !y || z) = true := by
      cases x <;> cases y <;> cases z <;> simp_all
    have prem : ((!a || !b || i) && (!a || !c || j) && (!b || !c || k) && (!a || !d || u) && (!b || !d || v) && (!c || !d || w) && (i.toNat+j.toNat+k.toNat+u.toNat+v.toNat+w.toNat == 1) && !(i.toNat+j.toNat+k.toNat+a.toNat+b.toNat+c.toNat == 1) && !(k.toNat+v.toNat+w.toNat+b.toNat+c.toNat+d.toNat == 1)) = true := by
      rw [impl _ _ _ h₁,impl _ _ _ h₂,impl _ _ _ h₃,impl _ _ _ h₄,impl _ _ _ h₅,impl _ _ _ h₆]
      simp [he,hA,hB]
    simp only [prem,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_true_eq] at ok
    exact ⟨ok.1, fun ha => ok.2.resolve_left (by simp [ha])⟩

  have all_powers (p e:ℕ) (hp:p.Prime) (ep:0< e) : ∃n,val n=p^e := by
    classical
    by_contra! absent
    obtain ⟨N,hlarge⟩ := eventually_large (p^e)
    let b := fun n=> mark p (val n)
    let edgeB := fun n m=> bit (val n) (val m)
    let R := fun n=> rank (b n) (b (n+1)) (b (n+2)) (edgeB n (n+1)) (edgeB n (n+2)) (edgeB (n+1) (n+2))
    have blocked (n:ℕ) (nh:N≤ n) : (edgeB n (n+1)).toNat+(edgeB n (n+2)).toNat+
        (edgeB (n+1) (n+2)).toNat+(b n).toNat+(b (n+1)).toNat+(b (n+2)).toNat≠1 := by
      intro h
      have w:quad (val n) (val (n+1)) (val (n+2)) (p^e)=1 := by
        simpa only [quad,tri,power_edge _ _ _ hp ep (pos _),edgeB,b,bit_value] using h
      have sel := selection (pow_pos hp.pos e) (fun i _ => absent i) w
      have hi:=hlarge (n+3) (by omega)
      omega
    have step (n:ℕ) (nh:N≤ n) : R (n+1)≤ R n ∧ (b n → R (n+1)< R n) := by
      have t := transitions (b n) (b (n+1)) (b (n+2)) (b (n+3))
        (edgeB n (n+1)) (edgeB n (n+2)) (edgeB (n+1) (n+2)) (edgeB n (n+3)) (edgeB (n+1) (n+3)) (edgeB (n+2) (n+3))
        (both_marked hp (pos _)) (both_marked hp (pos _)) (both_marked hp (pos _))
        (both_marked hp (pos _)) (both_marked hp (pos _)) (both_marked hp (pos _))
      exact t (by simpa only [edgeB,bit_value,quad,tri] using window n) (blocked n nh) (blocked (n+1) (by omega))
    let P := fun r:ℕ => ∃n≥ N,R n=r
    have ex : ∃r,P r := ⟨R N,N,le_rfl,rfl⟩
    obtain ⟨j,hj,hmin⟩ := Nat.find_spec ex
    obtain ⟨n,hn,hd⟩ := recurrent_multiples p hp j
    have rel : R n≤ R j := by
      clear hd
      induction n,hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n nlo ih => exact (step n (by omega)).1.trans ih
    have lo := (step n (by omega)).2 (by simpa [b,mark] using hd)
    have least := Nat.find_min' ex (show P (R (n+1)) from ⟨n+1,by omega,rfl⟩)
    omega

  let same (m x:ℕ) : Prop := ∀p,p.Prime → (p∣m ↔ p∣x)

  have same_edges {m x:ℕ} (h:same m x) (y:ℕ) (yp:0< y) :
      edge y m=edge y x := by
    have no : ¬y.Coprime m ↔ ¬y.Coprime x := by
      rw [Nat.Prime.not_coprime_iff_dvd,Nat.Prime.not_coprime_iff_dvd]
      exact ⟨fun ⟨p,hp,py,pm⟩ => ⟨p,hp,py,(h p hp).mp pm⟩,fun ⟨p,hp,py,px⟩ => ⟨p,hp,py,(h p hp).mpr px⟩⟩
    by_cases cm:y.Coprime m
    · have cx:y.Coprime x := by by_contra z;exact no.mpr z cm
      rw [cop_edge cm,cop_edge cx]
    · have cx:=no.mp cm
      have lm : 1< y.gcd m := by have g:=Nat.gcd_pos_of_pos_left m yp;change y.gcd m≠1 at cm;omega
      have lx : 1< y.gcd x := by have g:=Nat.gcd_pos_of_pos_left x yp;change y.gcd x≠1 at cx;omega
      simp [edge,lm,lx]

  have class_order {i m:ℕ} (mp:0< m) (h:same m (val i)) (sm:m< val i) :
      ∃j< i,val j=m := by
    by_contra! no
    have sel : val i≤ m := by
      apply selected_le
      refine ⟨mp,fun hm => by obtain ⟨j,hj,je⟩ := (hist_mem ..).mp hm;exact no j hj je,?_⟩
      intro len
      rw [hist_len] at len
      obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le len
      have ei : i=k+3 := by omega
      clear eq
      subst i
      have q := window k
      have q' : quad (val k) (val (k+1)) (val (k+2)) m=1 := by
        unfold quad at q ⊢
        rw [same_edges h _ (pos _),same_edges h _ (pos _),same_edges h _ (pos _)]
        exact q
      have ex:(eligible (terms (k+3)) m) := (elig_three k m).mpr
        ⟨mp,fun hm => by obtain ⟨j,hj,je⟩ := (hist_mem ..).mp hm;exact no j hj je,q'⟩
      exact ex.2.2 (by rw [hist_len];omega)
    omega

  have class_recurs_iff (m:ℕ) (hm:1< m) :
      (∀B,∃i≥ B,same m (val i)) ↔ (∀x,0< x → same m x → ∃i,val i=x) := by
    classical
    constructor
    · intro rec x xp hx
      obtain ⟨B,hi⟩ := eventually_large x
      obtain ⟨i,ib,hs⟩ := rec B
      obtain ⟨j,_,e⟩ := class_order xp (fun p hp => (hx p hp).symm.trans (hs p hp)) (hi i ib)
      exact ⟨j,e⟩
    · intro all B
      let k:=(terms B).sum+1
      have kp : 0< k := Nat.succ_pos _
      have hs : same m (m^k) := by
        intro p hp
        exact ⟨fun d => d.trans (dvd_pow_self _ kp.ne'),fun d => hp.dvd_of_dvd_pow d⟩
      obtain ⟨i,hi⟩ := all _ (pow_pos (by omega) _) hs
      refine ⟨i,?_,hi ▸ hs⟩
      by_contra! small
      have hl:=List.le_sum_of_mem ((hist_mem B (val i)).mpr ⟨i,small,rfl⟩)
      have hp := Nat.lt_pow_self (n:=k) hm
      rw [hi] at hl
      dsimp only [k] at hp hl
      omega

  have source_order (n p q:ℕ) (pp:p.Prime) (pq:q.Prime) (lt:p< q) (div:q∣val n) :
      ∃i< n,p∣val i := by
    classical
    by_contra! absent
    have hit : ∃j,q∣val j := ⟨n,div⟩
    let j:=Nat.find hit
    have jn : j≤ n := Nat.find_min' hit div
    have jq : q∣val j := Nat.find_spec hit
    obtain ⟨u,eq⟩ := jq
    have up : 0< u := by
      have hz:=pos j
      rw [eq] at hz
      by_contra! hu
      have hzero : u=0 := by omega
      rw [hzero,Nat.mul_zero] at hz
      omega
    have early (i:ℕ) (ij:i< j) : ¬q∣val i := Nat.find_min hit ij
    have m : val j≤ p*u := by
      apply selected_le
      refine ⟨Nat.mul_pos pp.pos up,?_,?_⟩
      · intro hx
        obtain ⟨i,ij,ie⟩ := (hist_mem ..).mp hx
        exact absent i (by omega) (ie ▸ dvd_mul_right ..)
      · intro len
        rw [hist_len] at len
        let k:=j-3
        have ej:k+3=j := by dsimp only [k];omega
        have edges (i:ℕ) (ij:i< j) : edge (val i) (p*u)=edge (val i) (val j) := by
          rw [eq,sym_edge (val i) (p*u),sym_edge (val i) (q*u),rm_edge (pp.coprime_iff_not_dvd.mpr (absent i (by omega))) (pos i),
            rm_edge (pq.coprime_iff_not_dvd.mpr (early i ij)) (pos i)]
        have ww:=window k
        rw [ej] at ww
        have rule:quad (val k) (val (k+1)) (val (k+2)) (p*u)=1 := by
          unfold quad at ww ⊢
          rw [edges k (by omega),edges (k+1) (by omega),edges (k+2) (by omega)]
          exact ww
        rw [←ej,show terms (k+3)=val (k+2)::val (k+1)::val k::terms k from rfl]
        simpa [quad_window] using rule
    rw [eq] at m
    exact (Nat.mul_lt_mul_of_pos_right lt up).not_ge m

  have full_iff :
      (type_of% @OMA.S_oeis_a354732.main) ↔
        (∀m:ℕ,1< m → (¬∃p e:ℕ,p.Prime ∧ 0< e ∧ m=p^e) → ∀B:ℕ,∃i≥ B,same m (val i)) ∧
        (∀k:ℕ,∃i j:ℕ,i< j ∧ val i=Nat.nth Nat.Prime k ∧ val j=Nat.nth Nat.Prime (k+1)) := by
    classical
    have exists_prime_term (p:ℕ) (hp:p.Prime) : ∃i,val i=p := by
      simpa only [pow_one] using all_powers p 1 hp (by omega)
    let f := fun k => Nat.find (exists_prime_term _ (Nat.prime_nth_prime k))
    have fval (k:ℕ) : val (f k)=Nat.nth Nat.Prime k := Nat.find_spec (exists_prime_term _ (Nat.prime_nth_prime k))
    have nthinc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    constructor
    · rintro ⟨bij,order⟩
      constructor
      · intro m hm _
        apply (class_recurs_iff m hm).mpr
        intro x hx _
        obtain ⟨j,hj,eq⟩ := bij.surjOn (show x∈{t:ℕ | 1≤ t} from hx)
        change 1≤ j at hj
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
        exact ⟨i,eq⟩
      · intro k
        refine ⟨f k,f (k+1),?_,fval k,fval (k+1)⟩
        have less : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k+1) := nthinc (Nat.lt_succ_self k)
        by_contra! h
        rcases h.eq_or_lt with e|lt
        · have eq:=congrArg val e
          rw [fval,fval] at eq
          exact (ne_of_gt less) eq
        · have iP : (val (f k)).Prime := fval k ▸ Nat.prime_nth_prime k
          have jP : (val (f (k+1))).Prime := fval (k+1) ▸ Nat.prime_nth_prime (k+1)
          have hrev:=order (f (k+1)+1) (f k+1) (by omega) (by omega) jP iP
          change val (f (k+1))< val (f k) at hrev
          rw [fval,fval] at hrev
          exact (lt_asymm less hrev)
    · rintro ⟨supply,adj⟩
      have onto (x:ℕ) (xp:0< x) : ∃i,val i=x := by
        by_cases e:x=1
        · exact ⟨0,initial.1.trans e.symm⟩
        have xg:1< x := by omega
        by_cases power:∃p t:ℕ,p.Prime ∧ 0< t ∧ x=p^t
        · obtain ⟨p,t,hp,ht,rfl⟩ := power
          exact all_powers p t hp ht
        · exact ((class_recurs_iff x xg).mp (supply x xg power)) x xp (fun _ _ => Iff.rfl)
      have inc : StrictMono f := by
        apply strictMono_nat_of_lt_succ
        intro k
        obtain ⟨i,j,lt,ei,ej⟩ := adj k
        have i' := distinct (ei.trans (fval k).symm)
        have j' := distinct (ej.trans (fval (k+1)).symm)
        omega
      constructor
      · refine ⟨?_,?_,?_⟩
        · intro n hn
          change 1≤ n at hn
          obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
          exact pos i
        · intro m hm n hn eq
          change 1≤ m at hm;change 1≤ n at hn
          obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
          obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
          exact congrArg Nat.succ (distinct eq)
        · intro x hx
          obtain ⟨i,eq⟩ := onto x hx
          exact ⟨i+1,by change 1≤ i+1;omega,eq⟩
      · intro m n hm mn mp np
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
        change (val i).Prime at mp
        change (val j).Prime at np
        change val i< val j
        let k:=Nat.count Nat.Prime (val i)
        let l:=Nat.count Nat.Prime (val j)
        have ek : Nat.nth Nat.Prime k=val i := Nat.nth_count mp
        have el : Nat.nth Nat.Prime l=val j := Nat.nth_count np
        have eqi := distinct ((fval k).trans ek)
        have eqj := distinct ((fval l).trans el)
        have kl:k< l := inc.lt_iff_lt.mp (by omega)
        simpa only [ek,el] using nthinc kl

  exact ⟨pos,distinct,unbounded_factors,recurrent_multiples,all_powers,source_order,fun _ _ => class_order,class_recurs_iff,full_iff⟩

theorem positive_terms : ∀n:ℕ,0<(a (n+1)) :=
  arithmetic_of_windows.1

theorem distinct_terms : Function.Injective (fun n:ℕ => (a (n+1))) :=
  arithmetic_of_windows.2.1

theorem unbounded_prime_support : ∀B:ℕ,∃q> B,q.Prime ∧ ∃n:ℕ,q∣(a (n+1)) :=
  arithmetic_of_windows.2.2.1

theorem recurrent_prime_multiples : ∀p:ℕ,p.Prime → ∀B:ℕ,∃n≥ B,p∣(a (n+1)) :=
  arithmetic_of_windows.2.2.2.1

theorem every_prime_power_occurs : ∀p e:ℕ,p.Prime → 0< e → ∃n:ℕ,(a (n+1))=p^e :=
  arithmetic_of_windows.2.2.2.2.1

theorem prime_divisors_first_enter_in_order : ∀n p q:ℕ,p.Prime → q.Prime → p< q → q∣(a (n+1)) → ∃i< n,p∣(a (i+1)) :=
  arithmetic_of_windows.2.2.2.2.2.1

theorem prime_support_classes_are_ordered : ∀i m:ℕ,0< m → (∀r:ℕ,r.Prime → (r∣m ↔ r∣(a (i+1)))) → m<(a (i+1)) → ∃j< i,(a (j+1))=m :=
  arithmetic_of_windows.2.2.2.2.2.2.1

theorem prime_support_class_recurrence : ∀m:ℕ,1< m → ((∀B:ℕ,∃i≥ B,(∀r:ℕ,r.Prime → (r∣m ↔ r∣(a (i+1))))) ↔ (∀x:ℕ,0< x → (∀r:ℕ,r.Prime → (r∣m ↔ r∣x)) → ∃i:ℕ,(a (i+1))=x)) :=
  arithmetic_of_windows.2.2.2.2.2.2.2.1

theorem exact_reduction : (type_of% @OMA.S_oeis_a354732.main) ↔ (∀m:ℕ,1< m → (¬∃p e:ℕ,p.Prime ∧ 0< e ∧ m=p^e) → ∀B:ℕ,∃i≥ B,(∀r:ℕ,r.Prime → (r∣m ↔ r∣(a (i+1))))) ∧ (∀k:ℕ,∃i j:ℕ,i< j ∧ (a (i+1))=Nat.nth Nat.Prime k ∧ (a (j+1))=Nat.nth Nat.Prime (k+1)) :=
  arithmetic_of_windows.2.2.2.2.2.2.2.2

end ParallelOnePair

namespace OMA.R_oeis_a354732_R1
open OMA.S_oeis_a354732 Nat Finset

/-- Each prime support containing at least two distinct primes recurs arbitrarily late. -/
def H1 : Prop := ∀m:ℕ,1< m → (¬∃p e:ℕ,p.Prime ∧ 0< e ∧ m=p^e) → ∀B:ℕ,∃i≥ B,(∀r:ℕ,r.Prime → (r∣m ↔ r∣(a (i+1))))

/-- Consecutive primes occur as terms in their numerical order. -/
def H2 : Prop := ∀k:ℕ,∃i j:ℕ,i< j ∧ (a (i+1))=Nat.nth Nat.Prime k ∧ (a (j+1))=Nat.nth Nat.Prime (k+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354732.main := fun h₁ h₂ => ParallelOnePair.exact_reduction.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a354732_R1
