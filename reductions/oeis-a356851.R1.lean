import OMAStatements.S_oeis_a356851

/-!
# Prime values and recurrent prime factors in Shannon's greedy sequence

At each step the least unused positive k must have a common prime factor
with every one of the preceding Omega(k) entries, counting prime factors
with multiplicity. A semiprime formed from a common prime of the last two
entries and a fresh large prime supplies a legal option at every stage.

Every prime p occurs as an actual value. Both 2p and 3p occur too.
More strongly, arbitrarily late squarefree entries are divisible by p.
Every prime already divides a term among the first (p-1)^2+1 positions.
At the first occurrence of a new prime divisor p after the initial entries,
the value is squarefree and equals p*d for 1<d<p: d and every r*d for
primes r<p already occur. Replacing the fresh factor p preserves all
earlier common-factor tests; taking the squarefree kernel can only shorten
the required lookback.

For recurrence, suppose the squarefree multiples of r occurring in the
sequence were bounded by M. At the first introduction q*d of a late prime
q>M+r, the squarefreeness and the earlier value r*d force r not to divide d
and d≤M. The immediately preceding Omega(d)+1 terms all share a factor
with d, as does q*d itself. For any fixed prime s>M*r+r+M the next step
therefore admits d*r*s, a squarefree multiple of r above M. This bounds
the next value by M*r*s even arbitrarily late, contradicting injectivity.
The recurrence forces the actual prime r to appear by greedy minimality.
The steps immediately following the prime value force 2r and 3r.

The remaining sufficient window assertions are separated by multiplicity:
semiprimes with both factors at least five, and integers with at least three
prime factors. Full surjectivity is still open. Scott R. Shannon published
the sequence and conjecture in https://oeis.org/A356851 . Sudharsan Rajendiran
formalized the registered greedy recursion in #57592.
-/

namespace ParallelOmega
open OMA.S_oeis_a356851 Nat Finset

set_option maxHeartbeats 2500000 in
theorem coverage_facts :
    (∀j : ℕ,(terms j).Nodup ∧ 1∈terms j ∧ (∀u∈terms j,0< u) ∧
        ∃x y L,terms j=x::y::L ∧ 1< x.gcd y) ∧
    (Set.MapsTo a {n : ℕ | 1≤ n} {n : ℕ | 1≤ n} ∧ Set.InjOn a {n : ℕ | 1≤ n}) ∧
    (∀j x : ℕ,x∈terms j → ∀p : ℕ,p.Prime → p∣x → ∀r : ℕ,r.Prime → r< p → ∃y∈terms j,r∣y) ∧
    (∀p : ℕ,p.Prime → ∃i : ℕ,1≤ i ∧ i≤(p-1)^2+1 ∧ p∣a i) ∧
    (∀p j : ℕ,p.Prime → (∀x∈terms j,¬p∣x) → p∣OMA.S_oeis_a356851.next (terms j) →
        Squarefree (OMA.S_oeis_a356851.next (terms j)) ∧ ∃d : ℕ,1< d ∧ d< p ∧ OMA.S_oeis_a356851.next (terms j)=p*d ∧ d∈terms j ∧
          ∀r : ℕ,r.Prime → r< p → r*d∈terms j) ∧
    (∀p : ℕ,p.Prime → ∀B : ℕ,∃i≥ B,1≤ i ∧ Squarefree (a i) ∧ p∣a i) ∧
    (∀p : ℕ,p.Prime → ∃i : ℕ,1≤ i ∧ a i=p) ∧
    (∀p : ℕ,p.Prime → (∃i : ℕ,1≤ i ∧ a i=2*p) ∧ (∃j : ℕ,1≤ j ∧ a j=3*p)) ∧
    ((∀p q : ℕ,p.Prime → q.Prime → 5≤ p → 5≤ q → ∀B : ℕ,∃j≥ B,
        ∀x∈(terms j).take 2,p∣x ∨ q∣x) → (∀m : ℕ,3≤ m.primeFactorsList.length → ∀B : ℕ,∃j≥ B,
        ∀x∈(terms j).take m.primeFactorsList.length,∃p∈m.primeFactors,p∣x) → (type_of% @OMA.S_oeis_a356851.main)) := by
  let Eligible (L : List ℕ) (k : ℕ) : Prop :=
    0< k ∧ k∉L ∧ ∀x∈L.take k.primeFactorsList.length,1< Nat.gcd k x

  have omega_mul {u v : ℕ} (hu : u≠0) (hv : v≠0) :
      (u*v).primeFactorsList.length = u.primeFactorsList.length+v.primeFactorsList.length := by
    simpa using (Nat.perm_primeFactorsList_mul hu hv).length_eq

  have common_prime {u v : ℕ} (h : 1< Nat.gcd u v) :
      ∃ p : ℕ,p.Prime ∧ p∣u ∧ p∣v := by
    let p := (u.gcd v).minFac
    have dvd := Nat.minFac_dvd (u.gcd v)
    exact ⟨p,Nat.minFac_prime (by omega),dvd.trans (Nat.gcd_dvd_left ..),dvd.trans (Nat.gcd_dvd_right ..)⟩

  have shares {u v p : ℕ} (hp : p.Prime) (hu : p∣u) (hv : p∣v) (up : 0< u) :
      1< Nat.gcd u v := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left v up) (Nat.dvd_gcd hu hv))

  have fresh_semiprime {x y : ℕ} (L : List ℕ) (h : 1< x.gcd y) (B : ℕ) :
      ∃p q : ℕ,p.Prime ∧ q.Prime ∧ B<q ∧ Eligible (x::y::L) (p*q) := by
    obtain ⟨p,pp,px,py⟩ := common_prime h
    obtain ⟨q,qgt,qp⟩ := Nat.exists_infinite_primes (B+(x::y::L).sum+1)
    have large : (x::y::L).sum<p*q := by
      have := Nat.le_mul_of_pos_left q pp.pos
      omega
    have pair : (p*q).primeFactorsList.length=2 := by
      rw [omega_mul pp.ne_zero qp.ne_zero,Nat.primeFactorsList_prime pp,Nat.primeFactorsList_prime qp]
      rfl
    have pos := Nat.mul_pos pp.pos qp.pos
    refine ⟨p,q,pp,qp,by omega,pos,fun mem => (not_le.mpr large) (List.le_sum_of_mem mem),?_⟩
    rw [pair]
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · exact shares pp (dvd_mul_right _ _) px pos
    · exact shares pp (dvd_mul_right _ _) py pos

  have least {L : List ℕ} (ex : ∃k,Eligible L k) :
      Eligible L (OMA.S_oeis_a356851.next L) ∧ ∀k,Eligible L k → OMA.S_oeis_a356851.next L≤k :=
    ⟨Nat.sInf_mem ex,fun _ hk => Nat.sInf_le hk⟩

  have history (j : ℕ) : (terms j).Nodup ∧ 1∈terms j ∧ (∀u∈terms j,0< u) ∧
      ∃x y L,terms j=x::y::L ∧ 1< x.gcd y := by
    induction j with
    | zero => exact ⟨by decide,by decide,by decide,4,2,[1],rfl,by decide⟩
    | succ j ih =>
      obtain ⟨nodup,one,positive,x,y,L,eqn,adj⟩ := ih
      obtain ⟨p,q,_,_,_,ok⟩ := fresh_semiprime L adj 0
      have legal := (least (L:=terms j) ⟨_,eqn ▸ ok⟩).1
      let u := OMA.S_oeis_a356851.next (terms j)
      have big : 1<u := by
        have up : 0<u := legal.1
        by_contra! no
        have z : u=1 := by omega
        exact legal.2.1 (show u∈terms j by rwa [z])
      have len : 0<u.primeFactorsList.length := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil u).mpr big)
      have xmem : x∈(terms j).take u.primeFactorsList.length := by
        rw [eqn]
        cases c : u.primeFactorsList.length with
        | zero => omega
        | succ t => simp
      have common := legal.2.2 x xmem
      change (u::terms j).Nodup ∧ 1∈u::terms j ∧ (∀t∈u::terms j,0<t) ∧ _
      refine ⟨List.nodup_cons.mpr ⟨legal.2.1,nodup⟩,List.mem_cons_of_mem _ one,?_,u,x,y::L,?_,common⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact legal.1
        · exact positive t ht
      · change u::terms j=u::x::y::L
        rw [eqn]

  have actual_least (j : ℕ) : Eligible (terms j) (OMA.S_oeis_a356851.next (terms j)) ∧
      ∀ k,Eligible (terms j) k → OMA.S_oeis_a356851.next (terms j)≤k := by
    obtain ⟨x,y,L,eqn,h⟩ := (history j).2.2.2
    obtain ⟨p,q,_,_,_,can⟩ := fresh_semiprime L h 0
    exact least ⟨_,eqn ▸ can⟩

  let v (n : ℕ) : ℕ := Nat.casesOn n 1 (fun i => Nat.casesOn i 2 (fun j => Nat.casesOn j 4 (fun k => OMA.S_oeis_a356851.next (terms k))))

  have reverse_history (n : ℕ) : (terms n).reverse = (List.range (n+3)).map v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (OMA.S_oeis_a356851.next (terms n)::terms n).reverse=_
      rw [List.reverse_cons,ih,show n+1+3=(n+3)+1 by omega,(List.range_succ : List.range (n+3+1)=_),List.map_append]
      rfl

  have original (n : ℕ) : a (n+1)=v n := by
    unfold a
    rw [if_neg (by omega),reverse_history,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp;omega)]
    simp

  have membership (k m : ℕ) : m∈terms k ↔ ∃i<k+3,v i=m := by
    rw [←List.mem_reverse,reverse_history,List.mem_map]
    simp only [List.mem_range]

  have length_history (k : ℕ) : (terms k).length=k+3 := by
    simpa using congrArg List.length (reverse_history k)

  have positive (i : ℕ) : 0<v i :=
    (history i).2.2.1 _ ((membership i _).mpr ⟨i,by omega,rfl⟩)

  have distinct : Function.Injective v := by
    intro i j eqn
    let B := max i j
    have nd : (terms B).reverse.Nodup := List.nodup_reverse.mpr (history B).1
    rw [reverse_history] at nd
    have ii : i∈List.range (B+3) := List.mem_range.mpr (by have := le_max_left i j;dsimp [B];omega)
    have jj : j∈List.range (B+3) := List.mem_range.mpr (by have := le_max_right i j;dsimp [B];omega)
    exact (List.nodup_map_iff_inj_on List.nodup_range).mp nd i ii j jj eqn

  have adjacent (i : ℕ) : 1< Nat.gcd (v (i+2)) (v (i+1)) := by
    obtain ⟨x,y,L,h,adj⟩ := (history i).2.2.2
    cases i with
    | zero => decide
    | succ j =>
      have shape (k : ℕ) : ∃ l,terms k=v (k+2)::v (k+1)::l := by
        induction k with
        | zero => exact ⟨[1],rfl⟩
        | succ k ih =>
          obtain ⟨l,hl⟩ := ih
          exact ⟨v (k+1)::l,by change v (k+3)::terms k=v (k+3)::v (k+2)::v (k+1)::l; rw [hl]⟩
      obtain ⟨r,hr⟩ := shape (j+1)
      rw [hr] at h
      simp only [List.cons.injEq] at h
      rwa [h.1,h.2.1]

  have positive_injection : Set.MapsTo a {n : ℕ | 1≤n} {n : ℕ | 1≤n} ∧
      Set.InjOn a {n : ℕ | 1≤n} := by
    constructor
    · rintro (_|i) hi
      · simp at hi
      · change 1≤a (i+1)
        rw [original]
        have := positive i
        omega
    · rintro (_|i) hi (_|j) hj h <;> simp_all [distinct.eq_iff]

  have omega_mono {a b : ℕ} (hb : 0<b) (ab : a∣b) :
      a.primeFactorsList.length≤b.primeFactorsList.length := by
    obtain ⟨c,hc⟩ := ab
    rw [hc] at hb ⊢
    rw [omega_mul (pos_of_mul_pos_left hb (Nat.zero_le _)).ne' (pos_of_mul_pos_right hb (Nat.zero_le _)).ne']
    omega

  have take_incl {i j : ℕ} (le : i≤j) (l : List ℕ) : l.take i ⊆ l.take j := by
    have h := (List.take_sublist i (l.take j)).subset
    simpa [List.take_take,Nat.min_eq_left le,Nat.min_eq_right le] using h

  have new_squarefree {L : List ℕ} {t p : ℕ} (law : Eligible L t)
      (least : ∀k,Eligible L k → t≤k) (pp : p.Prime) (pt : p∣t) (old : ∀x∈L,¬p∣x) : Squarefree t := by
    let R := ∏q∈t.primeFactors,q
    have rd : R∣t := t.prod_primeFactors_dvd
    have rp : 0<R := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    have same : R.primeFactors=t.primeFactors := Nat.primeFactors_prod_primeFactors t
    have carries (q : ℕ) (pq : q.Prime) (qt : q∣t) : q∣R := by
      have : q∈R.primeFactors := same ▸ pq.mem_primeFactors qt law.1.ne'
      exact Nat.dvd_of_mem_primeFactors this
    have wr : Eligible L R := by
      refine ⟨rp,fun h => old R h (carries p pp pt),?_⟩
      intro x hx
      obtain ⟨q,hq,qt,qx⟩ := common_prime (law.2.2 x (take_incl (omega_mono law.1 rd) L hx))
      exact shares hq (carries q hq qt) qx rp
    have eq := le_antisymm (least _ wr) (Nat.le_of_dvd law.1 rd)
    rw [eq]
    apply (squarefree_primorial t).squarefree_of_dvd
    rw [primorial_eq_prod_primesLE]
    apply Finset.prod_dvd_prod_of_subset
    exact fun q hq => Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd law.1 (Nat.dvd_of_mem_primeFactors hq),Nat.prime_of_mem_primeFactors hq⟩

  have earlier_cofactors {L : List ℕ} {t p d : ℕ} (law : Eligible L t)
      (least : ∀k,Eligible L k → t≤k) (pp : p.Prime) (td : t=p*d) (old : ∀x∈L,¬p∣x) :
      d∈L ∧ ∀q : ℕ,q.Prime → q<p → q*d∈L := by
    have tp := law.1
    rw [td] at tp
    have dp := pos_of_mul_pos_right tp (Nat.zero_le _)
    have od : t.primeFactorsList.length=1+d.primeFactorsList.length := by
      rw [td,omega_mul pp.ne_zero dp.ne',Nat.primeFactorsList_prime pp]
      rfl
    have stripped (x : ℕ) (hx : x∈L.take t.primeFactorsList.length) : 1< Nat.gcd d x := by
      obtain ⟨q,hq,qt,qx⟩ := common_prime (law.2.2 x hx)
      rw [td] at qt
      have nd : ¬q∣p := fun h => old x ((List.take_sublist _ _).subset hx)
        ((pp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one ▸ qx)
      exact shares hq ((hq.dvd_mul.mp qt).resolve_left nd) qx dp
    constructor
    · by_contra miss
      have sz : d.primeFactorsList.length≤t.primeFactorsList.length := by omega
      have low := least d ⟨dp,miss,fun x hx => stripped x (take_incl sz L hx)⟩
      rw [td] at low
      nlinarith [pp.one_lt,Nat.mul_lt_mul_of_pos_right pp.one_lt dp]
    · intro q hq qp
      by_contra miss
      have len : (q*d).primeFactorsList.length=t.primeFactorsList.length := by
        rw [od,omega_mul hq.ne_zero dp.ne',Nat.primeFactorsList_prime hq]
        rfl
      have pos := Nat.mul_pos hq.pos dp
      have low := least (q*d) (by
        refine ⟨pos,miss,?_⟩
        intro x hx
        rw [len] at hx
        obtain ⟨r,pr,rd,rx⟩ := common_prime (stripped x hx)
        exact shares pr (dvd_mul_of_dvd_right rd q) rx pos)
      rw [td] at low
      exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right qp dp)) low

  have prior_subset {i j : ℕ} (ij : i≤j) : terms i ⊆ terms j := by
    intro x hx
    obtain ⟨k,hk,vk⟩ := (membership i x).mp hx
    exact (membership j x).mpr ⟨k,by omega,vk⟩

  have prime_order (j : ℕ) : ∀x∈terms j,∀p : ℕ,p.Prime → p∣x →
      ∀r : ℕ,r.Prime → r<p → ∃y∈terms j,r∣y := by
    induction j with
    | zero =>
      intro x hx p pp px r rp less
      have xm : x∈([4,2,1]:List ℕ) := hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at xm
      rcases xm with rfl | rfl | rfl
      · rw [show 4=2*2 by decide] at px
        have pd : p∣2 := (pp.dvd_mul.mp px).elim id id
        have := Nat.le_of_dvd (by decide :0<2) pd
        have := rp.two_le
        omega
      · have pb := Nat.le_of_dvd (by decide :0<2) px
        have := rp.two_le
        omega
      · exact False.elim (pp.not_dvd_one px)
    | succ j ih =>
      intro x hx p pp px r rp less
      change x∈OMA.S_oeis_a356851.next (terms j)::terms j at hx
      rcases List.mem_cons.mp hx with ht | oldx
      · by_cases seen : ∃y∈terms j,p∣y
        · obtain ⟨y,hy,py⟩ := seen
          obtain ⟨z,hz,rz⟩ := ih y hy p pp py r rp less
          exact ⟨z,List.mem_cons_of_mem _ hz,rz⟩
        · push Not at seen
          obtain ⟨d,xd⟩ := px
          have found := earlier_cofactors (actual_least j).1 (actual_least j).2 pp (ht ▸ xd) seen
          exact ⟨r*d,List.mem_cons_of_mem _ (found.2 r rp less),dvd_mul_right _ _⟩
      · obtain ⟨z,hz,rz⟩ := ih x oldx p pp px r rp less
        exact ⟨z,List.mem_cons_of_mem _ hz,rz⟩

  have next_semiprime_bound {L : List ℕ} {x y q r : ℕ} (rq : r.Prime) (qq : q.Prime)
      (rx : r∣x) (ry : r∣y) (missing : ∀z∈x::y::L,¬q∣z) :
      OMA.S_oeis_a356851.next (x::y::L)≤r*q := by
    apply Nat.sInf_le
    change Eligible (x::y::L) (r*q)
    have eq : (r*q).primeFactorsList.length=2 := by
      rw [omega_mul rq.ne_zero qq.ne_zero,Nat.primeFactorsList_prime rq,Nat.primeFactorsList_prime qq]
      rfl
    refine ⟨Nat.mul_pos rq.pos qq.pos,fun h => missing (r*q) h (dvd_mul_left _ _),?_⟩
    rw [eq]
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · exact shares rq (dvd_mul_right _ _) rx (Nat.mul_pos rq.pos qq.pos)
    · exact shares rq (dvd_mul_right _ _) ry (Nat.mul_pos rq.pos qq.pos)

  have bounds_when_missing {j p : ℕ} (pp : p.Prime) (miss : ∀z∈terms j,¬p∣z) :
      ∀ x∈terms j, x≤(p-1)*p := by
    have two : 2∈terms j := prior_subset (Nat.zero_le j) (show 2∈terms 0 by decide)
    have pbig : 3≤p := by
      have := pp.two_le
      have no := miss 2 two
      by_contra! tiny
      have eq : p=2 := by omega
      simp [eq] at no
    induction j with
    | zero =>
      intro x hx
      have : x∈([4,2,1]:List ℕ) := hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at this
      have edge := Nat.mul_le_mul (by omega : 2≤p-1) pbig
      rcases this with rfl | rfl | rfl <;> omega
    | succ j ih =>
      have early : ∀z∈terms j,¬p∣z := fun z hz => miss z (List.mem_cons_of_mem _ hz)
      intro t ht
      change t∈OMA.S_oeis_a356851.next (terms j)::terms j at ht
      rcases List.mem_cons.mp ht with rfl | base
      · obtain ⟨x,y,L,hl,adj⟩ := (history j).2.2.2
        obtain ⟨r,rr,rx,ry⟩ := common_prime adj
        have xm : x∈terms j := by simp [hl]
        have sm : r<p := by
          by_contra! h
          rcases h.eq_or_lt with eq | lt
          · exact early x xm (eq ▸ rx)
          · obtain ⟨z,hz,pz⟩ := prime_order j x xm r rr rx p pp lt
            exact early z hz pz
        have small := Nat.mul_le_mul_right p (by omega :r≤p-1)
        rw [hl]
        exact (next_semiprime_bound rr pp rx ry (hl ▸ early)).trans small
      · exact ih early (prior_subset (Nat.zero_le j) (show 2∈terms 0 by decide)) t base

  have prime_divisor_hits {p : ℕ} (pp : p.Prime) :
      ∃i≤p*(p-1),p∣v i := by
    let B := p*(p-1)
    have big : 2≤B := by
      have := pp.two_le
      have h := Nat.mul_le_mul this (by omega :1≤p-1)
      simpa [B] using h
    let j := B-2
    by_contra! miss
    have absent : ∀x∈terms j,¬p∣x := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := (membership j x).mp hx
      apply miss i
      change i≤B
      dsimp [j] at hi
      omega
    have bound := bounds_when_missing pp absent
    have cover : (terms j).toFinset ⊆ Icc 1 B := by
      intro x hx
      have xt := List.mem_toFinset.mp hx
      exact mem_Icc.mpr ⟨(history j).2.2.1 x xt,by simpa [B,mul_comm] using bound x xt⟩
    have ct := card_le_card cover
    rw [List.toFinset_card_of_nodup (history j).1,length_history] at ct
    simp at ct
    dsimp [j] at ct
    omega

  have missing_length {j p : ℕ} (pp : p.Prime) (missing : ∀x∈terms j,¬p∣x) :
      j+3≤(p-1)^2 := by
    let N := (p-1)*p
    have size := bounds_when_missing pp missing
    have cover : (terms j).toFinset ⊆ (Ioc 0 N).filter (fun x => ¬p∣x) := by
      intro x hx
      have xt := List.mem_toFinset.mp hx
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(history j).2.2.1 x xt,size x xt⟩,missing x xt⟩
    have ct := card_le_card cover
    rw [List.toFinset_card_of_nodup (history j).1,length_history] at ct
    have total := Finset.card_filter_add_card_filter_not (s:=Ioc 0 N) (fun x => p∣x)
    rw [Nat.Ioc_filter_dvd_card_eq_div,Nat.card_Ioc,Nat.sub_zero] at total
    have div : N/p=p-1 := Nat.mul_div_cancel _ pp.pos
    rw [div] at total
    have e : p-1+1=p := by have := pp.pos;omega
    have num : N=(p-1)^2+(p-1) := by change (p-1)*p=_;nth_rw 2 [←e];ring
    omega

  have prime_by_square {p : ℕ} (pp : p.Prime) : ∃i≤(p-1)^2,p∣v i := by
    by_cases two : p=2
    · exact ⟨1,by simp [two],by simp [two,v]⟩
    let B := (p-1)^2
    have large : 2≤ B := by
      have p3 : 3≤ p := by have := pp.two_le;omega
      have t : 2≤ p-1 := by omega
      have pow := Nat.pow_le_pow_left t 2
      dsimp [B];omega
    by_contra! none
    have abs : ∀x∈terms (B-2),¬p∣x := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := (membership (B-2) x).mp hx
      exact none i (by change i≤ B;omega)
    have bad := missing_length pp abs
    change B-2+3≤ B at bad
    omega

  have introduction {p j : ℕ} (pp : p.Prime) (fresh : ∀x∈terms j,¬p∣x)
      (hit : p∣OMA.S_oeis_a356851.next (terms j)) :
      Squarefree (v (j+3)) ∧ ∃d : ℕ,1< d ∧ d< p ∧ v (j+3)=p*d ∧ d∈terms j ∧
        ∀r : ℕ,r.Prime → r< p → r*d∈terms j := by
    have law := (actual_least j).1
    have least := (actual_least j).2
    refine ⟨new_squarefree law least pp hit fresh,?_⟩
    obtain ⟨d,td⟩ := hit
    obtain ⟨used,smaller⟩ := earlier_cofactors law least pp td fresh
    obtain ⟨x,y,L,hl,adj⟩ := (history j).2.2.2
    have xm : x∈terms j := by simp [hl]
    obtain ⟨s,sp,sx,sy⟩ := common_prime adj
    have upper : s< p := by
      by_contra! neg
      rcases neg.eq_or_lt with eq | lt
      · exact fresh x xm (eq ▸ sx)
      · obtain ⟨z,hz,dv⟩ := prime_order j x xm s sp sx p pp lt
        exact fresh z hz dv
    have cap : OMA.S_oeis_a356851.next (terms j)≤ s*p := hl ▸ next_semiprime_bound sp pp sx sy (hl ▸ fresh)
    have ds : d≤ s := Nat.le_of_mul_le_mul_left (by simpa [td,mul_comm] using cap) pp.pos
    have dp := (history j).2.2.1 _ used
    have lower : 1< d := by
      by_contra! low
      have d1 : d=1 := by omega
      have nt : OMA.S_oeis_a356851.next (terms j)=p := by simpa [d1] using td
      have eq := law.2.2
      rw [nt,Nat.primeFactorsList_prime pp,hl] at eq
      have g := eq x (by simp)
      obtain ⟨q,qp,qt,qx⟩ := common_prime g
      exact fresh x xm ((pp.eq_one_or_self_of_dvd q qt).resolve_left qp.ne_one ▸ qx)
    exact ⟨d,lower,ds.trans_lt upper,td,used,smaller⟩

  have large_values (x : ℕ) : ∃ K,∀i≥K,x<v i := by
    classical
    have f : {i : ℕ|v i≤x}.Finite := (Set.finite_Iic x).preimage distinct.injOn
    let k := f.toFinset.sup id
    refine ⟨k+1,?_⟩
    intro i hi
    by_contra! small
    have mem := f.mem_toFinset.mpr (show v i≤x from small)
    have bd : i≤k := Finset.le_sup (f:=id) mem
    omega

  have late_new {q J : ℕ} (qp : q.Prime) (beyond : (terms J).sum<q) :
      ∃j≥J, (∀x∈terms j,¬q∣x) ∧ q∣OMA.S_oeis_a356851.next (terms j) := by
    classical
    obtain ⟨i,_,qi⟩ := prime_divisor_hits qp
    have ex : ∃j,∃x∈terms j,q∣x := ⟨i,v i,(membership i _).mpr ⟨i,by omega,rfl⟩,qi⟩
    let first := Nat.find ex
    have seen : ∃x∈terms first,q∣x := Nat.find_spec ex
    have high : J<first := by
      by_contra! le
      obtain ⟨x,hx,qx⟩ := seen
      have mem := prior_subset le hx
      have lo := Nat.le_of_dvd ((history J).2.2.1 _ mem) qx
      exact (not_lt_of_ge (lo.trans (List.le_sum_of_mem mem))) beyond
    let j := first-1
    have succ : first=j+1 := by dsimp [j];omega
    have absent : ∀x∈terms j,¬q∣x := by
      intro x hx qx
      have earlier : j<first := by omega
      exact Nat.find_min ex earlier ⟨x,hx,qx⟩
    rw [succ] at seen
    obtain ⟨x,hx,qx⟩ := seen
    change x∈OMA.S_oeis_a356851.next (terms j)::terms j at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨j,by omega,absent,qx⟩
    · exact False.elim (absent _ hx qx)

  have new_block {L : List ℕ} {t q d r s : ℕ} (nonempty : L≠[]) (law : Eligible L t)
      (td : t=q*d) (qp : q.Prime) (fresh : ∀x∈L,¬q∣x) (rp : r.Prime) (sp : s.Prime) :
      ∀ x∈(t::L).take (d*r*s).primeFactorsList.length,1<Nat.gcd (d*r*s) x := by
    have pos := law.1
    rw [td] at pos
    have dp := pos_of_mul_pos_right pos (Nat.zero_le _)
    have od : t.primeFactorsList.length=1+d.primeFactorsList.length := by
      rw [td,omega_mul qp.ne_zero dp.ne',Nat.primeFactorsList_prime qp]
      rfl
    have os : (d*r*s).primeFactorsList.length=t.primeFactorsList.length+1 := by
      rw [od,omega_mul (Nat.mul_ne_zero dp.ne' rp.ne_zero) sp.ne_zero,omega_mul dp.ne' rp.ne_zero,
        Nat.primeFactorsList_prime rp,Nat.primeFactorsList_prime sp]
      simp;omega
    have core (x : ℕ) (hx : x∈L.take t.primeFactorsList.length) : ∃p : ℕ,p.Prime ∧ p∣d ∧ p∣x := by
      obtain ⟨p,pp,pt,px⟩ := common_prime (law.2.2 x hx)
      rw [td] at pt
      have nq : ¬p∣q := fun h => fresh x ((List.take_sublist _ _).subset hx)
        ((qp.eq_one_or_self_of_dvd p h).resolve_left pp.ne_one ▸ px)
      exact ⟨p,pp,(pp.dvd_mul.mp pt).resolve_left nq,px⟩
    have hd : ∃p : ℕ,p.Prime ∧ p∣d := by
      cases L with
      | nil => contradiction
      | cons x xs =>
        have mem : x∈(x::xs).take t.primeFactorsList.length := by rw [od,Nat.add_comm];simp
        obtain ⟨p,pp,pd,_⟩ := core x mem
        exact ⟨p,pp,pd⟩
    have pos2 := Nat.mul_pos (Nat.mul_pos dp rp.pos) sp.pos
    intro x hx
    rw [os,List.take_succ_cons] at hx
    rcases List.mem_cons.mp hx with rfl | prev
    · obtain ⟨p,pp,pd⟩ := hd
      exact shares pp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pd r) s) (td ▸ dvd_mul_of_dvd_right pd q) pos2
    · obtain ⟨p,pp,pd,px⟩ := core x prev
      exact shares pp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pd r) s) px pos2

  have recurrent_squarefree (r : ℕ) (rp : r.Prime) : ∀ A : ℕ,∃i≥A,Squarefree (v i) ∧ r∣v i := by
    intro A
    by_contra! none
    let M := (terms A).sum
    have bounded (i : ℕ) (hs : Squarefree (v i)) (hi : r∣v i) : v i≤M := by
      have before : i<A := lt_of_not_ge (fun late => none i late hs hi)
      exact List.le_sum_of_mem ((membership A _).mpr ⟨i,by omega,rfl⟩)
    obtain ⟨s,hs,sp⟩ := Nat.exists_infinite_primes (M*r+r+M+1)
    obtain ⟨J,after⟩ := large_values (M*r*s)
    obtain ⟨q,hq,qp⟩ := Nat.exists_infinite_primes ((terms J).sum+M+r+1)
    obtain ⟨j,jJ,fresh,qt⟩ := late_new qp (by omega : (terms J).sum<q)
    obtain ⟨sqt,d,dbig,dq,td,_,prev⟩ := introduction qp fresh qt
    have law := (actual_least j).1
    have tdn : OMA.S_oeis_a356851.next (terms j)=q*d := td
    have dp := lt_trans Nat.zero_lt_one dbig
    have part : Squarefree d := (td ▸ sqt : Squarefree (q*d)).of_mul_right
    have no : ¬r∣d := by
      intro rd
      have rdv : r∣v (j+3) := td ▸ dvd_mul_of_dvd_right rd q
      have bd := bounded (j+3) sqt rdv
      rw [td] at bd
      have := Nat.le_mul_of_pos_right q dp
      omega
    have sqrd := (Nat.squarefree_mul (rp.coprime_iff_not_dvd.mpr no)).mpr ⟨rp.squarefree,part⟩
    obtain ⟨i,_,hi⟩ := (membership j _).mp (prev r rp (by omega))
    have bound := bounded i (hi ▸ sqrd) (hi ▸ dvd_mul_right _ _)
    rw [hi] at bound
    have dm : d≤M := (Nat.le_mul_of_pos_left d rp.pos).trans bound
    have high : M<d*r*s := by
      have := Nat.le_mul_of_pos_left s (Nat.mul_pos dp rp.pos)
      omega
    have nd : ¬s∣d*r := fun h => by
      have sz := Nat.le_of_dvd (Nat.mul_pos dp rp.pos) h
      rw [mul_comm d r] at sz
      omega
    have wide : Squarefree (d*r*s) := (Nat.squarefree_mul (sp.coprime_iff_not_dvd.mpr nd).symm).mpr
      ⟨by simpa [mul_comm] using sqrd,sp.squarefree⟩
    have absent : d*r*s∉terms (j+1) := by
      intro mem
      obtain ⟨k,_,hk⟩ := (membership (j+1) _).mp mem
      have rd : r∣d*r*s := dvd_mul_of_dvd_left (dvd_mul_left r d) s
      have bd := bounded k (hk ▸ wide) (hk ▸ rd)
      omega
    have nonempty : terms j≠[] := fun h => by have := (history j).2.1; simp [h] at this
    have eligible : Eligible (terms (j+1)) (d*r*s) :=
      ⟨Nat.mul_pos (Nat.mul_pos dp rp.pos) sp.pos,absent,new_block nonempty law tdn qp fresh rp sp⟩
    have low : v (j+1+3)≤d*r*s := (actual_least (j+1)).2 _ eligible
    have late := after (j+1+3) (by omega)
    have bd := Nat.mul_le_mul_right s (Nat.mul_le_mul_right r dm)
    omega

  have recurrent_multiples (r : ℕ) (rp : r.Prime) : ∀ A : ℕ,∃i≥A,r∣v i := by
    intro A
    obtain ⟨i,hi,_,hit⟩ := recurrent_squarefree r rp A
    exact ⟨i,hi,hit⟩

  have head_pair (k : ℕ) : ∃ l,terms k=v (k+2)::v (k+1)::l := by
    induction k with
    | zero => exact ⟨[1],rfl⟩
    | succ k ih =>
      obtain ⟨l,hl⟩ := ih
      exact ⟨v (k+1)::l,by change v (k+3)::terms k=v (k+3)::v (k+2)::v (k+1)::l; rw [hl]⟩

  have force_occurs {m : ℕ} (mp : 0< m)
      (many : ∀ B : ℕ,∃j≥ B,∀x∈(terms j).take m.primeFactorsList.length,1< Nat.gcd m x) :
      ∃i,v i=m := by
    classical
    by_contra! absent
    obtain ⟨B,large⟩ := large_values m
    obtain ⟨j,late,good⟩ := many B
    have miss : m∉terms j := by
      intro hit
      obtain ⟨i,_,vi⟩ := (membership j m).mp hit
      exact absent i vi
    have smaller : v (j+3)≤ m := (actual_least j).2 _ ⟨mp,miss,good⟩
    have greater := large (j+3) (by omega)
    omega

  have prime_occurs {p : ℕ} (pp : p.Prime) : ∃i,v i=p := by
    apply force_occurs pp.pos
    intro B
    obtain ⟨i,bi,pi⟩ := recurrent_multiples p pp (B+2)
    let j := i-2
    have ij : j+2=i := by dsimp [j];omega
    obtain ⟨L,hl⟩ := head_pair j
    refine ⟨j,by dsimp [j];omega,?_⟩
    rw [hl,Nat.primeFactorsList_prime pp,ij]
    intro x hx
    simp at hx
    subst x
    exact shares pp (dvd_refl _) pi pp.pos

  have dvd_of_prime_gcd {p x : ℕ} (pp : p.Prime) (h : 1< Nat.gcd p x) : p∣x := by
    obtain ⟨q,pq,qp,qx⟩ := common_prime h
    exact (pp.eq_one_or_self_of_dvd q qp).resolve_left pq.ne_one ▸ qx

  have pair_eligible {p r : ℕ} {x y : ℕ} {L : List ℕ} (pp : p.Prime) (rp : r.Prime)
      (px : p∣x) (py : p∣y) (miss : r*p∉x::y::L) : Eligible (x::y::L) (r*p) := by
    have len : (r*p).primeFactorsList.length=2 := by
      rw [omega_mul rp.ne_zero pp.ne_zero,Nat.primeFactorsList_prime rp,Nat.primeFactorsList_prime pp]
      rfl
    refine ⟨Nat.mul_pos rp.pos pp.pos,miss,?_⟩
    rw [len]
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact shares pp (dvd_mul_left _ _) px (Nat.mul_pos rp.pos pp.pos)
    · exact shares pp (dvd_mul_left _ _) py (Nat.mul_pos rp.pos pp.pos)

  have sixth : v 3=6 := by
    have allowed : Eligible (terms 0) 6 := by dsimp only [Eligible]; decide +kernel
    have law := (actual_least 0).1
    have small : v 3≤6 := (actual_least 0).2 _ allowed
    have candidates : ∀n≤6,Eligible (terms 0) n → n=6 := by
      intro n hn
      interval_cases n <;> dsimp only [Eligible] <;> decide +kernel
    exact candidates _ small law

  have two_three_prime {p : ℕ} (pp : p.Prime) : (∃i,v i=2*p) ∧ (∃i,v i=3*p) := by
    by_cases eq2 : p=2
    · subst p
      exact ⟨⟨2,rfl⟩,⟨3,sixth⟩⟩
    obtain ⟨i,vi⟩ := prime_occurs pp
    have start : 2≤ i := by
      by_contra! low
      interval_cases i
      · exact pp.ne_one vi.symm
      · exact eq2 vi.symm
    let j := i-2
    have ji : j+2=i := by dsimp [j];omega
    have pred : p∣v (j+1) := dvd_of_prime_gcd pp (by simpa only [ji,vi] using adjacent j)
    obtain ⟨L,hl⟩ := head_pair j
    rw [ji,vi] at hl
    let u := v (j+3)
    have ulaw : Eligible (terms j) u := (actual_least j).1
    have un : u≠p := fun e => ulaw.2.1 (by rw [e,hl];simp)
    have ubig : 1< u := by
      have pos : 0< u := ulaw.1
      have one := (history j).2.1
      by_contra! low
      have eq : u=1 := by omega
      exact ulaw.2.1 (by rwa [eq])
    have uf : 0< u.primeFactorsList.length := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil u).mpr ubig)
    have pu : p∣u := dvd_of_prime_gcd pp (by
      rw [Nat.gcd_comm]
      apply ulaw.2.2
      rw [hl]
      cases eq : u.primeFactorsList.length with
      | zero => omega
      | succ _ => simp)
    have hbound (r : ℕ) (rp : r.Prime) (miss : r*p∉terms j) : u≤ r*p := by
      apply (actual_least j).2
      rw [hl] at miss ⊢
      exact pair_eligible pp rp (dvd_refl _) pred miss
    have times : (∃k< j+4,v k=2*p) := by
      by_cases seen : 2*p∈terms j
      · obtain ⟨k,hk,vk⟩ := (membership j _).mp seen
        exact ⟨k,by omega,vk⟩
      · have lim := hbound 2 Nat.prime_two seen
        obtain ⟨k,ku⟩ := pu
        have bound : k≤2 := Nat.le_of_mul_le_mul_left (by simpa [ku,mul_comm] using lim) pp.pos
        have pos : 0< k := by by_contra! z; simp [show k=0 by omega] at ku;omega
        have two : k=2 := by
          by_contra! e
          have k1 : k=1 := by omega
          exact un (by simpa [k1] using ku)
        exact ⟨j+3,by omega,by simpa only [u,two,mul_comm] using ku⟩
    refine ⟨⟨_,times.choose_spec.2⟩,?_⟩
    classical
    by_contra! absent
    have no3 (k : ℕ) : 3*p∉terms k := by
      intro h
      obtain ⟨i,_,v3⟩ := (membership k _).mp h
      exact absent i v3
    have ucap := hbound 3 Nat.prime_three (no3 j)
    obtain ⟨d,du⟩ := pu
    have dcap : d≤3 := Nat.le_of_mul_le_mul_left (by simpa [du,mul_comm] using ucap) pp.pos
    have u2 : u=2*p := by
      interval_cases d
      · simp at du;omega
      · exact False.elim (un (by simpa using du))
      · simpa [mul_comm] using du
      · exact False.elim (absent (j+3) (by simpa [u,mul_comm] using du))
    let w := v (j+1+3)
    have wlaw : Eligible (terms (j+1)) w := (actual_least (j+1)).1
    have h2 : terms (j+1)=2*p::p::v (j+1)::L := by change u::terms j=_;rw [u2,hl]
    have wlimit : w≤3*p := by
      apply (actual_least (j+1)).2
      rw [h2]
      exact pair_eligible pp Nat.prime_three (dvd_mul_left _ _) (dvd_refl _) (h2 ▸ no3 (j+1))
    have twoIn : 2∈terms (j+1) := prior_subset (Nat.zero_le _) (show 2∈terms 0 by decide)
    have oneIn := (history (j+1)).2.1
    have wbig : 1< w := by
      have pos : 0< w := wlaw.1
      by_contra! low
      have eq : w=1 := by omega
      exact wlaw.2.1 (by rwa [eq])
    have len : 2≤ w.primeFactorsList.length := by
      by_contra! no
      have non := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil w).mpr wbig)
      have pr := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (show w.primeFactorsList.length=1 by omega)
      have d := dvd_of_prime_gcd pr (wlaw.2.2 (2*p) (by rw [show w.primeFactorsList.length=1 by omega,h2];simp))
      rcases pr.dvd_mul.mp d with h | h
      · have eq := (Nat.prime_two.eq_one_or_self_of_dvd w h).resolve_left pr.ne_one
        exact wlaw.2.1 (eq ▸ twoIn)
      · have eq := (pp.eq_one_or_self_of_dvd w h).resolve_left pr.ne_one
        exact wlaw.2.1 (by rw [eq,h2];simp)
    have pw : p∣w := dvd_of_prime_gcd pp (by
      rw [Nat.gcd_comm]
      apply wlaw.2.2
      apply take_incl len
      rw [h2];simp)
    obtain ⟨k,wk⟩ := pw
    have kcap : k≤3 := Nat.le_of_mul_le_mul_left (by simpa [wk,mul_comm] using wlimit) pp.pos
    interval_cases k
    · simp at wk;omega
    · have eq : w=p := by simpa using wk
      exact wlaw.2.1 (by rw [eq,h2];simp)
    · have eq : w=2*p := by simpa [mul_comm] using wk
      exact wlaw.2.1 (by rw [eq,h2];simp)
    · exact absent (j+1+3) (by simpa [w,mul_comm] using wk)

  have prime_pairs {m : ℕ} (mp : 0< m) (len : m.primeFactorsList.length=2) :
      ∃p q,p.Prime ∧ q.Prime ∧ m=p*q := by
    obtain ⟨p,q,eq⟩ := List.length_eq_two.mp len
    have pp := Nat.prime_of_mem_primeFactorsList (show p∈m.primeFactorsList by simp [eq])
    have qp := Nat.prime_of_mem_primeFactorsList (show q∈m.primeFactorsList by simp [eq])
    have prod := Nat.prod_primeFactorsList mp.ne'
    rw [eq] at prod
    exact ⟨p,q,pp,qp,by simpa using prod.symm⟩

  have final_from_windows
      (pairs : ∀p q : ℕ,p.Prime → q.Prime → 5≤ p → 5≤ q → ∀B : ℕ,∃j≥ B,
        ∀x∈(terms j).take 2,p∣x ∨ q∣x)
      (long : ∀m : ℕ,3≤ m.primeFactorsList.length → ∀B : ℕ, ∃j≥ B,
        ∀x∈(terms j).take m.primeFactorsList.length,∃p∈m.primeFactors,p∣x) :
      (type_of% @OMA.S_oeis_a356851.main) := by
    refine ⟨positive_injection.1,positive_injection.2,?_⟩
    intro m hm
    change 1≤ m at hm
    suffices get : ∃i,v i=m by
      obtain ⟨i,hi⟩ := get
      exact ⟨i+1,by change 1≤ i+1;omega,by rwa [original]⟩
    by_cases one : m=1
    · exact ⟨0,one.symm⟩
    have big : 1< m := by omega
    have nz := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr big)
    by_cases prime : m.Prime
    · exact prime_occurs prime
    by_cases two : m.primeFactorsList.length=2
    · obtain ⟨p,q,pp,qp,eq⟩ := prime_pairs (by omega) two
      subst m
      have small (r : ℕ) (pr : r.Prime) : r=2 ∨ r=3 ∨ 5≤ r := by
        have := pr.two_le
        by_contra! no
        have : r=4 := by omega
        exact (by decide : ¬Nat.Prime 4) (this ▸ pr)
      rcases small p pp with rfl | rfl | pg
      · exact (two_three_prime qp).1
      · exact (two_three_prime qp).2
      rcases small q qp with rfl | rfl | qg
      · simpa [mul_comm] using (two_three_prime pp).1
      · simpa [mul_comm] using (two_three_prime pp).2
      apply force_occurs (Nat.mul_pos pp.pos qp.pos)
      intro B
      obtain ⟨j,late,ok⟩ := pairs p q pp qp pg qg B
      refine ⟨j,late,?_⟩
      rw [two]
      intro x hx
      rcases ok x hx with px | qx
      · exact shares pp (dvd_mul_right _ _) px (Nat.mul_pos pp.pos qp.pos)
      · exact shares qp (dvd_mul_left _ _) qx (Nat.mul_pos pp.pos qp.pos)
    · have neq : m.primeFactorsList.length≠1 := fun h => prime (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
      have h3 : 3≤ m.primeFactorsList.length := by omega
      apply force_occurs (by omega)
      intro B
      obtain ⟨j,late,ok⟩ := long m h3 B
      refine ⟨j,late,fun x hx => ?_⟩
      obtain ⟨p,pm,px⟩ := ok x hx
      exact shares (Nat.prime_of_mem_primeFactors pm) (Nat.dvd_of_mem_primeFactors pm) px (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact history
  · exact positive_injection
  · exact prime_order
  · intro p pp
    obtain ⟨i,bnd,pi⟩ := prime_by_square pp
    exact ⟨i+1,by omega,by omega,by rwa [original]⟩
  · exact fun p j pp old hit => introduction pp old hit
  · intro p pp B
    obtain ⟨i,bi,square,pi⟩ := recurrent_squarefree p pp B
    exact ⟨i+1,by omega,by omega,by rwa [original],by rwa [original]⟩
  · intro p pp
    obtain ⟨i,hi⟩ := prime_occurs pp
    exact ⟨i+1,by omega,by rwa [original]⟩
  · intro p pp
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := two_three_prime pp
    exact ⟨⟨i+1,by omega,by rwa [original]⟩,⟨j+1,by omega,by rwa [original]⟩⟩
  · exact final_from_windows

theorem histories : ∀j : ℕ,(terms j).Nodup ∧ 1∈terms j ∧ (∀u∈terms j,0< u) ∧
    ∃x y L,terms j=x::y::L ∧ 1< x.gcd y :=
  coverage_facts.1

theorem positive_injective : Set.MapsTo a {n : ℕ | 1≤ n} {n : ℕ | 1≤ n} ∧ Set.InjOn a {n : ℕ | 1≤ n} :=
  coverage_facts.2.1

theorem ordered_prime_divisors : ∀j x : ℕ,x∈terms j → ∀p : ℕ,p.Prime → p∣x → ∀r : ℕ,r.Prime → r< p → ∃y∈terms j,r∣y :=
  coverage_facts.2.2.1

theorem first_divisor_deadline : ∀p : ℕ,p.Prime → ∃i : ℕ,1≤ i ∧ i≤(p-1)^2+1 ∧ p∣a i :=
  coverage_facts.2.2.2.1

theorem first_divisor_structure : ∀p j : ℕ,p.Prime → (∀x∈terms j,¬p∣x) → p∣OMA.S_oeis_a356851.next (terms j) →
    Squarefree (OMA.S_oeis_a356851.next (terms j)) ∧ ∃d : ℕ,1< d ∧ d< p ∧ OMA.S_oeis_a356851.next (terms j)=p*d ∧ d∈terms j ∧
      ∀r : ℕ,r.Prime → r< p → r*d∈terms j :=
  coverage_facts.2.2.2.2.1

theorem squarefree_recurrent : ∀p : ℕ,p.Prime → ∀B : ℕ,∃i≥ B,1≤ i ∧ Squarefree (a i) ∧ p∣a i :=
  coverage_facts.2.2.2.2.2.1

theorem every_prime : ∀p : ℕ,p.Prime → ∃i : ℕ,1≤ i ∧ a i=p :=
  coverage_facts.2.2.2.2.2.2.1

theorem two_and_three_times_prime : ∀p : ℕ,p.Prime → (∃i : ℕ,1≤ i ∧ a i=2*p) ∧ (∃j : ℕ,1≤ j ∧ a j=3*p) :=
  coverage_facts.2.2.2.2.2.2.2.1

theorem sufficient_windows : (∀p q : ℕ,p.Prime → q.Prime → 5≤ p → 5≤ q → ∀B : ℕ,∃j≥ B,
    ∀x∈(terms j).take 2,p∣x ∨ q∣x) → (∀m : ℕ,3≤ m.primeFactorsList.length → ∀B : ℕ,∃j≥ B,
    ∀x∈(terms j).take m.primeFactorsList.length,∃p∈m.primeFactors,p∣x) → (type_of% @OMA.S_oeis_a356851.main) :=
  coverage_facts.2.2.2.2.2.2.2.2

end ParallelOmega

namespace OMA.R_oeis_a356851_R1
open OMA.S_oeis_a356851 ParallelOmega Nat

/-- Arbitrarily late adjacent pairs each have a factor from a specified pair of primes at least five. -/
def H1 : Prop := ∀p q : ℕ,p.Prime → q.Prime → 5≤ p → 5≤ q → ∀B : ℕ,∃j≥ B,
    ∀x∈(terms j).take 2,p∣x ∨ q∣x

/-- Longer windows are covered by the prime factors of the given integer. -/
def H2 : Prop := ∀m : ℕ,3≤ m.primeFactorsList.length → ∀B : ℕ,∃j≥ B,
    ∀x∈(terms j).take m.primeFactorsList.length,∃p∈m.primeFactors,p∣x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356851.main :=
  sufficient_windows

end OMA.R_oeis_a356851_R1
