import OMAStatements.S_oeis_a379810

/-!
# Composite counts, occurrence deadlines and runs in the greedy sequence A381019

The registered statement was formalized by @max-otc in #64152. N. J. A. Sloane asks in A379810
whether Sada and Wechsler's greedy coprime sequence A381019 contains arbitrarily
long runs of composite terms. The first run of three is also asked for in the OEIS.
Sources: https://oeis.org/A379810 and https://oeis.org/A381019 .

For the first t^4 sequence terms, at most 2t^3 are composite. An earlier and
later term sharing a prime factor must be separated by more than the later
value. A composite at zero-based index i has value < i, since otherwise its
least prime factor would be an eligible smaller prime. The composites with
value at most t^3 contribute at most t^3 by injectivity. For each larger
composite, record its block of t^3 consecutive positions and its least prime
factor. Distinct indices have distinct records. This proves density zero for
composite entries and arbitrarily long prime runs arbitrarily late.

Russ Cox proved A381019 is a permutation in February 2025, and OEIS credits
Jinyuan Wang with an independent proof. See Cox's original argument at
https://oeis.org/A381019/a381019_1.txt . A quantitative form bounds the first
appearance of m by W(W+1), where W=(omega(m)+1)(m+1). Among W+1 disjoint
length-W blocks, one has every term > W. Each prime factor of m can occur in
at most one element of that block. One of omega(m)+1 disjoint groups of m+1
places then forces that m has already appeared. This gives an explicit lower
bound on the number of composite entries as well.

For runs in the conjectured direction, suppose every prime through B and 1
have appeared, and q distinct unused squares p^2 <= B < p^3 are eligible.
The next choice is composite and can spoil at most two of those squares:
three of their distinct prime divisors would have product > B. All the
other squares remain eligible when the window advances. The next k choices
are therefore composite whenever 2k <= q+1. H1 asks for one triple. H2
asks for a sufficiently large pool after the existence of a given run length
has been established. Existence of these pools and the conjecture remain open.
The sequence's published offset is one; index i in a(i+1) begins at zero.
-/

namespace ParallelCooldown
open OMA.S_oeis_a379810 Nat Finset

set_option maxHeartbeats 6000000 in
theorem quantitative_bounds :
    (∀i j p:ℕ,i< j → p.Prime → p∣a (i+1) → p∣a (j+1) → i+a (j+1)< j) ∧
    (∀n:ℕ,1< a (n+1) → ¬(a (n+1)).Prime → a (n+1)< n) ∧
    (∀t:ℕ,((range (t^4)).filter (fun i => 1< a (i+1) ∧ ¬(a (i+1)).Prime)).card≤ 2*t^3) ∧
    (∀K:ℕ,∀n≥(32*K+2)^4,K*((range (n)).filter (fun i => 1< a (i+1) ∧ ¬(a (i+1)).Prime)).card≤ n) ∧
    (∀k B:ℕ,∃n≥ B,∀i< k,(a (n+i+1)).Prime) ∧
    (∀m:ℕ,0< m → let W := (m.primeFactors.card+1)*(m+1); ∃n<(W+1)*W,a (n+1)=m) ∧
    (∀m X:ℕ,0< m → m≤ X → let W := (Nat.log 2 X+1)*(X+1); ∃n<(W+1)*W,a (n+1)=m) ∧
    (∀t:ℕ,let X := 2*(t+1); let W := (Nat.log 2 X+1)*(X+1); t≤ ((range ((W+1)*W)).filter (fun i => 1< a (i+1) ∧ ¬(a (i+1)).Prime)).card) ∧
    (∀P:Finset ℕ,∀B v:ℕ,0< v → v≤ B → (∀p∈P,p.Prime ∧ B< p^3) → (P.filter (fun p => p∣v)).card≤2) ∧
    (∀k n B:ℕ,∀P:Finset ℕ,(1∈seqList n ∧ ∀q≤ B,q.Prime → q∈seqList n) → (∀p∈P,p.Prime ∧ B< p^3 ∧ p^2≤ B ∧ (0< p^2 ∧ p^2∉seqList n ∧ ∀i:ℕ,1≤ i → i≤ min (p^2) (seqList n).length → Nat.Coprime (p^2) ((seqList n).getD (i-1) 0))) → 2*k≤ P.card+1 → ∀i< k,1< a (n+i+1) ∧ ¬(a (n+i+1)).Prime) ∧
    ((∃s:ℕ,1≤ s ∧ ∀i< 3,1< a (s+i) ∧ ¬(a (s+i)).Prime) → (∀k:ℕ,3≤ k → (∃s:ℕ,1≤ s ∧ ∀i< k,1< a (s+i) ∧ ¬(a (s+i)).Prime) → ∃n B:ℕ,∃P:Finset ℕ,(1∈seqList n ∧ ∀q≤ B,q.Prime → q∈seqList n) ∧ (∀p∈P,p.Prime ∧ B< p^3 ∧ p^2≤ B ∧ (0< p^2 ∧ p^2∉seqList n ∧ ∀i:ℕ,1≤ i → i≤ min (p^2) (seqList n).length → Nat.Coprime (p^2) ((seqList n).getD (i-1) 0))) ∧ 2*(k+1)≤ P.card+1) → type_of% @OMA.S_oeis_a379810.main) := by
  let eligible (l:List ℕ) (v:ℕ) : Prop := 0< v ∧ v∉l ∧
    ∀i:ℕ,1≤ i → i≤ min v l.length → Nat.Coprime v (l.getD (i-1) 0)

  let term (n:ℕ) := step (seqList n)

  have hist_len (n:ℕ) : (seqList n).length=n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [seqList,ih]

  have prime_above (l:List ℕ) (good:∀v∈l,0< v) : ∃p:ℕ,p.Prime ∧ eligible l p := by
    obtain ⟨p,lo,prime⟩ := Nat.exists_infinite_primes (l.sum+1)
    have small (v:ℕ) (hv:v∈l) : v< p := by have := List.single_le_sum (fun x _ => Nat.zero_le x) v hv;omega
    refine ⟨p,prime,prime.pos,fun h => (small p h).false,?_⟩
    intro i positive bounded
    have lim : i-1< l.length := by omega
    have mem : l.getD (i-1) 0∈l := by rw [List.getD_eq_getElem _ _ lim];exact List.getElem_mem ..
    exact prime.coprime_iff_not_dvd.mpr (fun div => (small _ mem).not_ge (Nat.le_of_dvd (good _ mem) div))

  have minimal {l:List ℕ} {v:ℕ} (ev:eligible l v) : step l≤ v := Nat.sInf_le ev

  have hist (n:ℕ) : (seqList n).Nodup ∧ (∀v∈seqList n,0< v) ∧ eligible (seqList n) (term n) := by
    have go (l:List ℕ) (good:∀v∈l,0< v) : eligible l (step l) := by
      obtain ⟨p,_,e⟩ := prime_above l good
      exact Nat.sInf_mem (s:={v : ℕ | eligible l v}) ⟨p,e⟩
    induction n with
    | zero =>
      have clean : ∀x∈seqList 0,0< x := by simp [seqList]
      exact ⟨List.nodup_nil,clean,go _ clean⟩
    | succ n ih =>
      have eqn : seqList (n+1)=term n::seqList n := rfl
      have clean : ∀x∈seqList (n+1),0< x := by
        intro x hx;rw [eqn,List.mem_cons] at hx
        exact hx.elim (fun e => e ▸ ih.2.2.1) (ih.2.1 x)
      exact ⟨List.nodup_cons.mpr ⟨ih.2.2.2.1,ih.1⟩,clean,go _ clean⟩

  have pos (n:ℕ) : 0< term n := (hist n).2.2.1

  have old_get {i n:ℕ} (hi:i< n) : (seqList n).getD (n-1-i) 0=term i := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e:i=n
      · subst i;simp [seqList,term]
      · have lt : i< n := by omega
        rw [show n+1-1-i=(n-1-i)+1 by omega,seqList,List.getD_cons_succ]
        exact ih lt

  have old_mem {i n:ℕ} (hi:i< n) : term i∈seqList n := by
    rw [←old_get hi]
    have lt : n-1-i<(seqList n).length := by rw [hist_len];omega
    rw [List.getD_eq_getElem _ _ lt];exact List.getElem_mem ..

  have mem_old {v n:ℕ} (h:v∈seqList n) : ∃i< n,term i=v := by
    induction n with
    | zero => simp [seqList] at h
    | succ n ih =>
      change v∈term n::seqList n at h
      rcases List.mem_cons.mp h with e|prev
      · exact ⟨n,by omega,e.symm⟩
      · obtain ⟨i,hi,eqn⟩ := ih prev;exact ⟨i,by omega,eqn⟩

  have distinct : Function.Injective term := by
    have diff (i j:ℕ) (lt:i< j) : term i≠term j := fun e => (hist j).2.2.2.1 (e ▸ old_mem lt)
    intro i j eqn
    rcases lt_trichotomy i j with lt|same|gt
    · exact (diff i j lt eqn).elim
    · exact same
    · exact (diff j i gt eqn.symm).elim

  have near_coprime {n i v:ℕ} (e:eligible (seqList n) v) (lt:i< n) (near:n≤ i+v) :
      v.Coprime (term i) := by
    have h := e.2.2 (n-i) (by omega) (by rw [hist_len];omega)
    rwa [show n-i-1=n-1-i by omega,old_get lt] at h

  have apart {i j p:ℕ} (lt:i< j) (pp:p.Prime) (pi:p∣term i) (pj:p∣term j) :
      i+term j< j := by
    by_contra! no
    have cp := near_coprime (hist j).2.2 lt no
    exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt pj pi) cp

  have eligible_iff (n v:ℕ) : eligible (seqList n) v ↔
      0< v ∧ (∀i< n,term i≠v) ∧ ∀i< n,n≤ i+v → v.Coprime (term i) := by
    constructor
    · intro e
      exact ⟨e.1,fun i hi eqn => e.2.1 (eqn ▸ old_mem hi),fun _ hi => near_coprime e hi⟩
    · rintro ⟨vp,fresh,near⟩
      refine ⟨vp,?_,?_⟩
      · intro mem;obtain ⟨i,hi,eqn⟩ := mem_old mem;exact fresh i hi eqn
      · intro d dp db
        rw [hist_len] at db
        have ib : n-d< n := by omega
        rw [show d-1=n-1-(n-d) by omega,old_get ib]
        exact near _ ib (by omega)

  have first : term 0=1 := by
    have ev : eligible (seqList 0) 1 := by simp [eligible,seqList]
    have le := minimal ev
    change term 0≤1 at le
    have := pos 0;omega

  have composite_small {n:ℕ} (big:1< term n) (comp:¬(term n).Prime) : term n< n := by
    let p := (term n).minFac
    have pp : p.Prime := Nat.minFac_prime (by omega)
    have pv : p∣term n := Nat.minFac_dvd _
    have low : p< term n := by
      have le : p≤ term n := Nat.le_of_dvd (pos _) pv
      by_contra! h
      have same : p=term n := by omega
      exact comp (same ▸ pp)
    by_contra! bound
    have free (i:ℕ) (hi:i< n) : ¬p∣term i := by
      intro div;have := apart hi pp div pv;omega
    have e : eligible (seqList n) p := (eligible_iff ..).mpr
      ⟨pp.pos,fun i hi eqn => free i hi (eqn ▸ dvd_refl p),fun i hi _ => pp.coprime_iff_not_dvd.mpr (free i hi)⟩
    have le := minimal e
    change term n≤ p at le
    omega

  let composites (N:ℕ) := (range N).filter (fun i => 1< term i ∧ ¬(term i).Prime)

  have finite_bound (t:ℕ) : (composites (t^4)).card≤2*t^3 := by
    classical
    by_cases z:t=0
    · subst t;simp [composites]
    let N := t^4
    let A := t^3
    let C := composites N
    let small := C.filter (fun i => term i≤ A)
    let big := C.filter (fun i => ¬term i≤ A)
    have ap : 0< A := by dsimp [A];positivity
    have low : small.card≤ A := by
      have c := Finset.card_le_card_of_injOn term (s:=small) (t:=Icc 1 A)
        (fun i hi => mem_Icc.mpr ⟨pos i,(mem_filter.mp hi).2⟩) distinct.injOn
      rwa [Nat.card_Icc] at c
    let code (i:ℕ) := (i/A,(term i).minFac)
    have high : big.card≤ t*t^2 := by
      have c := @Finset.card_le_card_of_injOn ℕ (ℕ×ℕ) big ((range t) ×ˢ (Icc 1 (t^2))) code
      have maps (i:ℕ) (hi:i∈big) : code i∈(range t) ×ˢ (Icc 1 (t^2)) := by
        have mem := (mem_filter.mp hi).1
        obtain ⟨idx,val⟩ := mem_filter.mp mem
        have ni : i< N := mem_range.mp idx
        have il : i< t*A := by dsimp [A,N] at *;rwa [←Nat.pow_succ'] 
        have p := Nat.minFac_prime (by omega : term i≠1)
        have sq := Nat.minFac_sq_le_self (pos i) val.2
        have vi := composite_small val.1 val.2
        have sm : (term i).minFac≤ t^2 := by
          by_contra! h
          have strict := Nat.pow_lt_pow_left h (by decide : 2≠0)
          dsimp [N] at ni
          nlinarith
        exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul ap).mpr il),mem_Icc.mpr ⟨p.pos,sm⟩⟩
      have inject : (↑big : Set ℕ).InjOn code := by
        have impossible (i j:ℕ) (ii:i∈big) (jj:j∈big) (lt:i< j) (eqn:code i=code j) : False := by
          have blocks : i/A=j/A := congrArg Prod.fst eqn
          have primes : (term i).minFac=(term j).minFac := congrArg Prod.snd eqn
          have vi := (mem_filter.mp (mem_filter.mp ii).1).2
          have larger := (mem_filter.mp jj).2
          have p := Nat.minFac_prime (by omega : term i≠1)
          have away := apart lt p (Nat.minFac_dvd _) (primes ▸ Nat.minFac_dvd _)
          have jb := Nat.mod_lt j ap
          have jdiv := Nat.mod_add_div j A
          have idiv := Nat.mod_add_div i A
          rw [←blocks] at jdiv
          omega
        intro i ii j jj eqn
        rcases lt_trichotomy i j with lt|same|gt
        · exact (impossible _ _ ii jj lt eqn).elim
        · exact same
        · exact (impossible _ _ jj ii gt eqn.symm).elim
      have cnt := c maps inject
      simpa only [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel] using cnt
    have parts : small.card+big.card=C.card := card_filter_add_card_filter_not ..
    change C.card≤2*A
    have eqn : t*t^2=A := by dsimp [A];ring
    omega

  have count_mono {n N:ℕ} (lo:n≤ N) : (composites n).card≤(composites N).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono lo))

  have density_zero (K:ℕ) : ∀n≥(32*K+2)^4,K*(composites n).card≤ n := by
    intro n large
    have ex : ∃t:ℕ,n≤ t^4 := ⟨n+1,by nlinarith [Nat.le_self_pow (by decide : 4≠0) (n+1)]⟩
    let t := Nat.find ex
    have nt : n≤ t^4 := Nat.find_spec ex
    have size : 32*K+2≤ t := by
      by_contra! h;have := Nat.pow_lt_pow_left h (by decide : 4≠0);omega
    have less : (t-1)^4< n := Nat.lt_of_not_ge (Nat.find_min ex (show t-1< t by omega))
    have cnt := (count_mono nt).trans (finite_bound t)
    have power := Nat.pow_le_pow_left (show t≤2*(t-1) by omega) 4
    have mult := Nat.mul_le_mul_right (t^3) (show 32*K≤ t by omega)
    have upto := Nat.mul_le_mul_left K cnt
    nlinarith

  have prime_runs (k B:ℕ) : ∃n≥ B,∀i< k,(term (n+i)).Prime := by
    classical
    by_contra! absent
    let t := B+4*k+4
    let N := t^4
    let C := 2*t^3
    let start (j:ℕ) := B+1+j*k
    have bound (j:ℕ) (hj:j< C+1) (i:ℕ) (hi:i< k) : start j+i< N := by
      change B+1+j*k+i< t^4
      have jk := Nat.mul_le_mul_right k (show j≤ C by omega)
      dsimp [C] at jk
      have mon := Nat.mul_le_mul_right (t^3) (show B+3*k+3≤ t by dsimp [t];omega)
      have one : 1≤ t^3 := Nat.one_le_pow _ _ (by dsimp [t];omega)
      nlinarith [Nat.mul_le_mul_left (B+1+k) one]
    have witnesses (j:ℕ) : ∃i< k,¬(term (start j+i)).Prime := absent _ (by dsimp [start];omega)
    choose off offB other using witnesses
    let f (j:ℕ) := start j+off j
    have inj : Function.Injective f := by
      have mono : StrictMono f := strictMono_nat_of_lt_succ (by
        intro j;have := offB j;dsimp [f,start];rw [Nat.succ_mul];omega)
      exact mono.injective
    have img (j:ℕ) (hj:j∈range (C+1)) : f j∈composites N := by
      have posi : 0< f j := by dsimp [f,start];omega
      have ne : term (f j)≠1 := by intro e;have := distinct (e.trans first.symm);omega
      have vp := pos (f j)
      exact mem_filter.mpr ⟨mem_range.mpr (bound j (mem_range.mp hj) _ (offB j)),by omega,other j⟩
    have c := Finset.card_le_card_of_injOn f img inj.injOn
    rw [card_range] at c
    have := finite_bound t
    change C+1≤(composites (t^4)).card at c
    change (composites (t^4)).card≤ C at this
    omega

  have high_block (W:ℕ) : ∃b< W+1,∀i< W,W< term (b*W+i) := by
    classical
    by_contra! no
    let off (b:ℕ) := if h:b< W+1 then (no b h).choose else 0
    have spec (b:ℕ) (hi:b< W+1) : off b< W ∧ term (b*W+off b)≤ W := by
      simpa only [off,dif_pos hi] using (no b hi).choose_spec
    let f (b:ℕ) := term (b*W+off b)
    have inj : (↑(range (W+1)) : Set ℕ).InjOn f := by
      intro i hi j hj eqn
      have oi := (spec _ (mem_range.mp hi)).1
      have oj := (spec _ (mem_range.mp hj)).1
      have equal := distinct eqn
      change i*W+off i=j*W+off j at equal
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · have := Nat.mul_le_mul_right W (show i+1≤ j by omega)
        rw [Nat.succ_mul] at this;omega
      · have := Nat.mul_le_mul_right W (show j+1≤ i by omega)
        rw [Nat.succ_mul] at this;omega
    have cnt := Finset.card_le_card_of_injOn f (s:=range (W+1)) (t:=Icc 1 W)
      (fun i hi => mem_Icc.mpr ⟨pos _,(spec _ (mem_range.mp hi)).2⟩) inj
    rw [card_range,Nat.card_Icc] at cnt
    omega

  have blocker {m n:ℕ} (mp:0< m) (unseen:∀i< n,term i≠m) (less:m< term n) :
      ∃i< n,n≤ i+m ∧ ∃p∈m.primeFactors,p∣term i := by
    by_contra! no
    have eligible' : eligible (seqList n) m := (eligible_iff ..).mpr ⟨mp,unseen,?_⟩
    · have le := minimal eligible'
      change term n≤ m at le
      omega
    · intro i hi near
      by_contra nc
      obtain ⟨p,prime,pm,pi⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
      exact no i hi near p (Nat.mem_primeFactors.mpr ⟨prime,pm,mp.ne'⟩) pi

  have coverage_deadline (m:ℕ) (mp:0< m) :
      let W := (m.primeFactors.card+1)*(m+1)
      ∃n<(W+1)*W,term n=m := by
    classical
    let d := m.primeFactors.card
    let W := (d+1)*(m+1)
    have mw : m< W := by
      have h : m+1≤ W := Nat.le_mul_of_pos_left _ (by omega)
      omega
    obtain ⟨b,hb,all⟩ := high_block W
    change ∃n<(W+1)*W,term n=m
    by_contra! absent
    have choose_hit (j:ℕ) (hj:j< d+1) :
        ∃p∈m.primeFactors,∃i:ℕ,b*W+j*(m+1)≤ i ∧ i< b*W+(j+1)*(m+1) ∧ p∣term i := by
      let n := b*W+j*(m+1)+m
      have room : (j+1)*(m+1)≤ W := Nat.mul_le_mul_right _ (by omega)
      have nz : j*(m+1)+m< W := by rw [Nat.succ_mul] at room;omega
      have inwin := all (j*(m+1)+m) nz
      have cutoff : n<(W+1)*W := by
        have order := Nat.mul_le_mul_right W (show b≤ W by omega)
        rw [Nat.succ_mul];dsimp [n];omega
      have large : m< term n := by
        change m< term (b*W+j*(m+1)+m)
        rw [Nat.add_assoc];omega
      obtain ⟨i,hi,near,p,pm,pv⟩ := blocker mp (fun i il => absent i (il.trans cutoff)) large
      refine ⟨p,pm,i,?_,?_,pv⟩
      · dsimp [n] at near;omega
      · rw [Nat.succ_mul];dsimp [n] at hi;omega
    let p (j:ℕ) := if h:j< d+1 then (choose_hit j h).choose else 0
    have info (j:ℕ) (hj:j< d+1) : p j∈m.primeFactors ∧
        ∃i:ℕ,b*W+j*(m+1)≤ i ∧ i< b*W+(j+1)*(m+1) ∧ p j∣term i := by
      simpa only [p,dif_pos hj] using (choose_hit j hj).choose_spec
    have different (j k:ℕ) (lo:j< k) (kb:k< d+1) : p j≠p k := by
      intro eqn
      obtain ⟨pm,i,il,iu,pi⟩ := info j (by omega)
      obtain ⟨_,t,tl,tu,pt⟩ := info k kb
      have order := Nat.mul_le_mul_right (m+1) (show j+1≤ k by omega)
      have it : i< t := by omega
      have room : (k+1)*(m+1)≤ W := Nat.mul_le_mul_right _ (by omega)
      have inwin := all (t-b*W) (by omega)
      rw [Nat.add_sub_of_le (by omega)] at inwin
      have prime := (Nat.mem_primeFactors.mp pm).1
      have far := apart it prime pi (eqn ▸ pt)
      omega
    have inj : (↑(range (d+1)):Set ℕ).InjOn p := by
      intro i hi j hj eqn
      rcases lt_trichotomy i j with lt|same|gt
      · exact (different i j lt (mem_range.mp hj) eqn).elim
      · exact same
      · exact (different j i gt (mem_range.mp hi) eqn.symm).elim
    have cnt := Finset.card_le_card_of_injOn p (s:=range (d+1)) (t:=m.primeFactors)
      (fun j hj => (info j (mem_range.mp hj)).1) inj
    rw [card_range] at cnt
    change d+1≤ d at cnt
    omega

  have prefix_coverage {m X:ℕ} (mp:0< m) (bound:m≤ X) :
      let W := (Nat.log 2 X+1)*(X+1)
      ∃n<(W+1)*W,term n=m := by
    have pow : 2^m.primeFactors.card≤∏p∈m.primeFactors,p := by
      simpa only [prod_const,id_eq] using (Finset.prod_le_prod' (s:=m.primeFactors)
        (f:=fun _ => 2) (g:=id) (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le))
    have low := Nat.le_of_dvd mp (Nat.prod_primeFactors_dvd m)
    have count := Nat.le_log_of_pow_le (by decide : 1<2) ((pow.trans low).trans bound)
    have w := Nat.mul_le_mul (Nat.succ_le_succ count) (Nat.succ_le_succ bound)
    obtain ⟨n,hn,eqn⟩ := coverage_deadline m mp
    exact ⟨n,hn.trans_le (Nat.mul_le_mul (Nat.succ_le_succ w) w),eqn⟩

  have composite_lower (t:ℕ) :
      let X := 2*(t+1)
      let W := (Nat.log 2 X+1)*(X+1)
      t≤(composites ((W+1)*W)).card := by
    classical
    let X := 2*(t+1)
    let W := (Nat.log 2 X+1)*(X+1)
    let v (i:ℕ) := 2*(i+2)
    have witnesses (i:ℕ) (hi:i< t) : ∃j<(W+1)*W,term j=v i :=
      prefix_coverage (by dsimp [v];omega) (by dsimp [v,X];omega)
    let f (i:ℕ) := if h:i< t then (witnesses i h).choose else 0
    have spec (i:ℕ) (hi:i< t) : f i<(W+1)*W ∧ term (f i)=v i := by
      simpa only [f,dif_pos hi] using (witnesses i hi).choose_spec
    have maps (i:ℕ) (hi:i∈range t) : f i∈composites ((W+1)*W) := by
      obtain ⟨jb,e⟩ := spec _ (mem_range.mp hi)
      apply mem_filter.mpr
      rw [e];refine ⟨mem_range.mpr jb,by dsimp [v];omega,?_⟩
      exact Nat.not_prime_mul (by decide) (by omega)
    have inj : (↑(range t) : Set ℕ).InjOn f := by
      intro i hi j hj eqn
      have equal := (spec i (mem_range.mp hi)).2.symm.trans ((congrArg term eqn).trans (spec j (mem_range.mp hj)).2)
      dsimp [v] at equal;omega
    simpa only [card_range] using Finset.card_le_card_of_injOn f maps inj

  have interference (P:Finset ℕ) (B v:ℕ) (vp:0< v) (vb:v≤ B)
      (large:∀p∈P,p.Prime ∧ B< p^3) : (P.filter (fun p => p∣v)).card≤2 := by
    by_contra! many
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp many
    obtain ⟨am,av⟩ := mem_filter.mp ha
    obtain ⟨bm,bv⟩ := mem_filter.mp hb
    obtain ⟨cm,cv⟩ := mem_filter.mp hc
    obtain ⟨pa,la⟩ := large a am
    obtain ⟨pb,lb⟩ := large b bm
    obtain ⟨pc,lc⟩ := large c cm
    have cop1 := (Nat.coprime_primes pa pb).mpr ab
    have cop2 := (Nat.coprime_primes pa pc).mpr ac
    have cop3 := (Nat.coprime_primes pb pc).mpr bc
    have divis := (cop2.mul_left cop3).mul_dvd_of_dvd_of_dvd (cop1.mul_dvd_of_dvd_of_dvd av bv) cv
    have prod := Nat.le_of_dvd vp divis
    let m := min a (min b c)
    have sm : m^3≤ a*b*c := by
      have aa : m≤ a := min_le_left .. 
      have bb : m≤ b := (min_le_right ..).trans (min_le_left ..)
      have cc : m≤ c := (min_le_right ..).trans (min_le_right ..)
      exact (by simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul (Nat.mul_le_mul aa bb) cc)
    have low : B< m^3 := by
      rcases min_choice a (min b c) with h|h
      · simpa only [m,h] using la
      · rcases min_choice b c with h2|h2
        · simpa only [m,h,h2] using lb
        · simpa only [m,h,h2] using lc
    omega

  have square_stays {n p:ℕ} (pp:p.Prime) (old:eligible (seqList n) (p^2)) (away:¬p∣term n) :
      eligible (seqList (n+1)) (p^2) := by
    have data := (eligible_iff ..).mp old
    apply (eligible_iff ..).mpr
    refine ⟨old.1,?_,?_⟩
    · intro i ib
      by_cases eqn:i=n
      · subst i;intro e;exact away (e ▸ dvd_pow_self p (by decide : 2≠0))
      · exact data.2.1 i (by omega)
    · intro i ib near
      by_cases eqn:i=n
      · subst i;exact (pp.coprime_iff_not_dvd.mpr away).pow_left 2
      · exact data.2.2 i (by omega) (by omega)

  have square_reserve (k n B:ℕ) (P:Finset ℕ)
      (cleared:1∈seqList n ∧ ∀q≤ B,q.Prime → q∈seqList n)
      (ready:∀p∈P,p.Prime ∧ B< p^3 ∧ p^2≤ B ∧ eligible (seqList n) (p^2))
      (size:2*k≤ P.card+1) :
      ∀i< k,1< term (n+i) ∧ ¬(term (n+i)).Prime := by
    induction k generalizing n P with
    | zero => simp
    | succ k ih =>
      have nonempty : 0< P.card := by omega
      obtain ⟨p,hp⟩ := card_pos.mp nonempty
      obtain ⟨_,_,ub,ok⟩ := ready p hp
      have bound : term n≤ B := (minimal ok).trans ub
      have used := (hist n).2.2.2.1
      have vp := pos n
      have notone : term n≠1 := fun e => used (e ▸ cleared.1)
      have comp : ¬(term n).Prime := fun pr => used (cleared.2 _ bound pr)
      let Q := P.filter (fun q => ¬q∣term n)
      have blk := interference P B (term n) vp bound (fun p h => ⟨(ready p h).1,(ready p h).2.1⟩)
      have cnt : (P.filter (fun q => q∣term n)).card+Q.card=P.card := card_filter_add_card_filter_not ..
      have later : ∀i< k,1< term ((n+1)+i) ∧ ¬(term ((n+1)+i)).Prime := by
        apply ih (n:=n+1) (P:=Q)
        · refine ⟨List.mem_cons_of_mem _ cleared.1,?_⟩
          intro q qb qprime;exact List.mem_cons_of_mem _ (cleared.2 q qb qprime)
        · intro q hq
          obtain ⟨hm,div⟩ := mem_filter.mp hq
          obtain ⟨pp,big,bc,e⟩ := ready q hm
          exact ⟨pp,big,bc,square_stays pp e div⟩
        · omega
      intro i hi
      cases i with
      | zero => simpa only [Nat.add_zero] using (show 1< term n ∧ ¬(term n).Prime from ⟨by omega,comp⟩)
      | succ i => simpa only [Nat.add_assoc,Nat.add_comm 1 i] using later i (by omega)

  have finish
      (triple : ∃n:ℕ,1≤ n ∧ ∀i<3,1< a (n+i) ∧ ¬(a (n+i)).Prime)
      (grow : ∀k:ℕ,3≤ k → (∃s:ℕ,1≤ s ∧ ∀i< k,1< a (s+i) ∧ ¬(a (s+i)).Prime) →
        ∃n B:ℕ,∃P:Finset ℕ,(1∈seqList n ∧ ∀q≤ B,q.Prime → q∈seqList n) ∧
          (∀p∈P,p.Prime ∧ B< p^3 ∧ p^2≤ B ∧ eligible (seqList n) (p^2)) ∧ 2*(k+1)≤ P.card+1) :
      type_of% @OMA.S_oeis_a379810.main := by
    have translate (n i:ℕ) : a (n+1+i)=term (n+i) := by
      change step (seqList (n+1+i-1))=step (seqList (n+i))
      rw [show n+1+i-1=n+i by omega]
    have long (k:ℕ) (h:3≤ k) : ∃s:ℕ,1≤ s ∧ ∀i< k,1< a (s+i) ∧ ¬(a (s+i)).Prime := by
      induction k,h using Nat.le_induction with
      | base => exact triple
      | succ k hk ih =>
        obtain ⟨n,B,P,cleared,ready,size⟩ := grow k hk ih
        refine ⟨n+1,by omega,?_⟩
        intro i hi;rw [translate]
        exact square_reserve _ _ _ _ cleared ready size _ hi
    intro k hk
    by_cases h:3≤ k
    · exact long k h
    · obtain ⟨n,s,hi⟩ := triple
      exact ⟨n,s,fun i ik => hi i (by omega)⟩

  exact ⟨fun _ _ _ h => apart h,fun _ => composite_small,finite_bound,density_zero,prime_runs,coverage_deadline,fun _ _ h b => prefix_coverage h b,composite_lower,interference,square_reserve,finish⟩

theorem index_separation : ∀i j p:ℕ,i< j → p.Prime → p∣a (i+1) → p∣a (j+1) → i+a (j+1)< j :=
  quantitative_bounds.1

theorem composite_below_index : ∀n:ℕ,1< a (n+1) → ¬(a (n+1)).Prime → a (n+1)< n :=
  quantitative_bounds.2.1

theorem composite_count_bound : ∀t:ℕ,((range (t^4)).filter (fun i => 1< a (i+1) ∧ ¬(a (i+1)).Prime)).card≤ 2*t^3 :=
  quantitative_bounds.2.2.1

theorem composites_density_zero : ∀K:ℕ,∀n≥(32*K+2)^4,K*((range (n)).filter (fun i => 1< a (i+1) ∧ ¬(a (i+1)).Prime)).card≤ n :=
  quantitative_bounds.2.2.2.1

theorem arbitrary_prime_runs : ∀k B:ℕ,∃n≥ B,∀i< k,(a (n+i+1)).Prime :=
  quantitative_bounds.2.2.2.2.1

theorem occurrence_deadline : ∀m:ℕ,0< m → let W := (m.primeFactors.card+1)*(m+1); ∃n<(W+1)*W,a (n+1)=m :=
  quantitative_bounds.2.2.2.2.2.1

theorem initial_segment_coverage : ∀m X:ℕ,0< m → m≤ X → let W := (Nat.log 2 X+1)*(X+1); ∃n<(W+1)*W,a (n+1)=m :=
  quantitative_bounds.2.2.2.2.2.2.1

theorem composite_count_lower : ∀t:ℕ,let X := 2*(t+1); let W := (Nat.log 2 X+1)*(X+1); t≤ ((range ((W+1)*W)).filter (fun i => 1< a (i+1) ∧ ¬(a (i+1)).Prime)).card :=
  quantitative_bounds.2.2.2.2.2.2.2.1

theorem square_interference : ∀P:Finset ℕ,∀B v:ℕ,0< v → v≤ B → (∀p∈P,p.Prime ∧ B< p^3) → (P.filter (fun p => p∣v)).card≤2 :=
  quantitative_bounds.2.2.2.2.2.2.2.2.1

theorem square_reserve_run : ∀k n B:ℕ,∀P:Finset ℕ,(1∈seqList n ∧ ∀q≤ B,q.Prime → q∈seqList n) → (∀p∈P,p.Prime ∧ B< p^3 ∧ p^2≤ B ∧ (0< p^2 ∧ p^2∉seqList n ∧ ∀i:ℕ,1≤ i → i≤ min (p^2) (seqList n).length → Nat.Coprime (p^2) ((seqList n).getD (i-1) 0))) → 2*k≤ P.card+1 → ∀i< k,1< a (n+i+1) ∧ ¬(a (n+i+1)).Prime :=
  quantitative_bounds.2.2.2.2.2.2.2.2.2.1

theorem sufficient_conditions : (∃s:ℕ,1≤ s ∧ ∀i< 3,1< a (s+i) ∧ ¬(a (s+i)).Prime) → (∀k:ℕ,3≤ k → (∃s:ℕ,1≤ s ∧ ∀i< k,1< a (s+i) ∧ ¬(a (s+i)).Prime) → ∃n B:ℕ,∃P:Finset ℕ,(1∈seqList n ∧ ∀q≤ B,q.Prime → q∈seqList n) ∧ (∀p∈P,p.Prime ∧ B< p^3 ∧ p^2≤ B ∧ (0< p^2 ∧ p^2∉seqList n ∧ ∀i:ℕ,1≤ i → i≤ min (p^2) (seqList n).length → Nat.Coprime (p^2) ((seqList n).getD (i-1) 0))) ∧ 2*(k+1)≤ P.card+1) → type_of% @OMA.S_oeis_a379810.main :=
  quantitative_bounds.2.2.2.2.2.2.2.2.2.2

end ParallelCooldown

namespace OMA.R_oeis_a379810_R1
open OMA.S_oeis_a379810 Nat Finset

/-- An initial witness for Sloane’s three-term question. -/
def H1 : Prop := (∃s:ℕ,1≤ s ∧ ∀i< 3,1< a (s+i) ∧ ¬(a (s+i)).Prime)

/-- After a length-k witness is known, some finite prefix has a large pool of eligible prime squares. -/
def H2 : Prop := ∀k:ℕ,3≤ k → (∃s:ℕ,1≤ s ∧ ∀i< k,1< a (s+i) ∧ ¬(a (s+i)).Prime) → ∃n B:ℕ,∃P:Finset ℕ,(1∈seqList n ∧ ∀q≤ B,q.Prime → q∈seqList n) ∧ (∀p∈P,p.Prime ∧ B< p^3 ∧ p^2≤ B ∧ (0< p^2 ∧ p^2∉seqList n ∧ ∀i:ℕ,1≤ i → i≤ min (p^2) (seqList n).length → Nat.Coprime (p^2) ((seqList n).getD (i-1) 0))) ∧ 2*(k+1)≤ P.card+1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379810.main := ParallelCooldown.sufficient_conditions

end OMA.R_oeis_a379810_R1
