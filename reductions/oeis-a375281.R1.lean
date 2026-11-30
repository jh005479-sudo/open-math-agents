import OMAStatements.S_oeis_a375281

/-!
# Quantitative first prime divisors in the primorial adjacency sequence

David James Sycamore introduced https://oeis.org/A375281 in 2024 and
conjectured that this greedy sequence is a permutation with its primes
in increasing order. Michael De Vlieger observed that entries with a
fixed set of prime factors occur in increasing numerical order. We
formalize that observation and characterize full coverage by recurrence
of any one such set. For two fixed supports a sufficiently large full
primorial support is compatible with both. Infinitely many occurrences
of the first support force every positive power of that primorial to
appear, which in turn forces every specified entry on the other side.

Every prime q occurs as a divisor by zero-based index primorial(q).
At its first appearance, let S be the preceding entry's prime factors,
let D be the primes up to q omitted by S, and let d be their product.
The new term is d unless |D|=|S|, in which case it is d times the
least prime factor of the preceding entry. Indeed, any possible first
q-multiple contains D; if another prime is necessary for the change
of cardinality, the cheapest choice is the least member of S. The
first q-multiple divides primorial(q), so is squarefree; every smaller
prime has appeared as a divisor strictly earlier.

There is a q-multiple between B and B+primorial(q)*2^B+1 inclusive.
Among the B+1 candidates primorial(q)*2^t for 0<=t<=B, one is fresh
at time B. If both ends of a pair omit q, all their prime divisors
are below q, so the candidate is admissible. A long gap would then
hold too many distinct positive entries below a common bound. Every
squarefree m divides arbitrarily late adjacent products.

An out-of-order prime q can occur only after a term divisible by
every smaller prime, missing q itself, and containing a prime greater
than q. The reduction leaves the case where q fills such an internal
gap, together with recurrence of a single set of prime factors.
The permutation and ordering of the prime values remain open.
-/

namespace ParallelPrimorial
open OMA.S_oeis_a375281 Nat Finset

theorem adjacency {x y : ℕ} (xp : 0< x) (yp : 0< y) :
    Adj x y ↔ x.primeFactors.card≠y.primeFactors.card ∧
      ∃k : ℕ,x.primeFactors ∪ y.primeFactors = primesLE k := by
  unfold Adj rad
  rw [Nat.primeFactors_mul xp.ne' yp.ne']
  refine and_congr_right fun _ => exists_congr fun k => ?_
  constructor
  · intro h
    have e := congrArg Nat.primeFactors h
    rwa [Nat.primeFactors_prod (fun p hp => (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors),primeFactors_primorial] at e
  · intro h
    rw [h,primorial_eq_prod_primesLE]

theorem far {x p : ℕ} (xp : 0< x) (pp : p.Prime) (lt : x< p) : Adj x (primorial p) := by
  have sub : x.primeFactors ⊆ primesLE p := by
    intro r hr
    exact mem_primesLE.mpr ⟨(le_of_mem_primeFactors hr).trans lt.le,prime_of_mem_primeFactors hr⟩
  have proper : x.primeFactors ⊂ primesLE p := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
    intro e
    have key : p ∈ x.primeFactors := e ▸ mem_primesLE.mpr ⟨le_rfl,pp⟩
    exact (not_le_of_gt lt) (le_of_mem_primeFactors key)⟩
  rw [adjacency xp (primorial_pos p),primeFactors_primorial]
  exact ⟨(card_lt_card proper).ne,⟨p,Finset.union_eq_right.mpr sub⟩⟩

theorem local_le {a : ℕ→ℕ} (lex : IsLexEarliest a) (n x : ℕ) (xp : 0< x)
    (fresh : ∀i< n, a i≠x) (prev : ∀i, i+1=n → Adj (a i) x) : a n≤ x := by
  let jump (k : ℕ) := primorial (Classical.choose (Nat.exists_infinite_primes (k+1)))
  have jump_gt (k : ℕ) : k< jump k :=
    lt_of_lt_of_le (Classical.choose_spec (Nat.exists_infinite_primes (k+1))).1 le_primorial_self
  have jump_adj {u k : ℕ} (up : 0< u) (uk : u≤ k) : Adj u (jump k) :=
    far up (Classical.choose_spec (Nat.exists_infinite_primes (k+1))).2
      (lt_of_le_of_lt uk (Classical.choose_spec (Nat.exists_infinite_primes (k+1))).1)
  let tower (m k : ℕ) := jump^[k] m
  have nextTower (m k : ℕ) : tower m (k+1)=jump (tower m k) := Function.iterate_succ_apply' _ _ _
  have tower_mono (m : ℕ) : StrictMono (tower m) :=
    strictMono_nat_of_lt_succ (fun k => (nextTower m k).symm ▸ jump_gt _)
  let B := max x ((range n).sup a)
  let f (i:ℕ) := if i< n then a i else if i=n then x else tower B (i-n)
  have bpos : 0< B := lt_of_lt_of_le xp (le_max_left _ _)
  have sep (i) (hi : i< n) : a i≤ B := (Finset.le_sup (mem_range.mpr hi)).trans (le_max_right _ _)
  have head (i) (hi : i< n) : f i=a i := if_pos hi
  have mid : f n=x := by simp [f]
  have tail (i) (hi : n< i) : f i=tower B (i-n) := by simp [f,show ¬i< n by omega,hi.ne']
  have top (i) (hi : n< i) : B< f i := by
    rw [tail i hi]
    exact tower_mono B (show 0< i-n by omega)
  have left (i) (hi : i≤ n) : f i≤ B := by
    rcases eq_or_lt_of_le hi with rfl|lt
    · rw [mid];exact le_max_left _ _
    · rw [head _ lt];exact sep _ lt
  have pos (i) : 0< f i := by
    rcases lt_trichotomy i n with lt|rfl|gt
    · rw [head _ lt];exact lex.1.1 i
    · simpa only [mid] using xp
    · exact bpos.trans (top _ gt)
  have diff (i j:ℕ) (lt:i< j) : f i≠f j := by
    by_cases jn : j< n
    · rw [head _ (by omega),head _ jn]
      exact fun e => lt.ne (lex.1.2.1 e)
    by_cases eqn : j=n
    · subst j
      rw [head _ lt,mid]
      exact fresh i lt
    have jgt : n< j := by omega
    by_cases in_ : i≤ n
    · exact (lt_of_le_of_lt (left _ in_) (top _ jgt)).ne
    · rw [tail _ (by omega),tail _ jgt]
      exact (tower_mono B (show i-n< j-n by omega)).ne
  have full : Valid f := by
    refine ⟨pos,(fun {i j} e => by rcases lt_trichotomy i j with h|h|h;exact False.elim (diff _ _ h e);exact h;exact False.elim (diff _ _ h e.symm)),?_⟩
    intro i
    rcases lt_trichotomy (i+1) n with h|h|h
    · rw [head _ (by omega),head _ h];exact lex.1.2.2 i
    · rw [head _ (by omega),h,mid];exact prev i h
    · by_cases eqn : i=n
      · subst i;rw [mid,tail _ h];simp only [Nat.add_sub_cancel_left,nextTower]
        change Adj x (jump B)
        exact jump_adj xp (le_max_left _ _)
      · have gt : n< i := by omega
        rw [tail _ gt,tail _ h,show i+1-n=(i-n)+1 by omega,nextTower]
        exact jump_adj (by simpa only [tail _ gt] using pos i) le_rfl
  rw [lex.2 n]
  exact Nat.sInf_le ⟨f,full,head,mid⟩

theorem start {a : ℕ→ℕ} (lex : IsLexEarliest a) : a 0=1 := by
  have h := local_le lex 0 1 (by decide) (by omega) (by omega)
  have := lex.1.1 0
  omega

theorem escapes {a : ℕ→ℕ} (inj : Function.Injective a) (x:ℕ) : ∃N : ℕ,∀i≥ N,x< a i := by
  have f : {i:ℕ | a i≤ x}.Finite := (Set.finite_Iic x).preimage inj.injOn
  obtain ⟨K,hK⟩ := f.bddAbove
  refine ⟨K+1,?_⟩
  intro i hi
  by_contra! bad
  exact (by have := hK (show i ∈ {i:ℕ | a i≤ x} from bad);omega)

theorem equivalent_support {x y w : ℕ} (xp:0< x) (yp:0< y) (wp:0< w)
    (e:x.primeFactors=y.primeFactors) : Adj x w ↔ Adj y w := by
  rw [adjacency xp wp,adjacency yp wp,e]

theorem symmetric {x y : ℕ} (xp : 0< x) (yp : 0< y) : Adj x y ↔ Adj y x := by
  rw [adjacency xp yp,adjacency yp xp,Finset.union_comm,ne_comm]

theorem frequent_neighbor {a : ℕ→ℕ} (lex : IsLexEarliest a) {x : ℕ} (xp : 0< x)
    (freq : ∀B : ℕ,∃i≥ B,Adj (a i) x) : ∃j,a j=x := by
  by_contra! gone
  obtain ⟨B,big⟩ := escapes lex.1.2.1 x
  obtain ⟨i,ib,hit⟩ := freq B
  have le := local_le lex (i+1) x xp (fun j _ => gone j) (by
    rintro j e
    have ji : j=i := by omega
    simpa only [ji] using hit)
  have := big (i+1) (by omega)
  omega

theorem initial_support {x z k : ℕ} (xp : 0< x) (zp : 0< z)
    (eqn : z.primeFactors=primesLE k) (proper : x.primeFactors⊂primesLE k) : Adj x z := by
  rw [adjacency xp zp,eqn]
  exact ⟨(card_lt_card proper).ne,⟨k,union_eq_right.mpr (Finset.ssubset_iff_subset_ne.mp proper).1⟩⟩

theorem big_cutoff {x p : ℕ} (pp : p.Prime) (lt:x< p) : x.primeFactors ⊂ primesLE p := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun r hr => mem_primesLE.mpr ⟨(le_of_mem_primeFactors hr).trans lt.le,prime_of_mem_primeFactors hr⟩,?_⟩
  intro eqn
  have h : p∈x.primeFactors := eqn ▸ mem_primesLE.mpr ⟨le_rfl,pp⟩
  have := le_of_mem_primeFactors h
  omega

theorem one_lineage_iff {a : ℕ→ℕ} (lex : IsLexEarliest a) :
    (∀m:ℕ,1≤ m → ∃i,a i=m) ↔
      ∃x:ℕ,0< x ∧ ∀B:ℕ,∃i≥ B,(a i).primeFactors=x.primeFactors := by
  constructor
  · intro cover
    refine ⟨2,by decide,?_⟩
    intro B
    let M := (range B).sup a
    obtain ⟨i,eqn⟩ := cover (2^(M+1)) (Nat.one_le_pow _ _ (by decide))
    have lg : M<2^(M+1) := by have := (Nat.lt_two_pow_self : M+1<2^(M+1));omega
    have ib : B≤ i := by
      by_contra! small
      have val : a i≤ M := Finset.le_sup (mem_range.mpr small)
      omega
    exact ⟨i,ib,by rw [eqn,Nat.primeFactors_pow _ (by omega : M+1≠0)]⟩
  · rintro ⟨x,xp,rec⟩ m mp
    obtain ⟨p,pl,pp⟩ := Nat.exists_infinite_primes (max x m+1)
    let K := primorial p
    have kpos : 0< K := primorial_pos _
    have kbig : 1< K := (show 1< p from pp.one_lt).trans_le le_primorial_self
    have mark (t : ℕ) : (K^(t+1)).primeFactors=primesLE p := by
      rw [Nat.primeFactors_pow _ (by omega : t+1≠0)]
      exact primeFactors_primorial _
    have visit (t : ℕ) : ∃i,a i=K^(t+1) := by
      apply frequent_neighbor lex (pow_pos kpos _)
      intro B
      obtain ⟨i,ib,eqn⟩ := rec B
      refine ⟨i,ib,(equivalent_support (lex.1.1 i) xp (pow_pos kpos _) eqn).mpr ?_⟩
      exact initial_support xp (pow_pos kpos _) (mark t) (big_cutoff pp (by omega))
    apply frequent_neighbor lex mp
    intro B
    let M := (range B).sup a
    obtain ⟨i,eqn⟩ := visit M
    have largest : M< K^(M+1) := by
      exact (Nat.lt_succ_self M).trans ((Nat.lt_two_pow_self : M+1<2^(M+1)).trans_le (Nat.pow_le_pow_left (show 2≤K from kbig) _))
    have ib : B≤ i := by
      by_contra! small
      have val : a i≤ M := Finset.le_sup (mem_range.mpr small)
      omega
    refine ⟨i,ib,(symmetric (lex.1.1 i) mp).mpr ?_⟩
    apply initial_support mp (lex.1.1 i) (by rw [eqn,mark]) (big_cutoff pp (by omega))

theorem lineage_order {a : ℕ→ℕ} (lex:IsLexEarliest a) {n x : ℕ}
    (xp:0< x) (lt:x< a n) (eqn:x.primeFactors=(a n).primeFactors) :
    ∃j< n,a j=x := by
  by_contra! none
  have le := local_le lex n x xp none (by
    rintro j rfl
    rw [symmetric (lex.1.1 j) xp,equivalent_support xp (lex.1.1 (j+1)) (lex.1.1 j) eqn,
      symmetric (lex.1.1 (j+1)) (lex.1.1 j)]
    exact lex.1.2.2 j)
  omega

theorem smooth_pair {x y q : ℕ} (xp : 0< x) (yp : 0< y) (pp : q.Prime)
    (adj : Adj x y) (nx : ¬q∣x) (ny : ¬q∣y) :
    x.primeFactors ⊂ primesLE q ∧ y.primeFactors ⊂ primesLE q := by
  obtain ⟨_,k,eqn⟩ := (adjacency xp yp).mp adj
  have qout : q∉x.primeFactors ∪ y.primeFactors := by
    simp only [mem_union,not_or]
    exact ⟨fun h => nx (dvd_of_mem_primeFactors h),fun h => ny (dvd_of_mem_primeFactors h)⟩
  rw [eqn] at qout
  have below : k< q := by by_contra! large;exact qout (mem_primesLE.mpr ⟨large,pp⟩)
  have small (S : Finset ℕ) (sub : S⊆primesLE k) : S⊂primesLE q := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun p hp => ?_,?_⟩
    · obtain ⟨pl,pp⟩ := mem_primesLE.mp (sub hp)
      exact mem_primesLE.mpr ⟨pl.trans below.le,pp⟩
    · intro e
      exact qout (sub (e ▸ mem_primesLE.mpr ⟨le_rfl,pp⟩))
  rw [←eqn] at small
  exact ⟨small _ subset_union_left,small _ subset_union_right⟩

theorem deadline {a : ℕ→ℕ} (lex:IsLexEarliest a) {q z : ℕ} (pp:q.Prime) (zp:0< z)
    (shape:z.primeFactors=primesLE q) (B:ℕ) (pre:∀j< B,a j≠z) :
    ∃i≥ B,i≤ B+z+1 ∧ q∣a i := by
  classical
  by_contra! missing
  have qz : q∣z := dvd_of_mem_primeFactors (shape ▸ mem_primesLE.mpr ⟨le_rfl,pp⟩)
  have bound (i:ℕ) (ilo:B+1≤ i) (ihi:i≤ B+z+1) : a i≤ z := by
    apply local_le lex i z zp
    · intro j jlt eqn
      by_cases jb : j< B
      · exact pre j jb eqn
      · exact missing j (by omega) (by omega) (eqn ▸ qz)
    · rintro j rfl
      exact initial_support (lex.1.1 _) zp shape
        (smooth_pair (lex.1.1 _) (lex.1.1 _) pp (lex.1.2.2 j)
          (missing j (by omega) (by omega)) (missing (j+1) (by omega) ihi)).1
  have cnt := @card_le_card_of_injOn ℕ ℕ (Icc (B+1) (B+z+1)) (Icc 1 z) a
    (fun i hi => mem_Icc.mpr ⟨lex.1.1 _,bound i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2⟩) lex.1.2.1.injOn
  simp only [Nat.card_Icc] at cnt
  omega

theorem bounded_first {a : ℕ→ℕ} (lex:IsLexEarliest a) {q : ℕ} (pp:q.Prime) :
    ∃i≤ primorial q,q∣a i := by
  classical
  let z := primorial q
  have zp : 0< z := primorial_pos _
  have qz := pp.dvd_primorial
  by_contra! missing
  have bound (i : ℕ) (ih:i≤ z) : a i≤ z := by
    cases i with
    | zero => rw [start lex];exact zp
    | succ i =>
      apply local_le lex _ _ zp (fun j hj eqn => missing j (by omega) (eqn ▸ qz))
      intro j ej
      have eqn : j=i := by omega
      subst j
      exact initial_support (lex.1.1 _) zp (primeFactors_primorial q)
        (smooth_pair (lex.1.1 _) (lex.1.1 _) pp (lex.1.2.2 i)
          (missing i (by omega)) (missing (i+1) ih)).1
  have cnt := @card_le_card_of_injOn ℕ ℕ (range (z+1)) (Icc 1 z) a
    (fun i hi => mem_Icc.mpr ⟨lex.1.1 _,bound i (by have := mem_range.mp hi;omega)⟩) lex.1.2.1.injOn
  simp only [card_range,Nat.card_Icc] at cnt
  omega

theorem late_prime {a : ℕ→ℕ} (lex:IsLexEarliest a) {q : ℕ} (pp:q.Prime) (B:ℕ) :
    ∃i≥ B, i≤ B+(primorial q)^((range B).sup a+1)+1 ∧ q∣a i := by
  let M := (range B).sup a
  have big : M<(primorial q)^(M+1) := by
    exact (Nat.lt_succ_self M).trans ((Nat.lt_two_pow_self : M+1<2^(M+1)).trans_le (Nat.pow_le_pow_left (pp.two_le.trans le_primorial_self) _))
  apply deadline lex pp (pow_pos (primorial_pos _) _) (by rw [Nat.primeFactors_pow _ (by omega),primeFactors_primorial])
  intro j jb eqn
  have val : a j≤ M := Finset.le_sup (mem_range.mpr jb)
  change a j = (primorial q)^(M+1) at eqn
  omega

theorem joint_coverage {a : ℕ→ℕ} (lex:IsLexEarliest a) {m : ℕ} (sq:Squarefree m) (B:ℕ) :
    ∃i≥ B, m∣a i*a (i+1) := by
  obtain ⟨q,mq,pp⟩ := Nat.exists_infinite_primes m
  obtain ⟨i,ib,_,hit⟩ := late_prime lex pp B
  obtain ⟨_,k,eqn⟩ := (lex.1.2.2 i)
  have qdiv : q∣rad (a i*a (i+1)) := by
    apply Finset.dvd_prod_of_mem
    exact pp.mem_primeFactors (dvd_mul_of_dvd_left hit _) (Nat.mul_ne_zero (lex.1.1 _).ne' (lex.1.1 _).ne')
  rw [eqn] at qdiv
  have mk := mq.trans (pp.dvd_primorial_iff.mp qdiv)
  refine ⟨i,ib,?_⟩
  have pre := sq.dvd_primorial.trans (primorial_dvd_primorial mk)
  rw [←eqn] at pre
  exact pre.trans (Nat.prod_primeFactors_dvd _)

theorem first_shape {a : ℕ→ℕ} (lex:IsLexEarliest a) {n q : ℕ} (pp:q.Prime)
    (newq:∀j≤ n,¬q∣a j) (appears:q∣a (n+1)) :
    let S := (a n).primeFactors
    let D := primesLE q \ S
    let d := ∏p∈D,p
    a (n+1) = if D.card=S.card then d*(a n).minFac else d := by
  classical
  let S := (a n).primeFactors
  let D := primesLE q \ S
  let d := ∏p∈D,p
  let Y := (a (n+1)).primeFactors
  change a (n+1)=if D.card=S.card then d*(a n).minFac else d
  have sp : S⊂primesLE q := by
    cases n with
    | zero => simpa [S,start lex] using (big_cutoff (x:=1) pp pp.one_lt)
    | succ n => exact (smooth_pair (lex.1.1 _) (lex.1.1 _) pp (lex.1.2.2 n) (newq _ (by omega)) (newq _ le_rfl)).2
  have ss := (Finset.ssubset_iff_subset_ne.mp sp).1
  have qp : q∈D := mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨le_rfl,pp⟩,fun h => newq _ le_rfl (dvd_of_mem_primeFactors h)⟩
  have dpr (p) (hp:p∈D) : p.Prime := prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have dpos : 0< d := Finset.prod_pos (fun r hr => (dpr r hr).pos)
  have qr : q∈Y := pp.mem_primeFactors appears (lex.1.1 _).ne'
  obtain ⟨dif,k,uk⟩ := (adjacency (lex.1.1 _) (lex.1.1 _)).mp (lex.1.2.2 n)
  change S.card≠Y.card at dif
  change S∪Y=primesLE k at uk
  have qk : q≤ k := (mem_primesLE.mp (uk ▸ mem_union_right S qr)).1
  have dy : D⊆Y := by
    intro r hr
    obtain ⟨hq,hs⟩ := mem_sdiff.mp hr
    have rk := mem_primesLE.mpr ⟨(mem_primesLE.mp hq).1.trans qk,(mem_primesLE.mp hq).2⟩
    rw [←uk,mem_union] at rk
    exact rk.resolve_left hs
  have join : S∪D=primesLE q := by ext r;simp only [D,mem_union,mem_sdiff];grind
  have minimal (T : Finset ℕ) (good:∀p∈T,p.Prime) (qt:q∈T)
      (num:S.card≠T.card) (un:S∪T=primesLE q) : a (n+1)≤∏p∈T,p := by
    have val : 0<∏p∈T,p := Finset.prod_pos (fun p hp => (good p hp).pos)
    have qz : q∣∏p∈T,p := Finset.dvd_prod_of_mem _ qt
    apply local_le lex _ _ val (fun j hj e => newq j (by omega) (e ▸ qz))
    rintro j ej
    have ji : j=n := by omega
    rw [ji,adjacency (lex.1.1 _) val,Nat.primeFactors_prod good]
    exact ⟨num,⟨q,un⟩⟩
  have divides (T : Finset ℕ) (tgood:∀p∈T,p.Prime) (sub:T⊆Y) : (∏p∈T,p)∣a (n+1) := by
    have ft := Nat.primeFactors_prod tgood
    have relation : (∏p∈T,p).primeFactors⊆(a (n+1)).primeFactors := by rw [ft];exact sub
    have h := (Nat.prod_primeFactors_dvd_iff (n:=∏p∈T,p) (lex.1.1 (n+1)).ne').mpr relation
    rwa [ft] at h
  by_cases same : D.card=S.card
  · rw [if_pos same]
    have nz : a n≠1 := by
      intro one
      have s0 : S=∅ := by simp [S,one]
      have := Finset.card_pos.mpr ⟨q,qp⟩
      rw [s0,card_empty] at same
      omega
    let r := (a n).minFac
    have rp : r.Prime := minFac_prime nz
    have rm : r∈S := rp.mem_primeFactors (minFac_dvd _) (lex.1.1 _).ne'
    have rd : r∉D := fun h => (mem_sdiff.mp h).2 rm
    have good (t) (ht:t∈insert r D) : t.Prime := (mem_insert.mp ht).elim (fun e => e ▸ rp) (dpr t)
    have un : S∪insert r D=primesLE q := by rw [←join];ext t;simp only [mem_union,mem_insert];grind
    have up := minimal (insert r D) good (mem_insert_of_mem qp) (by rw [card_insert_of_notMem rd,same];omega) un
    rw [prod_insert rd] at up
    have extra : ∃t∈Y,t∉D := by
      by_contra! none
      exact dif (same ▸ congrArg Finset.card (Finset.Subset.antisymm dy none))
    obtain ⟨t,ty,td⟩ := extra
    have tp : t.Prime := prime_of_mem_primeFactors ty
    have rt : r≤ t := by
      by_cases le : t≤ q
      · have m : t∈S := by
          by_contra out
          exact td (mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨le,tp⟩,out⟩)
        exact minFac_le_of_dvd tp.two_le (dvd_of_mem_primeFactors m)
      · have := (mem_primesLE.mp (ss rm)).1;omega
    have goodT (z) (hz:z∈insert t D) : z.Prime := (mem_insert.mp hz).elim (fun e => e ▸ tp) (dpr z)
    have strong := divides (insert t D) goodT (Finset.insert_subset ty dy)
    rw [prod_insert td] at strong
    have lw := Nat.le_of_dvd (lex.1.1 _) strong
    change a (n+1)≤ r*d at up
    change t*d≤ a (n+1) at lw
    exact le_antisymm (by simpa [mul_comm] using up) (by change d*r≤_;nlinarith)
  · rw [if_neg same]
    exact le_antisymm (minimal D dpr qp (Ne.symm same) join) (Nat.le_of_dvd (lex.1.1 _) (divides D dpr dy))

theorem first_divides {a : ℕ→ℕ} (lex:IsLexEarliest a) {n q : ℕ} (pp:q.Prime)
    (newq:∀j≤ n,¬q∣a j) (appears:q∣a (n+1)) :
    a (n+1)∣primorial q := by
  classical
  let S := (a n).primeFactors
  let D := primesLE q \ S
  have sub : D⊆primesLE q := Finset.sdiff_subset
  have qin : q∈D := mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨le_rfl,pp⟩,fun h => newq _ le_rfl (dvd_of_mem_primeFactors h)⟩
  have ss : S⊆primesLE q := by
    cases n with
    | zero => simp [S,start lex]
    | succ n => exact (Finset.ssubset_iff_subset_ne.mp (smooth_pair (lex.1.1 _) (lex.1.1 _) pp (lex.1.2.2 n)
        (newq n (by omega)) (newq _ le_rfl)).2).1
  have eqn := first_shape lex pp newq appears
  change a (n+1)=(if D.card=S.card then (∏ p∈D,p)*(a n).minFac else ∏ p∈D,p) at eqn
  rw [eqn,primorial_eq_prod_primesLE]
  split_ifs with same
  · have n1 : a n≠1 := by
      intro one
      have s0 : S=∅ := by simp [S,one]
      have cnt := card_pos.mpr ⟨q,qin⟩
      rw [s0,card_empty] at same
      omega
    have mem : (a n).minFac∈S := (minFac_prime n1).mem_primeFactors (minFac_dvd _) (lex.1.1 _).ne'
    have absent : (a n).minFac∉D := fun h => (mem_sdiff.mp h).2 mem
    have inc : insert (a n).minFac D ⊆ primesLE q := insert_subset (ss mem) sub
    have div := Finset.prod_dvd_prod_of_subset _ _ id inc
    simpa only [prod_insert absent,id_eq,mul_comm] using div
  · exact Finset.prod_dvd_prod_of_subset _ _ id sub

theorem prior_prime {a : ℕ→ℕ} (lex:IsLexEarliest a) {i p q : ℕ} (pp:p.Prime) (qq:q.Prime)
    (pq:p< q) (div:q∣a i) : ∃j< i,p∣a j := by
  cases i with
  | zero =>
    rw [start lex] at div
    exact False.elim (qq.not_dvd_one div)
  | succ n =>
    by_contra! prior
    have P (j) (jn:j≤ n) : ¬p∣a j := prior j (by omega)
    obtain ⟨_,k,un⟩ := (adjacency (lex.1.1 _) (lex.1.1 _)).mp (lex.1.2.2 n)
    have member := qq.mem_primeFactors div (lex.1.1 _).ne'
    have qk := (mem_primesLE.mp (un ▸ mem_union_right _ member)).1
    have pin : p∈primesLE k := mem_primesLE.mpr ⟨pq.le.trans qk,pp⟩
    rw [←un,mem_union] at pin
    have present := (pin.resolve_left (fun h => P n le_rfl (dvd_of_mem_primeFactors h)))
    have all := first_divides lex pp P (dvd_of_mem_primeFactors present)
    have bad := qq.dvd_primorial_iff.mp (div.trans all)
    omega

theorem uniform_return {a : ℕ→ℕ} (lex:IsLexEarliest a) {q : ℕ} (pp:q.Prime) (B:ℕ) :
    ∃i≥ B,i≤ B+(primorial q)*2^B+1 ∧ q∣a i := by
  classical
  let K := primorial q
  have kp : 0< K := primorial_pos _
  let f := fun t : ℕ => K*2^t
  have fi : Function.Injective f := by
    intro u v e
    exact Nat.pow_right_injective (by decide : 2≤2) (Nat.eq_of_mul_eq_mul_left kp e)
  let A := (range B).image a
  let C := (range (B+1)).image f
  have ex : ∃z∈C,z∉A := by
    by_contra! none
    have cc := Finset.card_le_card (show C⊆A from none)
    change ((range (B+1)).image f).card≤((range B).image a).card at cc
    rw [card_image_of_injective _ fi,card_image_of_injective _ lex.1.2.1,card_range,card_range] at cc
    omega
  obtain ⟨z,hz,gone⟩ := ex
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  have tb : t≤ B := by have := mem_range.mp ht;omega
  have fpos : 0< f t := by dsimp [f];positivity
  have radK : (f t).primeFactors = primesLE q := by
    rw [show f t=K*2^t from rfl,Nat.primeFactors_mul kp.ne' (by positivity),show K.primeFactors=primesLE q from primeFactors_primorial q]
    apply union_eq_left.mpr
    intro v mem
    by_cases zero:t=0
    · simp [zero] at mem
    · rw [Nat.primeFactors_pow _ zero,Nat.prime_two.primeFactors,mem_singleton] at mem
      simpa [mem] using (mem_primesLE.mpr ⟨pp.two_le,Nat.prime_two⟩ : 2∈primesLE q)
  have unseen (j) (jb:j< B) : a j≠f t := fun e => gone (mem_image.mpr ⟨j,mem_range.mpr jb,e⟩)
  obtain ⟨i,ib,ih,hit⟩ := deadline lex pp fpos radK B unseen
  have val : f t≤(primorial q)*2^B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) tb)
  exact ⟨i,ib,by omega,hit⟩

theorem hole_obstruction {a : ℕ→ℕ} (lex:IsLexEarliest a) {n p q : ℕ}
    (pp:p.Prime) (qq:q.Prime) (pq:p< q) (atq:a (n+1)=q)
    (miss:∀j≤ n,a j≠p) :
    (∀t:ℕ,t.Prime → t< q → t∣a n) ∧ ¬q∣a n ∧ ∃r:ℕ,r.Prime ∧ q< r ∧ r∣a n := by
  let S := (a n).primeFactors
  have st := (adjacency (lex.1.1 _) (lex.1.1 _)).mp (lex.1.2.2 n)
  rw [atq,qq.primeFactors] at st
  obtain ⟨diff,k,top⟩ := st
  change S.card≠({q}:Finset ℕ).card at diff
  change S∪{q}=primesLE k at top
  have qk : q≤ k := (mem_primesLE.mp (top ▸ mem_union_right _ (mem_singleton_self _))).1
  have small (t:ℕ) (tp:t.Prime) (tq:t< q) : t∈S := by
    have m : t∈primesLE k := mem_primesLE.mpr ⟨tq.le.trans qk,tp⟩
    rw [←top,mem_union,mem_singleton] at m
    exact m.resolve_right tq.ne
  have mp := small p pp pq
  have reject (h : ∃c:ℕ,S=primesLE c) : False := by
    obtain ⟨c,eqn⟩ := h
    have ad : Adj (a n) p := by
      rw [adjacency (lex.1.1 _) pp.pos,pp.primeFactors]
      refine ⟨by simpa only [card_singleton] using diff,⟨c,?_⟩⟩
      change S∪{p}=primesLE c
      simpa [Finset.union_singleton,Finset.insert_eq_of_mem mp] using eqn
    have comp := local_le lex (n+1) p pp.pos (fun j hj => miss j (by omega)) (by
      intro j h
      have ji : j=n := by omega
      simpa only [ji] using ad)
    omega
  have absent : q∉S := by
    intro h
    have eqn : S=primesLE k := by
      simpa [Finset.union_singleton,Finset.insert_eq_of_mem h] using top
    exact reject ⟨k,eqn⟩
  refine ⟨fun t tp tq => dvd_of_mem_primeFactors (small t tp tq),
    fun h => absent (qq.mem_primeFactors h (lex.1.1 _).ne'),?_⟩
  by_contra! no
  apply reject
  refine ⟨q-1,?_⟩
  ext t
  constructor
  · intro ht
    have tp := prime_of_mem_primeFactors ht
    have dv := dvd_of_mem_primeFactors ht
    have le : t≤ q := by by_contra! larger;exact no t tp larger dv
    have neq : t≠q := fun e => absent (e ▸ ht)
    exact mem_primesLE.mpr ⟨by omega,tp⟩
  · intro h
    obtain ⟨lt,tp⟩ := mem_primesLE.mp h
    exact small t tp (by have := qq.two_le;omega)

theorem finish
    (h₁ : ∀a : ℕ→ℕ, IsLexEarliest a →
      ∃x : ℕ,0< x ∧ ∀B : ℕ,∃i≥ B,(a i).primeFactors=x.primeFactors)
    (h₂ : ∀a : ℕ→ℕ, IsLexEarliest a → ∀n q : ℕ, q.Prime → a (n+1)=q →
      ¬q∣a n → (∃r : ℕ,r.Prime ∧ q< r ∧ r∣a n) →
      ∀p : ℕ,p.Prime → p< q → ∃j≤ n,a j=p) :
    type_of% @OMA.S_oeis_a375281.main := by
  intro a lex
  refine ⟨(one_lineage_iff lex).mpr (h₁ a lex),?_⟩
  intro i j pi pj lt
  cases j with
  | zero => rw [start lex] at pj;exact False.elim (Nat.not_prime_one pj)
  | succ n =>
    by_contra! bad
    have miss (t:ℕ) (tn:t≤ n) : a t≠a i := by
      intro e
      have ti := lex.1.2.1 e
      omega
    obtain ⟨_,hole,large⟩ := hole_obstruction lex pi pj lt rfl miss
    obtain ⟨t,tn,e⟩ := h₂ a lex n _ pj rfl hole large _ pi lt
    exact miss t tn e

end ParallelPrimorial

namespace OMA.R_oeis_a375281_R1
open OMA.S_oeis_a375281 ParallelPrimorial Nat

def H1 : Prop := ∀a : ℕ→ℕ, IsLexEarliest a →
  ∃x : ℕ, 0< x ∧ ∀B : ℕ, ∃i≥ B, (a i).primeFactors=x.primeFactors

def H2 : Prop := ∀a : ℕ→ℕ, IsLexEarliest a → ∀n q : ℕ, q.Prime → a (n+1)=q →
  ¬q∣a n → (∃r : ℕ, r.Prime ∧ q< r ∧ r∣a n) →
  ∀p : ℕ, p.Prime → p< q → ∃j≤ n, a j=p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375281.main :=
  finish

end OMA.R_oeis_a375281_R1
