import OMAStatements.S_oeis_a285493

/-!
# Completion and lexicographic attainment for the greedy Costas sequence

Peter Kagey's A285493 asks whether the least locally admissible choices form
a permutation of the positive integers. Every finite positive injective prefix
with distinct pair midpoints extends to a genuine infinite Costas permutation.
Given a prefix of length k and an unused value m, one may prescribe m at
any subsequent index j at least 2k. Consequently the greedy sequence is the
lexicographic lower bound approached by these permutations on every finite
prefix. It hits every positive integer exactly when a least permutation
actually exists.

The construction alternates filling missing first and second coordinates.
We choose the other coordinate beyond twice the previous maximum, which
separates new pair sums from all old pair sums. K. Drakakis gave related
infinite Costas constructions in “On Costas Sets and Costas Clouds” (2009)
and “On the Existence of Infinite Size Costas Arrays Configurations of
Nonattacking Queens on the Chessboard” (2010), https://doi.org/10.1155/2010/897196 .
The present formulation includes arbitrary prescribed prefixes and the exact
placement bound used for the registered greedy sequence.

A separate counting argument gives a(k+1) ≤ k+1+⌊k²/4⌋. A rejection on
column k+1 from an earlier pair is indexed by positive horizontal distances
u ≤ v, u+v ≤ k, of which there are ⌊k²/4⌋.

There is also an unconditional sparsity bound for the graph of any sequence
with distinct pair midpoints. In every interval of length N, the points within
a fixed-width strip of integer slope have distinct nonzero displacement vectors,
of which the enclosing difference rectangle contains only O(N). Thus the
strip contains O(√N) points, uniformly in the horizontal and vertical shifts.
In particular the fixed points have upper Banach density zero.
-/

namespace ParallelA285493

open OMA.S_oeis_a285493 Finset
open scoped BigOperators Classical

set_option maxHeartbeats 1000000 in
theorem costas_facts :
    (∃ a : ℕ→ℕ,Spec a) ∧
    (∀ (a : ℕ→ℕ) (k : ℕ),(∀ i,0 < i → i ≤ k → 0 < a i) →
        (∀ i,0 < i → i ≤ k → ∀ j,0 < j → j ≤ k → a i=a j → i=j) → Good k a →
        ∃ f : ℕ→ℕ,(Set.BijOn f {i : ℕ | 0 < i} {i : ℕ | 0 < i} ∧ ∀ n,Good n f) ∧ ∀ i,0 < i → i ≤ k → f i=a i) ∧
    (∀ (a : ℕ→ℕ) (k : ℕ),(∀ i,0 < i → i ≤ k → 0 < a i) →
        (∀ i,0 < i → i ≤ k → ∀ j,0 < j → j ≤ k → a i=a j → i=j) → Good k a →
        ∀ j m : ℕ,k < j → 2*k ≤ j → 0 < m →
        (∀ i,0 < i → i ≤ k → a i ≠ m) → ∃ f : ℕ→ℕ,(Set.BijOn f {i : ℕ | 0 < i} {i : ℕ | 0 < i} ∧ ∀ n,Good n f) ∧ f j=m ∧ ∀ i,0 < i → i ≤ k → f i=a i) ∧
    (∀ a : ℕ→ℕ,Spec a → ∃ F : ℕ→ℕ→ℕ,∀ k,(Set.BijOn (F k) {i : ℕ | 0 < i} {i : ℕ | 0 < i} ∧ ∀ n,Good n (F k)) ∧ ∀ i,0 < i → i ≤ k → F k i=a i) ∧
    (∀ (a : ℕ→ℕ) (F : ℕ→ℕ→ℕ),(∀ k i,0 < i → i ≤ k → F k i=a i) → ∀ v : ℕ,
        ((∃ i,0 < i ∧ a i=v) ↔ ∃ K,∀ k ≥ K,∃ j,0 < j ∧ j ≤ K ∧ F k j=v) ∧
        ((¬∃ i,0 < i ∧ a i=v) ↔ ∀ k j,0 < j → F k j=v → k < j)) ∧
    (∀ a b : ℕ→ℕ,Spec a → ((∀ i,0 < i → 0 < b i) ∧ Set.InjOn b {i : ℕ | 0 < i} ∧ ∀ n,Good n b) → ¬(∃ n : ℕ,0 < n ∧ b n < a n ∧ ∀ i,0 < i → i < n → b i=a i)) ∧
    (∀ a : ℕ→ℕ,Spec a → (Set.BijOn a {i : ℕ | 0 < i} {i : ℕ | 0 < i} ↔
        ∃ b : ℕ→ℕ,(Set.BijOn b {i : ℕ | 0 < i} {i : ℕ | 0 < i} ∧ ∀ n,Good n b) ∧ ∀ c : ℕ→ℕ,(Set.BijOn c {i : ℕ | 0 < i} {i : ℕ | 0 < i} ∧ ∀ n,Good n c) → ¬(∃ n : ℕ,0 < n ∧ c n < b n ∧ ∀ i,0 < i → i < n → c i=b i))) ∧
    (∀ a : ℕ→ℕ,Spec a → ∀ k : ℕ,a (k+1) ≤ k+1+(k/2)*(k-k/2)) ∧
    (∀ a : ℕ→ℕ,(∀ n,Good n a) → ∀ (t B : ℤ) (W A N : ℕ),
        ((Ico A (A+N)).filter (fun i => 0 < i ∧ B ≤ (a i:ℤ)-t*i ∧ (a i:ℤ)-t*i ≤ B+W)).card^2 ≤ (2*N+1)*(2*W+1)+N) ∧
    (∀ a : ℕ→ℕ,(∀ n,Good n a) → ∀ (t : ℤ) (W : ℕ) (ε : ℝ),0 < ε →
        ∃ K : ℕ,∀ (B : ℤ) (A N : ℕ),K ≤ N → (((Ico A (A+N)).filter (fun i => 0 < i ∧ B ≤ (a i:ℤ)-t*i ∧ (a i:ℤ)-t*i ≤ B+W)).card:ℝ)/(N:ℝ) < ε) ∧
    ((type_of% @OMA.S_oeis_a285493.main) ↔ (∃ b : ℕ→ℕ,((∀ i,0 < i → 0 < b i) ∧ Set.InjOn b {i : ℕ | 0 < i} ∧ ∀ n,Good n b) ∧
        (∀ v : ℕ,0 < v → Even v → ∃ i,0 < i ∧ b i=v) ∧ ∀ c : ℕ→ℕ,((∀ i,0 < i → 0 < c i) ∧ Set.InjOn c {i : ℕ | 0 < i} ∧ ∀ n,Good n c) →
        (∀ v : ℕ,0 < v → Even v → ∃ i,0 < i ∧ c i=v) → ¬(∃ n : ℕ,0 < n ∧ c n < b n ∧ ∀ i,0 < i → i < n → c i=b i)) ∧ (∃ b : ℕ→ℕ,((∀ i,0 < i → 0 < b i) ∧ Set.InjOn b {i : ℕ | 0 < i} ∧ ∀ n,Good n b) ∧
        (∀ v : ℕ,0 < v → Odd v → ∃ i,0 < i ∧ b i=v) ∧ ∀ c : ℕ→ℕ,((∀ i,0 < i → 0 < c i) ∧ Set.InjOn c {i : ℕ | 0 < i} ∧ ∀ n,Good n c) →
        (∀ v : ℕ,0 < v → Odd v → ∃ i,0 < i ∧ c i=v) → ¬(∃ n : ℕ,0 < n ∧ c n < b n ∧ ∀ i,0 < i → i < n → c i=b i))) := by
  classical
  let sidon (S : Finset (ℕ×ℕ)) : Prop :=
    ∀ p∈S,∀ q∈S,∀ r∈S,∀ s∈S,p+q=r+s → (p=r ∧ q=s) ∨ (p=s ∧ q=r)

  let partialMap (S : Finset (ℕ×ℕ)) : Prop :=
    (∀ p∈S,0 < p.1 ∧ 0 < p.2) ∧ (∀ p∈S,∀ q∈S,p.1=q.1 → p=q) ∧
      (∀ p∈S,∀ q∈S,p.2=q.2 → p=q) ∧ sidon S

  have sidon_extend {S : Finset (ℕ×ℕ)} {z : ℕ×ℕ} (old : sidon S)
      (apart : ∀ q∈insert z S,∀ r∈S,∀ s∈S,z+q≠r+s) : sidon (insert z S) := by
    intro p hp q hq r hr s hs eq
    by_cases e : p=r
    · subst r;exact Or.inl ⟨rfl,add_left_cancel eq⟩
    by_cases f : p=s
    · subst s;rw [add_comm r p] at eq;exact Or.inr ⟨rfl,add_left_cancel eq⟩
    by_cases g : q=r
    · subst r;rw [add_comm q s] at eq;exact Or.inr ⟨add_right_cancel eq,rfl⟩
    by_cases h : q=s
    · subst s;exact Or.inl ⟨add_right_cancel eq,rfl⟩
    by_cases pz : p=z
    · subst p
      exact False.elim (apart q hq r (mem_of_mem_insert_of_ne hr (Ne.symm e)) s
        (mem_of_mem_insert_of_ne hs (Ne.symm f)) eq)
    by_cases qz : q=z
    · subst q
      rw [add_comm p z] at eq
      exact False.elim (apart p hp r (mem_of_mem_insert_of_ne hr (Ne.symm g)) s
        (mem_of_mem_insert_of_ne hs (Ne.symm h)) eq)
    have po:=mem_of_mem_insert_of_ne hp pz
    have qo:=mem_of_mem_insert_of_ne hq qz
    rcases mem_insert.mp hr with rz|ro
    · subst r;exact False.elim (apart s hs p po q qo eq.symm)
    rcases mem_insert.mp hs with sz|so
    · subst s;rw [add_comm r z] at eq;exact False.elim (apart r hr p po q qo eq.symm)
    exact old p po q qo r ro s so eq

  have coordinate_extend {S : Finset (ℕ×ℕ)} {z : ℕ×ℕ} (f : (ℕ×ℕ)→ℕ)
      (inj : ∀ p∈S,∀ q∈S,f p=f q → p=q) (fresh : ∀ p∈S,f p≠f z) :
      ∀ p∈insert z S,∀ q∈insert z S,f p=f q → p=q := by
    intro p hp q hq eq
    rcases mem_insert.mp hp with rfl|po <;> rcases mem_insert.mp hq with rfl|qo
    · rfl
    · exact False.elim (fresh q qo eq.symm)
    · exact False.elim (fresh p po eq)
    · exact inj _ po _ qo eq

  have add_point {S : Finset (ℕ×ℕ)} {z : ℕ×ℕ} (good : partialMap S)
      (pos : 0 < z.1 ∧ 0 < z.2)
      (xnew : ∀ p∈S,p.1≠z.1) (ynew : ∀ p∈S,p.2≠z.2)
      (apart : (∀ p∈S,2*p.1 < z.1) ∨ ∀ p∈S,2*p.2 < z.2) : partialMap (insert z S) := by
    refine ⟨?_,coordinate_extend Prod.fst good.2.1 xnew,
      coordinate_extend Prod.snd good.2.2.1 ynew,sidon_extend good.2.2.2 ?_⟩
    · intro p hp;rcases mem_insert.mp hp with rfl|old
      · exact pos
      · exact good.1 _ old
    · intro q _ r hr s hs eq
      rcases apart with h|h
      · have a:=h r hr
        have b:=h s hs
        have e:=congrArg Prod.fst eq
        change z.1+q.1=r.1+s.1 at e
        omega
      · have a:=h r hr
        have b:=h s hs
        have e:=congrArg Prod.snd eq
        change z.2+q.2=r.2+s.2 at e
        omega

  let ensureX (S : Finset (ℕ×ℕ)) (i : ℕ) : Finset (ℕ×ℕ) :=
    if i∈S.image Prod.fst then S else insert (i,2*S.sup Prod.snd+1) S

  let ensureY (S : Finset (ℕ×ℕ)) (i : ℕ) : Finset (ℕ×ℕ) :=
    if i∈S.image Prod.snd then S else insert (2*S.sup Prod.fst+1,i) S

  have ensure_x (S : Finset (ℕ×ℕ)) (i : ℕ) (pos : 0 < i) (good : partialMap S) :
      S⊆ensureX S i ∧ partialMap (ensureX S i) ∧ ∃ p∈ensureX S i,p.1=i := by
    unfold ensureX
    split
    next has =>
      have h : i∈S.image Prod.fst:=has
      exact ⟨Subset.rfl,good,mem_image.mp h⟩
    next absent =>
      have nh : i∉S.image Prod.fst:=absent
      have high (p : ℕ×ℕ) (hp : p∈S) : p.2 ≤ S.sup Prod.snd:=le_sup hp
      refine ⟨subset_insert ..,add_point good ⟨pos,by omega⟩ ?_ ?_ (Or.inr ?_),_,mem_insert_self ..,rfl⟩
      · intro p hp eq;exact nh (mem_image.mpr ⟨p,hp,eq⟩)
      · intro p hp;have:=high p hp;change p.2≠2*S.sup Prod.snd+1;omega
      · intro p hp;have:=high p hp;change 2*p.2 < 2*S.sup Prod.snd+1;omega

  have ensure_y (S : Finset (ℕ×ℕ)) (i : ℕ) (pos : 0 < i) (good : partialMap S) :
      S⊆ensureY S i ∧ partialMap (ensureY S i) ∧ ∃ p∈ensureY S i,p.2=i := by
    unfold ensureY
    split
    next has =>
      have h : i∈S.image Prod.snd:=has
      exact ⟨Subset.rfl,good,mem_image.mp h⟩
    next absent =>
      have nh : i∉S.image Prod.snd:=absent
      have high (p : ℕ×ℕ) (hp : p∈S) : p.1 ≤ S.sup Prod.fst:=le_sup hp
      refine ⟨subset_insert ..,add_point good ⟨by omega,pos⟩ ?_ ?_ (Or.inl ?_),_,mem_insert_self ..,rfl⟩
      · intro p hp;have:=high p hp;change p.1≠2*S.sup Prod.fst+1;omega
      · intro p hp eq;exact nh (mem_image.mpr ⟨p,hp,eq⟩)
      · intro p hp;have:=high p hp;change 2*p.1 < 2*S.sup Prod.fst+1;omega

  let complete (f : ℕ→ℕ) : Prop :=
    Set.BijOn f {i | 0 < i} {v | 0 < v} ∧ ∀ n,Good n f

  have extend_all (S : Finset (ℕ×ℕ)) (okay : partialMap S) :
      ∃ f : ℕ→ℕ,complete f ∧ ∀ p∈S,f p.1=p.2 := by
    let L : ℕ → Finset (ℕ×ℕ):=Nat.rec S (fun k t => ensureY (ensureX t (k+1)) (k+1))
    have good (k : ℕ) : partialMap (L k) := by
      induction k with
      | zero => exact okay
      | succ k ih => exact (ensure_y _ _ (by omega) (ensure_x _ _ (by omega) ih).2.1).2.1
    have mono : Monotone L := by
      apply monotone_nat_of_le_succ;intro k
      have x:=ensure_x _ (k+1) (by omega) (good k)
      exact x.1.trans (ensure_y _ _ (by omega) x.2.1).1
    let U : Set (ℕ×ℕ):={p|∃ k,p∈L k}
    have pair {p q : ℕ×ℕ} (a : p∈U) (b : q∈U) : ∃ k,p∈L k ∧ q∈L k := by
      obtain ⟨i,hi⟩:=a
      obtain ⟨j,hj⟩:=b
      exact ⟨max i j,mono (le_max_left ..) hi,mono (le_max_right ..) hj⟩
    have pointAt (i : ℕ) (pos : 0 < i) : ∃ v,(i,v)∈U := by
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      have x:=ensure_x _ (j+1) (by omega) (good j)
      obtain ⟨p,hp,eq⟩:=x.2.2
      refine ⟨p.2,j+1,?_⟩
      have mem : p∈L (j+1):=(ensure_y _ _ (by omega) x.2.1).1 hp
      have point : (j+1,p.2)=p:=Prod.ext eq.symm rfl
      rw [point];exact mem
    have atValue (v : ℕ) (pos : 0 < v) : ∃ i,(i,v)∈U := by
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      have x:=ensure_x _ (j+1) (by omega) (good j)
      obtain ⟨p,hp,eq⟩:=(ensure_y _ _ (by omega) x.2.1).2.2
      have point : (p.1,j+1)=p:=Prod.ext rfl eq.symm
      exact ⟨p.1,j+1,by rw [point];exact hp⟩
    let f:=fun i : ℕ => if hi : 0 < i then (pointAt i hi).choose else 0
    have graph (i : ℕ) (hi : 0 < i) : (i,f i)∈U:=by simpa only [f,dif_pos hi] using (pointAt i hi).choose_spec
    have unique {p q : ℕ×ℕ} (hp : p∈U) (hq : q∈U) (eq : p.1=q.1) : p=q := by
      obtain ⟨k,ha,hb⟩:=pair hp hq;exact (good k).2.1 p ha q hb eq
    have positive {p : ℕ×ℕ} (hp : p∈U) : 0 < p.1 ∧ 0 < p.2 := by
      obtain ⟨k,ha⟩:=hp;exact (good k).1 _ ha
    refine ⟨f,⟨⟨fun i hi => (positive (graph i hi)).2,?_,?_⟩,?_⟩,?_⟩
    · intro i hi j hj e
      obtain ⟨k,him,hjm⟩:=pair (graph i hi) (graph j hj)
      exact congrArg Prod.fst ((good k).2.2.1 _ him _ hjm e)
    · intro v hv
      obtain ⟨i,mem⟩:=atValue v hv
      have ip:=(positive mem).1
      exact ⟨i,ip,congrArg Prod.snd (unique (graph i ip) mem rfl)⟩
    · intro n i j r s ip _ jp _ rp _ sp _ h1 h2
      obtain ⟨k1,hi,hj⟩:=pair (graph i ip) (graph j jp)
      obtain ⟨k2,hr,hs⟩:=pair (graph r rp) (graph s sp)
      have eqs : (i,f i)+(j,f j)=(r,f r)+(s,f s):=Prod.ext h1 h2
      rcases (good (max k1 k2)).2.2.2 _ (mono (le_max_left ..) hi) _ (mono (le_max_left ..) hj)
        _ (mono (le_max_right ..) hr) _ (mono (le_max_right ..) hs) eqs with ⟨a,b⟩|⟨a,b⟩
      · exact Or.inl ⟨congrArg Prod.fst a,congrArg Prod.fst b⟩
      · exact Or.inr ⟨congrArg Prod.fst a,congrArg Prod.fst b⟩
    · intro p hp
      have mem : p∈U:=⟨0,hp⟩
      exact congrArg Prod.snd (unique (graph p.1 (positive mem).1) mem rfl)

  let seed (a : ℕ→ℕ) (k : ℕ) : Finset (ℕ×ℕ) :=
    (Icc 1 k).image (fun i => (i,a i))

  have seed_hit (a : ℕ→ℕ) (k i : ℕ) (hi : 0 < i) (ik : i ≤ k) : (i,a i)∈seed a k :=
    mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi,ik⟩,rfl⟩

  have seed_ok {a : ℕ→ℕ} {k : ℕ} (pos : ∀ i,0 < i → i ≤ k → 0 < a i)
      (inj : ∀ i,0 < i → i ≤ k → ∀ j,0 < j → j ≤ k → a i=a j → i=j)
      (ok : Good k a) : partialMap (seed a k) := by
    constructor
    · intro p hp;obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
      obtain ⟨l,u⟩:=mem_Icc.mp hi
      exact ⟨l,pos i l u⟩
    constructor
    · intro p hp q hq e
      obtain ⟨i,_,rfl⟩:=mem_image.mp hp
      obtain ⟨j,_,rfl⟩:=mem_image.mp hq
      change i=j at e;subst j;rfl
    constructor
    · intro p hp q hq e
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hq
      have e':=inj i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 e
      subst j;rfl
    · intro p hp q hq r hr s hs e
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hq
      obtain ⟨u,hu,rfl⟩:=mem_image.mp hr
      obtain ⟨v,hv,rfl⟩:=mem_image.mp hs
      rcases ok i j u v (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
        (mem_Icc.mp hu).1 (mem_Icc.mp hu).2 (mem_Icc.mp hv).1 (mem_Icc.mp hv).2
        (congrArg Prod.fst e) (congrArg Prod.snd e) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩

  have spec_legal {a : ℕ→ℕ} (hs : Spec a) :
      (∀ i,0 < i → 0 < a i) ∧ Set.InjOn a {n | 0 < n} ∧ ∀ n,Good n a := by
    refine ⟨fun i hi => (hs i hi).1,?_,?_⟩
    · intro i hi j hj e
      rcases lt_trichotomy i j with lt|eq|gt
      · exact False.elim ((hs j hj).2.1 i hi lt e)
      · exact eq
      · exact False.elim ((hs i hi).2.1 j hj gt e.symm)
    · intro n
      by_cases hn : 0 < n
      · exact (hs n hn).2.2.1
      · intro p q r s;omega

  have extend_prefix {a : ℕ→ℕ} (k : ℕ) (h : partialMap (seed a k)) :
      ∃ f : ℕ→ℕ,complete f ∧ ∀ i,0 < i → i ≤ k → f i=a i := by
    obtain ⟨f,hf,fixed⟩:=extend_all _ h
    exact ⟨f,hf,fun i hi ik => fixed _ (seed_hit _ _ _ hi ik)⟩

  have place_missing {a : ℕ→ℕ} (k j m : ℕ) (h : partialMap (seed a k))
      (later : k < j) (far : 2*k ≤ j) (mp : 0 < m) (unused : ∀ i,0 < i → i ≤ k → a i≠m) :
      ∃ f : ℕ→ℕ,complete f ∧ f j=m ∧ ∀ i,0 < i → i ≤ k → f i=a i := by
    let z:=(j,m)
    let S:=seed a k
    have bounds (p : ℕ×ℕ) (hp : p∈S) : 0 < p.1 ∧ p.1 ≤ k := by
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hp;exact mem_Icc.mp hi
    have newX (p : ℕ×ℕ) (hp : p∈S) : p.1≠z.1:=by have :=(bounds p hp).2;change p.1≠j;omega
    have newY (p : ℕ×ℕ) (hp : p∈S) : p.2≠z.2:=by
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hp;exact unused i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    have withZ : partialMap (insert z S) := by
      refine ⟨?_,coordinate_extend Prod.fst h.2.1 newX,coordinate_extend Prod.snd h.2.2.1 newY,
        sidon_extend h.2.2.2 ?_⟩
      · intro p hp;rcases mem_insert.mp hp with rfl|e
        · exact ⟨by change 0 < j;omega,mp⟩
        · exact h.1 _ e
      · intro q hq r hr s hs eq
        have qp : 0 < q.1:=by rcases mem_insert.mp hq with rfl|e;exact later.trans_le' (Nat.zero_le _);exact (bounds _ e).1
        have qr:=(bounds _ hr).2
        have qs:=(bounds _ hs).2
        have e:=congrArg Prod.fst eq
        change j+q.1=r.1+s.1 at e;omega
    obtain ⟨f,hf,preserve⟩:=extend_all _ withZ
    exact ⟨f,hf,preserve z (mem_insert_self ..),fun i pos hi => preserve _ (mem_insert_of_mem (seed_hit _ _ _ pos hi))⟩

  let legal (f : ℕ→ℕ) : Prop := (∀ i,0 < i → 0 < f i) ∧ Set.InjOn f {i | 0 < i} ∧ ∀ n,Good n f

  let before (f g : ℕ→ℕ) : Prop := ∃ n : ℕ,0 < n ∧ f n < g n ∧ ∀ i,0 < i → i < n → f i=g i

  have agree_good {a b : ℕ→ℕ} {n : ℕ} (g : Good n a)
      (eq : ∀ i,0 < i → i ≤ n → a i=b i) : Good n b := by
    intro i j r s ip hi jp hj rp hr sp hs h1 h2
    apply g i j r s ip hi jp hj rp hr sp hs h1
    rwa [eq i ip hi,eq j jp hj,eq r rp hr,eq s sp hs]

  have seed_legal {a : ℕ→ℕ} (h : legal a) (k : ℕ) : partialMap (seed a k) :=
    seed_ok (fun i hi _ => h.1 i hi) (fun _ hi _ _ hj _ e => h.2.1 hi hj e) (h.2.2 k)

  have greedy_lower {a b : ℕ→ℕ} (h : Spec a) (hb : legal b) : ¬before b a := by
    rintro ⟨n,pos,smaller,agree⟩
    have matching (i : ℕ) (i0 : 0 < i) (le : i ≤ n) : b i=Function.update a n (b n) i := by
      by_cases e : i=n
      · subst i;simp
      · rw [Function.update_of_ne e,agree i i0 (by omega)]
    have allowed : Good n (Function.update a n (b n)):=agree_good (hb.2.2 n) matching
    have new (i : ℕ) (i0 : 1 ≤ i) (lt : i < n) : a i≠b n := by
      rw [←agree i i0 lt]
      intro e;have :=hb.2.1 i0 pos e;omega
    have bound:=(h n pos).2.2.2 (b n) (hb.1 n pos) new allowed
    omega

  have from_complete {f : ℕ→ℕ} (c : complete f) : legal f :=
    ⟨fun _ hp => c.1.1 hp,c.1.2.1,c.2⟩

  have minimal_iff {a : ℕ→ℕ} (h : Spec a) (P : ℕ→Prop) :
      (∀ v,0 < v → P v → ∃ i,0 < i ∧ a i=v) ↔
      ∃ b : ℕ→ℕ,legal b ∧ (∀ v,0 < v → P v → ∃ i,0 < i ∧ b i=v) ∧
        ∀ c : ℕ→ℕ,legal c → (∀ v,0 < v → P v → ∃ i,0 < i ∧ c i=v) → ¬before c b := by
    have ha : legal a:=spec_legal h
    constructor
    · intro hits
      exact ⟨a,ha,hits,fun _ hc _ => greedy_lower h hc⟩
    · rintro ⟨b,hb,hits,minimal⟩
      have eq (n : ℕ) (pos : 0 < n) : a n=b n := by
        induction n using Nat.strong_induction_on with
        | h n ih =>
          rcases lt_trichotomy (a n) (b n) with ab|eq|ba
          · obtain ⟨c,hc,ag⟩:=extend_prefix n (seed_legal ha n)
            have sur (v : ℕ) (hv : 0 < v) (_ : P v) : ∃ i,0 < i ∧ c i=v:=hc.1.2.2 hv
            apply False.elim (minimal c (from_complete hc) sur _)
            exact ⟨n,pos,by rwa [ag n pos le_rfl],fun i hi lt => (ag i hi lt.le).trans (ih i lt hi)⟩
          · exact eq
          · exact False.elim (greedy_lower h hb ⟨n,pos,ba,fun i hi lt => (ih i lt hi).symm⟩)
      intro v hv pv
      obtain ⟨i,hi,mem⟩:=hits v hv pv
      exact ⟨i,hi,(eq i hi).trans mem⟩

  have complete_iff_minimal {a : ℕ→ℕ} (h : Spec a) :
      Set.BijOn a {i | 0 < i} {v | 0 < v} ↔
        ∃ b : ℕ→ℕ,complete b ∧ ∀ c : ℕ→ℕ,complete c → ¬before c b := by
    have ha : legal a:=spec_legal h
    constructor
    · intro bij
      exact ⟨a,⟨bij,ha.2.2⟩,fun c hc => greedy_lower h (from_complete hc)⟩
    · rintro ⟨b,hb,least⟩
      have hit : ∀ v,0 < v → True → ∃ i,0 < i ∧ a i=v := by
        apply (minimal_iff h (fun _=>True)).mpr
        refine ⟨b,from_complete hb,fun _ hv _ => hb.1.2.2 hv,?_⟩
        intro c hc all
        exact least c ⟨⟨fun _ hi => hc.1 _ hi,hc.2.1,fun _ hv => all _ hv trivial⟩,hc.2.2⟩
      exact ⟨fun _ hi => ha.1 _ hi,ha.2.1,fun _ hv => hit _ hv trivial⟩

  let strip (a : ℕ→ℕ) (t B : ℤ) (W A N : ℕ) : Finset ℕ :=
    (Ico A (A+N)).filter (fun i => 0 < i ∧ B ≤ (a i:ℤ)-t*i ∧ (a i:ℤ)-t*i ≤ B+W)

  have strip_count {a : ℕ→ℕ} (ok : ∀ n,Good n a) (t B : ℤ) (W A N : ℕ) :
      (strip a t B W A N).card^2 ≤ ((2*N+1)*(2*W+1))+N := by
    let S:=strip a t B W A N
    let res:=fun i : ℕ => (a i:ℤ)-t*i
    let d:=fun p : ℕ×ℕ => ((p.2:ℤ)-p.1,res p.2-res p.1)
    let box:=Icc (-(N:ℤ)) (N:ℤ) ×ˢ Icc (-(W:ℤ)) (W:ℤ)
    have info {i : ℕ} (hi : i∈S) : (A ≤ i ∧ i < A+N) ∧ 0 < i ∧ B ≤ res i ∧ res i ≤ B+W := by
      have g:=mem_filter.mp hi
      exact ⟨mem_Ico.mp g.1,g.2⟩
    have sub (p : ℕ×ℕ) (hp : p∈S.offDiag) : d p∈box := by
      obtain ⟨i,j⟩:=p
      obtain ⟨iS,jS,_⟩:=mem_offDiag.mp hp
      obtain ⟨⟨i1,i2⟩,_,il,ih⟩:=info iS
      obtain ⟨⟨j1,j2⟩,_,jl,jh⟩:=info jS
      change B ≤ res i at il
      change res i ≤ B+W at ih
      change B ≤ res j at jl
      change res j ≤ B+W at jh
      apply mem_product.mpr
      constructor <;> apply mem_Icc.mpr
      · change -(N:ℤ) ≤ (j:ℤ)-i ∧ (j:ℤ)-i ≤ N
        constructor <;> omega
      · change -(W:ℤ) ≤ res j-res i ∧ res j-res i ≤ W
        constructor <;> omega
    have inj : Set.InjOn d (↑S.offDiag : Set (ℕ×ℕ)) := by
      rintro ⟨i,j⟩ hij ⟨u,v⟩ huv same
      obtain ⟨iS,jS,ij⟩:=mem_offDiag.mp hij
      obtain ⟨uS,vS,_⟩:=mem_offDiag.mp huv
      have c1:=congrArg Prod.fst same
      change (j:ℤ)-i=(v:ℤ)-u at c1
      have c2:=congrArg Prod.snd same
      change ((a j:ℤ)-t*j)-((a i:ℤ)-t*i)=((a v:ℤ)-t*v)-((a u:ℤ)-t*u) at c2
      have h1 : j+u=v+i:=by omega
      have h2 : a j+a u=a v+a i:=by
        have corr:=congrArg (fun z : ℤ=>t*z) c1
        zify
        linarith only [c2,show t*((j:ℤ)-i)=t*((v:ℤ)-u) from corr]
      rcases ok (A+N) j u v i (info jS).2.1 (info jS).1.2.le (info uS).2.1 (info uS).1.2.le
          (info vS).2.1 (info vS).1.2.le (info iS).2.1 (info iS).1.2.le h1 h2 with ⟨jv,ui⟩|⟨ji,_⟩
      · exact Prod.ext ui.symm jv
      · exact False.elim (ij ji.symm)
    have bound:=card_le_card_of_injOn d sub inj
    have boxcard : box.card=(2*N+1)*(2*W+1) := by
      rw [card_product,Int.card_Icc,Int.card_Icc]
      congr 1 <;> omega
    rw [offDiag_card,boxcard] at bound
    have size : S.card ≤ N:=by
      have z : S⊆Ico A (A+N):=filter_subset .. 
      simpa using card_le_card z
    change S.card^2 ≤ _
    rw [pow_two];omega

  have thin_strips {a : ℕ→ℕ} (ok : ∀ n,Good n a) (t : ℤ) (W : ℕ) (ε : ℝ) (he : 0 < ε) :
      ∃ K : ℕ,∀ B : ℤ,∀ A N : ℕ,K ≤ N →
        ((strip a t B W A N).card:ℝ)/(N:ℝ) < ε := by
    obtain ⟨K,hK⟩:=exists_nat_gt ((3*(2*(W:ℝ)+1)+1)/ε^2)
    refine ⟨K+1,fun B A N hn => ?_⟩
    have positive : 0 < N:=by omega
    have Npos : 0 < (N:ℝ):=by exact_mod_cast positive
    let h:=(strip a t B W A N).card
    have count : h^2 ≤ (3*(2*W+1)+1)*N := by
      have e:=strip_count ok t B W A N
      change h^2 ≤ _ at e
      calc
        h^2 ≤ (2*N+1)*(2*W+1)+N:=e
        _ ≤ (3*N)*(2*W+1)+N:=Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
        _ = _ := by ring
    have rc : (h:ℝ)^2 ≤ (3*(2*(W:ℝ)+1)+1)*(N:ℝ):=by exact_mod_cast count
    have lb := (div_lt_iff₀ (sq_pos_of_pos he)).mp hK
    have kn : (K:ℝ) ≤ N:=by exact_mod_cast (show K ≤ N by omega)
    have bound : 3*(2*(W:ℝ)+1)+1 < (N:ℝ)*ε^2:=lt_of_lt_of_le lb (mul_le_mul_of_nonneg_right kn (sq_nonneg _))
    change (h:ℝ)/(N:ℝ) < ε
    apply (div_lt_iff₀ Npos).mpr
    nlinarith [mul_lt_mul_of_pos_right bound Npos,sq_nonneg ((h:ℝ)-ε*N),mul_pos he Npos]

  let agrees (f g : ℕ→ℕ) (k : ℕ) : Prop := ∀ i,0 < i → i ≤ k → f i=g i

  have greedy_exists : ∃ a : ℕ→ℕ,Spec a := by
    let choices:=fun (f : ℕ→ℕ) (k : ℕ) => {v : ℕ | ∃ b : ℕ→ℕ,complete b ∧ agrees b f k ∧ b (k+1)=v}
    let L : ℕ→(ℕ→ℕ):=Nat.rec (fun _=>0) (fun k f=>Function.update f (k+1) (sInf (choices f k)))
    have filled (k : ℕ) : ∃ b : ℕ→ℕ,complete b ∧ agrees b (L k) k := by
      induction k with
      | zero =>
        have empty : partialMap ∅ := by
          refine ⟨by simp,by simp,by simp,?_⟩;intro p hp;simp at hp
        obtain ⟨b,hb,_⟩:=extend_all ∅ empty
        exact ⟨b,hb,fun i hi ik => by omega⟩
      | succ k ih =>
        obtain ⟨b,hb,ag⟩:=ih
        have ne : (choices (L k) k).Nonempty:=⟨b (k+1),b,hb,ag,rfl⟩
        obtain ⟨c,hc,old,chosen⟩:=Nat.sInf_mem ne
        refine ⟨c,hc,fun i pos le => ?_⟩
        change c i=Function.update (L k) (k+1) (sInf (choices (L k) k)) i
        by_cases e : i=k+1
        · subst i;simpa
        · rw [Function.update_of_ne e];exact old i pos (by omega)
    let a:=fun i : ℕ => L i i
    have stable (i k : ℕ) (ik : i ≤ k) : L k i=a i := by
      induction k,ik using Nat.le_induction with
      | base => rfl
      | succ k le ih =>
        change Function.update (L k) (k+1) _ i=_
        rw [Function.update_of_ne (by omega)];exact ih
    have agreement (k : ℕ) : ∃ b : ℕ→ℕ,complete b ∧ agrees b a k := by
      obtain ⟨b,hb,ag⟩:=filled k
      exact ⟨b,hb,fun i pos ik => (ag i pos ik).trans (stable i k ik)⟩
    refine ⟨a,?_⟩
    intro n pos
    obtain ⟨b,hb,ag⟩:=agreement n
    have bg:=from_complete hb
    have positive:=bg.1 n pos
    rw [ag n pos le_rfl] at positive
    refine ⟨positive,?_,agree_good (bg.2.2 n) ag,?_⟩
    · intro i ip lt eq
      have same : b i=b n:=by rw [ag i ip lt.le,ag n pos le_rfl,eq]
      have :=bg.2.1 ip pos same
      omega
    · intro v vp unused allowed
      obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      let f:=Function.update a (k+1) v
      have isOld (i : ℕ) (hi : i ≤ k) : f i=a i:=by dsimp [f];rw [Function.update_of_ne (by omega)]
      have isNew : f (k+1)=v:=by simp [f]
      have po (i : ℕ) (ip : 0 < i) (ik : i ≤ k+1) : 0 < f i := by
        by_cases e : i=k+1
        · simpa [e,isNew] using vp
        · rw [isOld _ (by omega),←ag i ip ik];exact bg.1 _ ip
      have inj (i : ℕ) (ip : 0 < i) (ik : i ≤ k+1) (j : ℕ) (jp : 0 < j) (jk : j ≤ k+1)
          (same : f i=f j) : i=j := by
        by_cases ei : i=k+1
        · subst i;by_contra diff
          rw [isNew,isOld j (by omega)] at same
          exact unused j jp (by omega) same.symm
        by_cases ej : j=k+1
        · subst j;rw [isNew,isOld i (by omega)] at same;exact False.elim (unused i ip (by omega) same)
        rw [isOld i (by omega),isOld j (by omega),←ag i ip ik,←ag j jp jk] at same
        exact bg.2.1 ip jp same
      obtain ⟨c,hc,ca⟩:=extend_prefix (k+1) (seed_ok po inj allowed)
      have cv : v∈choices (L k) k := by
        refine ⟨c,hc,fun i ip ik => ?_,?_⟩
        · rw [ca i ip (by omega),isOld i ik,stable i k ik]
        · exact (ca _ (by omega) le_rfl).trans isNew
      have bound:=Nat.sInf_le cv
      change Function.update (L k) (k+1) (sInf (choices (L k) k)) (k+1) ≤ v
      simpa using bound

  let leastFor (P : ℕ→Prop) : Prop :=
    ∃ b : ℕ→ℕ,legal b ∧ (∀ v,0 < v → P v → ∃ i,0 < i ∧ b i=v) ∧
      ∀ c : ℕ→ℕ,legal c → (∀ v,0 < v → P v → ∃ i,0 < i ∧ c i=v) → ¬before c b

  have parity_minima : (type_of% @OMA.S_oeis_a285493.main) ↔ leastFor Even ∧ leastFor Odd := by
    constructor
    · intro all
      obtain ⟨a,h⟩:=greedy_exists
      have hits:=(all a h).2.2
      exact ⟨(minimal_iff h Even).mp (fun _ hv _ => hits hv),(minimal_iff h Odd).mp (fun _ hv _ => hits hv)⟩
    · rintro ⟨even,odd⟩ a h
      have ha:=spec_legal h
      refine ⟨fun _ ip => ha.1 _ ip,ha.2.1,?_⟩
      intro v hv
      rcases Nat.even_or_odd v with he|ho
      · exact (minimal_iff h Even).mpr even v hv he
      · exact (minimal_iff h Odd).mpr odd v hv ho

  have approximants {a : ℕ→ℕ} (h : Spec a) :
      ∃ F : ℕ→ℕ→ℕ,(∀ k,complete (F k) ∧ agrees (F k) a k) := by
    have exist (k : ℕ) : ∃ f : ℕ→ℕ,complete f ∧ agrees f a k:=extend_prefix k (seed_legal (spec_legal h) k)
    exact ⟨fun k => (exist k).choose,fun k => (exist k).choose_spec⟩

  have inverse_escape {a : ℕ→ℕ} {F : ℕ→ℕ→ℕ} (ag : ∀ k,agrees (F k) a k) (v : ℕ) :
      ((∃ i,0 < i ∧ a i=v) ↔ ∃ K,∀ k ≥ K,∃ j,0 < j ∧ j ≤ K ∧ F k j=v) ∧
      ((¬∃ i,0 < i ∧ a i=v) ↔ ∀ k j,0 < j → F k j=v → k < j) := by
    constructor
    · constructor
      · rintro ⟨i,hp,eq⟩;exact ⟨i,fun k hk => ⟨i,hp,le_rfl,(ag k i hp hk).trans eq⟩⟩
      · rintro ⟨K,hK⟩
        obtain ⟨j,jp,hj,eq⟩:=hK K le_rfl
        exact ⟨j,jp,(ag K j jp hj).symm.trans eq⟩
    · constructor
      · intro absent k j hp eq;by_contra! small
        exact absent ⟨j,hp,(ag k j hp small).symm.trans eq⟩
      · rintro escape ⟨i,hp,eq⟩
        exact (Nat.lt_irrefl i) (escape i i hp ((ag i i hp le_rfl).trans eq))

  let clashValue (a : ℕ→ℕ) (n u h : ℕ) : ℕ :=
    a (n-(u+h))+a (n-u)-a (n-(u+(u+h)))

  let bad (a : ℕ→ℕ) (k : ℕ) : Finset ℕ :=
    (range (k/2)).biUnion (fun i => (range (k-2*(i+1)+1)).image (clashValue a (k+1) (i+1)))

  have bad_size (a : ℕ→ℕ) (k : ℕ) : (bad a k).card ≤ (k/2)*(k-k/2) := by
    let m:=k/2
    have h (i : ℕ) (le : i ≤ m) : ∑ j ∈ range i,(k-2*(j+1)+1) = i*(k-i) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [sum_range_succ,ih (by omega)]
        have e : 2*(i+1) ≤ k:=by dsimp [m] at le;omega
        let d:=k-2*(i+1)
        have d0 : k-i=d+i+2:=by dsimp [d];omega
        have d1 : k-(i+1)=d+i+1:=by dsimp [d];omega
        rw [d0,d1]
        change i*(d+i+2)+(d+1)=(i+1)*(d+i+1)
        ring
    calc
      (bad a k).card ≤ ∑ i ∈ range m,((range (k-2*(i+1)+1)).image (clashValue a (k+1) (i+1))).card :=
        card_biUnion_le
      _ ≤ ∑ i ∈ range m,(k-2*(i+1)+1) := by
        apply sum_le_sum
        intro i _
        exact card_image_le.trans_eq (card_range _)
      _ = _ := h m le_rfl

  have collision_in {a : ℕ→ℕ} {k v t r s : ℕ}
      (tp : 0 < t) (rk : r ≤ k) (sk : s ≤ k)
      (sum : k+1+t=r+s) (eq : v+a t=a r+a s) : v∈bad a k := by
    have sorted (r s : ℕ) (order : r ≤ s) (rk : r ≤ k) (sk : s ≤ k)
        (sum : k+1+t=r+s) (eq : v+a t=a r+a s) : v∈bad a k := by
      let u:=k+1-s
      let w:=k+1-r
      have up : 0 < u:=by dsimp [u];omega
      have uw : u ≤ w:=by dsimp [u,w];omega
      have total : u+w ≤ k:=by dsimp [u,w];omega
      apply mem_biUnion.mpr
      refine ⟨u-1,mem_range.mpr (by omega),mem_image.mpr ⟨w-u,mem_range.mpr (by omega),?_⟩⟩
      unfold clashValue
      have e1 : k+1-(u-1+1+(w-u))=r:=by dsimp [w,u];omega
      have e2 : k+1-(u-1+1)=s:=by dsimp [w,u];omega
      have e3 : k+1-(u-1+1+(u-1+1+(w-u)))=t:=by dsimp [w,u];omega
      rw [e1,e2,e3];omega
    rcases le_total r s with rs|sr
    · exact sorted r s rs rk sk sum eq
    · exact sorted s r sr sk rk (by omega) (by omega)

  have greedy_cap {a : ℕ→ℕ} (hs : Spec a) (k : ℕ) :
      a (k+1) ≤ k+1+(k/2)*(k-k/2) := by
    let S:=seed a k
    let used:=(Icc 1 k).image a
    have legalA : legal a:=spec_legal hs
    have old:=seed_legal legalA k
    have small : Icc 1 (a (k+1)-1) ⊆ used∪bad a k := by
      intro v hv
      obtain ⟨vp,vl⟩:=mem_Icc.mp hv
      by_contra absent
      have unused : v∉used:=fun z => absent (mem_union_left _ z)
      have allowed : v∉bad a k:=fun z => absent (mem_union_right _ z)
      let z:=(k+1,v)
      have strong : sidon (insert z S) := by
        apply sidon_extend old.2.2.2
        intro q hq r hr s ht e
        obtain ⟨i,hi,rfl⟩:=mem_image.mp hr
        obtain ⟨j,hj,rfl⟩:=mem_image.mp ht
        obtain ⟨ip,iu⟩:=mem_Icc.mp hi
        obtain ⟨jp,ju⟩:=mem_Icc.mp hj
        rcases mem_insert.mp hq with rfl|qo
        · have col:=congrArg Prod.fst e
          change k+1+(k+1)=i+j at col;omega
        · obtain ⟨t,th,rfl⟩:=mem_image.mp qo
          exact allowed (collision_in (mem_Icc.mp th).1 iu ju (congrArg Prod.fst e) (congrArg Prod.snd e))
      let f:=Function.update a (k+1) v
      have inside (i : ℕ) (ip : 0 < i) (ik : i ≤ k+1) : (i,f i)∈insert z S := by
        by_cases ie : i=k+1
        · subst i;change (k+1,Function.update a (k+1) v (k+1))∈_;rw [Function.update_self];exact mem_insert_self ..
        · change (i,Function.update a (k+1) v i)∈_;rw [Function.update_of_ne ie]
          exact mem_insert_of_mem (seed_hit a k i ip (by omega))
      have gf : Good (k+1) f := by
        intro i j r s ip iu jp ju rp ru sp su h1 h2
        have eq : (i,f i)+(j,f j)=(r,f r)+(s,f s):=Prod.ext h1 h2
        rcases strong _ (inside _ ip iu) _ (inside _ jp ju) _ (inside _ rp ru) _ (inside _ sp su) eq with ⟨e,d⟩|⟨e,d⟩
        · exact Or.inl ⟨congrArg Prod.fst e,congrArg Prod.fst d⟩
        · exact Or.inr ⟨congrArg Prod.fst e,congrArg Prod.fst d⟩
      have free (i : ℕ) (ip : 1 ≤ i) (lt : i < k+1) : a i ≠ v :=
        fun eq => unused (mem_image.mpr ⟨i,mem_Icc.mpr ⟨ip,by omega⟩,eq⟩)
      have lo:=(hs _ (by omega)).2.2.2 v vp free gf
      have pos:=(hs (k+1) (by omega)).1
      omega
    have cap:=(card_le_card small).trans (card_union_le ..)
    have ub : used.card ≤ k:=by apply card_image_le.trans;rw [Nat.card_Icc];omega
    have bb:=bad_size a k
    rw [Nat.card_Icc] at cap
    omega
  exact ⟨greedy_exists,
    fun a k hp hi hg => extend_prefix k (seed_ok hp hi hg),
    fun a k hp hi hg j m => place_missing k j m (seed_ok hp hi hg),
    fun _ => approximants,
    fun _ _ => inverse_escape,
    fun _ _ => greedy_lower,
    fun _ => complete_iff_minimal,
    fun _ => greedy_cap,
    fun _ => strip_count,
    fun _ => thin_strips,
    parity_minima⟩

theorem greedy_spec_exists : ∃ a : ℕ→ℕ,Spec a :=
  costas_facts.1

theorem permutation_extension : ∀ (a : ℕ→ℕ) (k : ℕ),(∀ i,0 < i → i ≤ k → 0 < a i) →
    (∀ i,0 < i → i ≤ k → ∀ j,0 < j → j ≤ k → a i=a j → i=j) → Good k a →
    ∃ f : ℕ→ℕ,(Set.BijOn f {i : ℕ | 0 < i} {i : ℕ | 0 < i} ∧ ∀ n,Good n f) ∧ ∀ i,0 < i → i ≤ k → f i=a i :=
  costas_facts.2.1

theorem prescribed_value : ∀ (a : ℕ→ℕ) (k : ℕ),(∀ i,0 < i → i ≤ k → 0 < a i) →
    (∀ i,0 < i → i ≤ k → ∀ j,0 < j → j ≤ k → a i=a j → i=j) → Good k a →
    ∀ j m : ℕ,k < j → 2*k ≤ j → 0 < m →
    (∀ i,0 < i → i ≤ k → a i ≠ m) → ∃ f : ℕ→ℕ,(Set.BijOn f {i : ℕ | 0 < i} {i : ℕ | 0 < i} ∧ ∀ n,Good n f) ∧ f j=m ∧ ∀ i,0 < i → i ≤ k → f i=a i :=
  costas_facts.2.2.1

theorem approximating_permutations : ∀ a : ℕ→ℕ,Spec a → ∃ F : ℕ→ℕ→ℕ,∀ k,(Set.BijOn (F k) {i : ℕ | 0 < i} {i : ℕ | 0 < i} ∧ ∀ n,Good n (F k)) ∧ ∀ i,0 < i → i ≤ k → F k i=a i :=
  costas_facts.2.2.2.1

theorem inverse_alternative : ∀ (a : ℕ→ℕ) (F : ℕ→ℕ→ℕ),(∀ k i,0 < i → i ≤ k → F k i=a i) → ∀ v : ℕ,
    ((∃ i,0 < i ∧ a i=v) ↔ ∃ K,∀ k ≥ K,∃ j,0 < j ∧ j ≤ K ∧ F k j=v) ∧
    ((¬∃ i,0 < i ∧ a i=v) ↔ ∀ k j,0 < j → F k j=v → k < j) :=
  costas_facts.2.2.2.2.1

theorem lexicographic_bound : ∀ a b : ℕ→ℕ,Spec a → ((∀ i,0 < i → 0 < b i) ∧ Set.InjOn b {i : ℕ | 0 < i} ∧ ∀ n,Good n b) → ¬(∃ n : ℕ,0 < n ∧ b n < a n ∧ ∀ i,0 < i → i < n → b i=a i) :=
  costas_facts.2.2.2.2.2.1

theorem attainment : ∀ a : ℕ→ℕ,Spec a → (Set.BijOn a {i : ℕ | 0 < i} {i : ℕ | 0 < i} ↔
    ∃ b : ℕ→ℕ,(Set.BijOn b {i : ℕ | 0 < i} {i : ℕ | 0 < i} ∧ ∀ n,Good n b) ∧ ∀ c : ℕ→ℕ,(Set.BijOn c {i : ℕ | 0 < i} {i : ℕ | 0 < i} ∧ ∀ n,Good n c) → ¬(∃ n : ℕ,0 < n ∧ c n < b n ∧ ∀ i,0 < i → i < n → c i=b i)) :=
  costas_facts.2.2.2.2.2.2.1

theorem entry_bound : ∀ a : ℕ→ℕ,Spec a → ∀ k : ℕ,a (k+1) ≤ k+1+(k/2)*(k-k/2) :=
  costas_facts.2.2.2.2.2.2.2.1

theorem strip_bound : ∀ a : ℕ→ℕ,(∀ n,Good n a) → ∀ (t B : ℤ) (W A N : ℕ),
    ((Ico A (A+N)).filter (fun i => 0 < i ∧ B ≤ (a i:ℤ)-t*i ∧ (a i:ℤ)-t*i ≤ B+W)).card^2 ≤ (2*N+1)*(2*W+1)+N :=
  costas_facts.2.2.2.2.2.2.2.2.1

theorem uniform_strip_density : ∀ a : ℕ→ℕ,(∀ n,Good n a) → ∀ (t : ℤ) (W : ℕ) (ε : ℝ),0 < ε →
    ∃ K : ℕ,∀ (B : ℤ) (A N : ℕ),K ≤ N → (((Ico A (A+N)).filter (fun i => 0 < i ∧ B ≤ (a i:ℤ)-t*i ∧ (a i:ℤ)-t*i ≤ B+W)).card:ℝ)/(N:ℝ) < ε :=
  costas_facts.2.2.2.2.2.2.2.2.2.1

theorem parity_criterion : (type_of% @OMA.S_oeis_a285493.main) ↔ (∃ b : ℕ→ℕ,((∀ i,0 < i → 0 < b i) ∧ Set.InjOn b {i : ℕ | 0 < i} ∧ ∀ n,Good n b) ∧
    (∀ v : ℕ,0 < v → Even v → ∃ i,0 < i ∧ b i=v) ∧ ∀ c : ℕ→ℕ,((∀ i,0 < i → 0 < c i) ∧ Set.InjOn c {i : ℕ | 0 < i} ∧ ∀ n,Good n c) →
    (∀ v : ℕ,0 < v → Even v → ∃ i,0 < i ∧ c i=v) → ¬(∃ n : ℕ,0 < n ∧ c n < b n ∧ ∀ i,0 < i → i < n → c i=b i)) ∧ (∃ b : ℕ→ℕ,((∀ i,0 < i → 0 < b i) ∧ Set.InjOn b {i : ℕ | 0 < i} ∧ ∀ n,Good n b) ∧
    (∀ v : ℕ,0 < v → Odd v → ∃ i,0 < i ∧ b i=v) ∧ ∀ c : ℕ→ℕ,((∀ i,0 < i → 0 < c i) ∧ Set.InjOn c {i : ℕ | 0 < i} ∧ ∀ n,Good n c) →
    (∀ v : ℕ,0 < v → Odd v → ∃ i,0 < i ∧ c i=v) → ¬(∃ n : ℕ,0 < n ∧ c n < b n ∧ ∀ i,0 < i → i < n → c i=b i)) :=
  costas_facts.2.2.2.2.2.2.2.2.2.2

end ParallelA285493

namespace OMA.R_oeis_a285493_R1

open OMA.S_oeis_a285493 ParallelA285493

/-- The legal injections attaining every positive even value have a lexicographically least member. -/
def H1 : Prop :=
  ∃ b : ℕ→ℕ,((∀ i,0 < i → 0 < b i) ∧ Set.InjOn b {i : ℕ | 0 < i} ∧ ∀ n,Good n b) ∧
      (∀ v : ℕ,0 < v → Even v → ∃ i,0 < i ∧ b i=v) ∧ ∀ c : ℕ→ℕ,((∀ i,0 < i → 0 < c i) ∧ Set.InjOn c {i : ℕ | 0 < i} ∧ ∀ n,Good n c) →
      (∀ v : ℕ,0 < v → Even v → ∃ i,0 < i ∧ c i=v) → ¬(∃ n : ℕ,0 < n ∧ c n < b n ∧ ∀ i,0 < i → i < n → c i=b i)

/-- The legal injections attaining every positive odd value have a lexicographically least member. -/
def H2 : Prop :=
  ∃ b : ℕ→ℕ,((∀ i,0 < i → 0 < b i) ∧ Set.InjOn b {i : ℕ | 0 < i} ∧ ∀ n,Good n b) ∧
      (∀ v : ℕ,0 < v → Odd v → ∃ i,0 < i ∧ b i=v) ∧ ∀ c : ℕ→ℕ,((∀ i,0 < i → 0 < c i) ∧ Set.InjOn c {i : ℕ | 0 < i} ∧ ∀ n,Good n c) →
      (∀ v : ℕ,0 < v → Odd v → ∃ i,0 < i ∧ c i=v) → ¬(∃ n : ℕ,0 < n ∧ c n < b n ∧ ∀ i,0 < i → i < n → c i=b i)

theorem necessary (h : type_of% @OMA.S_oeis_a285493.main) : H1 ∧ H2 :=
  parity_criterion.mp h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285493.main :=
  fun he ho => parity_criterion.mpr ⟨he,ho⟩

end OMA.R_oeis_a285493_R1
