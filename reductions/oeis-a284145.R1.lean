import OMAStatements.S_oeis_a284145

/-!
# Prime divisibility and triangular packing in OEIS A284145

Bob Selcoe's A284145 fills a triangle by rows. Each new entry is the least
unused positive integer coprime to the earlier entries sharing its row,
column, diagonal or antidiagonal. Selcoe asks whether every positive
integer occurs and whether every individual column and diagonal contains
a multiple of each prime. The OEIS notes also describe increasing order
within a fixed prime support, including powers of one prime.
Source: https://oeis.org/A284145. Sudharsan Rajendiran contributed the
registered Lean statement.

All powers of any fixed prime occur. If multiples of p stopped, choose an
unused power larger than all of them. An arbitrarily late cell outside all
the finitely many occupied p-lines admits that power. This contradicts
the eventual lower bound on the entries, which follows from injectivity.
The same greedy comparison at an actual p-multiple then gives each power.
The whole permutation assertion is equivalent to arbitrarily late
simultaneous multiples of each finite set of at least two distinct primes.

For any prime p, at most floor((2R+1)/3) entries in the first R rows are
divisible by p. The underlying three-direction board bound is classical:
Gabriel Nivasch and Eyal Lev, Nonattacking Queens on a Triangle,
Mathematics Magazine 78 (2005), 399–403,
https://www.jstor.org/stable/30044202. Compare also N. J. A. Sloane's
triangular-board argument for a different placement rule in A269526,
https://oeis.org/A269526. Here we use the three coordinates column minus
one, row minus column, and R minus row. On p-multiples each coordinate
takes distinct nonnegative integer values, and their sum is R-1.

A fixed column c omitting p can have at most (2R+1+3c)/3 cells through
row R attacked by an earlier p-multiple. A fixed diagonal of offset d
omitting p can have at most (2R+1+6d)/3 such cells. One previous mark
contributes at most one ordinary obstruction on either line. Exceptional
obstructions come from the first c columns or the first d diagonals.
Consequently the occurrence of a p-multiple on any fixed column or
diagonal is equivalent to every sufficiently late cell on that line
having an earlier p-multiple on one of its four lines. Prime-power
coverage and both quantitative bounds hold unconditionally.
-/

namespace ParallelCoprimeTriangle
open OMA.S_oeis_a284145 Nat Finset
open scoped Classical

set_option maxHeartbeats 5000000 in
theorem arithmetic_and_packing :
    (Function.Injective OMA.S_oeis_a284145.val) ∧
    (∀p:ℕ,p.Prime → ∀e:ℕ,∃i,OMA.S_oeis_a284145.val i=p^e) ∧
    (∀p R:ℕ,p.Prime → ∀I:Finset ℕ,(∀i∈I,(pos i).1≤ R) → (∀i∈I,p∣OMA.S_oeis_a284145.val i) → 3*I.card≤2*R+1) ∧
    (∀p R c:ℕ,p.Prime → ∀E:Finset ℕ,(∀t∈E,(pos t).1≤ R) → (∀t∈E,(pos t).2=c) → (∀i,p∣OMA.S_oeis_a284145.val i → (pos i).2≠c) → (∀t∈E,(∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t))) → 3*E.card≤2*R+1+3*c) ∧
    (∀p R d:ℕ,p.Prime → ∀E:Finset ℕ,(∀t∈E,(pos t).1≤ R) → (∀t∈E,(pos t).1-(pos t).2=d) → (∀i,p∣OMA.S_oeis_a284145.val i → (pos i).1-(pos i).2≠d) → (∀t∈E,(∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t))) → 3*E.card≤2*R+1+6*d) ∧
    (∀p c:ℕ,p.Prime → 0< c → ((∃i,(pos i).2=c ∧ p∣OMA.S_oeis_a284145.val i) ↔ ∃B,∀t≥ B,(pos t).2=c → (∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t)))) ∧
    (∀p d:ℕ,p.Prime → ((∃i,(pos i).1-(pos i).2=d ∧ p∣OMA.S_oeis_a284145.val i) ↔ ∃B,∀t≥ B,(pos t).1-(pos t).2=d → (∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t)))) ∧
    (Set.BijOn a {n:ℕ | 1≤ n} {m:ℕ | 1≤ m} ↔ (∀S:Finset ℕ,2≤ S.card → (∀p∈S,p.Prime) → ∀B:ℕ,∃i≥ B,∀p∈S,p∣OMA.S_oeis_a284145.val i)) ∧
    ((type_of% @OMA.S_oeis_a284145.main) ↔ (∀S:Finset ℕ,2≤ S.card → (∀p∈S,p.Prime) → ∀B:ℕ,∃i≥ B,∀p∈S,p∣OMA.S_oeis_a284145.val i) ∧ (∀p:ℕ,p.Prime → ∀c:ℕ,0< c → (∃B,∀t≥ B,(pos t).2=c → (∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t))) ∧ (∃B,∀t≥ B,(pos t).1-(pos t).2=c-1 → (∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t))))) := by
  let Legal (t m : ℕ) : Prop :=
    0< m ∧ (∀e∈st t,e.2.2 ≠ m) ∧
      ∀e∈st t,onLine (e.1,e.2.1) (pos t) → m.Coprime e.2.2

  let entry (t : ℕ) : ℕ × ℕ × ℕ := ((pos t).1,(pos t).2,OMA.S_oeis_a284145.val t)

  have members (t : ℕ) (e : ℕ × ℕ × ℕ) : e∈st t ↔ ∃i< t,entry i=e := by
    induction t with
    | zero => simp [st]
    | succ t ih =>
      change e ∈ entry t :: st t ↔ _
      rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i,h,rfl⟩)
        · exact ⟨t,by omega,rfl⟩
        · exact ⟨i,by omega,rfl⟩
      · rintro ⟨i,h,rfl⟩
        rcases (show i≤ t by omega).eq_or_lt with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr ⟨i,hi,rfl⟩

  have actual (t : ℕ) : Legal t (OMA.S_oeis_a284145.val t) ∧ ∀m, Legal t m → OMA.S_oeis_a284145.val t ≤ m := by
    classical
    let L := (st t).map (fun e => e.2.2)
    let V := L.sum
    obtain ⟨q,hq,qp⟩ := Nat.exists_infinite_primes (V+1)
    have bound (e) (h:e∈st t) : e.2.2≤ V := List.le_sum_of_mem (List.mem_map.mpr ⟨e,h,rfl⟩)
    have positive (e) (h:e∈st t) : 0< e.2.2 → ¬q∣e.2.2 := by
      intro hpos Hd
      have small := Nat.le_of_dvd hpos Hd
      have large := bound e h
      omega
    have hist : ∀j≤ t,∀e∈st j,0< e.2.2 := by
      intro j
      induction j with
      | zero => simp [st]
      | succ j ih =>
        intro hj e he
        have old := ih (by omega)
        change e ∈ entry j :: st j at he
        rcases List.mem_cons.mp he with rfl|he
        · change 0< OMA.S_oeis_a284145.val j
          have sub (z) (hz:z∈st j) : z∈st t := by
            obtain ⟨i,hi,rfl⟩ := (members j z).mp hz
            exact (members t _).mpr ⟨i,by omega,rfl⟩
          have ex : ∃m,Legal j m := ⟨q,qp.pos,fun z hz eq => by
            have := bound z (sub _ hz);omega,fun z hz _ => qp.coprime_iff_not_dvd.mpr
              (positive z (sub _ hz) (old z hz))⟩
          exact (Nat.sInf_mem ex).1
        · exact old e he
    have ex : ∃m,Legal t m := ⟨q,qp.pos,fun e h eq => by
      have := bound e h;omega,fun e h _ => qp.coprime_iff_not_dvd.mpr (positive e h (hist t le_rfl e h))⟩
    exact ⟨Nat.sInf_mem ex,fun m hm => Nat.sInf_le hm⟩

  have distinct : Function.Injective OMA.S_oeis_a284145.val := by
    intro i j eq
    by_contra! ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact (actual j).1.2.1 (entry i) ((members j _).mpr ⟨i,h,rfl⟩) eq
    · exact (actual i).1.2.1 (entry j) ((members i _).mpr ⟨j,h,rfl⟩) eq.symm

  have large_values (B : ℕ) : ∃K,∀i≥ K,B< OMA.S_oeis_a284145.val i := by
    classical
    have f : {i : ℕ | OMA.S_oeis_a284145.val i≤ B}.Finite := (Set.finite_Iic B).preimage distinct.injOn
    let k := f.toFinset.sup id
    refine ⟨k+1,?_⟩
    intro i hi
    by_contra! small
    have h : i≤ k := Finset.le_sup (f:=id) (f.mem_toFinset.mpr small)
    omega

  have valid (t : ℕ) : 1≤(pos t).2 ∧ (pos t).2≤(pos t).1 := by
    induction t with
    | zero => decide
    | succ t ih =>
      change 1≤(nextPos (pos t)).2 ∧ (nextPos (pos t)).2≤(nextPos (pos t)).1
      unfold nextPos
      split <;> simp_all

  have line_free {p i j : ℕ} (pp : p.Prime) (hi:p∣OMA.S_oeis_a284145.val i) (hj:p∣OMA.S_oeis_a284145.val j) (ij:i< j) :
      ¬onLine (pos i) (pos j) := by
    intro line
    have h := (actual j).1.2.2 (entry i) ((members j _).mpr ⟨i,ij,rfl⟩) line
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,hj,hi⟩) h

  have min_sum (s : Finset ℕ) : s.card*s.card ≤ 2*(∑ x∈s,x)+s.card := by
    classical
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s hs ih =>
      have notmem : a∉s := fun h => (hs a h).false
      have sub : s⊆range a := fun i hi => Finset.mem_range.mpr (hs i hi)
      have cap : s.card≤ a := by simpa using Finset.card_le_card sub
      rw [card_insert_of_notMem notmem, sum_insert notmem]
      nlinarith

  have sum_distinct (I : Finset ℕ) (f : ℕ → ℕ) (inj : Set.InjOn f I) :
      I.card*I.card ≤ 2*(∑i∈I,f i)+I.card := by
    classical
    have h := min_sum (I.image f)
    rw [Finset.card_image_of_injOn inj, Finset.sum_image (fun x hx y hy h => inj hx hy h)] at h
    exact h

  have density (p R : ℕ) (pp:p.Prime) (I : Finset ℕ) (rows : ∀i∈I,(pos i).1≤ R)
      (mult : ∀i∈I,p∣OMA.S_oeis_a284145.val i) : 3*I.card ≤ 2*R+1 := by
    classical
    let X (i : ℕ) := (pos i).2-1
    let Y (i : ℕ) := (pos i).1-(pos i).2
    let Z (i : ℕ) := R-(pos i).1
    have one_way {i j : ℕ} (h:i< j) (hi:i∈I) (hj:j∈I) :
        X i≠X j ∧ Y i≠Y j ∧ Z i≠Z j := by
      have n := line_free pp (mult i hi) (mult j hj) h
      have vi := valid i; have vj := valid j; have ri := rows i hi; have rj := rows j hj
      dsimp [X,Y,Z,onLine] at *
      omega
    have symm_way {i j : ℕ} (hi:i∈I) (hj:j∈I) (ne:i≠j) :
        X i≠X j ∧ Y i≠Y j ∧ Z i≠Z j := by
      rcases lt_or_gt_of_ne ne with h|h
      · exact one_way h hi hj
      · obtain ⟨a,b,c⟩ := one_way h hj hi
        exact ⟨Ne.symm a,Ne.symm b,Ne.symm c⟩
    have hx := sum_distinct I X (fun i hi j hj h => by
      by_contra ne;exact (symm_way hi hj ne).1 h)
    have hy := sum_distinct I Y (fun i hi j hj h => by
      by_contra ne;exact (symm_way hi hj ne).2.1 h)
    have hz := sum_distinct I Z (fun i hi j hj h => by
      by_contra ne;exact (symm_way hi hj ne).2.2 h)
    have eqn : (∑i∈I,X i)+(∑i∈I,Y i)+(∑i∈I,Z i)+I.card = I.card*R := by
      calc
        _ = ∑i∈I,(X i+Y i+Z i+1) := by simp [Finset.sum_add_distrib]
        _ = ∑ _i∈I,R := by
          apply Finset.sum_congr rfl
          intro i hi
          have v := valid i;have r := rows i hi
          dsimp [X,Y,Z];omega
        _ = _ := by simp
    by_cases empty : I.card=0
    · simp [empty]
    · have times : I.card*(3*I.card) ≤ I.card*(2*R+1) := by nlinarith only [hx,hy,hz,eqn]
      exact Nat.le_of_mul_le_mul_left times (by omega)

  have to_cell (r k : ℕ) (kpos:0< k) (kr:k≤ r) : ∃t,pos t=(r,k) := by
    have row (r : ℕ) : ∀k:ℕ, 0< k → k≤ r+1 → ∃t,pos t=(r+1,k) := by
      induction r with
      | zero =>
        intro k hk hsmall
        have : k=1 := by omega
        exact ⟨0,by rw [this];rfl⟩
      | succ r prior =>
        intro k hk hsmall
        obtain ⟨j,last⟩ := prior (r+1) (by omega) le_rfl
        have start : pos (j+1)=(r+2,1) := by simp [pos,nextPos,last]
        have step (v : ℕ) (hv:v≤ r+1) : pos (j+1+v)=(r+2,1+v) := by
          induction v with
          | zero => simpa using start
          | succ v ih =>
            have prev := ih (by omega)
            have less : 1+v< r+2 := by omega
            change nextPos (pos (j+1+v))=_
            rw [prev]
            simp [nextPos,less,Nat.add_assoc]
        exact ⟨j+1+(k-1),by simpa [Nat.add_sub_of_le hk] using step (k-1) (by omega)⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
    exact row n k kpos kr

  have order_pos {i t : ℕ} (it:i< t) : (pos i).1<(pos t).1 ∨
      (pos i).1=(pos t).1 ∧ (pos i).2<(pos t).2 := by
    induction t with
    | zero => omega
    | succ t ih =>
      have step : (pos t).1<(pos (t+1)).1 ∨
          (pos t).1=(pos (t+1)).1 ∧ (pos t).2<(pos (t+1)).2 := by
        change (pos t).1<(nextPos (pos t)).1 ∨ _
        simp only [pos,nextPos];split <;> simp_all
      rcases (show i≤ t by omega).eq_or_lt with rfl|h
      · exact step
      · have previous := ih h;omega

  have cofinal_cells (B : ℕ) : ∃i≥ B,∀j< B,¬onLine (pos j) (pos i) := by
    let R := (range B).sup (fun i => (pos i).1)+1
    have large (j : ℕ) (hj:j< B) : (pos j).1< R := by
      have h := le_sup (f:=fun i => (pos i).1) (mem_range.mpr hj)
      dsimp [R];omega
    have Rpos : 0< R := by dsimp [R];omega
    obtain ⟨i,hi⟩ := to_cell (3*R) R Rpos (by omega)
    have noline (j : ℕ) (hj:j< B) : ¬onLine (pos j) (pos i) := by
      have r := large j hj;have v := valid j
      rw [hi];unfold onLine;omega
    refine ⟨i,?_,noline⟩
    by_contra! below
    exact noline i below (Or.inl rfl)

  have recurring (p : ℕ) (pp:p.Prime) (A : ℕ) : ∃i≥ A,p∣OMA.S_oeis_a284145.val i := by
    classical
    by_contra! none
    let M := (range A).sup OMA.S_oeis_a284145.val
    let e := M+1
    let m := p^e
    have growth : M< m := by
      have := Nat.lt_pow_self (n:=e) pp.one_lt
      dsimp [m,e] at *;omega
    have pm : p∣m := dvd_pow_self p (by dsimp [e];omega)
    have unused (j : ℕ) : OMA.S_oeis_a284145.val j ≠ m := by
      intro eq
      by_cases hj:j< A
      · have h : OMA.S_oeis_a284145.val j≤ M := le_sup (f:=OMA.S_oeis_a284145.val) (mem_range.mpr hj)
        omega
      · exact none j (by omega) (eq ▸ pm)
    obtain ⟨K,large⟩ := large_values m
    obtain ⟨i,hi,far⟩ := cofinal_cells (max K A)
    have bound := (actual i).2 m ⟨Nat.pow_pos pp.pos,by
      intro z hz
      obtain ⟨j,_,rfl⟩ := (members i z).mp hz
      exact unused j,by
        intro z hz line
        obtain ⟨j,_,rfl⟩ := (members i z).mp hz
        by_cases hj:j< A
        · exact False.elim (far j (by omega) line)
        · exact (pp.coprime_iff_not_dvd.mpr (none j (by omega))).pow_left e⟩
    exact (not_lt_of_ge bound) (large i (by omega))

  have prime_powers (p : ℕ) (pp:p.Prime) (e : ℕ) : ∃i,OMA.S_oeis_a284145.val i=p^e := by
    classical
    by_contra! unused
    obtain ⟨K,large⟩ := large_values (p^e)
    obtain ⟨i,hi,hit⟩ := recurring p pp K
    have bound := (actual i).2 (p^e) ⟨Nat.pow_pos pp.pos,by
      intro z hz
      obtain ⟨j,_,rfl⟩ := (members i z).mp hz
      exact unused j,by
        intro z hz line
        obtain ⟨j,hj,rfl⟩ := (members i z).mp hz
        have hp : ¬p∣OMA.S_oeis_a284145.val j := fun hd => line_free pp hd hit hj line
        exact (pp.coprime_iff_not_dvd.mpr hp).pow_left e⟩
    exact (not_lt_of_ge bound) (large i hi)

  have support_supplies (m : ℕ) (mpos:0< m)
      (supply : ∀B:ℕ,∃i≥ B,m∣OMA.S_oeis_a284145.val i) : ∃i,OMA.S_oeis_a284145.val i=m := by
    classical
    by_contra! unused
    obtain ⟨K,large⟩ := large_values m
    obtain ⟨i,hi,hit⟩ := supply K
    have bound := (actual i).2 m ⟨mpos,by
      intro z hz
      obtain ⟨j,_,rfl⟩ := (members i z).mp hz
      exact unused j,by
        intro z hz line
        exact ((actual i).1.2.2 z hz line).of_dvd_left hit⟩
    exact (not_lt_of_ge bound) (large i hi)

  have pos_inj : Function.Injective pos := by
    intro i j h
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have := order_pos lt;rw [h] at this;omega
    · have := order_pos gt;rw [h] at this;omega

  have field_inj {p : ℕ} (pp:p.Prime) {i j : ℕ} (hi:p∣OMA.S_oeis_a284145.val i) (hj:p∣OMA.S_oeis_a284145.val j) :
      ((pos i).2=(pos j).2 ∨ (pos i).1-(pos i).2=(pos j).1-(pos j).2) → i=j := by
    intro eq
    by_contra ne
    have vi := valid i;have vj := valid j
    rcases lt_or_gt_of_ne ne with h|h
    · have := line_free pp hi hj h;unfold onLine at this;omega
    · have := line_free pp hj hi h;unfold onLine at this;omega

  let marks (p R T : ℕ) : Finset ℕ :=
    (range T).filter (fun i => (pos i).1≤ R ∧ p∣OMA.S_oeis_a284145.val i)

  have marks_bound (p R T : ℕ) (pp:p.Prime) : 3*(marks p R T).card≤2*R+1 :=
    density p R pp _ (fun _ hi => (mem_filter.mp hi).2.1) (fun _ hi => (mem_filter.mp hi).2.2)

  have blocked_col (p R c : ℕ) (pp:p.Prime) (E : Finset ℕ)
      (row : ∀t∈E,(pos t).1≤ R) (col : ∀t∈E,(pos t).2=c)
      (missingLine : ∀i,p∣OMA.S_oeis_a284145.val i → (pos i).2≠c)
      (blocked : ∀t∈E,∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t)) :
      3*E.card≤2*R+1+3*c := by
    classical
    let M := marks p R (E.sup id+1)
    let N := M.filter (fun i => (pos i).2< c)
    let r (i : ℕ) := (pos i).1
    let k (i : ℕ) := (pos i).2
    let f (i : ℕ) := r i + (k i-c) + (c-k i)
    have countN : N.card≤ c := by
      have bd := Finset.card_le_card_of_injOn (s:=N) (t:=range c) k
        (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
        (fun x hx y hy h => field_inj pp (mem_filter.mp (mem_filter.mp hx).1).2.2
          (mem_filter.mp (mem_filter.mp hy).1).2.2 (Or.inl h))
      simpa using bd
    have incl : E.image r ⊆ M.image f ∪ N.image r := by
      intro v hv
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
      obtain ⟨i,it,hm,line⟩ := blocked t ht
      have lex := order_pos it
      have rbound := row t ht
      have kk := col t ht
      have different := missingLine i hm
      have sup : t≤ E.sup id := le_sup (f:=id) ht
      have mem : i∈M := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hm⟩
      unfold onLine at line
      by_cases eq : (pos i).1=(pos t).1
      · apply mem_union.mpr;right
        have small : (pos i).2< c := by omega
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem,small⟩,eq⟩
      · apply mem_union.mpr;left
        refine mem_image.mpr ⟨i,mem,?_⟩
        dsimp [f,r,k];omega
    have rinj : Set.InjOn r E := by
      intro i hi j hj eq
      apply pos_inj;apply Prod.ext
      · exact eq
      · exact (col i hi).trans (col j hj).symm
    have counts := Finset.card_le_card incl
    rw [Finset.card_image_of_injOn rinj] at counts
    have u := Finset.card_union_le (M.image f) (N.image r)
    have a := Finset.card_image_le (s:=M) (f:=f)
    have b := Finset.card_image_le (s:=N) (f:=r)
    have d : 3*M.card≤2*R+1 := marks_bound _ _ _ pp
    omega

  have blocked_diag (p R d : ℕ) (pp:p.Prime) (E : Finset ℕ)
      (row : ∀t∈E,(pos t).1≤ R) (diag : ∀t∈E,(pos t).1-(pos t).2=d)
      (missingLine : ∀i,p∣OMA.S_oeis_a284145.val i → (pos i).1-(pos i).2≠d)
      (blocked : ∀t∈E,∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t)) :
      3*E.card≤2*R+1+6*d := by
    classical
    let M := marks p R (E.sup id+1)
    let r (i : ℕ) := (pos i).1
    let g (i : ℕ) := (pos i).1-(pos i).2
    let N := M.filter (fun i => g i< d)
    let f (i : ℕ) := (pos i).2+d
    let a (i : ℕ) := ((pos i).1+(pos i).2+d)/2
    have countN : N.card≤ d := by
      have bd := Finset.card_le_card_of_injOn (s:=N) (t:=range d) g
        (fun x hx => mem_range.mpr (mem_filter.mp hx).2)
        (fun x hx y hy h => field_inj pp (mem_filter.mp (mem_filter.mp hx).1).2.2
          (mem_filter.mp (mem_filter.mp hy).1).2.2 (Or.inr h))
      simpa using bd
    have incl : E.image r ⊆ M.image r ∪ N.image f ∪ N.image a := by
      intro v hv
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
      obtain ⟨i,it,hm,line⟩ := blocked t ht
      have lex := order_pos it
      have vi := valid i;have vt := valid t
      have rb := row t ht;have hdiag := diag t ht;have hd := missingLine i hm
      have sup : t≤ E.sup id := le_sup (f:=id) ht
      have mem : i∈M := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hm⟩
      unfold onLine at line
      by_cases eq : (pos i).1=(pos t).1
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem,eq⟩))))
      · have near : i∈N := mem_filter.mpr ⟨mem,by dsimp [g];omega⟩
        by_cases cc : (pos i).2=(pos t).2
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image.mpr ⟨i,near,by dsimp [f,r];omega⟩))))
        · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨i,near,by dsimp [a,r];omega⟩))
    have rinj : Set.InjOn r E := by
      intro i hi j hj eq
      have vi:=valid i; have vj:=valid j;have gi:=diag i hi;have gj:=diag j hj
      apply pos_inj;apply Prod.ext
      · exact eq
      · dsimp [r] at eq;omega
    have counts := Finset.card_le_card incl
    rw [Finset.card_image_of_injOn rinj] at counts
    have u := Finset.card_union_le (M.image r) (N.image f)
    have w := Finset.card_union_le (M.image r ∪ N.image f) (N.image a)
    have a1 := Finset.card_image_le (s:=M) (f:=r)
    have a2 := Finset.card_image_le (s:=N) (f:=f)
    have a3 := Finset.card_image_le (s:=N) (f:=a)
    have densityM : 3*M.card≤2*R+1 := marks_bound _ _ _ pp
    omega

  let block (p t : ℕ) : Prop := ∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t)

  have lines_criterion (p : ℕ) (pp:p.Prime) (L : ℕ → ℕ) (v C : ℕ)
      (same : ∀i t:ℕ,L i=v → L t=v → onLine (pos i) (pos t))
      (exists_row : ∃F:ℕ,∀n:ℕ,∃i:ℕ,L i=v ∧ (pos i).1=F+n)
      (bound : ∀R:ℕ,∀E:Finset ℕ, (∀i∈E,(pos i).1≤ R) → (∀i∈E,L i=v) →
        (∀j,p∣OMA.S_oeis_a284145.val j → L j≠v) → (∀i∈E,block p i) → 3*E.card≤2*R+1+C) :
      (∃i,L i=v ∧ p∣OMA.S_oeis_a284145.val i) ↔ ∃B,∀i≥ B,L i=v → block p i := by
    classical
    constructor
    · rintro ⟨i,hit,dv⟩
      exact ⟨i+1,fun t ht h => ⟨i,by omega,dv,same i t hit h⟩⟩
    · rintro ⟨B,tail⟩
      by_contra! none
      have missingLine (j : ℕ) (hd:p∣OMA.S_oeis_a284145.val j) : L j≠v := fun eq => none j eq hd
      obtain ⟨F,rows⟩ := exists_row
      choose index line hrow using rows
      let K := (range B).sup (fun i => (pos i).1)+1
      let N := 2*(F+K)+C+2
      let f (n : ℕ) := index (K+n)
      let E := (range N).image f
      have inj : Function.Injective f := by
        intro i j eq
        have a := hrow (K+i);have b := hrow (K+j)
        change index (K+i)=index (K+j) at eq
        rw [eq] at a;omega
      have card : E.card=N := by simp [E,Finset.card_image_of_injective _ inj]
      have rb : ∀i∈E,(pos i).1≤ F+K+N := by
        intro i hi
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
        have h := mem_range.mp hn
        have eq : (pos (f n)).1=F+(K+n) := hrow _
        omega
      have lv : ∀i∈E,L i=v := by
        intro i hi
        obtain ⟨n,_,rfl⟩ := mem_image.mp hi
        exact line _
      have blk : ∀i∈E,block p i := by
        intro i hi
        apply tail i _ (lv i hi)
        obtain ⟨n,_,rfl⟩ := mem_image.mp hi
        by_contra! less
        have cap := Finset.le_sup (f:=fun j => (pos j).1) (mem_range.mpr less)
        have eq : (pos (f n)).1=F+(K+n) := hrow _
        dsimp [K] at eq;omega
      have h := bound _ E rb lv missingLine blk
      rw [card] at h;dsimp [N] at h;omega

  have column_iff (p c : ℕ) (pp:p.Prime) (cp:0< c) :
      (∃i,(pos i).2=c ∧ p∣OMA.S_oeis_a284145.val i) ↔ ∃B,∀i≥ B,(pos i).2=c → block p i := by
    apply lines_criterion p pp (fun i => (pos i).2) c (3*c)
    · intro i t hi ht
      exact Or.inr (Or.inl (hi.trans ht.symm))
    · refine ⟨c,fun n => ?_⟩
      obtain ⟨i,hi⟩ := to_cell (c+n) c cp (by omega)
      exact ⟨i,by rw [hi],by rw [hi]⟩
    · intro R E hr hc ho hb
      exact blocked_col p R c pp E hr hc ho hb

  have diagonal_iff (p d : ℕ) (pp:p.Prime) :
      (∃i,(pos i).1-(pos i).2=d ∧ p∣OMA.S_oeis_a284145.val i) ↔
        ∃B,∀i≥ B,(pos i).1-(pos i).2=d → block p i := by
    apply lines_criterion p pp (fun i => (pos i).1-(pos i).2) d (6*d)
    · intro i t hi ht
      have a:=valid i;have b:=valid t
      unfold onLine;omega
    · refine ⟨d+1,fun n => ?_⟩
      obtain ⟨i,hi⟩ := to_cell (d+1+n) (n+1) (by omega) (by omega)
      exact ⟨i,by rw [hi];simp;omega,by rw [hi]⟩
    · intro R E hr hg ho hb
      exact blocked_diag p R d pp E hr hg ho hb

  have bij_iff : Set.BijOn a {n:ℕ | 1≤ n} {m:ℕ | 1≤ m} ↔
      ∀m:ℕ,0< m → ∀B:ℕ,∃i≥ B,m∣OMA.S_oeis_a284145.val i := by
    classical
    constructor
    · intro h m hm B
      let S := (range B).sup OMA.S_oeis_a284145.val
      let n := m*(S+1)
      have big : S< n := by
        have := Nat.le_mul_of_pos_left (S+1) hm
        dsimp [n];omega
      obtain ⟨j,hj,eq⟩ := h.surjOn (show n∈{m:ℕ | 1≤ m} from by dsimp;omega)
      change 1≤ j at hj
      have v : OMA.S_oeis_a284145.val (j-1)=n := by simpa [a,show j≠0 by omega] using eq
      refine ⟨j-1,?_,v ▸ dvd_mul_right m (S+1)⟩
      by_contra! small
      have cap : OMA.S_oeis_a284145.val (j-1)≤ S := le_sup (f:=OMA.S_oeis_a284145.val) (mem_range.mpr small)
      omega
    · intro h
      refine ⟨?_,?_,?_⟩
      · intro n hn
        change 1≤ n at hn
        change 1≤ a n
        simp only [a,if_neg (show n≠0 by omega)]
        have h := (actual (n-1)).1.1
        omega
      · intro i hi j hj eq
        change 1≤ i at hi;change 1≤ j at hj
        simp [a,show i≠0 by omega,show j≠0 by omega] at eq
        have := distinct eq;omega
      · intro y hy
        change 1≤ y at hy
        obtain ⟨i,hi⟩ := support_supplies y hy (h y hy)
        exact ⟨i+1,by simp,by simpa [a] using hi⟩

  have mixed_iff : Set.BijOn a {n:ℕ | 1≤ n} {m:ℕ | 1≤ m} ↔
      ∀S:Finset ℕ,2≤ S.card → (∀p∈S,p.Prime) → ∀B:ℕ,∃i≥ B,∀p∈S,p∣OMA.S_oeis_a284145.val i := by
    classical
    constructor
    · intro bij S _ primes B
      let m := ∏p∈S,p
      have mpos : 0< m := Finset.prod_pos (fun p hp => (primes p hp).pos)
      obtain ⟨i,hi,dv⟩ := bij_iff.mp bij m mpos B
      exact ⟨i,hi,fun p hp => dvd_trans (Finset.dvd_prod_of_mem id hp) dv⟩
    · intro mixed
      have occurs (m:ℕ) (mpos:0< m) : ∃i,OMA.S_oeis_a284145.val i=m := by
        let S := m.primeFactors
        have supply (B : ℕ) : ∃i≥ B,∀p∈S,p∣OMA.S_oeis_a284145.val i := by
          by_cases many : 2≤ S.card
          · exact mixed S many (fun p hp => Nat.prime_of_mem_primeFactors hp) B
          · by_cases h0:S=∅
            · exact ⟨B,le_rfl,by simp [h0]⟩
            · obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr h0
              have eq : S={p} := by
                have card : S.card=1 := by have := Finset.card_pos.mpr ⟨p,hp⟩;omega
                obtain ⟨q,hq⟩ := Finset.card_eq_one.mp card
                have pq : p=q := by simpa [hq] using hp
                simpa [pq] using hq
              obtain ⟨i,hi,hd⟩ := recurring p (Nat.prime_of_mem_primeFactors hp) B
              exact ⟨i,hi,by simpa [eq] using hd⟩
        by_contra! absent
        obtain ⟨B,high⟩ := large_values m
        obtain ⟨i,hi,mult⟩ := supply B
        have cap := (actual i).2 m ⟨mpos,by
          intro z hz
          obtain ⟨j,_,rfl⟩ := (members i z).mp hz
          exact absent j,by
            intro z hz line
            by_contra! bad
            obtain ⟨p,pp,hm,hz'⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
            have pi := mult p (Nat.mem_primeFactors.mpr ⟨pp,hm,mpos.ne'⟩)
            exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pi,hz'⟩) ((actual i).1.2.2 z hz line)⟩
        exact (not_lt_of_ge cap) (high i hi)
      refine ⟨?_,?_,?_⟩
      · intro n hn
        change 1≤ n at hn;change 1≤ a n
        simp only [a,if_neg (show n≠0 by omega)]
        have h := (actual (n-1)).1.1
        omega
      · intro i hi j hj eq
        change 1≤ i at hi;change 1≤ j at hj
        simp [a,show i≠0 by omega,show j≠0 by omega] at eq
        have := distinct eq;omega
      · intro y hy
        obtain ⟨i,hi⟩ := occurs y (show 0< y from hy)
        exact ⟨i+1,by simp,by simpa [a] using hi⟩

  have split_iff : (type_of% @OMA.S_oeis_a284145.main) ↔
      (∀S:Finset ℕ,2≤ S.card → (∀p∈S,p.Prime) → ∀B:ℕ,∃i≥ B,∀p∈S,p∣OMA.S_oeis_a284145.val i) ∧
      (∀p:ℕ,p.Prime → ∀c:ℕ,0< c → (∃B,∀t≥ B,(pos t).2=c → block p t) ∧
        (∃B,∀t≥ B,(pos t).1-(pos t).2=c-1 → block p t)) := by
    constructor
    · rintro ⟨bi,cols,diags⟩
      refine ⟨mixed_iff.mp bi,fun p pp c hc => ⟨(column_iff p c pp hc).mp (cols c hc p pp),?_⟩⟩
      apply (diagonal_iff p (c-1) pp).mp
      obtain ⟨t,ht,hp⟩ := diags c hc p pp
      exact ⟨t,by omega,hp⟩
    · rintro ⟨mix,lines⟩
      refine ⟨mixed_iff.mpr mix,fun c hc p pp => (column_iff p c pp hc).mpr (lines p pp c hc).1,?_⟩
      intro d hd p pp
      obtain ⟨t,ht,hp⟩ := (diagonal_iff p (d-1) pp).mpr (lines p pp d hd).2
      have v:=valid t
      exact ⟨t,by omega,hp⟩

  exact ⟨distinct,prime_powers,density,blocked_col,blocked_diag,column_iff,diagonal_iff,mixed_iff,split_iff⟩

theorem entry_injectivity : Function.Injective OMA.S_oeis_a284145.val :=
  arithmetic_and_packing.1

theorem prime_powers_occur : ∀p:ℕ,p.Prime → ∀e:ℕ,∃i,OMA.S_oeis_a284145.val i=p^e :=
  arithmetic_and_packing.2.1

theorem prime_packing_bound : ∀p R:ℕ,p.Prime → ∀I:Finset ℕ,(∀i∈I,(pos i).1≤ R) → (∀i∈I,p∣OMA.S_oeis_a284145.val i) → 3*I.card≤2*R+1 :=
  arithmetic_and_packing.2.2.1

theorem obstructed_column_bound : ∀p R c:ℕ,p.Prime → ∀E:Finset ℕ,(∀t∈E,(pos t).1≤ R) → (∀t∈E,(pos t).2=c) → (∀i,p∣OMA.S_oeis_a284145.val i → (pos i).2≠c) → (∀t∈E,(∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t))) → 3*E.card≤2*R+1+3*c :=
  arithmetic_and_packing.2.2.2.1

theorem obstructed_diagonal_bound : ∀p R d:ℕ,p.Prime → ∀E:Finset ℕ,(∀t∈E,(pos t).1≤ R) → (∀t∈E,(pos t).1-(pos t).2=d) → (∀i,p∣OMA.S_oeis_a284145.val i → (pos i).1-(pos i).2≠d) → (∀t∈E,(∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t))) → 3*E.card≤2*R+1+6*d :=
  arithmetic_and_packing.2.2.2.2.1

theorem column_coverage_criterion : ∀p c:ℕ,p.Prime → 0< c → ((∃i,(pos i).2=c ∧ p∣OMA.S_oeis_a284145.val i) ↔ ∃B,∀t≥ B,(pos t).2=c → (∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t))) :=
  arithmetic_and_packing.2.2.2.2.2.1

theorem diagonal_coverage_criterion : ∀p d:ℕ,p.Prime → ((∃i,(pos i).1-(pos i).2=d ∧ p∣OMA.S_oeis_a284145.val i) ↔ ∃B,∀t≥ B,(pos t).1-(pos t).2=d → (∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t))) :=
  arithmetic_and_packing.2.2.2.2.2.2.1

theorem permutation_iff_mixed_multiples : Set.BijOn a {n:ℕ | 1≤ n} {m:ℕ | 1≤ m} ↔ (∀S:Finset ℕ,2≤ S.card → (∀p∈S,p.Prime) → ∀B:ℕ,∃i≥ B,∀p∈S,p∣OMA.S_oeis_a284145.val i) :=
  arithmetic_and_packing.2.2.2.2.2.2.2.1

theorem exact_reduction : (type_of% @OMA.S_oeis_a284145.main) ↔ (∀S:Finset ℕ,2≤ S.card → (∀p∈S,p.Prime) → ∀B:ℕ,∃i≥ B,∀p∈S,p∣OMA.S_oeis_a284145.val i) ∧ (∀p:ℕ,p.Prime → ∀c:ℕ,0< c → (∃B,∀t≥ B,(pos t).2=c → (∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t))) ∧ (∃B,∀t≥ B,(pos t).1-(pos t).2=c-1 → (∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t)))) :=
  arithmetic_and_packing.2.2.2.2.2.2.2.2

end ParallelCoprimeTriangle

namespace OMA.R_oeis_a284145_R1
open OMA.S_oeis_a284145 Nat Finset

/-- Every finite mixed prime support divides entries arbitrarily far out. -/
def H1 : Prop := ∀S:Finset ℕ,2≤ S.card → (∀p∈S,p.Prime) → ∀B:ℕ,∃i≥ B,∀p∈S,p∣OMA.S_oeis_a284145.val i

/-- On every column and diagonal, each prime eventually obstructs every cell. -/
def H2 : Prop := ∀p:ℕ,p.Prime → ∀c:ℕ,0< c → (∃B,∀t≥ B,(pos t).2=c → (∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t))) ∧ (∃B,∀t≥ B,(pos t).1-(pos t).2=c-1 → (∃i< t,p∣OMA.S_oeis_a284145.val i ∧ onLine (pos i) (pos t)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284145.main := fun h₁ h₂ => ParallelCoprimeTriangle.exact_reduction.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a284145_R1
