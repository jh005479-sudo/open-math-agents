import OMAStatements.S_oeis_a357579

/-!
# Perfect-power-free permutation completions and quadratic greedy growth

OEIS A357579 chooses the smallest unused integer such that the sum of no consecutive block is a perfect power. The conjecture asks whether it eventually lists every nonpower. The earlier reduction split the candidates by parity.

Every finite valid prefix can be extended to a valid permutation of all nonpowers. In one such completion every nonpower m appears within the first N+2m positions, where N is the length of the prefix. More generally, any two disjoint valid words can be joined by one separator, with a whole infinite arithmetic progression of permissible separators. This follows by forcing a distinct prime of multiplicity exactly one in each of finitely many translated sums. These extensions allow arbitrary future choices, and the coverage of the lexicographically earliest extension remains open.

For the greedy sequence itself, the first n terms are distinct and the nth term satisfies a(n) ≤ 67,108,864 n² for every positive n. The proof counts squares and higher powers in translated intervals and applies a uniform finite search bound. If m is a missing nonpower, for every sufficiently late partial sum S_n there is an earlier S_j with S_n-S_j+m a perfect power. The remaining question is reduced to whether a bounded set of recent suffixes can be avoided arbitrarily late and whether distant obstructions have bounded-length witnesses.

Original sequence and references: https://oeis.org/A357579 . Catalogue statement by Sudharsan Rajendiran.
-/

namespace AvoidPowers
open OMA.S_oeis_a357579

theorem single_prime_blocks {p n : ℕ} (hp : p.Prime) (one : p ∣ n) (two : ¬p^2 ∣ n) : ¬ IsPow n := by
  rintro ⟨b,e,he,rfl⟩
  have div := hp.dvd_of_dvd_pow one
  exact two ((pow_dvd_pow_of_dvd div 2).trans (pow_dvd_pow b he))

/-- A whole residue class of spacers gives each prescribed translate a prime
divisor of multiplicity exactly one. -/
theorem avoiding_progression (S : Finset ℕ) : ∃ A M : ℕ, 0 < M ∧
    ∀ x, x ≡ A [MOD M] → ∀ t∈S, ¬ IsPow (x+t) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,1,by decide,by simp⟩
  | @insert t S new ih =>
    obtain ⟨A,M,mp,prior⟩ := ih
    obtain ⟨p,big,prime⟩ := Nat.exists_infinite_primes (M+t+2)
    have cop : M.Coprime (p^2) := (prime.coprime_iff_not_dvd.mpr
      (fun d => (by omega : ¬ p ≤ M) (Nat.le_of_dvd mp d))).symm.pow_right _
    let u := Nat.chineseRemainder cop A (p-t)
    refine ⟨u.val,M*p^2,Nat.mul_pos mp (pow_pos prime.pos _),fun x hx s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl|h
    · have z : x+s ≡ p [MOD p^2] := by
        have fromCRT := ((hx.of_dvd (dvd_mul_left _ _)).trans u.property.2).add_right s
        simpa only [Nat.sub_add_cancel (by omega : s≤p)] using fromCRT
      have pp : ¬p^2 ∣ p := by
        intro d
        have := Nat.le_of_dvd prime.pos d
        have := prime.two_le
        nlinarith
      exact single_prime_blocks prime ((z.dvd_iff (dvd_pow_self _ (by decide : 2≠0))).2 dvd_rfl)
        (fun d => pp ((z.dvd_iff dvd_rfl).1 d))
    · exact prior x ((hx.of_dvd (dvd_mul_right _ _)).trans u.property.1) s h

theorem avoiding_large (S : Finset ℕ) (B : ℕ) : ∃ x>B, ∀ t∈S, ¬ IsPow (x+t) := by
  obtain ⟨A,M,mp,h⟩ := avoiding_progression S
  have larger : B+1 ≤ (B+1)*M := Nat.le_mul_of_pos_right _ mp
  refine ⟨A+(B+1)*M,by omega,h _ ?_⟩
  simp [Nat.ModEq,Nat.add_mod]

end AvoidPowers

namespace AvoidPowers
open OMA.S_oeis_a357579 Finset

private def roots (A X e : ℕ) : Finset ℕ :=
  (range (A+X+2)).filter (fun b => A ≤ b^e ∧ b^e ≤ A+X)

private def shifts (A X e : ℕ) := (roots A X e).image (fun b => b^e-A)

theorem shift_card {A X e L : ℕ} (ep : e≠0) (scale : X ≤ L^e) : (shifts A X e).card ≤ L+1 := by
  classical
  by_cases ex : (roots A X e).Nonempty
  · let m := (roots A X e).min' ex
    have lb := (mem_filter.mp (min'_mem (roots A X e) ex)).2.1
    change A ≤ m^e at lb
    have inc : roots A X e ⊆ Icc m (m+L) := by
      intro b hb
      have le : m ≤ b := min'_le _ _ hb
      refine mem_Icc.mpr ⟨le,?_⟩
      have ub := (mem_filter.mp hb).2.2
      let d := b-m
      have eq : m+d=b := by dsimp [d]; omega
      have pp : m^e+d^e ≤ (m+d)^e := pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) ep
      rw [eq] at pp
      by_contra! far
      have dist : L<d := by dsimp [d]; omega
      have := Nat.pow_lt_pow_left dist ep
      omega
    exact card_image_le.trans ((card_le_card inc).trans (by rw [Nat.card_Icc];omega))
  · simp [shifts,not_nonempty_iff_eq_empty.mp ex]

private def bad (A X E : ℕ) : Finset ℕ :=
  shifts A X 2 ∪ ((range (E+1)).filter (fun e => 3≤e)).biUnion (shifts A X)

theorem mem_bad {A X E x : ℕ} (bounded : A+X < 2^(E+1)) (xle : x≤X)
    (power : IsPow (x+A)) : x∈bad A X E := by
  obtain ⟨b,e,ge,eq⟩ := power
  have insert (b e : ℕ) (ep : 0<e) (eq : x+A=b^e) : x∈shifts A X e := by
    apply mem_image.mpr
    refine ⟨b,mem_filter.mpr ⟨mem_range.mpr ?_,by omega,by omega⟩,by omega⟩
    rcases Nat.eq_zero_or_pos b with z|pos
    · omega
    · have := le_self_pow (a:=b) pos (by omega : e≠0)
      omega
  by_cases small : b≤1
  · apply mem_union_left
    have eq' : x+A=b^2 := by interval_cases b <;> simpa [zero_pow (by omega : e≠0)] using eq
    exact insert b 2 (by decide) eq'
  by_cases sq : e=2
  · exact mem_union_left _ (insert b 2 (by decide) (sq ▸ eq))
  have maxE : e ≤ E := by
    by_contra! large
    have h1 : 2^(E+1) ≤ 2^e := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2^e ≤ b^e := Nat.pow_le_pow_left (by omega) e
    omega
  exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,insert b e (by omega) eq⟩)

theorem bad_card {A X E L J : ℕ} (sq : X≤L^2) (cube : X≤J^3) (pos : 1 ≤ J) :
    (bad A X E).card ≤ L+1+(E+1)*(J+1) := by
  let I := (range (E+1)).filter (fun e => 3≤e)
  have sizes (e : ℕ) (he : e∈I) : (shifts A X e).card ≤ J+1 := by
    have minE := (mem_filter.mp he).2
    exact shift_card (by omega) (cube.trans (Nat.pow_le_pow_right pos minE))
  have num : I.card ≤ E+1 := by simpa [I] using (card_filter_le (range (E+1)) (fun e => 3≤e))
  have U : (I.biUnion (shifts A X)).card ≤ (E+1)*(J+1) := calc
    _ ≤ ∑ e∈I, (shifts A X e).card := card_biUnion_le
    _ ≤ ∑ _e∈I, (J+1) := Finset.sum_le_sum sizes
    _ = I.card*(J+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ num
  exact (card_union_le _ _).trans (Nat.add_le_add (shift_card (by decide : 2≠0) sq) U)

end AvoidPowers

namespace AvoidPowers
open OMA.S_oeis_a357579 Finset

private def Admits (l : List ℕ) (x : ℕ) : Prop := x∉l ∧ ∀ k≤l.length, ¬IsPow (x+(l.take k).sum)

theorem next_valid (l : List ℕ) : Admits l (OMA.S_oeis_a357579.next l) := by
  let S := (range (l.length+1)).image fun k => (l.take k).sum
  obtain ⟨x,big,h⟩ := avoiding_large S l.sum
  apply Nat.sInf_mem (s:={z : ℕ | Admits l z})
  refine ⟨x,fun mem => big.not_ge (List.le_sum_of_mem mem),fun k hk => h _ ?_⟩
  exact mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩

theorem length_terms (n : ℕ) : (terms n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

theorem list_sum_cap {l : List ℕ} {U : ℕ} (h : ∀ x∈l,x≤U) : l.sum ≤ l.length*U := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have head := h a (by simp)
    have tail := ih (fun x hx => h x (by simp [hx]))
    simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add head tail

theorem finite_search (l : List ℕ) (X E L J : ℕ) (sq : X≤L^2) (cube : X≤J^3)
    (jp : 1≤J) (limit : l.sum+X < 2^(E+1))
    (enough : l.length+(l.length+1)*(L+1+(E+1)*(J+1)) ≤ X) :
    OMA.S_oeis_a357579.next l ≤ X := by
  classical
  let S := range (l.length+1)
  let pieces := fun k : ℕ => bad (l.take k).sum X E
  let U := l.toFinset ∪ S.biUnion pieces
  have count : U.card ≤ X := calc
    _ ≤ l.toFinset.card+(S.biUnion pieces).card := card_union_le _ _
    _ ≤ l.length + ∑ k∈S,(pieces k).card := Nat.add_le_add (List.toFinset_card_le l) card_biUnion_le
    _ ≤ l.length + ∑ _k∈S,(L+1+(E+1)*(J+1)) :=
      Nat.add_le_add_left (sum_le_sum (fun _ _ => bad_card sq cube jp)) _
    _ ≤ X := by simpa [S] using enough
  have outside : ¬ range (X+1) ⊆ U := fun inc => (by simp; omega : ¬(range (X+1)).card ≤ U.card) (card_le_card inc)
  obtain ⟨x,hx,good⟩ := Set.not_subset.mp outside
  have bounded : x≤X := by have := mem_range.mp hx; omega
  apply le_trans (Nat.sInf_le (m:=x) (s:={m : ℕ | Admits l m}) ?_) bounded
  refine ⟨fun mem => good (mem_union_left _ (List.mem_toFinset.mpr mem)),?_⟩
  intro k hk no
  apply good
  apply mem_union_right
  apply mem_biUnion.mpr
  have sBound : (l.take k).sum ≤ l.sum := by
    have eq := congrArg List.sum (List.take_append_drop k l)
    rw [List.sum_append] at eq; omega
  exact ⟨k,mem_range.mpr (by omega),mem_bad (by omega) bounded no⟩

theorem block_bound (k : ℕ) {l : List ℕ} (len : l.length < (2^k)^3)
    (prior : ∀ x∈l, x ≤ 2^20*(2^k)^6) : OMA.S_oeis_a357579.next l ≤ 2^20*(2^k)^6 := by
  let r := 2^k
  have pos : 0 < r := pow_pos (by decide) _
  have r1 : 1≤r := pos
  have r3 : r ≤ r^3 := le_self_pow r1 (by decide)
  have cubePos : 1 ≤ r^3 := pow_pos pos _
  have r6 : r^3 ≤ r^6 := Nat.pow_le_pow_right r1 (by decide)
  have n := len
  change l.length < r^3 at n
  have lg : k ≤ r := (Nat.lt_pow_self (n:=k) (by decide : 1<2)).le
  let E := 9*k+20
  have Ecap : E+1 ≤ 30*r := by dsimp [E]; omega
  let X := 2^20*r^6
  have sumCap : l.sum ≤ l.length*X := list_sum_cap prior
  apply finite_search l X E (1024*r^3) (128*r^2)
  · dsimp [X]; ring_nf; omega
  · dsimp [X]; ring_nf; omega
  · exact Nat.mul_pos (by decide) (pow_pos pos _)
  · have cap : l.sum+X ≤ r^3*X := by
      calc
        _ ≤ (l.length+1)*X := by rw [Nat.add_mul,one_mul]; omega
        _ ≤ r^3*X := Nat.mul_le_mul_right _ (by omega)
    have eq : r^3*X=2^(9*k+20) := by
      dsimp [r,X]; rw [pow_add, mul_comm 9 k, pow_mul]
      ring
    rw [eq] at cap
    exact cap.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp [E];omega))
  · have profile : 1024*r^3+1+(E+1)*(128*r^2+1) ≤ 5000*r^3 := by
      have b := Nat.mul_le_mul_right (128*r^2+1) Ecap
      nlinarith only [b,r3,cubePos]
    have b := Nat.mul_le_mul (show l.length+1 ≤ r^3 by omega) profile
    dsimp [X]
    nlinarith only [b,n,r6,cubePos]

end AvoidPowers

namespace AvoidPowers
open OMA.S_oeis_a357579

theorem cap_early_terms (k n : ℕ) (hn : n≤(2^k)^3) : ∀ x∈terms n, x ≤ 2^20*(2^k)^6 := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have prior := ih (by omega)
    intro x hx
    rcases List.mem_cons.mp hx with he|prev
    · subst x
      exact block_bound k (by rw [length_terms]; omega) prior
    · exact prior x prev

theorem quadratic_bound (n : ℕ) (pos : 0<n) : a n ≤ 67108864*n^2 := by
  let k := Nat.clog 8 n
  have lower : n ≤ 8^k := Nat.le_pow_clog (by decide) _
  have upper : 8^k ≤ 8*n := by
    by_cases zero : k=0
    · rw [zero]; simp; omega
    · obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero zero
      have small : 8^j < n := Nat.pow_lt_of_lt_clog (by change j<k; omega)
      rw [eq,pow_succ]
      omega
  have eight : (2^k)^3=8^k := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
  have six : (2^k)^6=(8^k)^2 := by rw [←eight,←pow_mul (2^k) 3 2]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have mem : a (j+1)∈terms (j+1) := by simp [a,terms]
  have bound := cap_early_terms k (j+1) (by rwa [eight]) _ mem
  rw [six] at bound
  have leSq := Nat.pow_le_pow_left upper 2
  nlinarith only [bound,leSq]

end AvoidPowers

namespace AvoidPowers
open OMA.S_oeis_a357579 Finset

private def Clean : List ℕ → Prop
  | [] => True
  | x::l => Clean l ∧ Admits l x

theorem greedy_clean (n : ℕ) : Clean (terms n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,next_valid _⟩

private theorem take_bound (a : List ℕ) (k : ℕ) : (a.take k).sum ≤ a.sum := by
  have eq := congrArg List.sum (List.take_append_drop k a)
  rw [List.sum_append] at eq
  omega

/-- A bridge is safe whenever its whole translate interval is free of powers. -/
theorem bridge_words (l r : List ℕ) (cl : Clean l) (cr : Clean r)
    (disjoint : ∀ y∈r,y∉l) {x : ℕ} (big : l.sum+r.sum < x)
    (gap : ∀ t ≤ l.sum+r.sum, ¬IsPow (x+t)) : Clean (r++x::l) := by
  induction r with
  | nil =>
    refine ⟨cl,fun mem => (by simpa using big : l.sum < x).not_ge (List.le_sum_of_mem mem),?_⟩
    intro k _
    exact gap _ (by simpa using take_bound l k)
  | cons a r ih =>
    obtain ⟨cleanR,ad⟩ := cr
    have sum : (a::r).sum=a+r.sum := rfl
    have inner := ih cleanR (fun y hy => disjoint y (by simp [hy])) (by omega)
      (fun t h => gap t (by omega))
    refine ⟨inner,?_,?_⟩
    · intro mem
      rcases List.mem_append.mp mem with hr|ht
      · exact ad.1 hr
      · rcases List.mem_cons.mp ht with eq|hl
        · omega
        · exact disjoint a (by simp) hl
    · intro k bound
      by_cases small : k≤r.length
      · simpa [List.take_append_of_le_length small] using ad.2 k small
      · let j := k-r.length
        have jpos : 0<j := by dsimp [j]; omega
        have eq : k=r.length+((j-1)+1) := by dsimp [j]; omega
        have form : (List.take k (r++x::l)).sum=r.sum+(x+(l.take (j-1)).sum) := by
          rw [eq,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
          simp
        change ¬IsPow (a+(List.take k (r++x::l)).sum)
        rw [form,show a+(r.sum+(x+(l.take (j-1)).sum))=x+(a+r.sum+(l.take (j-1)).sum) by omega]
        exact gap _ (by have := take_bound l (j-1); omega)

theorem bridge_progression (l r : List ℕ) (cl : Clean l) (cr : Clean r)
    (disjoint : ∀ y∈r,y∉l) :
    ∃ A M : ℕ, 0 < M ∧ ∀ k, Clean (r++(A+k*M)::l) := by
  let B := l.sum+r.sum
  obtain ⟨a,M,mp,h⟩ := avoiding_progression (range (B+1))
  refine ⟨a+(B+1)*M,M,mp,fun k => bridge_words l r cl cr disjoint ?_ ?_⟩
  · have up := Nat.le_mul_of_pos_right (B+1) mp
    change B < a+(B+1)*M+k*M
    omega
  · intro t ht
    apply h _ _ t (mem_range.mpr (by dsimp [B];omega))
    simp [Nat.ModEq,Nat.add_mod]

theorem insert_after_one (l : List ℕ) (cl : Clean l) {m : ℕ}
    (mp : ¬ IsPow m) (unused : m∉l) : ∃ x, Clean (m::x::l) := by
  have singleton : Clean [m] := by
    refine ⟨trivial,by simp,?_⟩
    intro k hk; simpa using mp
  obtain ⟨A,M,_,h⟩ := bridge_progression l [m] cl singleton (by simpa using unused)
  exact ⟨A,by simpa using h 0⟩

end AvoidPowers

namespace AvoidPowers
open OMA.S_oeis_a357579

theorem clean_drop {l : List ℕ} (cl : Clean l) (k : ℕ) : Clean (l.drop k) := by
  induction k generalizing l with
  | zero => simpa using cl
  | succ k ih => cases l with
    | nil => trivial
    | cons a l => exact ih cl.1

theorem clean_nodup {l : List ℕ} (cl : Clean l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih => exact List.nodup_cons.mpr ⟨cl.2.1,ih cl.1⟩

theorem clean_nonpower {l : List ℕ} (cl : Clean l) : ∀ m∈l,¬ IsPow m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl|old
    · simpa using cl.2.2 0 (by omega)
    · exact ih cl.1 _ old

private theorem extend (l : List ℕ) (cl : Clean l) (m : ℕ) :
    ∃ s : List ℕ, s.length=2 ∧ Clean (s++l) ∧ (¬IsPow m → m ∈ s++l) := by
  by_cases new : ¬IsPow m ∧ m∉l
  · obtain ⟨x,c⟩ := insert_after_one l cl new.1 new.2
    exact ⟨[m,x],rfl,c,by simp⟩
  · let x := OMA.S_oeis_a357579.next l
    let y := OMA.S_oeis_a357579.next (x::l)
    refine ⟨[y,x],rfl,⟨⟨cl,next_valid _⟩,next_valid _⟩,?_⟩
    intro np
    have mem : m∈l := by by_contra h; exact new ⟨np,h⟩
    simp [mem]

private noncomputable def stages (l : List ℕ) (cl : Clean l) : ℕ → {s : List ℕ // Clean s}
  | 0 => ⟨l,cl⟩
  | n+1 =>
    let t := stages l cl n
    let u := extend t.val t.property (n+1)
    ⟨u.choose++t.val,u.choose_spec.2.1⟩

/-- Every clean prefix, including every greedy prefix, extends to an enumeration
of all nonpowers. The completion reaches m within at most 2m further terms. -/
theorem permutation_completion (l : List ℕ) (cl : Clean l) :
    ∃ b : ℕ → ℕ, (∀ n, Clean (((List.range n).map b).reverse)) ∧
      (List.range l.length).map b=l.reverse ∧
      ∀ m, ¬IsPow m → ∃ i<l.length+2*m, b i=m := by
  let R := stages l cl
  let U := fun n => (extend (R n).val (R n).property (n+1)).choose
  have ex (n : ℕ) := (extend (R n).val (R n).property (n+1)).choose_spec
  have step (n : ℕ) : (R (n+1)).val=U n++(R n).val := rfl
  have len (n : ℕ) : (R n).val.length=l.length+2*n := by
    induction n with
    | zero => simp [R,stages]
    | succ n ih => rw [step,List.length_append,(ex n).1,ih]; omega
  let F := fun k => (R k).val.reverse
  have fl (k : ℕ) : (F k).length=l.length+2*k := by simpa [F] using len k
  have fs (k : ℕ) : F (k+1)=F k++(U k).reverse := by simp [F,step]
  let val := fun (k i : ℕ) => ((F k)[i]?).getD 0
  have stable {s t i : ℕ} (st : s≤t) (hi : i<l.length+2*s) : val t i=val s i := by
    induction t,st using Nat.le_induction with
    | base => rfl
    | succ t le ih =>
      have hit : i<(F t).length := by rw [fl]; omega
      dsimp only [val] at *
      rw [fs, List.getElem?_append_left hit,ih]
  let b := fun i => val (i+1) i
  have agrees (k i : ℕ) (hi : i<l.length+2*k) : b i=val k i := by
    rcases le_total k (i+1) with h|h
    · exact stable h hi
    · exact (stable h (by omega)).symm
  have pref {n k : ℕ} (hn : n≤l.length+2*k) : (List.range n).map b=(F k).take n := by
    apply List.ext_getElem
    · simp [fl,Nat.min_eq_left hn]
    · intro i hi hj
      have ii : i<n := by simpa using hi
      have hit : i<(F k).length := (fl k) ▸ (by omega)
      simp [List.getElem_take,agrees k i (by omega),val,List.getElem?_eq_getElem hit]
  refine ⟨b,?_,?_,?_⟩
  · intro n
    rw [pref (k:=n) (by omega),show F n=(R n).val.reverse from rfl,List.take_reverse,List.reverse_reverse]
    exact clean_drop (R n).property _
  · have h := pref (n:=l.length) (k:=0) (by omega)
    change (List.range l.length).map b=l.reverse.take l.length at h
    rwa [List.take_of_length_le (by simp)] at h
  · intro m np
    have nz : m≠0 := fun eq => np ⟨0,2,by decide,by simp [eq]⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have contains : n+1∈F (n+1) := List.mem_reverse.mpr ((ex n).2.2 np)
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp contains
    rw [fl] at hi
    exact ⟨i,hi,by rw [agrees _ _ hi]; simpa [val,List.getElem?_eq_getElem (show i<(F (n+1)).length by rwa [fl])] using eq⟩

end AvoidPowers

namespace AvoidPowers
open OMA.S_oeis_a357579

private noncomputable def value (n : ℕ) := OMA.S_oeis_a357579.next (terms n)
theorem value_eq (n : ℕ) : a (n+1)=value n := by simp [a,terms,value]

theorem mem_history (n m : ℕ) : m∈terms n ↔ ∃ i<n,value i=m := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,hi,e⟩)
      · exact ⟨n,by omega,rfl⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      rcases lt_or_eq_of_le (by omega : i≤n) with lo|rfl
      · exact Or.inr ⟨i,lo,e⟩
      · exact Or.inl e.symm

theorem injective_values : Function.Injective value := by
  have sep {i j : ℕ} (lt : i<j) (e : value i=value j) : False :=
    (next_valid (terms j)).1 ((mem_history j _).2 ⟨i,lt,e⟩)
  intro i j eq
  rcases lt_trichotomy i j with a|a|a
  · exact False.elim (sep a eq)
  · exact a
  · exact False.elim (sep a eq.symm)

private def Block (m n k : ℕ) : Prop := IsPow (m+((terms n).take k).sum)

theorem eventual_obstruction {m : ℕ} (np : ¬IsPow m) (skip : ∀ i,value i≠m) :
    ∃ N, ∀ n≥N, ∃ k, 0<k ∧ k≤n ∧ Block m n k := by
  obtain ⟨N,hi⟩ := Filter.eventually_atTop.1 (injective_values.nat_tendsto_atTop.eventually_gt_atTop m)
  refine ⟨N,fun n hn => ?_⟩
  by_contra! no
  have applied : Admits (terms n) m := by
    refine ⟨fun old => ?_,fun k hk => ?_⟩
    · obtain ⟨i,_,eq⟩ := (mem_history n m).1 old
      exact skip i eq
    · by_cases zero : k=0
      · simpa [zero] using np
      · exact no k (by omega) (by rwa [length_terms] at hk)
  have least : value n ≤ m := Nat.sInf_le (s:={z : ℕ | Admits (terms n) z}) applied
  exact (hi n hn).not_ge least

theorem prefix_difference (n k : ℕ) (hk : k≤n) :
    ((terms n).take k).sum+(terms (n-k)).sum=(terms n).sum := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by omega
    simp [this,terms]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have eq := ih k (by omega)
      simpa [terms,List.take_succ_cons,Nat.add_assoc] using
        congrArg (fun x => OMA.S_oeis_a357579.next (terms n)+x) eq

theorem missing_translated_sums {m : ℕ} (np : ¬IsPow m) (skip : ∀ i,value i≠m) :
    ∃ N, ∀ n≥N, ∃ j<n, IsPow (m+((terms n).sum-(terms j).sum)) := by
  obtain ⟨N,hn⟩ := eventual_obstruction np skip
  refine ⟨N,fun n nn => ?_⟩
  obtain ⟨k,hk,bound,b⟩ := hn n nn
  have eq := prefix_difference n k bound
  exact ⟨n-k,by omega,by rw [show (terms n).sum-(terms (n-k)).sum=((terms n).take k).sum by omega];exact b⟩

end AvoidPowers

namespace OMA.R_oeis_a357579_R2
open AvoidPowers OMA.S_oeis_a357579

/-- Arbitrarily late stages escape any fixed number of recent obstructions,
unless the candidate has already appeared. -/
def H1 : Prop := ∀ m, ¬IsPow m → ∀ K B : ℕ, ∃ n≥B, m∈terms n ∨
  ∀ k ≤ min K n, ¬Block m n k

/-- At sufficiently late stages an obstructed unused candidate always has a
witness of bounded length, with the bound allowed to depend on the candidate. -/
def H2 : Prop := ∀ m, ¬IsPow m → ∃ K B : ℕ, ∀ n≥B, m∉terms n →
  (∃ k≤n, Block m n k) → ∃ k ≤ min K n, Block m n k

theorem necessary (covered : type_of% @OMA.S_oeis_a357579.main) : H1 ∧ H2 := by
  have eventual (m : ℕ) (np : ¬IsPow m) : ∃ i, ∀ n≥i, m∈terms n := by
    obtain ⟨j,hj,e⟩ := covered m np
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    rw [value_eq] at e
    exact ⟨i+1,fun n hn => (mem_history n m).2 ⟨i,by omega,e⟩⟩
  constructor
  · intro m np K B
    obtain ⟨i,hi⟩ := eventual m np
    exact ⟨max B i,le_max_left _ _,Or.inl (hi _ (le_max_right _ _))⟩
  · intro m np
    obtain ⟨i,hi⟩ := eventual m np
    exact ⟨0,i,fun n hn no => False.elim (no (hi n hn))⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357579.main := by
  intro h1 h2 m np
  by_contra! omitted
  have skip (i : ℕ) : value i≠m := by simpa only [←value_eq] using omitted (i+1) (by omega)
  have never (n : ℕ) : m∉terms n := by
    intro h
    obtain ⟨i,_,e⟩ := (mem_history n m).1 h
    exact skip i e
  obtain ⟨N,obs⟩ := eventual_obstruction np skip
  obtain ⟨K,B,detect⟩ := h2 m np
  obtain ⟨n,late,clears⟩ := h1 m np K (max N B)
  obtain ⟨k,_,bound,hk⟩ := obs n (le_trans (le_max_left _ _) late)
  obtain ⟨j,hj,block⟩ := detect n (le_trans (le_max_right _ _) late) (never n) ⟨k,bound,hk⟩
  exact (clears.resolve_left (never n)) j hj block

end OMA.R_oeis_a357579_R2
