import OMAStatements.S_oeis_a239066
import Mathlib

/-!
# Minimal multigrades of positive integers

OEIS A239066 asks for the smallest possible largest entry in two distinct multisets of d+1 positive integers with equal sums of like powers through degree d. For d=5, the minimum is 17, and the only pair at that minimum, up to order, is [1,4,6,12,14,17] and [2,2,9,9,16,16]. Multiplicities are allowed. The proof enumerates all sorted rows of length six bounded by 17 and proves that equal sums and equal weighted fourth and fifth moments distinguish every other pair. Lean checks the finite certificate in its kernel.

The published OEIS examples realize maxima 85, 51, 199, and 627 for degrees 6, 7, 8, and 9 respectively. Four finite lower-bound questions remain. For each, the rows must have identical counts in each residue class modulo 2 and 3. At degrees 8 and 9 the counts modulo 5 also agree, and at degree 9 the counts modulo 4 agree. The proof derives these restrictions from equality of binomial moments using Pascal's identity. They apply to all row entries, without an upper bound on their individual values.

The witness data come from OEIS A239066 (https://oeis.org/A239066). This submission verifies the data, the degree-five lower bound and classification, and the residue restrictions. The reduction states the four higher-degree lower bounds explicitly as hypotheses.
-/

namespace OMA.Multigrades

/-- Enumerate sorted rows with a given number of positive entries and prescribed sum. -/
private def rows (cap : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, s => if s = 0 then [[]] else []
  | k+1, lo, s =>
    if s < lo*(k+1) ∨ cap*(k+1) < s then [] else
    (List.range (cap+1-lo)).flatMap fun i =>
      let x := lo+i
      if x ≤ s then (rows cap k x (s-x)).map (x :: ·) else []

private def weight (x : ℕ) : ℕ := x^4 + 1024*x^5

private def score (l : List ℕ) : ℕ := (l.map weight).sum

/-- Calculate the scores without allocating a complete copy of each row. -/
private def scores (cap : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, s => if s = 0 then [0] else []
  | k+1, lo, s =>
    if s < lo*(k+1) ∨ cap*(k+1) < s then [] else
    (List.range (cap+1-lo)).flatMap fun i =>
      let x := lo+i
      if x ≤ s then (scores cap k x (s-x)).map (weight x + ·) else []

/-- Split according to successive binary digits. A successful tree separates
all entries, whether or not the given digits cover the full key. -/
private def unique (fuel bit : ℕ) (l : List ℕ) : Bool :=
  match l with
  | [] | [_] => true
  | _ :: _ :: _ =>
    match fuel with
    | 0 => false
    | f+1 =>
      let pred := fun x : ℕ => (x / bit) % 2 == 0
      unique f (2*bit) (l.filter pred) && unique f (2*bit) (l.filter (fun x => !pred x))
termination_by structural fuel

private def test (cap len total : ℕ) : Bool := unique 36 1 (scores cap len 1 total)

end OMA.Multigrades

namespace OMA.Multigrades

theorem sum_interval (l : List ℕ) {lo cap : ℕ}
    (h : ∀ x ∈ l, lo ≤ x ∧ x ≤ cap) :
    lo*l.length ≤ l.sum ∧ l.sum ≤ cap*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

theorem rows_complete (l : List ℕ) {cap lo : ℕ} (hs : l.Pairwise (· ≤ ·))
    (hb : ∀ x ∈ l, lo ≤ x ∧ x ≤ cap) : l ∈ rows cap l.length lo l.sum := by
  induction l generalizing lo with
  | nil => simp [rows]
  | cons x l ih =>
    obtain ⟨hlt,hcap⟩ := hb x (by simp)
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hs
    have bounds := sum_interval (x::l) hb
    simp only [List.sum_cons,List.length_cons] at bounds ⊢
    rw [rows, if_neg (by omega)]
    apply List.mem_flatMap.mpr
    refine ⟨x-lo, List.mem_range.mpr (by omega), ?_⟩
    have hsub : lo+(x-lo)=x := by omega
    simp only [hsub, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨l, ih ht (fun a ha => ⟨hx a ha, (hb a (by simp [ha])).2⟩), rfl⟩

theorem scores_eq (cap k lo s : ℕ) :
    scores cap k lo s = (rows cap k lo s).map score := by
  induction k generalizing lo s with
  | zero => by_cases hs : s=0 <;> simp [rows,scores,hs,score]
  | succ k ih =>
    rw [rows, scores]
    split
    · rfl
    · rw [List.map_flatMap]
      apply List.flatMap_congr
      intro i _
      dsimp only
      split
      · simp [ih, List.map_map, Function.comp_def,score]
      · rfl

theorem nodup_split (pred : ℕ → Bool) (l : List ℕ)
    (a : (l.filter pred).Nodup) (b : (l.filter (fun x => !pred x)).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases e : pred x with
    | true =>
      simp [e] at a b
      exact List.nodup_cons.mpr ⟨a.1, ih a.2 b⟩
    | false =>
      simp [e] at a b
      exact List.nodup_cons.mpr ⟨b.1, ih a b.2⟩

theorem unique_nodup (fuel bit : ℕ) (l : List ℕ) (h : unique fuel bit l = true) : l.Nodup := by
  induction fuel generalizing bit l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b,l⟩⟩ <;> simp_all [unique]
  | succ f ih =>
    rcases l with _ | ⟨a, _ | ⟨b,l⟩⟩
    · simp
    · simp
    · rw [unique, Bool.and_eq_true] at h
      exact nodup_split _ _ (ih _ _ h.1) (ih _ _ h.2)

theorem score_injective {cap k s : ℕ} (ev : test cap k s = true)
    {u v : List ℕ} (hu : u ∈ rows cap k 1 s) (hv : v ∈ rows cap k 1 s)
    (eq : score u = score v) : u = v := by
  have hn := unique_nodup _ _ _ ev
  rw [scores_eq] at hn
  exact List.inj_on_of_nodup_map hn hu hv eq

end OMA.Multigrades

namespace OMA.Multigrades

private def best : List ℕ := [1,4,6,12,14,17]
private def other : List ℕ := [2,2,9,9,16,16]

private def candidates (s : ℕ) : List (List ℕ) :=
  if s=54 then (rows 17 6 1 s).erase best else rows 17 6 1 s

private def good (s : ℕ) : Bool :=
  unique 36 1 (if s=54 then (candidates s).map score else scores 17 6 1 s)

theorem in_candidates {s : ℕ} {l : List ℕ} (hl : l ∈ rows 17 6 1 s) (he : l ≠ best) :
    l ∈ candidates s := by
  unfold candidates
  split
  · exact (List.mem_erase_of_ne he).2 hl
  · exact hl

theorem injective_except {s : ℕ} (cert : good s = true) {x y : List ℕ}
    (hx : x ∈ rows 17 6 1 s) (hy : y ∈ rows 17 6 1 s)
    (ex : x ≠ best) (ey : y ≠ best) (he : score x = score y) : x=y := by
  have hk : ((candidates s).map score).Nodup := by
    by_cases hs : s=54
    · exact unique_nodup 36 1 _ (by simpa only [good,if_pos hs] using cert)
    · rw [candidates,if_neg hs,← scores_eq]
      exact unique_nodup 36 1 _ (by simpa only [good,if_neg hs] using cert)
  exact List.inj_on_of_nodup_map hk (in_candidates hx ex) (in_candidates hy ey) he

end OMA.Multigrades

namespace OMA.Multigrades

set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
theorem all_fingerprints (s : ℕ) (hs : s ≤ 102) : good s = true := by
  interval_cases s <;> decide +kernel

end OMA.Multigrades

namespace OMA.Multigrades
open OMA.S_oeis_a239066

private def Attained (n m : ℕ) : Prop := ∃ X Y : Multiset ℕ, IsPositiveIdealMultigrade n X Y ∧
  (∀ x ∈ X, x ≤ m) ∧ (∀ y ∈ Y, y ≤ m)

theorem from_rows {n cap : ℕ} (u v : List ℕ)
    (lu : u.length = n+1) (lv : v.length = n+1)
    (hne : (u : Multiset ℕ) ≠ (v : Multiset ℕ))
    (hu : ∀ x ∈ u, 0 < x ∧ x ≤ cap) (hv : ∀ x ∈ v, 0 < x ∧ x ≤ cap)
    (eq : ∀ k : Fin (n+1), 0 < k.val →
      (u.map (· ^ k.val)).sum = (v.map (· ^ k.val)).sum) : Attained n cap := by
  refine ⟨u,v,⟨lu,lv,hne,fun x hx => (hu x hx).1, fun x hx => (hv x hx).1, ?_⟩,
    fun x hx => (hu x hx).2, fun x hx => (hv x hx).2⟩
  intro k hk
  obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hk
  exact eq ⟨k, by omega⟩ hl

theorem witness_5 : Attained 5 17 := by
  apply from_rows [1, 4, 6, 12, 14, 17] [2, 2, 9, 9, 16, 16] <;> decide +kernel

theorem witness_6 : Attained 6 85 := by
  apply from_rows [1, 19, 20, 51, 57, 80, 82] [2, 12, 31, 40, 69, 71, 85] <;> decide +kernel

theorem witness_7 : Attained 7 51 := by
  apply from_rows [1, 5, 10, 24, 28, 42, 47, 51] [2, 3, 12, 21, 31, 40, 49, 50] <;> decide +kernel

theorem witness_8 : Attained 8 199 := by
  apply from_rows [1, 25, 31, 84, 87, 134, 158, 182, 198] [2, 18, 42, 66, 113, 116, 169, 175, 199] <;> decide +kernel

theorem witness_9 : Attained 9 627 := by
  apply from_rows [1, 13, 126, 214, 215, 413, 414, 502, 615, 627] [6, 7, 134, 183, 243, 385, 445, 494, 621, 622] <;> decide +kernel

end OMA.Multigrades

namespace OMA.Multigrades
open OMA.S_oeis_a239066

theorem score_moments (l : List ℕ) : score l =
    (l.map (· ^ 4)).sum + 1024*(l.map (· ^ 5)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [score,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [weight,Nat.mul_add]
    omega

theorem classified_rows {x y : List ℕ} (lx : x.length = 6) (ly : y.length = 6)
    (sx : x.Pairwise (· ≤ ·)) (sy : y.Pairwise (· ≤ ·))
    (bx : ∀ t ∈ x, 1 ≤ t ∧ t ≤ 17) (by' : ∀ t ∈ y, 1 ≤ t ∧ t ≤ 17)
    (hs : x.sum = y.sum) (hk : score x = score y) (hne : x ≠ y) :
    (x = best ∧ y = other) ∨ (x = other ∧ y = best) := by
  have rx := rows_complete x sx bx
  have ry := rows_complete y sy by'
  rw [lx] at rx
  rw [ly, ← hs] at ry
  have cap := (sum_interval x bx).2
  rw [lx] at cap
  have cert := all_fingerprints x.sum (by omega)
  have ro : other ∈ rows 17 6 1 54 := by
    have h := rows_complete other (by decide) (cap:=17) (lo:=1) (by decide)
    exact h
  have en : other ≠ best := by decide
  have keq : score best = score other := by decide +kernel
  by_cases ex : x=best
  · subst x
    exact Or.inl ⟨rfl, injective_except cert ry ro (Ne.symm hne) en (hk.symm.trans keq)⟩
  · by_cases ey : y=best
    · subst y
      have ht : x.sum = 54 := hs
      rw [ht] at rx cert
      exact Or.inr ⟨injective_except cert rx ro ex en (hk.trans keq),rfl⟩
    · exact (hne (injective_except cert rx ry ex ey hk)).elim

/-- At the minimum there is exactly one unordered pair of multisets. -/
theorem optimal_pair {X Y : Multiset ℕ} (h : IsPositiveIdealMultigrade 5 X Y)
    (hx : ∀ x ∈ X, x ≤ 17) (hy : ∀ y ∈ Y, y ≤ 17) :
    (X = (best : Multiset ℕ) ∧ Y = (other : Multiset ℕ)) ∨
    (X = (other : Multiset ℕ) ∧ Y = (best : Multiset ℕ)) := by
  obtain ⟨cx,cy,neq,px,py,mom⟩ := h
  let u := X.sort (· ≤ ·)
  let v := Y.sort (· ≤ ·)
  have ux : (u : Multiset ℕ) = X := Multiset.sort_eq _ _
  have vy : (v : Multiset ℕ) = Y := Multiset.sort_eq _ _
  have mom' (k : ℕ) (hk : k ∈ Finset.Icc 1 5) :
      (u.map (· ^ k)).sum = (v.map (· ^ k)).sum := by
    have hm := mom k hk
    rw [← ux,← vy] at hm
    exact hm
  have e1 : u.sum=v.sum := by simpa using mom' 1 (by decide)
  have ek : score u = score v := by
    rw [score_moments,score_moments,mom' 4 (by decide),mom' 5 (by decide)]
  have el : u ≠ v := fun he => neq (ux.symm.trans ((congrArg (fun l : List ℕ => (l : Multiset ℕ)) he).trans vy))
  have hb := classified_rows (x:=u) (y:=v)
    (by simpa [u] using cx) (by simpa [v] using cy)
    (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _)
    (fun a ha => ⟨px a ((Multiset.mem_sort _).mp ha),hx a ((Multiset.mem_sort _).mp ha)⟩)
    (fun a ha => ⟨py a ((Multiset.mem_sort _).mp ha),hy a ((Multiset.mem_sort _).mp ha)⟩) e1 ek el
  rw [← ux,← vy]
  rcases hb with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact Or.inl ⟨congrArg _ hu,congrArg _ hv⟩
  · exact Or.inr ⟨congrArg _ hu,congrArg _ hv⟩

theorem degree_five : IsSmallestMaxIdealMultigrade 5 17 := by
  refine ⟨witness_5, ?_⟩
  intro X Y h
  by_contra! small
  obtain ⟨ha,hb⟩ := small
  have r := optimal_pair h (fun a m => (ha a m).le) (fun a m => (hb a m).le)
  have inc : 17 ∈ (best : Multiset ℕ) := by decide
  rcases r with ⟨hx,_⟩ | ⟨_,hy⟩
  · exact (Nat.lt_irrefl 17) (ha 17 (hx ▸ inc))
  · exact (Nat.lt_irrefl 17) (hb 17 (hy ▸ inc))

end OMA.Multigrades

namespace OMA.Multigrades

private def mixed (l : List ℕ) (k j : ℕ) : ℕ :=
  (l.map (fun x => x^j * x.descFactorial k)).sum

theorem falling_step (x k : ℕ) : x.descFactorial (k+1) + k*x.descFactorial k = x*x.descFactorial k := by
  rw [Nat.descFactorial_succ]
  by_cases h : k ≤ x
  · rw [← Nat.add_mul, Nat.sub_add_cancel h]
  · rw [(Nat.descFactorial_eq_zero_iff_lt).2 (by omega)]
    simp

theorem mixed_step (l : List ℕ) (k j : ℕ) :
    mixed l (k+1) j + k*mixed l k j = mixed l k (j+1) := by
  induction l with
  | nil => simp [mixed]
  | cons x l ih =>
    have step := congrArg (fun z => x^j*z) (falling_step x k)
    simp only [mixed,List.map_cons,List.sum_cons] at ih ⊢
    simp only [Nat.pow_succ] at *
    linear_combination (norm := ring_nf) step + ih

theorem mixed_eq {u v : List ℕ} {n : ℕ}
    (hm : ∀ j ≤ n, (u.map (· ^ j)).sum = (v.map (· ^ j)).sum)
    (k j : ℕ) (bound : k+j ≤ n) : mixed u k j = mixed v k j := by
  induction k generalizing j with
  | zero => simpa [mixed] using hm j (by omega)
  | succ k ih =>
    have a := mixed_step u k j
    have b := mixed_step v k j
    rw [ih j (by omega), ih (j+1) (by omega)] at a
    omega

theorem mixed_choose (l : List ℕ) (k : ℕ) :
    mixed l k 0 = k.factorial * (l.map (fun x => x.choose k)).sum := by
  induction l with
  | nil => simp [mixed]
  | cons x l ih =>
    simp only [mixed,List.map_cons,List.sum_cons,pow_zero,one_mul] at ih ⊢
    rw [Nat.descFactorial_eq_factorial_mul_choose, ih, Nat.mul_add]

theorem choose_moments_eq {u v : List ℕ} {n : ℕ}
    (hm : ∀ j ≤ n, (u.map (· ^ j)).sum = (v.map (· ^ j)).sum) {k : ℕ} (hk : k ≤ n) :
    (u.map (fun x => x.choose k)).sum = (v.map (fun x => x.choose k)).sum := by
  have e := mixed_eq hm k 0 (by omega)
  rw [mixed_choose,mixed_choose] at e
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) e

private def binForm : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | a::cs, k, x => a*x.choose k + binForm cs (k+1) x

private def shifted : List ℕ → List ℕ
  | [] => []
  | a :: cs => (a+cs.headD 0) :: shifted cs

theorem form_shift_succ (cs : List ℕ) (k x : ℕ) :
    binForm cs (k+1) (x+1) =
    cs.headD 0 * x.choose k + binForm (shifted cs) (k+1) x := by
  induction cs generalizing k with
  | nil => simp [binForm,shifted]
  | cons a cs ih =>
    simp only [List.headD_cons,binForm,shifted,Nat.choose_succ_succ]
    rw [ih (k+1)]
    ring

theorem form_shift (cs : List ℕ) (x : ℕ) :
    binForm cs 0 (x+1) = binForm (shifted cs) 0 x := by
  cases cs with
  | nil => rfl
  | cons a cs =>
    simp only [binForm,shifted,Nat.choose_zero_right,Nat.mul_one]
    rw [form_shift_succ cs 0 x]
    simp [Nat.add_assoc]

theorem form_mod (cs : List ℕ) (k x m : ℕ) :
    binForm cs k x ≡ binForm (cs.map (· % m)) k x [MOD m] := by
  induction cs generalizing k with
  | nil => rfl
  | cons a cs ih =>
    simp only [binForm,List.map_cons]
    exact ((Nat.mod_modEq a m).symm.mul_right _).add (ih (k+1))

theorem sum_form_cons (u : List ℕ) (a : ℕ) (cs : List ℕ) (k : ℕ) :
    (u.map (binForm (a::cs) k)).sum = a*(u.map (fun x => x.choose k)).sum +
        (u.map (binForm cs (k+1))).sum := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    rw [ih]
    change a*x.choose k+binForm cs (k+1) x+_ = _
    omega

theorem sum_form_equal {u v : List ℕ} {n : ℕ}
    (hm : ∀ j ≤ n, (u.map (· ^ j)).sum = (v.map (· ^ j)).sum)
    (cs : List ℕ) (k : ℕ) (h : k+cs.length ≤ n+1) :
    (u.map (binForm cs k)).sum = (v.map (binForm cs k)).sum := by
  induction cs generalizing k with
  | nil => simp [binForm]
  | cons a cs ih =>
    simp only [List.length_cons] at h
    rw [sum_form_cons,sum_form_cons,choose_moments_eq hm (by omega : k ≤ n), ih (k+1) (by omega)]

end OMA.Multigrades

namespace OMA.Multigrades

/-- The offset r selects the class of minus r modulo q. -/
private def residueCount (l : List ℕ) (q r : ℕ) := (l.filter (fun x => (x+r)%q == 0)).length

private def transitions (tab : List (List ℕ)) (q m d : ℕ) : Prop :=
  ∀ r : Fin q, ((tab[r.val]!).length ≤ d+1) ∧
    binForm (tab[r.val]!) 0 0 % m = (if r.val=0 then 1 else 0) % m ∧
    ((shifted (tab[r.val]!)).map (· % m)) = tab[(r.val+1)%q]!

theorem periodic_form {tab : List (List ℕ)} {q m d : ℕ} (hq : 0 < q)
    (cert : transitions tab q m d) (x : ℕ) (r : Fin q) :
    binForm (tab[r.val]!) 0 x ≡ (if (x+r.val)%q=0 then 1 else 0) [MOD m] := by
  induction x generalizing r with
  | zero =>
    simpa only [Nat.ModEq,Nat.zero_add,Nat.mod_eq_of_lt r.isLt] using (cert r).2.1
  | succ x ih =>
    let t : Fin q := ⟨(r.val+1)%q, Nat.mod_lt _ hq⟩
    rw [form_shift]
    have next := form_mod (shifted (tab[r.val]!)) 0 x m
    rw [(cert r).2.2] at next
    have idx : (x+t.val)%q=(x+1+r.val)%q := by
      dsimp [t]
      rw [Nat.add_mod_mod]
      congr 1
      omega
    have h := ih t
    rw [idx] at h
    exact next.trans h

theorem sum_indicator {tab : List (List ℕ)} {q m d : ℕ} (hq : 0 < q)
    (cert : transitions tab q m d) (l : List ℕ) (r : Fin q) :
    (l.map (binForm (tab[r.val]!) 0)).sum ≡ residueCount l q r.val [MOD m] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have add := (periodic_form hq cert x r).add ih
    by_cases h : (x+r.val)%q=0 <;>
      simpa [residueCount,h,Nat.add_comm] using add

theorem residue_sieve {u v : List ℕ} {q m d : ℕ} {tab : List (List ℕ)}
    (hq : 0 < q) (cert : transitions tab q m d)
    (hm : ∀ j ≤ d, (u.map (· ^ j)).sum = (v.map (· ^ j)).sum) (r : Fin q) :
    residueCount u q r.val ≡ residueCount v q r.val [MOD m] := by
  have left := sum_indicator hq cert u r
  have right := sum_indicator hq cert v r
  rw [sum_form_equal hm (tab[r.val]!) 0 (by simpa using (cert r).1)] at left
  exact left.symm.trans right

theorem residue_eq_of_short {u v : List ℕ} {q m d : ℕ} {tab : List (List ℕ)}
    (hq : 0 < q) (cert : transitions tab q m d) (hu : u.length < m) (hv : v.length < m)
    (hm : ∀ j ≤ d, (u.map (· ^ j)).sum = (v.map (· ^ j)).sum) (r : Fin q) :
    residueCount u q r.val = residueCount v q r.val := by
  have e := residue_sieve hq cert hm r
  have bu : residueCount u q r.val < m := lt_of_le_of_lt (List.length_filter_le ..) hu
  have bv : residueCount v q r.val < m := lt_of_le_of_lt (List.length_filter_le ..) hv
  change residueCount u q r.val % m = residueCount v q r.val % m at e
  simpa only [Nat.mod_eq_of_lt bu,Nat.mod_eq_of_lt bv] using e

end OMA.Multigrades

namespace OMA.Multigrades

private def table_2 : List (List ℕ) := [[1, 15, 2, 12, 8], [0, 1, 14, 4, 8]]

theorem transitions_2 : transitions table_2 2 16 4 := by
  unfold transitions
  decide +kernel

/-- Equality of moments through degree 4 fixes every residue count modulo 2 for rows of size less than 16. -/
theorem same_residues_2 {u v : List ℕ} (hu : u.length < 16) (hv : v.length < 16)
    (hm : ∀ j ≤ 4, (u.map (· ^ j)).sum = (v.map (· ^ j)).sum) (r : Fin 2) :
    residueCount u 2 r.val = residueCount v 2 r.val :=
  residue_eq_of_short (by decide) transitions_2 hu hv hm r

private def table_3 : List (List ℕ) := [[1, 26, 1, 0, 24, 9, 9], [0, 0, 1, 24, 6, 18, 9], [0, 1, 25, 3, 24, 0, 9]]

theorem transitions_3 : transitions table_3 3 27 6 := by
  unfold transitions
  decide +kernel

/-- Equality of moments through degree 6 fixes every residue count modulo 3 for rows of size less than 27. -/
theorem same_residues_3 {u v : List ℕ} (hu : u.length < 27) (hv : v.length < 27)
    (hm : ∀ j ≤ 6, (u.map (· ^ j)).sum = (v.map (· ^ j)).sum) (r : Fin 3) :
    residueCount u 3 r.val = residueCount v 3 r.val :=
  residue_eq_of_short (by decide) transitions_3 hu hv hm r

private def table_5 : List (List ℕ) := [[1, 24, 1, 24, 1, 0, 20, 20, 20], [0, 0, 0, 0, 1, 20, 15, 15, 20], [0, 0, 0, 1, 21, 10, 5, 10, 20], [0, 0, 1, 22, 6, 15, 15, 5, 20], [0, 1, 23, 3, 21, 5, 20, 0, 20]]

theorem transitions_5 : transitions table_5 5 25 8 := by
  unfold transitions
  decide +kernel

/-- Equality of moments through degree 8 fixes every residue count modulo 5 for rows of size less than 25. -/
theorem same_residues_5 {u v : List ℕ} (hu : u.length < 25) (hv : v.length < 25)
    (hm : ∀ j ≤ 8, (u.map (· ^ j)).sum = (v.map (· ^ j)).sum) (r : Fin 5) :
    residueCount u 5 r.val = residueCount v 5 r.val :=
  residue_eq_of_short (by decide) transitions_5 hu hv hm r

private def table_4 : List (List ℕ) := [[1, 15, 1, 15, 2, 10, 0, 12, 8, 8], [0, 0, 0, 1, 12, 10, 12, 4, 0, 8], [0, 0, 1, 13, 6, 6, 0, 4, 8, 8], [0, 1, 14, 3, 12, 6, 4, 12, 0, 8]]

theorem transitions_4 : transitions table_4 4 16 9 := by
  unfold transitions
  decide +kernel

/-- Equality of moments through degree 9 fixes every residue count modulo 4 for rows of size less than 16. -/
theorem same_residues_4 {u v : List ℕ} (hu : u.length < 16) (hv : v.length < 16)
    (hm : ∀ j ≤ 9, (u.map (· ^ j)).sum = (v.map (· ^ j)).sum) (r : Fin 4) :
    residueCount u 4 r.val = residueCount v 4 r.val :=
  residue_eq_of_short (by decide) transitions_4 hu hv hm r

end OMA.Multigrades

namespace OMA.Multigrades
open OMA.S_oeis_a239066

private def sameMoments (d : ℕ) (u v : List ℕ) : Prop :=
  ∀ j ≤ d, (u.map (· ^ j)).sum = (v.map (· ^ j)).sum

private def possibleRow (d m : ℕ) (u : List ℕ) : Prop :=
  u.length=d+1 ∧ u.Pairwise (· ≤ ·) ∧ ∀ a ∈ u, 0 < a ∧ a < m

private def agreeAt (q : ℕ) (u v : List ℕ) : Prop :=
  ∀ r : Fin q, residueCount u q r.val = residueCount v q r.val

private def sieve (d : ℕ) (u v : List ℕ) : Prop :=
  agreeAt 2 u v ∧ agreeAt 3 u v ∧ (8 ≤ d → agreeAt 5 u v) ∧ (9 ≤ d → agreeAt 4 u v)

theorem pass_sieve {d : ℕ} {u v : List ℕ} (h6 : 6 ≤ d) (h9 : d ≤ 9)
    (lu : u.length=d+1) (lv : v.length=d+1) (mom : sameMoments d u v) : sieve d u v := by
  refine ⟨same_residues_2 (by omega) (by omega) (fun j hj => mom j (by omega)),
    same_residues_3 (by omega) (by omega) (fun j hj => mom j (by omega)), ?_, ?_⟩
  · intro h
    exact same_residues_5 (by omega) (by omega) (fun j hj => mom j (by omega))
  · intro h
    exact same_residues_4 (by omega) (by omega) (fun j hj => mom j (by omega))

theorem lower_from_rows {d m : ℕ} (h6 : 6 ≤ d) (h9 : d ≤ 9) (upper : Attained d m)
    (lower : ∀ u v : List ℕ, possibleRow d m u → possibleRow d m v →
      sieve d u v → sameMoments d u v → u=v) : IsSmallestMaxIdealMultigrade d m := by
  refine ⟨upper,?_⟩
  intro X Y valid
  obtain ⟨cx,cy,neq,px,py,hm⟩ := valid
  by_contra! small
  let u := X.sort (· ≤ ·)
  let v := Y.sort (· ≤ ·)
  have ux : (u : Multiset ℕ) = X := Multiset.sort_eq _ _
  have vy : (v : Multiset ℕ) = Y := Multiset.sort_eq _ _
  have lu : u.length = d+1 := by simpa [u] using cx
  have lv : v.length = d+1 := by simpa [v] using cy
  have mom : sameMoments d u v := by
    intro j hj
    rcases j with _ | j
    · simp [lu,lv]
    · have h := hm (j+1) (Finset.mem_Icc.mpr ⟨by omega,hj⟩)
      rw [← ux,← vy] at h
      exact h
  have bu : possibleRow d m u := by
    refine ⟨lu,Multiset.pairwise_sort _ _,fun a ha => ?_⟩
    have inc : a ∈ X := (Multiset.mem_sort _).mp ha
    exact ⟨px a inc, small.1 a inc⟩
  have bv : possibleRow d m v := by
    refine ⟨lv,Multiset.pairwise_sort _ _,fun a ha => ?_⟩
    have inc : a ∈ Y := (Multiset.mem_sort _).mp ha
    exact ⟨py a inc, small.2 a inc⟩
  exact neq (ux.symm.trans ((congrArg (fun l : List ℕ => (l : Multiset ℕ))
    (lower u v bu bv (pass_sieve h6 h9 lu lv mom) mom)).trans vy))

end OMA.Multigrades

namespace OMA.R_oeis_a239066_R1
open OMA.Multigrades

def H1 : Prop := ∀ u v : List ℕ, possibleRow 6 85 u → possibleRow 6 85 v →
  sieve 6 u v → sameMoments 6 u v → u=v

def H2 : Prop := ∀ u v : List ℕ, possibleRow 7 51 u → possibleRow 7 51 v →
  sieve 7 u v → sameMoments 7 u v → u=v

def H3 : Prop := ∀ u v : List ℕ, possibleRow 8 199 u → possibleRow 8 199 v →
  sieve 8 u v → sameMoments 8 u v → u=v

def H4 : Prop := ∀ u v : List ℕ, possibleRow 9 627 u → possibleRow 9 627 v →
  sieve 9 u v → sameMoments 9 u v → u=v

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a239066.main := by
  intro h₁ h₂ h₃ h₄
  exact ⟨degree_five,lower_from_rows (by decide) (by decide) witness_6 h₁,
    lower_from_rows (by decide) (by decide) witness_7 h₂,
    lower_from_rows (by decide) (by decide) witness_8 h₃,
    lower_from_rows (by decide) (by decide) witness_9 h₄⟩

end OMA.R_oeis_a239066_R1
