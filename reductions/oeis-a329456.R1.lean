import OMAStatements.S_oeis_a329456
import Mathlib

/-!
# Existence and the first 78 terms of the least prime-window sequence

A329456 asks for the earliest infinite sequence of distinct nonnegative integers in which exactly four of the ten pair sums in every five consecutive positions are prime. It also asks whether this sequence contains every nonnegative integer.

This partial result proves unconditionally that an infinite valid sequence exists and that there is a unique lexicographically earliest one. It certifies all 78 terms published in the OEIS entry, including the greedy choices relative to every smaller alternative. In particular the earliest infinite sequence takes every value from 0 through 61. Surjectivity for all larger values remains open.

The construction appends 108, 115, 82, 69 to the 78 entries. From index 78 on, repeat residues 0,1,4,3,2,5 modulo 6. Each adjacent residue sum is coprime to 6, so Dirichlet's theorem lets us make each adjacent sum prime while choosing the new term beyond any prescribed bound. Every pair at distances 2, 3 or 4 has sum divisible by 2 or 3 and is large enough to be composite. The four adjacent pairs give exactly four prime sums per window. The four bridge values and all earlier windows are checked directly by the Lean kernel. This proves that the observed greedy prefix really has an infinite continuation.

Among all infinite valid words, recursively minimize the next digit over the still-possible infinite continuations. Every finite portion of the diagonal word agrees with a valid continuation. This establishes injectivity, the window property, and global lexicographic minimality. Local checks exclude every smaller choice at the 78 certified positions.

The two unproved sufficient hypotheses concern the remaining surjectivity question. The first asks for a future position where an as-yet unobserved target is locally compatible with the preceding four values. The second asks for an infinite continuation after such an insertion when all smaller nonnegative integers have appeared. Only four pair tests change upon inserting a single candidate.

Credit to M. F. Hasler and Eric Angelini for the problem, the OEIS contributors for the published terms and discussion of prime constellations, and OriRune for the Lean statement. https://oeis.org/A329456
-/

namespace A329456
open OMA.S_oeis_a329456

private def digits : Fin 6 → ℕ := ![0,1,4,3,2,5]
private def phase (n : ℕ) : ℕ := digits ⟨n%6,Nat.mod_lt _ (by decide)⟩

theorem phase_lt (n : ℕ) : phase n < 6 := by
  have h : ∀ i : Fin 6, digits i < 6 := by decide
  exact h _

theorem phase_add (n k : ℕ) : phase (n+k) = phase (n%6+k) := by
  unfold phase
  congr 1
  apply Fin.ext
  exact (Nat.mod_add_mod n 6 k).symm

theorem adjacent_coprime (n : ℕ) : Nat.Coprime (phase n + phase (n+1)) 6 := by
  have h : ∀ i : Fin 6, Nat.Coprime (phase i + phase (i.val+1)) 6 := by decide
  simpa only [phase, Nat.mod_mod, Nat.mod_add_mod] using h ⟨n%6,Nat.mod_lt _ (by decide)⟩

theorem prime_mod_six {p : ℕ} (hp : p.Prime) (big : 3 < p) : p%6=1 ∨ p%6=5 := by
  have h2 : ¬2 ∣ p := fun h => Nat.not_prime_of_dvd_of_lt h (by decide) (by omega) hp
  have h3 : ¬3 ∣ p := fun h => Nat.not_prime_of_dvd_of_lt h (by decide) big hp
  omega

theorem path_windows (a : ℕ → ℕ) (n : ℕ)
    (res : ∀ i : Fin 5, a (n+i.val)%6 = phase (n+i.val))
    (big : ∀ i : Fin 5, 3 < a (n+i.val))
    (edges : ∀ i : Fin 4, Nat.Prime (a (n+i.val)+a (n+i.val+1))) : primeSumCount a n = 4 := by
  classical
  have table : ∀ k : Fin 6, ∀ i j : Fin 5, i < j →
      ((phase (k.val+i.val)+phase (k.val+j.val))%6=1 ∨
        (phase (k.val+i.val)+phase (k.val+j.val))%6=5) → j.val=i.val+1 := by decide
  have eqF : (Finset.univ.filter fun ij : Fin 5 × Fin 5 =>
    ij.1 < ij.2 ∧ Nat.Prime (a (n+ij.1.val)+a (n+ij.2.val))) =
      Finset.univ.filter (fun ij : Fin 5 × Fin 5 => ij.2.val=ij.1.val+1) := by
    ext ij
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hlt,hp⟩
      have modp := prime_mod_six hp (by have := big ij.1; omega)
      rw [Nat.add_mod, res, res, phase_add n ij.1.val, phase_add n ij.2.val] at modp
      exact table ⟨n%6,Nat.mod_lt _ (by decide)⟩ ij.1 ij.2 hlt modp
    · intro h
      have hi := ij.2.isLt
      refine ⟨by change ij.1.val < ij.2.val;omega,?_⟩
      simpa only [h, Nat.add_assoc] using edges ⟨ij.1.val,by omega⟩
  unfold primeSumCount
  rw [eqF]
  decide

theorem next_exists {x n : ℕ} (hx : x%6=phase n) (B : ℕ) :
    ∃ y, B < y ∧ x < y ∧ y%6=phase (n+1) ∧ (x+y).Prime := by
  obtain ⟨p,hp,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (B+2*x+6)
    (q:=6) (a:=phase n+phase (n+1)) (by decide) (adjacent_coprime n)
  have hres : p%6 = (phase n+phase (n+1))%6 := cong
  refine ⟨p-x,by omega,by omega,?_,by rwa [Nat.add_sub_of_le (by omega)]⟩
  have h1 := phase_lt n
  have h2 := phase_lt (n+1)
  omega

private noncomputable def next (x n B : ℕ) : ℕ :=
  if hx : x%6=phase n then Nat.find (next_exists hx B) else 0

theorem next_spec {x n : ℕ} (hx : x%6=phase n) (B : ℕ) :
    B < next x n B ∧ x < next x n B ∧
      next x n B % 6=phase (n+1) ∧ (x+next x n B).Prime := by
  simp only [next,dif_pos hx]
  exact Nat.find_spec (next_exists hx B)
end A329456

namespace A329456
open OMA.S_oeis_a329456

/-- The 78 published terms, followed by four terms joining the periodic residue pattern. -/
private def seed : List ℕ :=
  [0, 1, 2, 3, 24, 4, 5, 7, 8, 6, 9, 10, 11, 13, 18, 12, 16, 19, 29, 25, 42, 14, 15, 17, 20, 21, 22, 23, 26, 38, 45, 27, 28, 33, 40, 32, 31, 39, 30, 41, 48, 49, 36, 35, 34, 37, 43, 66, 47, 50, 46, 51, 52, 53, 55, 54, 44, 56, 83, 63, 59, 68, 64, 67, 72, 85, 57, 70, 79, 78, 58, 60, 61, 121, 76, 71, 90, 73, 108, 115, 82, 69]

private def value (n : ℕ) := seed.getD n 0

/-- Inverse table for the finite prefix and its joining terms. -/
private def position (k : ℕ) := ([0, 1, 2, 3, 5, 6, 9, 7, 8, 10, 11, 12, 15, 13, 21, 22, 16, 23, 14, 17, 24, 25, 26, 27, 4, 19, 28, 31, 32, 18, 38, 36, 35, 33, 44, 43, 42, 45, 29, 37, 34, 39, 20, 46, 56, 30, 50, 48, 40, 41, 49, 51, 52, 53, 55, 54, 57, 66, 70, 60, 71, 72, 82, 59, 62, 82, 47, 63, 61, 81, 67, 75, 64, 77, 82, 82, 74, 82, 69, 68, 82, 82, 80, 58, 82, 65, 82, 82, 82, 82, 76, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 78, 82, 82, 82, 82, 82, 82, 79, 82, 82, 82, 82, 82, 73] : List ℕ).getD k 82

private noncomputable def tail (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 69
  | k+1 => next (tail B k) (81+k) (max 121 (B k))

theorem tail_res (B : ℕ → ℕ) (k : ℕ) : tail B k % 6 = phase (81+k) := by
  induction k with
  | zero => change 69 % 6 = phase 81; decide
  | succ k ih =>
    simpa only [tail,Nat.add_assoc] using (next_spec ih (max 121 (B k))).2.2.1

theorem tail_step (B : ℕ → ℕ) (k : ℕ) :
    max 121 (B k) < tail B (k+1) ∧ tail B k < tail B (k+1) ∧
      (tail B k + tail B (k+1)).Prime := by
  have h := next_spec (tail_res B k) (max 121 (B k))
  exact ⟨h.1,h.2.1,h.2.2.2⟩

private noncomputable def whole (B : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n < 81 then value n else tail B (n-81)

theorem whole_seed (B : ℕ → ℕ) {n : ℕ} (hn : n < 82) : whole B n = value n := by
  by_cases h : n < 81
  · simp [whole,h]
  · have : n=81 := by omega
    subst n; rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem whole_injective (B : ℕ → ℕ) : Function.Injective (whole B) := by
  have inverse : ∀ i : Fin 82, position (value i) = i.val := by decide +kernel
  have older (i j : Fin 82) (e : value i = value j) : i = j :=
    Fin.ext ((inverse i).symm.trans ((congrArg position e).trans (inverse j)))
  have cap : ∀ i : Fin 82, value i ≤ 121 := by decide +kernel
  have later {n : ℕ} (hn : 82 ≤ n) : 121 < whole B n := by
    have h := (tail_step B (n-82)).1
    simpa [whole,show ¬ n < 81 by omega,show n-81=n-82+1 by omega] using
      (le_max_left 121 (B (n-82))).trans_lt h
  intro i j h
  by_cases hi : i<82 <;> by_cases hj : j<82
  · rw [whole_seed B hi, whole_seed B hj] at h
    exact congrArg Fin.val (older ⟨i,hi⟩ ⟨j,hj⟩ h)
  · have a := cap ⟨i,hi⟩
    have b := later (Nat.le_of_not_gt hj)
    rw [← h,whole_seed B hi] at b
    exact False.elim (a.not_gt b)
  · have a := cap ⟨j,hj⟩
    have b := later (Nat.le_of_not_gt hi)
    rw [h,whole_seed B hj] at b
    exact False.elim (a.not_gt b)
  · have mon : StrictMono (tail B) := strictMono_nat_of_lt_succ fun k => (tail_step B k).2.1
    simp only [whole, if_neg (show ¬ i<81 by omega), if_neg (show ¬ j<81 by omega)] at h
    have := mon.injective h
    omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem whole_window (B : ℕ → ℕ) (n : ℕ) : primeSumCount (whole B) n = 4 := by
  by_cases small : n < 78
  · have old : ∀ j : Fin 78, primeSumCount value j=4 := by decide +kernel
    have h := old ⟨n,small⟩
    unfold primeSumCount at h ⊢
    convert h using 2
    apply Finset.filter_congr
    intro ij _
    have i := ij.1.isLt
    have j := ij.2.isLt
    rw [whole_seed B (n:=n+ij.1.val) (by omega),whole_seed B (n:=n+ij.2.val) (by omega)]
  · have res (k : ℕ) (hk : 78 ≤ k) : whole B k % 6 = phase k := by
      by_cases t : k < 81
      · rw [whole_seed B (by omega)]; interval_cases k <;> decide
      · simpa [whole,t,show 81+(k-81)=k by omega] using tail_res B (k-81)
    have big (k : ℕ) (hk : 78 ≤ k) : 3 < whole B k := by
      by_cases t : k < 82
      · rw [whole_seed B t]; interval_cases k <;> decide
      · have ht := (tail_step B (k-82)).1
        have hc := le_max_left 121 (B (k-82))
        simp only [whole,if_neg (show ¬ k<81 by omega),show k-81=k-82+1 by omega]
        omega
    have edge (k : ℕ) (hk : 78 ≤ k) : (whole B k + whole B (k+1)).Prime := by
      by_cases t : k<81
      · rw [whole_seed B (by omega),whole_seed B (by omega)]
        interval_cases k <;> decide
      · simpa only [whole,if_neg t,if_neg (show ¬ k+1<81 by omega),show k+1-81=k-81+1 by omega]
          using (tail_step B (k-81)).2.2
    exact path_windows (whole B) n (fun i => res _ (by omega)) (fun i => big _ (by omega))
      (fun i => edge _ (by omega))

theorem whole_valid (B : ℕ → ℕ) : Valid (whole B) := ⟨whole_injective B,whole_window B⟩

end A329456

namespace A329456
open OMA.S_oeis_a329456

private abbrev InfiniteWord := {a : ℕ → ℕ // Valid a}

private def compatible (n : ℕ) (u v : ℕ → ℕ) : Prop := ∀ j < n, v j = u j

private theorem attainable (u : InfiniteWord) (n : ℕ) :
    ∃ k : ℕ, ∃ v : InfiniteWord, compatible n u.val v.val ∧ v.val n = k :=
  ⟨u.val n,u,fun _ _ => rfl,rfl⟩

noncomputable section
open Classical

private def choiceWord (u : InfiniteWord) (n : ℕ) : InfiniteWord :=
  (Nat.find_spec (attainable u n)).choose

theorem choice_prefix (u : InfiniteWord) (n : ℕ) : compatible n u.val (choiceWord u n).val :=
  (Nat.find_spec (attainable u n)).choose_spec.1

theorem choice_min (u v : InfiniteWord) (n : ℕ) (h : compatible n u.val v.val) :
    (choiceWord u n).val n ≤ v.val n := by
  rw [show (choiceWord u n).val n = Nat.find (attainable u n) from
    (Nat.find_spec (attainable u n)).choose_spec.2]
  exact Nat.find_min' (attainable u n) ⟨v,h,rfl⟩

private def approximation (u : InfiniteWord) : ℕ → InfiniteWord
  | 0 => u
  | n+1 => choiceWord (approximation u n) n

private def diagonal (u : InfiniteWord) (n : ℕ) := (approximation u (n+1)).val n

theorem prefix_stable (u : InfiniteWord) {n j : ℕ} (hj : j<n) :
    (approximation u n).val j = diagonal u j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hj) with rfl|h
    · rfl
    · exact (choice_prefix (approximation u n) n j h).trans (ih h)

theorem diagonal_min_digit (u : InfiniteWord) (v : ℕ → ℕ) (hv : Valid v) (i : ℕ)
    (h : ∀ j < i, v j = diagonal u j) : diagonal u i ≤ v i :=
  choice_min (approximation u i) ⟨v,hv⟩ i (fun j hj => (h j hj).trans (prefix_stable u hj).symm)

theorem diagonal_valid (u : InfiniteWord) : Valid (diagonal u) := by
  constructor
  · intro i j h
    have h' := (prefix_stable u (n:=i+j+1) (j:=i) (by omega)).trans
      (h.trans (prefix_stable u (n:=i+j+1) (j:=j) (by omega)).symm)
    exact (approximation u (i+j+1)).property.1 h'
  · intro n
    have h := (approximation u (n+5)).property.2 n
    unfold primeSumCount at h ⊢
    convert h using 2
    apply Finset.filter_congr
    intro ij _
    have hi := ij.1.isLt
    have hj := ij.2.isLt
    rw [prefix_stable u (n:=n+5) (j:=n+ij.1.val) (by omega),
      prefix_stable u (n:=n+5) (j:=n+ij.2.val) (by omega)]

theorem diagonal_least (u : InfiniteWord) (v : ℕ → ℕ) (hv : Valid v) :
    diagonal u = v ∨ LexLess (diagonal u) v := by
  by_cases e : diagonal u = v
  · exact Or.inl e
  · right
    have ne : ∃ i, diagonal u i ≠ v i := by
      by_contra! no
      exact e (funext no)
    let k := Nat.find ne
    have prior : ∀ j < k, diagonal u j = v j := fun j hj =>
      not_ne_iff.mp (Nat.find_min ne hj)
    exact ⟨k,lt_of_le_of_ne (diagonal_min_digit u v hv k (fun j hj => (prior j hj).symm))
      (Nat.find_spec ne),prior⟩

end
end A329456

namespace A329456
open OMA.S_oeis_a329456

private def trial (i c j : ℕ) : ℕ := if j=i then c else value j

private def rules (i : ℕ) : Prop :=
  ∀ c : Fin (value i), (position c < i ∧ value (position c) = c.val) ∨
    (4 ≤ i ∧ primeSumCount (trial i c) (i-4) ≠ 4)

private instance (i : ℕ) : Decidable (rules i) := by unfold rules; infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem prefix_rules : ∀ i : Fin 78, rules i := by
  intro i
  fin_cases i <;> decide +kernel

end A329456

namespace A329456
open OMA.S_oeis_a329456

private noncomputable def canonical := diagonal ⟨whole (fun _ => 0),whole_valid _⟩

theorem canonical_valid : Valid canonical := diagonal_valid _
theorem canonical_least {a : ℕ → ℕ} (ha : Valid a) :
    canonical = a ∨ LexLess canonical a := diagonal_least _ _ ha

theorem canonical_unique {b : ℕ → ℕ} (hb : Valid b)
    (least : ∀ v : ℕ → ℕ, Valid v → b = v ∨ LexLess b v) : canonical = b := by
  rcases canonical_least hb with h|⟨i,hi,hprev⟩
  · exact h
  rcases least canonical canonical_valid with h|⟨j,hj,hprev'⟩
  · exact h.symm
  rcases lt_trichotomy i j with small|e|large
  · exact (by have := hprev' i small; omega)
  · subst j; omega
  · exact (by have := hprev j large; omega)

theorem canonical_prefix {i : ℕ} (hi : i<78) : canonical i = value i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have prev (j : ℕ) (hj : j < i) : canonical j = value j := ih j hj (by omega)
    have upper : canonical i ≤ value i := by
      rw [← whole_seed (fun _ => 0) (n:=i) (by omega)]
      apply diagonal_min_digit _ _ (whole_valid _)
      intro j hj
      exact (whole_seed _ (by omega)).trans (prev j hj).symm
    apply le_antisymm upper
    by_contra! below
    rcases prefix_rules ⟨i,hi⟩ ⟨canonical i,below⟩ with dup|fail
    · have h := (prev _ dup.1).trans dup.2
      have e := canonical_valid.1 h
      exact (ne_of_lt dup.1) e
    · change 4 ≤ i ∧ primeSumCount (trial i (canonical i)) (i-4) ≠ 4 at fail
      have eq (k : Fin 5) :
          trial i (canonical i) (i-4+k.val) = canonical (i-4+k.val) := by
        have h4 := fail.1
        have hk := k.isLt
        by_cases e : i-4+k.val=i
        · simp [trial,e]
        · exact (if_neg e).trans (prev _ (by omega)).symm
      apply fail.2
      calc primeSumCount (trial i (canonical i)) (i-4) = primeSumCount canonical (i-4) := by
             unfold primeSumCount
             congr 1
             apply Finset.filter_congr
             intro ij _
             rw [eq,eq]
           _ = 4 := canonical_valid.2 _

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem initial_coverage (m : ℕ) (hm : m<62) : ∃ i, canonical i = m := by
  have checked : ∀ k : Fin 62, position k < 78 ∧ value (position k) = k.val := by decide +kernel
  have h := checked ⟨m,hm⟩
  exact ⟨_,(canonical_prefix h.1).trans h.2⟩

end A329456

namespace OMA.R_oeis_a329456_R1
open A329456 OMA.S_oeis_a329456

private def admissibleWindow (n m : ℕ) : Prop :=
  4 ≤ n ∧ primeSumCount (fun j => if j=n then m else canonical j) (n-4)=4

private theorem common_prefix_bound {a : ℕ → ℕ} {m : ℕ} (h : ∀ k < m, ∃ j, a j = k) :
    ∃ N : ℕ, ∀ k < m, ∃ j < N, a j = k := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨M,hM⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨i,hi⟩ := h m (by omega)
    refine ⟨max M (i+1),fun k hk => ?_⟩
    by_cases e : k=m
    · exact ⟨i,by omega,e ▸ hi⟩
    · obtain ⟨j,hj,hit⟩ := hM k (by omega)
      exact ⟨j,by omega,hit⟩

/-- An unobserved target has a future locally admissible insertion position. -/
def H1 : Prop := ∀ m ≥ 62, ∀ N : ℕ,
  (∃ j < N, canonical j = m) ∨ ∃ n ≥ N, admissibleWindow n m

/-- A locally admissible insertion of the least missing value can be continued forever. -/
def H2 : Prop := ∀ n m : ℕ, 62 ≤ m → admissibleWindow n m →
  (∀ j < n, canonical j ≠ m) → (∀ k < m, ∃ j < n, canonical j = k) →
  ∃ b : ℕ → ℕ, Valid b ∧ (∀ j < n, b j = canonical j) ∧ b n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329456.main := by
  intro opportunities supply
  refine ⟨canonical,canonical_valid,fun b hb => canonical_least hb,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m<62
    · exact initial_coverage m small
    obtain ⟨N,bound⟩ := common_prefix_bound ih
    rcases opportunities m (by omega) N with ⟨j,_,hit⟩|⟨n,hn,window⟩
    · exact ⟨j,hit⟩
    by_cases prior : ∃ j < n, canonical j=m
    · obtain ⟨j,_,h⟩ := prior; exact ⟨j,h⟩
    push_neg at prior
    have lower (k : ℕ) (hk : k < m) : ∃ j < n, canonical j=k := by
      obtain ⟨j,hj,h⟩ := bound k hk
      exact ⟨j,by omega,h⟩
    obtain ⟨b,hb,agree,hit⟩ := supply n m (by omega) window prior lower
    have le : canonical n ≤ m := hit ▸ diagonal_min_digit _ b hb n agree
    refine ⟨n,le_antisymm le ?_⟩
    by_contra! lt
    obtain ⟨j,hj,dup⟩ := lower (canonical n) lt
    exact hj.ne (canonical_valid.1 dup)

end OMA.R_oeis_a329456_R1
