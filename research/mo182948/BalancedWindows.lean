import Mathlib

/-!
# Balanced words containing a complete window

Will Schaefer asked on MathOverflow for the probability of seeing all letters in a
window of length a or 2a in a uniform word containing b copies of each of a letters.
This file verifies a recurrence for the exact success probability for every
positive window length. It also verifies three ingredients in the accompanying
balanced-word growth proof: safe joins of padded words, recovery of the individual
words after cyclic relabeling, and equality of all final letter counts.

Source: https://mathoverflow.net/questions/182948
The project registration records the adjacent-change observation for a binary alphabet:
https://github.com/lefttosolve2/open-math-agents/pull/97519
-/


/-! Exact probabilities for windows that contain all letters of a balanced word.
The state retains the letter counts and the most recent L-1 letters. -/
namespace BalancedWindows
open Finset
open scoped BigOperators

/-- A window beginning at the head is absent or omits at least one letter. -/
def Front {a : ℕ} (L : ℕ) (w : List (Fin a)) : Prop :=
  w.length < L ∨ ∃ c : Fin a, c ∉ w.take L

/-- Every full length-L window omits a letter. -/
def Avoids {a : ℕ} (L : ℕ) : List (Fin a) → Prop
  | [] => True
  | c :: w => Front L (c :: w) ∧ Avoids L w

theorem avoids_iff {a : ℕ} (L : ℕ) (w : List (Fin a)) :
    Avoids L w ↔ ∀ i, i < w.length → Front L (w.drop i) := by
  induction w with
  | nil => simp [Avoids]
  | cons c w ih =>
    constructor
    · rintro ⟨start,rest⟩ (_ | i) hi
      · exact start
      · exact ih.mp rest i (by simpa using hi)
    · intro h
      exact ⟨h 0 (by simp),ih.mpr (fun i hi => h (i+1) (by simpa using hi))⟩

abbrev Occupancy (a : ℕ) := Fin a → ℕ
def counts {a : ℕ} (w : List (Fin a)) : Occupancy a := fun c => w.count c
def addLetter {a : ℕ} (u : Occupancy a) (c : Fin a) : Occupancy a :=
  fun d => if c=d then u d+1 else u d

private lemma counts_nil (a : ℕ) : counts ([] : List (Fin a)) = fun _ => 0 := by
  funext x
  simp [counts]

private lemma count_prepend {a : ℕ} (c : Fin a) (w : List (Fin a)) :
    counts (c::w) = addLetter (counts w) c := by
  funext d
  by_cases h : c=d
  · subst c; simp [counts,addLetter]
  · simp [counts,addLetter,h]

private lemma front_take {a L : ℕ} (c : Fin a) (w : List (Fin a)) :
    Front (L+1) (c::w.take L) ↔ Front (L+1) (c::w) := by
  change Front (L+1) ((c::w).take (L+1)) ↔ Front (L+1) (c::w)
  simp [Front,List.take_take]

private lemma retained {a : ℕ} (L : ℕ) (c : Fin a) (w : List (Fin a)) :
    (c::w.take L).take L = (c::w).take L := by
  cases L with
  | zero => simp
  | succ L => simp [List.take_take]

private lemma avoids_suffix {a : ℕ} (L : ℕ) (v w : List (Fin a)) :
    Avoids L (v++w) → Avoids L w := by
  induction v with
  | nil => simp
  | cons x v ih => intro h; exact ih h.2

/-- Dynamic program for b copies per letter and full window length L+1. -/
noncomputable def dp {a : ℕ} (L b : ℕ) (n : ℕ) (u : Occupancy a) (s : List (Fin a)) : ℕ := by
  classical
  exact match n with
    | 0 => if ∀ c, u c=b then 1 else 0
    | n+1 => ∑ c : Fin a, if Front (L+1) (c::s) then
          dp L b n (addLetter u c) ((c::s).take L) else 0

/-- Counts all balanced avoiding completions with a prescribed suffix. -/
noncomputable def completions {a : ℕ} (L b n : ℕ) (w : List (Fin a)) : ℕ := by
  classical
  exact ∑ v : Fin n → Fin a, if
    Avoids (L+1) ((List.ofFn v).reverse ++ w) ∧
      (∀ c, counts ((List.ofFn v).reverse ++ w) c=b) then 1 else 0

private lemma completions_step {a : ℕ} (L b n : ℕ) (w : List (Fin a)) :
    completions L b (n+1) w = ∑ c : Fin a, completions L b n (c::w) := by
  classical
  let F := fun v : Fin (n+1) → Fin a => if
      Avoids (L+1) ((List.ofFn v).reverse ++ w) ∧
        (∀ c, counts ((List.ofFn v).reverse ++ w) c=b) then 1 else 0
  change (∑ v, F v) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin a)).sum_comp F,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  unfold completions
  apply Finset.sum_congr rfl
  intro v _
  change F (Fin.cons c v) = _
  simp [F,List.append_assoc]

private lemma completions_bad {a : ℕ} (L b n : ℕ) (w : List (Fin a))
    (h : ¬ Avoids (L+1) w) : completions L b n w = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro v _
  exact if_neg fun hg => h (avoids_suffix _ _ _ hg.1)

/-- The count and the last L letters suffice for all future extensions. -/
theorem dp_correct {a : ℕ} (L b n : ℕ) (w : List (Fin a)) (hw : Avoids (L+1) w) :
    dp L b n (counts w) (w.take L) = completions L b n w := by
  classical
  induction n generalizing w with
  | zero => simp [dp,completions,hw]
  | succ n ih =>
    rw [dp,completions_step]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : Front (L+1) (c::w)
    · rw [if_pos ((front_take c w).mpr h),retained,←count_prepend]
      exact ih _ ⟨h,hw⟩
    · rw [if_neg (fun start => h ((front_take c w).mp start))]
      exact (completions_bad L b n (c::w) (fun good => h good.1)).symm

private lemma avoids_of_short {a : ℕ} {w : List (Fin a)} {L : ℕ}
    (h : w.length < L) : Avoids L w := by
  apply (avoids_iff ..).mpr
  intro i _
  exact Or.inl (by simpa only [List.length_drop] using
    (show w.length-i < L by omega))

/-- Number of outcomes in the uniform sample, and outcomes with a successful window. -/
noncomputable def outcomeCount (a b n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : Fin n → Fin a =>
    ∀ c, counts (List.ofFn v).reverse c = b)).card

noncomputable def successCount (a b L n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : Fin n → Fin a =>
    (∀ c, counts (List.ofFn v).reverse c=b) ∧ ¬Avoids (L+1) (List.ofFn v).reverse)).card

theorem dp_total (a b n : ℕ) :
    dp (a:=a) n b n (fun _ => 0) [] = outcomeCount a b n := by
  classical
  have D := dp_correct (a:=a) n b n [] trivial
  rw [counts_nil,List.take_nil] at D
  rw [D]
  unfold completions outcomeCount
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro v _
  have h : Avoids (n+1) (List.ofFn v).reverse := avoids_of_short (by simp)
  simp [h]

theorem success_plus_fail (a b L n : ℕ) :
    successCount a b L n + dp (a:=a) L b n (fun _ => 0) [] = outcomeCount a b n := by
  classical
  have D := dp_correct (a:=a) L b n [] trivial
  rw [counts_nil,List.take_nil] at D
  rw [D]
  unfold successCount outcomeCount completions
  simp only [List.append_nil,Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : Avoids (L+1) (List.ofFn v).reverse <;> simp [h]

/-- Exact finite uniform success probability, including short words and both source windows. -/
theorem window_probability (a b L : ℕ) :
    (successCount a b L (a*b) : ℚ) / outcomeCount a b (a*b) =
      ((dp (a:=a) (a*b) b (a*b) (fun _ => 0) [] -
        dp (a:=a) L b (a*b) (fun _ => 0) [] : ℕ) : ℚ) /
        dp (a:=a) (a*b) b (a*b) (fun _ => 0) [] := by
  rw [dp_total,← success_plus_fail a b L (a*b),Nat.add_sub_cancel]
end BalancedWindows


/-! A cyclic collection of padded avoiding words can be joined safely. -/
namespace BalancedWindows
open Finset

/-- Each admissible window in a block omits an alphabet letter. -/
def MissingWindows {a : ℕ} (L m : ℕ) (w : ℕ → Fin a) : Prop :=
  ∀ i, i+L ≤ m → ∃ c, ∀ d, d<L → w (i+d) ≠ c

private lemma thirdLetter {a : ℕ} (ha : 3 ≤ a) (x y : Fin a) :
    ∃ c : Fin a, c ≠ x ∧ c ≠ y := by
  classical
  by_contra! bad
  have sub : (univ : Finset (Fin a)) ⊆ {x,y} := by
    intro c _
    by_cases h : c=x
    · simp [h]
    · simp [bad c h]
  have bound := card_le_card sub
  have bound' := Finset.card_insert_le x ({y} : Finset (Fin a))
  simp only [card_univ,Fintype.card_fin] at bound
  simp only [card_singleton] at bound'
  omega

/-- Position inside the original word after adding L copies of each endpoint. -/
def clampIndex (m L t : ℕ) : ℕ := min (m-1) (t-L)

/-- Read an infinite sequence of blocks of length m, each with L extra boundary letters at both ends. -/
def guardedWord {a : ℕ} (m L : ℕ) (words : ℕ → ℕ → Fin a) (t : ℕ) : Fin a :=
  words (t/(m+2*L)) (clampIndex m L (t%(m+2*L)))

private lemma guarded_at {a m L : ℕ} (hwidth : 0 < m+2*L)
    (words : ℕ → ℕ → Fin a) (q r : ℕ) (hr : r < m+2*L) :
    guardedWord m L words (q*(m+2*L)+r) = words q (clampIndex m L r) := by
  unfold guardedWord
  rw [Nat.mul_comm q _,Nat.mul_add_div hwidth,Nat.div_eq_of_lt hr,Nat.add_zero,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr]

/-- Every window of the concatenation is safe. A crossing window sees at most two letters. -/
theorem guarded_missing {a m L : ℕ} (ha : 3 ≤ a) (hL : 0 < L) (hm : L ≤ m)
    (words : ℕ → ℕ → Fin a) (safe : ∀ q, MissingWindows L m (words q)) (i : ℕ) :
    ∃ c, ∀ d, d<L → guardedWord m L words (i+d) ≠ c := by
  let K := m+2*L
  have hK : 0 < K := by dsimp [K];omega
  let q := i/K
  let r := i%K
  have hr : r<K := Nat.mod_lt _ hK
  have split : i=q*K+r := (Nat.div_add_mod i K).symm.trans (by dsimp [q,r];rw [Nat.mul_comm])
  by_cases stays : r+L ≤ K
  · let j := min (m-L) (r-L)
    obtain ⟨c,hc⟩ := safe q j (by dsimp [j];omega)
    refine ⟨c,fun d hd => ?_⟩
    have inside : r+d<K := by omega
    have eqn : i+d=q*K+(r+d) := by omega
    rw [eqn,guarded_at hK words q (r+d) inside]
    have bounds : j ≤ clampIndex m L (r+d) ∧ clampIndex m L (r+d)<j+L := by
      dsimp [clampIndex,j]; omega
    have H := hc (clampIndex m L (r+d)-j) (by omega)
    simpa [Nat.add_sub_of_le bounds.1] using H
  · obtain ⟨c,left,right⟩ := thirdLetter ha (words q (m-1)) (words (q+1) 0)
    refine ⟨c,fun d hd => ?_⟩
    by_cases within : r+d < K
    · have eqn : i+d=q*K+(r+d) := by omega
      rw [eqn,guarded_at hK words q (r+d) within]
      have e : clampIndex m L (r+d)=m-1 := by dsimp [clampIndex,K] at *;omega
      simpa [e] using left.symm
    · have rest : r+d-K < K := by dsimp [K] at *;omega
      have eqn : i+d=(q+1)*K+(r+d-K) := by rw [Nat.add_mul];simp;omega
      rw [eqn,guarded_at hK words (q+1) (r+d-K) rest]
      have e : clampIndex m L (r+d-K)=0 := by dsimp [clampIndex,K] at *;omega
      simpa [e] using right.symm

/-- A padded block has an initial buffer, an original word, and a final buffer. -/
abbrev Slot (L m : ℕ) := Fin L ⊕ Fin m ⊕ Fin L

/-- Cyclically rotate the letter values in block i. -/
def rotateBlocks {a L m : ℕ} [NeZero a] (x y : Fin a)
    (ws : Fin a → Fin m → Fin a) (i : Fin a) : Slot L m → Fin a
  | .inl _ => x+i
  | .inr (.inl j) => ws i j+i
  | .inr (.inr _) => y+i

/-- Given the positions and the block indices, every chosen word can be recovered. -/
theorem rotate_injective {a L m : ℕ} [NeZero a] (x y : Fin a) :
    Function.Injective (fun ws : Fin a → Fin m → Fin a => @rotateBlocks a L m _ x y ws) := by
  intro u v h
  funext i j
  have e := congrFun (congrFun h i) (.inr (.inl j))
  exact add_right_cancel (show u i j+i=v i j+i from e)

/-- Independent choices of blocks with the same histogram give equal total multiplicities. -/
theorem rotate_balanced {a L m : ℕ} [NeZero a] (x y : Fin a)
    (ws : Fin a → Fin m → Fin a) (freq : Fin a → ℕ)
    (hist : ∀ i d, (∑ j : Fin m, if ws i j=d then 1 else 0) = freq d)
    (total : ∑ d, freq d = m) (c : Fin a) :
    (∑ i : Fin a, ∑ t : Slot L m, if rotateBlocks x y ws i t=c then 1 else 0) = m+2*L := by
  classical
  have shift (z : Fin a) : (∑ i : Fin a, if z+i=c then L else 0) = L := by
    have e : ∀ i : Fin a, z+i=c ↔ i=c-z := fun i => by rw [add_comm,eq_sub_iff_add_eq]
    simp_rw [e]
    simp
  have cent (i : Fin a) : (∑ j : Fin m, if ws i j+i=c then 1 else 0) = freq (c-i) := by
    simp_rw [←eq_sub_iff_add_eq]
    exact hist i (c-i)
  have rotations : (∑ i : Fin a, freq (c-i)) = m :=
    ((Equiv.subLeft c).sum_comp freq).trans total
  have block (i : Fin a) :
      (∑ t : Slot L m, if rotateBlocks x y ws i t=c then 1 else 0) =
        (if x+i=c then L else 0) + (freq (c-i) + (if y+i=c then L else 0)) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    change (∑ _ : Fin L, if x+i=c then 1 else 0) +
      ((∑ j : Fin m, if ws i j+i=c then 1 else 0) +
      (∑ _ : Fin L, if y+i=c then 1 else 0)) = _
    rw [cent]
    by_cases h : x+i=c <;> by_cases g : y+i=c <;> simp [h,g]
  simp_rw [block,Finset.sum_add_distrib]
  rw [shift,shift,rotations]
  omega
end BalancedWindows
