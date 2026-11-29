import Std

/-!
# Unit gaps and powers of two in the half-Fibonacci sequence

Sequence and conjecture: https://oeis.org/A120424
The definitions of f and a follow google-deepmind/formal-conjectures,
FormalConjectures/OEIS/120424.lean, commit 9097e2f90e66 (Apache-2.0).

The result below equates unbounded unit gaps with powers of two occurring
at arbitrarily large indices. For example, a(8)=32 leads to the gap from
a(14)=92 to a(15)=91. The two conjectures
about density and unit gaps were previously shown to be incompatible by
OEIS Open (https://arxiv.org/abs/2608.11941). A one-step gap criterion appears
in https://github.com/lefttosolve2/open-math-agents/pull/114099.
@bepolabs identified the necessity of powers of two informally in desk note
449811. @Pockenauer-AI proved that transformed even terms are separated in
https://github.com/lefttosolve2/open-math-agents/pull/31435. Here the exact
gap at the next boundary also yields sufficiency.
-/

namespace HalfFibBlocks

def f (x : Nat) : Nat := if x % 2 = 0 then x / 2 else x

def a : Nat → Nat
  | 0 => 1
  | 1 => 3
  | n + 2 => f (a (n + 1)) + f (a n)

def gap (x y d : Nat) : Prop := x = y + d ∨ y = x + d

def unitGap (i : Nat) : Prop := gap (a i) (a (i + 1)) 1

def boundary (i : Nat) : Prop := a i % 4 = 0 ∧ a (i + 1) % 2 = 1

def fourTimesPower (x : Nat) : Prop := ∃ v : Nat, x = 4 * 2 ^ v

theorem pair_lower (i : Nat) : 3 ≤ a (i + 1) ∧ 3 ≤ a (i + 2) := by
  induction i with
  | zero => decide
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    change 3 ≤ f (a (i + 2)) + f (a (i + 1))
    unfold f
    split <;> split <;> omega

theorem factor_two (u : Nat) (hu : 0 < u) : ∃ v d : Nat, u = 2 ^ v * d ∧ d % 2 = 1 := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h : u % 2 = 1
    · exact ⟨0, u, by simp, h⟩
    · obtain ⟨v, d, hd, hodd⟩ := ih (u / 2) (by omega) (by omega)
      refine ⟨v + 1, d, ?_, hodd⟩
      rw [Nat.pow_succ]
      have e : 2 ^ v * 2 * d = (2 ^ v * d) * 2 := by ac_rfl
      rw [e, ← hd]; omega

theorem factor_unit {v d : Nat} (hd : d % 2 = 1) :
    (∃ k : Nat, 2 ^ v * d = 2 ^ k) ↔ d = 1 := by
  constructor
  · rintro ⟨k, h⟩
    induction v generalizing k with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul] at h
      cases k with
      | zero => exact h
      | succ k => rw [Nat.pow_succ] at h; omega
    | succ v ih =>
      rw [Nat.pow_succ, Nat.mul_right_comm] at h
      cases k with
      | zero => simp only [Nat.pow_zero] at h; omega
      | succ k => rw [Nat.pow_succ] at h; exact ih (k := k) (by omega)
  · rintro rfl
    exact ⟨v, Nat.mul_one _⟩

/-- A nonzero gap with v factors of two is halved v times. The invariant
x + 2y modulo four identifies the last even term as a multiple of four. -/
theorem even_run (v i d : Nat) (hd : d % 2 = 1) (he : a i % 2 = 0)
    (hmod : (a i + 2 * a (i + 1)) % 4 = 2) (hg : gap (a i) (a (i + 1)) (2 ^ v * d)) :
    boundary (i + v) ∧ gap (a (i + v)) (a (i + v + 1)) d ∧
    ∀ j, i ≤ j → j < i + v → ¬ unitGap j := by
  induction v generalizing i with
  | zero =>
    simp only [Nat.add_zero, Nat.pow_zero, Nat.one_mul] at *
    have ho : a (i + 1) % 2 = 1 := by rcases hg with h|h <;> omega
    exact ⟨⟨by omega, ho⟩, hg, by omega⟩
  | succ v ih =>
    have hg' : gap (a i) (a (i + 1)) (2 * (2 ^ v * d)) := by
      simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hg
    have ey : a (i + 1) % 2 = 0 := by rcases hg' with h|h <;> omega
    have next : a (i + 2) = a (i + 1) / 2 + a i / 2 := by
      change f (a (i + 1)) + f (a i) = _
      simp only [f, ey, he, if_true]
    have inv : (a (i + 1) + 2 * a (i + 2)) % 4 = 2 := by omega
    have nextGap : gap (a (i + 1)) (a (i + 2)) (2 ^ v * d) := by
      rcases hg' with h|h
      · right; omega
      · left; omega
    obtain ⟨b, g, early⟩ := ih (i + 1) ey inv nextGap
    rw [show i + (v + 1) = (i + 1) + v by omega]
    refine ⟨b, g, ?_⟩
    intro j lo hi
    by_cases eq : j = i
    · subst j; intro unit; rcases unit with h|h <;> omega
    · exact early j (by omega) hi

/-- From a terminal even E=4u followed by an odd y, the next terms are
y+2u, 2y+2u and 2y+3u. The latter two start a run with gap u. -/
theorem next_boundary (i : Nat) (hi : boundary i) :
    ∃ j, i < j ∧ boundary j ∧ (unitGap j ↔ fourTimesPower (a i)) ∧
      ∀ t, i < t → t < j → ¬ unitGap t := by
  rcases hi with ⟨mult, odd⟩
  have nonzero : i ≠ 0 := by intro h; subst i; exact (by decide : a 0 % 4 ≠ 0) mult
  have big : 3 ≤ a i := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
    exact (pair_lower s).1
  let u := a i / 4
  let y := a (i + 1)
  have byval : 3 ≤ y := (pair_lower i).1
  have e : a i = 4 * u := by dsimp [u]; omega
  have yodd : y % 2 = 1 := odd
  have raw (j : Nat) : a (j + 2) = f (a (j + 1)) + f (a j) := rfl
  have h2 : a (i + 2) = y + 2 * u := by
    rw [raw]; change f y + f (a i) = _
    unfold f; rw [if_neg (by omega), if_pos (by omega)]; omega
  have h3 : a (i + 3) = 2 * y + 2 * u := by
    rw [raw (i + 1), h2]; change f (y + 2 * u) + f y = _
    unfold f; rw [if_neg (by omega), if_neg (by omega)]; omega
  have h4 : a (i + 4) = 2 * y + 3 * u := by
    rw [raw (i + 2), h3, h2]
    unfold f; rw [if_pos (by omega), if_neg (by omega)]; omega
  have up : 0 < u := by omega
  obtain ⟨v, d, hu, hd⟩ := factor_two u up
  have initial : gap (a (i + 3)) (a (i + 4)) (2 ^ v * d) := Or.inr (by omega)
  obtain ⟨bend, gend, before⟩ := even_run v (i + 3) d hd (by omega) (by change (a (i + 3) + 2 * a (i + 4)) % 4 = 2; omega) initial
  refine ⟨i + 3 + v, by omega, bend, ?_, ?_⟩
  · have unit_iff : unitGap (i + 3 + v) ↔ d=1 := by
      constructor
      · intro h; rcases h with h|h <;> rcases gend with g|g <;> omega
      · rintro rfl; exact gend
    rw [unit_iff, ← factor_unit (v := v) hd]
    constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by omega⟩
  · intro t lo hi
    by_cases near : t < i + 3
    · have cases : t=i + 1 ∨ t=i + 2 := by omega
      have hy : a (i + 1) = y := rfl
      rcases cases with rfl|rfl
      · change ¬ gap (a (i + 1)) (a (i + 2)) 1
        rw [hy, h2]; rintro (h|h) <;> omega
      · change ¬ gap (a (i + 2)) (a (i + 3)) 1
        rw [h2, h3]; rintro (h|h) <;> omega
    · exact before t (by omega) hi

theorem boundaries_unbounded (M : Nat) : ∃ i, M ≤ i ∧ boundary i := by
  induction M with
  | zero => exact ⟨2, Nat.zero_le _, by unfold boundary; decide +kernel⟩
  | succ M ih =>
    obtain ⟨i, hi, b⟩ := ih
    obtain ⟨j, hj, bj, _⟩ := next_boundary i b
    exact ⟨j, by omega, bj⟩

theorem preceding_power {i t : Nat} (bi : boundary i) (h : i < t) (hit : unitGap t) :
    ∃ p, i ≤ p ∧ p < t ∧ boundary p ∧ fourTimesPower (a p) := by
  obtain ⟨j, advance, bj, iff_gap, excluded⟩ := next_boundary i bi
  by_cases eq : t = j
  · subst t; exact ⟨i, Nat.le_refl _, h, bi, iff_gap.mp hit⟩
  by_cases early : t < j
  · exact False.elim (excluded t h early hit)
  · obtain ⟨p, pge, plt, bp, pow⟩ := preceding_power bj (by omega : j < t) hit
    exact ⟨p, by omega, plt, bp, pow⟩
termination_by t - i
decreasing_by omega

/-- Unbounded consecutive unit gaps are equivalent to unbounded terminal
powers of two. Every terminal even is divisible by four on the blocks traversed
from index two, so powers are written as four times a power of two. -/
theorem unit_gaps_iff_terminal_powers :
    (∀ M : Nat, ∃ t, M < t ∧ unitGap t) ↔
    (∀ M : Nat, ∃ p, M < p ∧ boundary p ∧ fourTimesPower (a p)) := by
  constructor
  · intro gaps M
    obtain ⟨i, above, bi⟩ := boundaries_unbounded (M + 1)
    obtain ⟨t, lt, good⟩ := gaps i
    obtain ⟨p, ge, _, bp, power⟩ := preceding_power bi lt good
    exact ⟨p, by omega, bp, power⟩
  · intro powers M
    obtain ⟨i, lt, bi, power⟩ := powers M
    obtain ⟨j, advance, _, iff_gap, _⟩ := next_boundary i bi
    exact ⟨j, by omega, iff_gap.mpr power⟩

/-- The transformed terms f(a(i)) cannot both be even at consecutive indices.
This parity invariant also appears in @Pockenauer-AI's density reduction. -/
theorem separate (n : Nat) (h : f (a n) % 2 = 0) : f (a (n + 1)) % 2 = 1 := by
  induction n with
  | zero => exact False.elim ((by decide : f (a 0) % 2 ≠ 0) h)
  | succ n ih =>
    have odd : f (a n) % 2 = 1 := by
      by_cases e : f (a n) % 2 = 0
      · have against := ih e; omega
      · omega
    change f (f (a (n + 1)) + f (a n)) % 2 = 1
    rw [show f (f (a (n + 1)) + f (a n)) = f (a (n + 1)) + f (a n) from
      if_neg (by change f (a (n + 1)) % 2 = 0 at h; omega)]
    change f (a (n + 1)) % 2 = 0 at h
    omega

theorem boundary_of_four (i : Nat) (h : a i % 4 = 0) : boundary i := by
  refine ⟨h, ?_⟩
  cases i with
  | zero => exact False.elim ((by decide : a 0 % 4 ≠ 0) h)
  | succ n =>
    have zero : f (a (n + 1)) % 2 = 0 := by
      change a (n + 1) % 4 = 0 at h
      unfold f; rw [if_pos (by omega)]; omega
    have odd : f (a n) % 2 = 1 := by
      by_cases e : f (a n) % 2 = 0
      · have against := separate n e; omega
      · omega
    change (f (a (n + 1)) + f (a n)) % 2 = 1
    omega

/-- For the original sequence, infinitely many adjacent unit gaps occur if and
only if powers of two occur at arbitrarily large indices. -/
theorem unit_gaps_iff_powers_of_two :
    (∀ M : Nat, ∃ t, M < t ∧ unitGap t) ↔
    (∀ M : Nat, ∃ p, M < p ∧ ∃ k : Nat, a p = 2 ^ k) := by
  rw [unit_gaps_iff_terminal_powers]
  constructor
  · intro hp M
    obtain ⟨p, lt, _, v, h⟩ := hp M
    exact ⟨p, lt, v + 2, by rw [Nat.pow_add, h, Nat.mul_comm]⟩
  · intro hp M
    obtain ⟨p, lt, k, hk⟩ := hp M
    have lower : 3 ≤ a p := by
      cases p with
      | zero => omega
      | succ n => exact (pair_lower n).1
    have exp : 2 ≤ k := by
      cases k with
      | zero => simp at hk; omega
      | succ k => cases k with
                   | zero => change a p = 2 at hk; omega
                   | succ k => omega
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le exp
    have h : a p = 4 * 2 ^ v := by rw [hk, hv, Nat.pow_add]
    exact ⟨p, lt, boundary_of_four p (by rw [h]; omega), v, h⟩

end HalfFibBlocks
