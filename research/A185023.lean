import Std

/-!
# Lower bound on cycle lengths in OEIS A185023

The source conjectures that every positive integer eventually reaches 1.
The theorem below rules out any nontrivial positive return of fewer than 665 steps.
It uses the map in the OEIS entry, with integer comparisons throughout.

First certify that every starting value from 2 through 65535 drops below its
initial value. Then strong induction proves that they all reach 1. Any other
cycle stays above that range. Multiplying the step bounds around such a cycle
puts its proportion of expanding steps strictly between 42/53 and 485/612.
These are Farey neighbors, so its length is at least 53 + 612.

Source: https://oeis.org/A185023
The product estimate follows @yuka30240's reduction:
https://github.com/lefttosolve2/open-math-agents/pull/29272
-/

namespace A185023

def step (n : Nat) : Nat :=
  if n % 3 = 0 then n / 3 else if n % 3 = 1 then (4 * n - 1) / 3 else (4 * n + 1) / 3

def orbit : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => orbit k (step n)

theorem orbit_add (i j n : Nat) : orbit (i + j) n = orbit j (orbit i n) := by
  induction i generalizing n with
  | zero => simp [orbit]
  | succ i ih => simpa only [Nat.succ_add, orbit] using ih (step n)

def descends (bound : Nat) : Nat → Nat → Bool
  | 0, n => decide (n < bound)
  | fuel + 1, n => decide (n < bound) || descends bound fuel (step n)

theorem descent_sound {b t n : Nat} (h : descends b t n = true) :
    ∃ j, orbit j n < b := by
  induction t generalizing n with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ t ih =>
    simp only [descends, Bool.or_eq_true, decide_eq_true_eq] at h
    cases h with
    | inl h => exact ⟨0, h⟩
    | inr h =>
      obtain ⟨j, hj⟩ := ih h
      exact ⟨j + 1, hj⟩

/-- A balanced tree keeps kernel evaluation shallow at interval boundaries. -/
def checkBlock : Nat → Nat → Bool
  | 0, a => decide (a ≤ 1) || descends a 109 a
  | d + 1, a => checkBlock d a && checkBlock d (a + 2 ^ d)

theorem block_sound {d a n : Nat} (h : checkBlock d a = true)
    (ha : a ≤ n) (hn : n < a + 2 ^ d) (hpos : 1 < n) : ∃ j, orbit j n < n := by
  induction d generalizing a with
  | zero =>
    have e : a = n := by simp at hn; omega
    subst a
    simp only [checkBlock, Bool.or_eq_true, decide_eq_true_eq] at h
    exact descent_sound (h.resolve_left (by omega))
  | succ d ih =>
    simp only [checkBlock, Bool.and_eq_true] at h
    by_cases hx : n < a + 2 ^ d
    · exact ih h.1 ha hx
    · apply ih h.2 (by omega)
      rw [Nat.pow_succ] at hn
      omega

theorem joinBlocks {d a : Nat} (left : checkBlock d a = true)
    (right : checkBlock d (a + 2 ^ d) = true) : checkBlock (d + 1) a = true := by
  simp [checkBlock, left, right]

set_option maxHeartbeats 4000000 in
theorem all_small_descend : checkBlock 16 0 = true := by
  iterate 5 (all_goals apply joinBlocks)
  all_goals decide +kernel

theorem pos_step {n : Nat} (h : 0 < n) : 0 < step n := by
  unfold step
  split <;> (try split) <;> omega

theorem pos_orbit {n : Nat} (hn : 0 < n) (j : Nat) : 0 < orbit j n := by
  induction j generalizing n with
  | zero => exact hn
  | succ j ih => exact ih (pos_step hn)

theorem small_reach_one (n : Nat) (hn : 0 < n) (hbound : n < 65536) :
    ∃ t, orbit t n = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = 1
    · exact ⟨0, he⟩
    · obtain ⟨j, hj⟩ := block_sound all_small_descend (Nat.zero_le n) hbound (by omega)
      obtain ⟨t, ht⟩ := ih (orbit j n) hj (pos_orbit hn j) (by omega)
      exact ⟨j + t, (orbit_add j t n).trans ht⟩



/-- Increasing the exponent preserves a cross-multiplied lower bound for (a/b)^x. -/
theorem carryLower {a b c x y : Nat} (hb : 0 < b) (hab : b ≤ a) (hxy : x ≤ y) :
    (c * b ^ x ≤ a ^ x → c * b ^ y ≤ a ^ y) ∧
    (c * b ^ x < a ^ x → c * b ^ y < a ^ y) := by
  induction hxy with
  | refl => exact ⟨id, id⟩
  | step _ ih =>
    simp only [Nat.pow_succ, ← Nat.mul_assoc]
    exact ⟨fun h => Nat.mul_le_mul (ih.1 h) hab,
      fun h => Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (ih.2 h) hb)
        (Nat.mul_le_mul_left _ hab)⟩

/-- A rational lower endpoint u/v strictly below log(3)/log(a/b). -/
theorem belowWindow {a b s k u v : Nat} (hb : 0 < b) (hab : b ≤ a) (hk : 0 < k)
    (gap : a ^ u < 3 ^ v * b ^ u) (bound : 3 ^ k * b ^ s ≤ a ^ s) :
    k * u < s * v := by
  apply Nat.lt_of_not_ge
  intro h
  have atSV := Nat.pow_le_pow_left bound v
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at atSV
  have atKU := (carryLower hb hab h).1 atSV
  have strict := Nat.pow_lt_pow_left gap (by omega : k ≠ 0)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at strict
  rw [Nat.mul_comm u k, Nat.mul_comm v k] at strict
  exact (Nat.not_lt_of_ge atKU) strict

/-- The dual endpoint comparison for the other side of the window. -/
theorem aboveWindow {a b s k u v : Nat} (hb : 0 < b) (hab : b ≤ a) (hk : 0 < k)
    (gap : 3 ^ v * b ^ u < a ^ u) (bound : a ^ s ≤ 3 ^ k * b ^ s) :
    s * v < k * u := by
  apply Nat.lt_of_not_ge
  intro h
  have strict := Nat.pow_lt_pow_left gap (by omega : k ≠ 0)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at strict
  rw [Nat.mul_comm u k, Nat.mul_comm v k] at strict
  have atSV := (carryLower hb hab h).2 strict
  have weak := Nat.pow_le_pow_left bound v
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at weak
  exact (Nat.not_lt_of_ge weak) atSV

/-- Apply the parent reduction's prefix_bounds at the minimum 65536.
The two rational bounds on s/k are Farey neighbors. -/
theorem period_at_least_665 {k s : Nat} (hk : 0 < k)
    (lo : 262143 ^ s ≤ 3 ^ k * 65536 ^ s)
    (hi : 3 ^ k * 65536 ^ s ≤ 262145 ^ s) : 665 ≤ k := by
  have left := belowWindow (u := 42) (v := 53) (by decide) (by decide) hk (by decide +kernel) hi
  have right := aboveWindow (u := 485) (v := 612) (by decide) (by decide) hk (by decide +kernel) lo
  omega


theorem orbit_succ_last (k n : Nat) : orbit (k + 1) n = step (orbit k n) := by
  exact orbit_add k 1 n

theorem orbit_one (j : Nat) : orbit j 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem repeat_return {k n : Nat} (ret : orbit k n = n) (q : Nat) :
    orbit (q * k) n = n := by
  induction q with
  | zero => simp [orbit]
  | succ q ih => rw [Nat.succ_mul, orbit_add, ih, ret]

theorem cycle_stays_large {k n : Nat} (hk : 0 < k) (hn : 1 < n) (ret : orbit k n = n)
    (i : Nat) : 65536 ≤ orbit i n := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨t, ht⟩ := small_reach_one _ (pos_orbit (by omega : 0 < n) i) h
  have atOne : orbit (i + t) n = 1 := (orbit_add i t n).trans ht
  let m := (i + t) * k
  have hle : i + t ≤ m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (i+t) hk
  have eqn : (i + t) + (m - (i + t)) = m := by omega
  have toOne : orbit m n = 1 := by
    rw [← eqn, orbit_add, atOne, orbit_one]
  have back : orbit m n = n := repeat_return ret (i+t)
  exact (by omega : n ≠ 1) (back.symm.trans toOne)

def expansions (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => expansions n k + (if orbit k n % 3 = 0 then 0 else 1)

/-- Multiply the one-step distortion bounds along a segment. This specializes
the prefix argument of the Left to Solve reduction by @yuka30240. -/
theorem product_bounds (k n : Nat) (large : ∀ i, 65536 ≤ orbit i n) :
    let s := expansions n k
    262143 ^ s * n ≤ 3 ^ k * 65536 ^ s * orbit k n ∧
    3 ^ k * 65536 ^ s * orbit k n ≤ 262145 ^ s * n := by
  induction k with
  | zero => simp [expansions, orbit]
  | succ k ih =>
    let x := orbit k n
    let s := expansions n k
    obtain ⟨lo, hi⟩ := ih
    change 262143^s * n ≤ 3^k * 65536^s * x at lo
    change 3^k * 65536^s * x ≤ 262145^s * n at hi
    have hx : 65536 ≤ x := large k
    rw [orbit_succ_last]
    change 262143^(s + (if x % 3 = 0 then 0 else 1)) * n ≤
        3^(k+1) * 65536^(s + (if x % 3 = 0 then 0 else 1)) * step x ∧
      3^(k+1) * 65536^(s + (if x % 3 = 0 then 0 else 1)) * step x ≤
        262145^(s + (if x % 3 = 0 then 0 else 1)) * n
    by_cases hd : x % 3 = 0
    · have he : 3 * step x = x := by simp [step, hd]; omega
      simp only [hd, if_true, Nat.add_zero, Nat.pow_succ]
      rw [show 3^k * 3 * 65536^s * step x = 3^k * 65536^s * (3 * step x) by ac_rfl, he]
      exact ⟨lo, hi⟩
    · have hs : 262143*x ≤ 196608*step x ∧ 196608*step x ≤ 262145*x := by
        simp only [step, hd, if_false]; split <;> omega
      simp only [hd, if_false, Nat.pow_succ]
      constructor
      · calc
          _ = 262143*(262143^s*n) := by ac_rfl
          _ ≤ 262143*(3^k*65536^s*x) := Nat.mul_le_mul_left _ lo
          _ = (3^k*65536^s)*(262143*x) := by ac_rfl
          _ ≤ (3^k*65536^s)*(196608*step x) := Nat.mul_le_mul_left _ hs.1
          _ = _ := by change _ * ((3*65536)*_) = _; ac_rfl
      · calc
          _ = (3^k*65536^s)*(196608*step x) := by
            change _ = _ * ((3*65536)*_); ac_rfl
          _ ≤ (3^k*65536^s)*(262145*x) := Nat.mul_le_mul_left _ hs.2
          _ = 262145*(3^k*65536^s*x) := by ac_rfl
          _ ≤ _ := by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
                         Nat.mul_le_mul_left 262145 hi

/-- A nontrivial positive cycle of the OEIS A185023 map has at least 665 steps. -/
theorem cycle_period_lower_bound {n k : Nat} (hn : 1 < n) (hk : 0 < k)
    (ret : orbit k n = n) : 665 ≤ k := by
  obtain ⟨lo, hi⟩ := product_bounds k n (cycle_stays_large hk hn ret)
  rw [ret] at lo hi
  exact period_at_least_665 hk (Nat.le_of_mul_le_mul_right lo (by omega))
    (Nat.le_of_mul_le_mul_right hi (by omega))

end A185023
