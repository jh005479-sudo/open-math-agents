import Std

/-!
# An explicit exceptional-set bound for first descent in OEIS A185023

The map and contraction test are those of the Left to Solve reduction by
@yuka30240 (https://github.com/lefttosolve2/open-math-agents/pull/29272).
For mathematical context, Farhad Banazadeh also proves density-one first
descent for this map (https://doi.org/10.5281/zenodo.22964212).
The finite-moment argument counts actual starting values, including every
positive block offset. At each step, the three residue classes contribute weights
1, 2 and 2. Their sum gives a moment of 5^k on every block of 3^k starting values.
A trajectory above its starting value after every one of 4m steps must have taken
more than 3m expanding branches. Comparing its weight with the total gives the
exceptional fraction (625/648)^m. All calculations use integer arithmetic.
-/

namespace A185023Descent

def step (n : Nat) : Nat :=
  if n % 3 = 0 then n / 3 else if n % 3 = 1 then (4 * n - 1) / 3 else (4 * n + 1) / 3

def mark (n : Nat) : Nat := if n % 3 = 0 then 0 else 1

def hits : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => mark n + hits k (step n)

/-- Sum over the integers from zero up to, but excluding, the bound. -/
def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => total n g + g n

theorem total_congr (n : Nat) {f g : Nat → Nat} (h : ∀ i, f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, h]

theorem total_scale (n c : Nat) (g : Nat → Nat) :
    total n (fun i => c * g i) = c * total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.mul_add]

theorem split_three (n : Nat) (g : Nat → Nat) : total (3 * n) g =
    total n (fun i => g (3 * i)) + total n (fun i => g (3 * i + 1)) +
    total n (fun i => g (3 * i + 2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.mul_succ, total, ih]
    omega

def slope (n : Nat) : Nat := if n % 3 = 0 then 1 else 4

theorem shift (x b : Nat) : step (3 * x + b) = slope b * x + step b := by
  unfold step slope
  have e : (3 * x + b) % 3 = b % 3 := by omega
  rw [e]
  split <;> (try split) <;> omega

theorem triple_weight {a : Nat} (ha : a % 3 = 1) (b : Nat) :
    2 ^ mark b + 2 ^ mark (a + b) + 2 ^ mark (a * 2 + b) = 5 := by
  simp only [mark]
  split <;> split <;> split <;> first | decide | omega

/-- Exact exponential moment on an affine progression with slope 1 modulo 3. -/
theorem moment (k a b : Nat) (ha : a % 3 = 1) :
    total (3 ^ k) (fun i => 2 ^ hits k (a * i + b)) = 5 ^ k := by
  induction k generalizing a b with
  | zero => simp [hits, total]
  | succ k ih =>
    have branch (t : Nat) : total (3 ^ k) (fun i => 2 ^ hits (k + 1) (a * (3 * i + t) + b)) =
        2 ^ mark (a * t + b) * 5 ^ k := by
      let r := a * t + b
      have hs : (slope r * a) % 3 = 1 := by
        simp only [slope]
        split <;> omega
      have eqn (i : Nat) :
          2 ^ hits (k + 1) (a * (3 * i + t) + b) =
            2 ^ mark r * 2 ^ hits k ((slope r * a) * i + step r) := by
        have he : a * (3 * i + t) + b = 3 * (a * i) + r := by dsimp [r]; grind
        have hm : mark (3 * (a * i) + r) = mark r := by
          unfold mark
          have e : (3 * (a * i) + r) % 3 = r % 3 := by omega
          rw [e]
        rw [he, hits, hm, shift, Nat.pow_add, Nat.mul_assoc]
      rw [total_congr _ eqn, total_scale, ih _ _ hs]
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, split_three]
    have h0 := branch 0
    have h1 := branch 1
    have h2 := branch 2
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [h0, h1, h2, ← Nat.add_mul, ← Nat.add_mul, triple_weight ha, Nat.pow_succ]
    exact Nat.mul_comm _ _

/-- A lower bound on a ratio of powers persists when the exponent increases. -/
theorem extend_ratio {a b c s t : Nat} (hab : b ≤ a) (hst : s ≤ t)
    (h : c * b ^ s ≤ a ^ s) : c * b ^ t ≤ a ^ t := by
  induction hst with
  | refl => exact h
  | step _ ih =>
    simp only [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul ih hab

/-- At most three expansions per four steps suffice for the project's strict test. -/
theorem contraction {n s m : Nat} (hn : 4 ≤ n) (hm : 0 < m) (hs : s ≤ 3 * m) :
    (4 * n + 1) ^ s < 3 ^ (4 * m) * n ^ s := by
  have h : 4 * (4 * n + 1) ≤ 17 * n := by omega
  have hc := Nat.pow_le_pow_left h 3
  rw [Nat.mul_pow, Nat.mul_pow] at hc
  have positive := Nat.pow_pos (by omega : n > 0) (n := 3)
  have cube : (4 * n + 1) ^ 3 < 3 ^ 4 * n ^ 3 := by
    change 64 * (4 * n + 1) ^ 3 ≤ 4913 * n ^ 3 at hc
    change (4 * n + 1) ^ 3 < 81 * n ^ 3
    omega
  have bound := Nat.pow_lt_pow_left cube (by omega : m ≠ 0)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at bound
  exact Nat.lt_of_not_ge fun bad => (Nat.not_le_of_lt bound)
    (extend_ratio (by omega) hs bad)

def orbit : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => orbit k (step x)

theorem segment_bound (k b x : Nat) (above : ∀ j, j < k → b ≤ orbit j x) :
    3 ^ k * b ^ (hits k x) * orbit k x ≤ (4 * b + 1) ^ (hits k x) * x := by
  induction k generalizing x with
  | zero => simp [orbit, hits]
  | succ k ih =>
    have bx : b ≤ x := above 0 (by omega)
    have one : 3 * b ^ (mark x) * step x ≤ (4 * b + 1) ^ (mark x) * x := by
      by_cases h : x % 3 = 0
      · simp [mark, step, h]; omega
      · have step_bound : 3 * step x ≤ 4 * x + 1 := by
          unfold step; rw [if_neg h]; split <;> omega
        have scaled := Nat.mul_le_mul_left b step_bound
        simp only [mark, if_neg h, Nat.pow_one]
        grind
    have tail := ih (step x) (fun j hj => above (j + 1) (by omega))
    simp only [hits, orbit, Nat.pow_succ, Nat.pow_add]
    calc
      _ = (3 * b ^ mark x) * (3 ^ k * b ^ hits k (step x) * orbit k (step x)) := by ac_rfl
      _ ≤ (3 * b ^ mark x) * ((4 * b + 1) ^ hits k (step x) * step x) := Nat.mul_le_mul_left _ tail
      _ = (4 * b + 1) ^ hits k (step x) * (3 * b ^ mark x * step x) := by ac_rfl
      _ ≤ (4 * b + 1) ^ hits k (step x) * ((4 * b + 1) ^ mark x * x) := Nat.mul_le_mul_left _ one
      _ = _ := by ac_rfl

theorem many_hits_of_no_descent {m n : Nat} (hm : 0 < m) (hn : 4 ≤ n)
    (h : ∀ j : Fin (4 * m + 1), n ≤ orbit j.val n) : 3 * m < hits (4 * m) n := by
  apply Nat.lt_of_not_ge
  intro few
  have strict := Nat.mul_lt_mul_of_pos_right (contraction hn hm few) (by omega : 0 < n)
  have all := segment_bound (4 * m) n n (fun j hj => h ⟨j, by omega⟩)
  have last := h ⟨4 * m, by omega⟩
  have le := Nat.mul_le_mul_left (3 ^ (4 * m) * n ^ hits (4 * m) n) last
  exact (Nat.not_le_of_lt strict) (Nat.le_trans le all)

theorem total_mono (n : Nat) {f g : Nat → Nat} (h : ∀ i, f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (h n)

/-- Indicator of failure to drop below the starting value through step k. -/
def survives (k n : Nat) : Nat :=
  if ∀ j : Fin (k + 1), n ≤ orbit j.val n then 1 else 0

/-- Among any 3^(4m) consecutive integers starting at b ≥ 4, at most a fraction
(625/648)^m stay at or above their starting value for all of the first 4m steps. -/
theorem exceptional_count (m b : Nat) (hm : 0 < m) (hb : 4 ≤ b) :
    2 ^ (3 * m) * total (3 ^ (4 * m)) (fun i => survives (4 * m) (i + b)) ≤ 5 ^ (4 * m) := by
  have pointwise (i : Nat) :
      2 ^ (3 * m) * survives (4 * m) (i + b) ≤ 2 ^ hits (4 * m) (i + b) := by
    unfold survives
    split
    · rename_i h
      rw [Nat.mul_one]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (many_hits_of_no_descent hm (by omega) h))
    · simp
  have exact_sum := moment (4 * m) 1 b (by decide)
  simp only [Nat.one_mul] at exact_sum
  rw [← total_scale, ← exact_sum]
  exact total_mono _ pointwise

/-- The exceptional-set estimate also applies to the exact strict inequality in
the project's open hypothesis H2. Here we count failure at the specified horizon. -/
theorem exceptional_test_count (m b : Nat) (hm : 0 < m) (hb : 4 ≤ b) :
    let k := 4 * m
    2 ^ (3 * m) * total (3 ^ k) (fun i =>
      let n := i + b
      let s := hits k n
      if 3 ^ k * n ^ s ≤ (4 * n + 1) ^ s then 1 else 0) ≤ 5 ^ k := by
  let k := 4 * m
  have pointwise (i : Nat) :
      (2 ^ (3 * m) * (if 3 ^ k * (i + b) ^ hits k (i + b) ≤ (4 * (i + b) + 1) ^ hits k (i + b)
        then 1 else 0)) ≤ 2 ^ hits k (i + b) := by
    split
    · rename_i h
      have many : 3 * m < hits k (i + b) := by
        apply Nat.lt_of_not_ge
        intro few
        exact (Nat.not_le_of_lt (contraction (by omega) hm few)) h
      rw [Nat.mul_one]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt many)
    · simp
  dsimp only
  have exact_sum := moment k 1 b (by decide)
  simp only [Nat.one_mul] at exact_sum
  rw [← total_scale, ← exact_sum]
  exact total_mono _ pointwise

theorem total_append (n t : Nat) (g : Nat → Nat) :
    total (n + t) g = total n g + total t (fun i => g (n + i)) := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    change total (n + t) g + g (n + t) = total n g + (total t (fun i => g (n + i)) + g (n + t))
    rw [ih, Nat.add_assoc]

theorem total_increasing {n N : Nat} (h : n ≤ N) (g : Nat → Nat) :
    total n g ≤ total N g := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Increasing the time horizon by 128 steps at least halves the exceptional fraction. -/
theorem ratio_gap (d : Nat) :
    let m := 32 * (d + 1)
    (2 * d) * 5 ^ (4 * m) ≤ 2 ^ (3 * m) * 3 ^ (4 * m) := by
  dsimp
  have gain : 2 * 625 ^ 32 ≤ 648 ^ 32 := by decide +kernel
  have p := Nat.pow_le_pow_left gain (d + 1)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at p
  have dbl : 2 * d ≤ 2 ^ (d + 1) := by
    have lt := Nat.lt_two_pow_self (n := d)
    rw [Nat.pow_succ]
    omega
  have e := Nat.le_trans (Nat.mul_le_mul_right (625 ^ (32 * (d + 1))) dbl) p
  rw [Nat.pow_mul 5 4, Nat.pow_mul 2 3, Nat.pow_mul 3 4, ← Nat.mul_pow]
  exact e

/-- Uniform density-one first descent in a finitary form. For every denominator d,
a fixed time k works for all sufficiently long intervals, wherever they start above 3:
at most one d-th of the interval has failed to drop by time k. -/
theorem uniform_first_descent (d : Nat) :
    ∃ k L : Nat, 0 < k ∧ 0 < L ∧ ∀ N b : Nat, L ≤ N → 4 ≤ b →
      d * total N (fun i => survives k (i + b)) ≤ N := by
  let m := 32 * (d + 1)
  let k := 4 * m
  let L := 3 ^ k
  have hm : 0 < m := by dsimp [m]; omega
  have hp : 0 < 2 ^ (3 * m) := Nat.pow_pos (by decide)
  have hL : 0 < L := Nat.pow_pos (by decide)
  have block (b : Nat) (hb : 4 ≤ b) :
      (2 * d) * total L (fun i => survives k (i + b)) ≤ L := by
    have bound := exceptional_count m b hm hb
    have h := Nat.le_trans (Nat.mul_le_mul_left (2 * d) bound) (ratio_gap d)
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ (3 * m)) _ hp
    calc
      2 ^ (3 * m) * ((2 * d) * total L (fun i => survives k (i + b))) =
        (2 * d) * (2 ^ (3 * m) * total L (fun i => survives k (i + b))) := Nat.mul_left_comm _ _ _
      _ ≤ _ := h
  have blocks (q b : Nat) (hb : 4 ≤ b) :
      (2 * d) * total (q * L) (fun i => survives k (i + b)) ≤ q * L := by
    induction q with
    | zero => simp [total]
    | succ q ih =>
      rw [Nat.succ_mul q L, total_append, Nat.mul_add]
      have h := block (q * L + b) (by omega)
      simp only [show ∀ i, q * L + i + b = i + (q * L + b) by intro i; omega]
      exact Nat.add_le_add ih h
  refine ⟨k, L, by dsimp [k]; omega, hL, ?_⟩
  intro N b hN hb
  let q := N / L + 1
  have low := Nat.div_mul_le_self N L
  have division := Nat.mod_add_div N L
  have rem_lt := Nat.mod_lt N hL
  have endpoints : N ≤ q * L ∧ q * L ≤ 2 * N := by
    dsimp only [q]
    rw [Nat.succ_mul (N / L) L, Nat.mul_comm (N / L) L]
    rw [Nat.mul_comm (N / L) L] at low
    omega
  have monotone := total_increasing endpoints.1 (fun i => survives k (i + b))
  have bound := Nat.le_trans (Nat.mul_le_mul_left (2 * d) monotone) (blocks q b hb)
  rw [Nat.mul_assoc] at bound
  omega

end A185023Descent
