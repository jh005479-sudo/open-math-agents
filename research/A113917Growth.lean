import research.A113918Certificate

namespace ZeroSplit.Growth

private def radix (b : Nat) (hb : 2 ≤ b) : Nat → List Nat
  | 0 => []
  | n+1 => (n+1) % b :: radix b hb ((n+1) / b)
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

private theorem radix_step {b n : Nat} {hb : 2 ≤ b} (hn : 0 < n) :
    radix b hb n = n % b :: radix b hb (n / b) := by
  cases n with
  | zero => omega
  | succ n => rw [radix]

private theorem one_digit {b n : Nat} {hb : 2 ≤ b} (hn : 0 < n) (small : n < b) :
    radix b hb n = [n] := by
  rw [radix_step hn, Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small, radix]

/-- A positive one-digit square is a single chunk. So is a two-digit square
with nonzero units digit. -/
theorem unsplit {b x : Nat} (hb : 2 ≤ b) (pos : 0 < x)
    (h : x^2 < b ∨ x^2 < b*b ∧ ¬ b ∣ x^2) : x^2 ∈ next b x := by
  let n := x^2
  have pn : 0 < n := Nat.pow_pos pos
  have eq := digits_agree hb (radix b hb) (by rw [radix]) (fun _ ht => radix_step ht) n
  apply (next_spec _ _ _).mpr
  by_cases small : n < b
  · refine ⟨[n],⟨[],[],?_,by simp,by simp; omega,by simp,by simp⟩,?_⟩
    · simpa only [List.nil_append,List.append_nil] using eq.trans (one_digit pn small)
    · simp [value,n]
  · have two : n < b*b ∧ ¬ b ∣ n := h.resolve_left small
    have lo : 0 < n % b := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact two.2 (Nat.dvd_of_mod_eq_zero hz)
    have hi : 0 < n / b := Nat.div_pos (by omega) (by omega)
    have top : n / b < b := (Nat.div_lt_iff_lt_mul (by omega)).mpr two.1
    refine ⟨[n%b,n/b],⟨[],[],?_,by simp,by simp; omega,by simp,by simp⟩,?_⟩
    · simpa only [List.nil_append,List.append_nil] using
        eq.trans ((radix_step pn).trans (by rw [one_digit hi top]))
    · simpa [value] using Nat.mod_add_div n b

/-- The values 2, 4, 16, 256, ... encountered before the first possible split. -/
def tower : Nat → Nat
  | 0 => 2
  | k+1 => tower k ^ 2

theorem power_form (k : Nat) : tower k = 2 ^ (2 ^ k) := by
  induction k with
  | zero => decide
  | succ k ih => rw [tower,ih,Nat.pow_succ 2 k,Nat.pow_mul]

theorem tower_reachable {b : Nat} (hb : 2 ≤ b) (k : Nat)
    (h : tower k < b ∨ tower k < b*b ∧ ¬ b ∣ tower k) : Reaches b (tower k) := by
  induction k with
  | zero => exact .start
  | succ k ih =>
    have pos : 0 < tower k := by rw [power_form]; exact Nat.pow_pos (by decide)
    have grows : tower k ≤ tower k ^ 2 := by
      simpa [Nat.pow_succ] using Nat.mul_le_mul_left (tower k) (show 1 ≤ tower k from pos)
    change tower k ^ 2 < b ∨ tower k ^ 2 < b*b ∧ ¬ b ∣ tower k ^ 2 at h
    have previous : tower k < b ∨ tower k < b*b ∧ ¬ b ∣ tower k := by
      rcases h with small | ⟨bound,nd⟩
      · exact Or.inl (Nat.lt_of_le_of_lt grows small)
      · refine Or.inr ⟨Nat.lt_of_le_of_lt grows bound,fun d => nd ?_⟩
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_left_of_dvd d _
    exact .step (ih previous) (unsplit hb pos h)

end ZeroSplit.Growth

namespace ZeroSplit.Growth

private theorem grows_past (k : Nat) : k + 2 ≤ tower k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := Nat.mul_le_mul_left (tower k) (show 2 ≤ tower k by omega)
    simp only [tower,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    omega

private theorem crossing {b : Nat} (hb : 2 < b) (k : Nat) (h : b ≤ tower k) :
    ∃ j, tower j < b ∧ b ≤ tower j ^ 2 := by
  induction k with
  | zero => change b ≤ 2 at h; omega
  | succ k ih =>
    by_cases before : tower k < b
    · exact ⟨k,before,h⟩
    · exact ih (by omega)

/-- This lower bound holds in every base greater than two, regardless of
whether the full reachable set is finite. -/
theorem square_crosses_base {b : Nat} (hb : 2 < b) :
    ∃ x, Reaches b x ∧ x < b ∧ b ≤ x^2 := by
  obtain ⟨j,small,cross⟩ := crossing hb b (Nat.le_trans (by omega) (grows_past b))
  exact ⟨tower j,tower_reachable (by omega) j (Or.inl small),small,cross⟩

/-- If the base divides no power of two, the first double-exponential
power at least the base also survives without a split. -/
theorem reaches_at_least_base {b : Nat} (hb : 2 < b) (oddFactor : ∀ k, ¬ b ∣ 2^k) :
    ∃ x, Reaches b x ∧ b ≤ x ∧ x < b^2 := by
  obtain ⟨j,small,cross⟩ := crossing hb b (Nat.le_trans (by omega) (grows_past b))
  have bound : tower (j+1) < b*b := by
    have h := Nat.mul_lt_mul_of_lt_of_le small (Nat.le_of_lt small) (by omega : 0 < b)
    simpa [tower,Nat.pow_succ] using h
  have nd : ¬ b ∣ tower (j+1) := by rw [power_form]; exact oddFactor _
  exact ⟨tower (j+1),tower_reachable (by omega) _ (Or.inr ⟨bound,nd⟩),cross,
    by simpa [Nat.pow_succ] using bound⟩

end ZeroSplit.Growth

namespace ZeroSplit.Growth

private theorem divisor_of_two_pow (k b : Nat) (h : b ∣ 2^k) : ∃ e, b = 2^e := by
  induction k generalizing b with
  | zero =>
    exact ⟨0,Nat.eq_one_of_dvd_one (by simpa using h)⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := h
    rw [Nat.pow_succ] at hq
    by_cases even : b % 2 = 0
    · have half : b = (b/2)*2 := by omega
      have eq : 2^k * 2 = ((b/2)*q)*2 := calc
        _ = b*q := hq
        _ = ((b/2)*2)*q := congrArg (· * q) half
        _ = _ := by ac_rfl
      obtain ⟨e,he⟩ := ih (b/2) ⟨q,by omega⟩
      exact ⟨e+1,by rw [Nat.pow_succ,←he];exact half⟩
    · have b1 : b % 2 = 1 := by omega
      have parity := congrArg (· % 2) hq
      simp only [Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod, b1, Nat.one_mul,
        Nat.mod_mod] at parity
      have half : q = (q/2)*2 := by omega
      have eq : 2^k * 2 = (b*(q/2))*2 := calc
        _ = b*q := hq
        _ = b*((q/2)*2) := congrArg (b * ·) half
        _ = _ := by ac_rfl
      exact ih b ⟨q/2,by omega⟩

theorem non_power_base {b : Nat} (hb : 2 ≤ b) (hp : ¬ ∃ e, b = 2^e) :
    ∃ x, Reaches b x ∧ b ≤ x ∧ x < b^2 := by
  have ne : b ≠ 2 := fun eq => hp ⟨1,by simpa using eq⟩
  exact reaches_at_least_base (by omega) (fun k h => hp (divisor_of_two_pow k b h))

end ZeroSplit.Growth

namespace ZeroSplit.Growth

private theorem radix_shift {b r : Nat} (hb : 2 ≤ b) (hp : 0 < r) (hr : r < b) (k : Nat) :
    radix b hb (b^k * r) = List.replicate k 0 ++ [r] := by
  induction k with
  | zero => simpa using one_digit (hb := hb) hp hr
  | succ k ih =>
    have product : b^(k+1)*r = b*(b^k*r) := by rw [Nat.pow_succ]; ac_rfl
    rw [product,radix_step (Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos (by omega)) hp))]
    simp [Nat.mul_div_cancel_left _ (by omega : 0 < b), ih, List.replicate_succ]

private theorem single_block {r : Nat} (hr : 0 < r) (k : Nat) :
    (((List.replicate k 0 ++ [r]).splitOn 0).filter (fun l => !l.isEmpty)) = [[r]] := by
  induction k with
  | zero =>
    have h : 0 ∉ [r] := by simp; omega
    simp [List.splitOn_eq_singleton h]
  | succ k ih => simp [List.replicate_succ,List.splitOn_cons_eq_if_modifyHead,ih]

/-- Squaring a power of two in radix 2^e produces one nonzero digit.
Its exponent doubles modulo e. -/
theorem next_in_power_base {e : Nat} (he : 0 < e) (a : Nat) :
    next (2^e) (2^a) = [2^((a*2)%e)] := by
  let b := 2^e
  let t := a*2
  let r := 2^(t%e)
  have hb : 2 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hr : r < b := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) (Nat.mod_lt _ he)
  have decomp : (2^a)^2 = b^(t/e)*r := by
    simp only [b,r,←Nat.pow_mul,←Nat.pow_add]
    congr 1
    exact (Nat.div_add_mod t e).symm
  have d := digits_agree hb (radix b hb) (by rw [radix]) (fun _ hn => radix_step hn) ((2^a)^2)
  rw [decomp,radix_shift hb (Nat.pow_pos (by decide : 0 < 2)) hr] at d
  change (((digits b ((2^a)^2)).splitOn 0).filter _).map _ = [r]
  rw [decomp,d,single_block (Nat.pow_pos (by decide : 0 < 2))]
  simp [value,r]

theorem exact_power_orbit {e : Nat} (he : 2 ≤ e) (x : Nat) :
    Reaches (2^e) x ↔ ∃ k : Nat, x = 2^((2^k)%e) := by
  have seed : 2 = 2^((2^0)%e) := by simp [Nat.mod_eq_of_lt (show 1 < e by omega)]
  have advance (k : Nat) : ((2^k%e)*2)%e = (2^(k+1))%e := by
    rw [Nat.pow_succ,Nat.mod_mul_mod]
  constructor
  · intro h
    induction h with
    | start => exact ⟨0,seed⟩
    | @step u v _ edge ih =>
      obtain ⟨k,rfl⟩ := ih
      rw [next_in_power_base (by omega)] at edge
      exact ⟨k+1,by simpa [advance] using edge⟩
  · rintro ⟨k,rfl⟩
    induction k with
    | zero => rw [←seed]; exact .start
    | succ k ih =>
      apply Reaches.step ih
      rw [next_in_power_base (by omega),advance]
      simp

/-- For every radix at least three, a reachable value has two or more
digits exactly when the radix is not a power of two. -/
theorem crosses_iff {b : Nat} (hb : 2 < b) :
    (∃ x, Reaches b x ∧ b ≤ x) ↔ ¬ ∃ e : Nat, b = 2^e := by
  constructor
  · rintro ⟨x,reach,large⟩ ⟨e,rfl⟩
    have he : 2 ≤ e := by
      cases e with
      | zero => simp at hb
      | succ e => cases e with
        | zero => simp at hb
        | succ e => omega
    obtain ⟨k,rfl⟩ := (exact_power_orbit he x).mp reach
    exact Nat.not_le_of_gt (Nat.pow_lt_pow_of_lt (by decide : 1 < 2)
        (Nat.mod_lt _ (by omega : 0 < e))) large
  · intro h
    obtain ⟨x,reach,large,_⟩ := non_power_base (by omega) h
    exact ⟨x,reach,large⟩

end ZeroSplit.Growth
