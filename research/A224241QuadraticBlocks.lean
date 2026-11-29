import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Interval.Finset.Basic

/-! A restriction on polynomial constructions for OEIS A224241. In a
power-of-two block radix T, the two XORs obtained from k = aT²+bT+c
can both be squares of fixed integer linear polynomials in T at only finitely
many widths, assuming a > 0 and natural coefficients for k. The binary-block
construction was proposed by @kaleidoKurt in Left to Solve desk note #466690.
Conjecture source: https://oeis.org/A224241. -/
namespace A224241Blocks

theorem pow_dvd_xor_add (x h t : Nat) :
    2^t ∣ (x ^^^ (x+h)) ↔ 2^t ∣ h := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.xor_mod_two_pow]
  have zero {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
    simpa only [not_not] using not_congr (Nat.xor_ne_zero_iff (x := a) (y := b))
  rw [zero, ← Nat.modEq_zero_iff_dvd]
  change x ≡ x+h [MOD 2^t] ↔ h ≡ 0 [MOD 2^t]
  constructor
  · intro eq
    apply Nat.ModEq.add_left_cancel' x
    simpa using eq.symm
  · intro eq
    simpa using (Nat.ModEq.rfl (a := x)).add eq.symm

/-- The first bit where x and x+h differ is the lowest set bit of h. -/
theorem xor_add_valuation {h : Nat} (pos : 0 < h) (x : Nat) :
    padicValNat 2 (x ^^^ (x+h)) = padicValNat 2 h := by
  have ne : x ^^^ (x+h) ≠ 0 := Nat.xor_ne_zero_iff.mpr (by omega)
  have iff (t : Nat) : t ≤ padicValNat 2 (x ^^^ (x+h)) ↔ t ≤ padicValNat 2 h := by
    rw [← padicValNat_dvd_iff_le (p := 2) ne, ← padicValNat_dvd_iff_le (p := 2) pos.ne']
    exact pow_dvd_xor_add x h t
  exact le_antisymm ((iff _).mp le_rfl) ((iff _).mpr le_rfl)

/-- The leading XOR coefficients of the two candidates have consecutive
2-adic valuations, whereas a square has even 2-adic valuation. -/
theorem leading_obstruction (x : Nat) {h : Nat} (pos : 0 < h) :
    ¬ (IsSquare (x ^^^ (x+h)) ∧ IsSquare (x ^^^ (x+2*h))) := by
  rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
  have rVal := xor_add_valuation pos x
  have sVal := xor_add_valuation (show 0 < 2*h by omega) x
  rw [hr, ← sq, padicValNat.pow] at rVal
  rw [hs, ← sq, padicValNat.pow, padicValNat.mul (by decide : 2 ≠ 0) pos.ne',
      padicValNat_self (p := 2)] at sVal
  omega

private theorem block_xor {m s t : Nat} (hs : s < 2^m) (ht : t < 2^m) (g : Nat) :
    (s+2^m*g) ^^^ (t+2^m*g) = s ^^^ t := by
  have pos : 0 < 2^m := by positivity
  have hi : ((s+2^m*g) ^^^ (t+2^m*g)) / 2^m = 0 := by
    rw [Nat.xor_div_two_pow, Nat.add_mul_div_left _ _ pos, Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt hs, Nat.div_eq_of_lt ht, Nat.xor_self]
  have lo : ((s+2^m*g) ^^^ (t+2^m*g)) % 2^m = s ^^^ t := by
    rw [Nat.xor_mod_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht]
  have join := Nat.mod_add_div ((s+2^m*g) ^^^ (t+2^m*g)) (2^m)
  simpa [hi,lo] using join.symm

def k (a b c T : Nat) := a*T^2+b*T+c
def mid (a b c : Nat) := b^2+2*a*c
def low (b c T : Nat) := 2*b*c*T+c^2
private def high (a b T : Nat) := a^2*T+2*a*b

private theorem expanded (a b c T : Nat) :
    (k a b c T)^2 = T^2*(mid a b c+T*high a b T)+low b c T := by
  unfold k mid low high
  ring

private theorem leading_block (a b c i m : Nat)
    (h₀ : low b c (2^m) < (2^m)^2) (h₁ : low b (c+i) (2^m) < (2^m)^2)
    (s₀ : mid a b c < 2^m) (s₁ : mid a b (c+i) < 2^m) :
    (((k a b c (2^m))^2) ^^^ ((k a b c (2^m)+i)^2)) / (2^m)^2 =
      (mid a b c) ^^^ (mid a b c + 2*a*i) := by
  have pow : (2^m)^2 = 2^(m*2) := (Nat.pow_mul ..).symm
  have decomp (u v : Nat) : (u ^^^ v) / (2^m)^2 = u / (2^m)^2 ^^^ v / (2^m)^2 := by
    rw [pow, Nat.xor_div_two_pow]
  have pos : 0 < (2^m)^2 := by positivity
  rw [decomp, show k a b c (2^m)+i = k a b (c+i) (2^m) by unfold k; omega,
      expanded, expanded, Nat.mul_add_div pos, Nat.mul_add_div pos,
      Nat.div_eq_of_lt h₀, Nat.div_eq_of_lt h₁, Nat.add_zero, Nat.add_zero,
      block_xor s₀ s₁, show mid a b (c+i) = mid a b c + 2*a*i by unfold mid; ring]

private theorem root_leading (r s T : Nat) (pos : 0 < T) (h : 2*r*s*T+s^2 < T^2) :
    (r*T+s)^2 / T^2 = r^2 := by
  rw [show (r*T+s)^2 = T^2*r^2+(2*r*s*T+s^2) by ring,
      Nat.mul_add_div (Nat.pow_pos pos), Nat.div_eq_of_lt h, Nat.add_zero]

/-- Once the middle and lower blocks fit, simultaneous exact linear-root
identities are impossible. For fixed coefficients all four bounds hold
for every sufficiently large T = 2^m. -/
theorem no_linear_roots (a b c m r s u v : Nat) (ha : 0 < a)
    (middle : mid a b (c+2) < 2^m)
    (lower : low b (c+2) (2^m) < (2^m)^2)
    (rfit : 2*r*s*(2^m)+s^2 < (2^m)^2) (ufit : 2*u*v*(2^m)+v^2 < (2^m)^2) :
    ¬ ((((k a b c (2^m))^2) ^^^ ((k a b c (2^m)+1)^2)) = (r*2^m+s)^2 ∧
       (((k a b c (2^m))^2) ^^^ ((k a b c (2^m)+2)^2)) = (u*2^m+v)^2) := by
  rintro ⟨one,two⟩
  have hb (i : Nat) (hi : i ≤ 2) : mid a b (c+i) < 2^m := by
    unfold mid at middle ⊢
    exact lt_of_le_of_lt (by gcongr) middle
  have hl (i : Nat) (hi : i ≤ 2) : low b (c+i) (2^m) < (2^m)^2 := by
    unfold low at lower ⊢
    exact lt_of_le_of_lt (by gcongr) lower
  have calc₁ := leading_block a b c 1 m (by simpa using hl 0 (by decide)) (hl 1 (by decide))
    (by simpa using hb 0 (by decide)) (hb 1 (by decide))
  have calc₂ := leading_block a b c 2 m (by simpa using hl 0 (by decide)) (hl 2 (by decide))
    (by simpa using hb 0 (by decide)) (hb 2 (by decide))
  rw [one,root_leading _ _ _ (by positivity) rfit] at calc₁
  rw [two,root_leading _ _ _ (by positivity) ufit] at calc₂
  apply leading_obstruction (mid a b c) (show 0 < 2*a by omega)
  exact ⟨⟨r,by simpa [sq] using calc₁.symm⟩,⟨u,by simpa [sq, Nat.mul_comm (2*a) 2] using calc₂.symm⟩⟩

private theorem xor_blocks {m s t : Nat} (hs : s < 2^m) (ht : t < 2^m) (g h : Nat) :
    (s+2^m*g) ^^^ (t+2^m*h) = (s ^^^ t)+2^m*(g ^^^ h) := by
  have pos : 0 < 2^m := by positivity
  have hi : ((s+2^m*g) ^^^ (t+2^m*h)) / 2^m = g ^^^ h := by
    rw [Nat.xor_div_two_pow, Nat.add_mul_div_left _ _ pos, Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt hs, Nat.div_eq_of_lt ht, Nat.zero_add, Nat.zero_add]
  have lo : ((s+2^m*g) ^^^ (t+2^m*h)) % 2^m = s ^^^ t := by
    rw [Nat.xor_mod_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht]
  simpa only [hi,lo] using (Nat.mod_add_div ((s+2^m*g) ^^^ (t+2^m*h)) (2^m)).symm

/-- Exact coefficients when the three changing digit blocks fit the radix. -/
theorem xor_polynomial (a b c i m : Nat)
    (fit : max ((c+i)^2) (max (2*b*(c+i)) (mid a b (c+i))) < 2^m) :
    ((k a b c (2^m))^2) ^^^ ((k a b c (2^m)+i)^2) =
      (c^2 ^^^ (c+i)^2) + (2^m)*((2*b*c ^^^ 2*b*(c+i)) +
      (2^m)*(mid a b c ^^^ (mid a b c+2*a*i))) := by
  let T := 2^m
  have c₁ : (c+i)^2 < T := (max_lt_iff.mp fit).1
  have b₁ : 2*b*(c+i) < T := (max_lt_iff.mp (max_lt_iff.mp fit).2).1
  have a₁ : mid a b (c+i) < T := (max_lt_iff.mp (max_lt_iff.mp fit).2).2
  have c₀ : c^2 < T := lt_of_le_of_lt (by gcongr; omega) c₁
  have b₀ : 2*b*c < T := lt_of_le_of_lt (by gcongr; omega) b₁
  have a₀ : mid a b c < T := by unfold mid at a₁ ⊢; exact lt_of_le_of_lt (by gcongr; omega) a₁
  have digits (d : Nat) :
      (k a b d T)^2 = d^2+T*(2*b*d+T*(mid a b d+T*high a b T)) := by
    unfold k mid high
    ring
  change (k a b c T)^2 ^^^ (k a b c T+i)^2 = _
  rw [show k a b c T+i = k a b (c+i) T by unfold k; omega,
    digits, digits, xor_blocks c₀ c₁, xor_blocks b₀ b₁, block_xor a₀ a₁,
    show mid a b (c+i) = mid a b c+2*a*i by unfold mid; ring]

private theorem leading_of_three {A B C p q t w z : Int} (tw : t < w) (wz : w < z)
    (first : C+t*(B+t*A) = (p*t+q)^2)
    (second : C+w*(B+w*A) = (p*w+q)^2)
    (third : C+z*(B+z*A) = (p*z+q)^2) : A = p^2 := by
  have H : ((w-t)*(z-t)*(z-w))*(A-p^2) = 0 := by
    linear_combination (z-w)*first - (z-t)*second + (w-t)*third
  have nz : 0 < (w-t)*(z-t)*(z-w) :=
    mul_pos (mul_pos (sub_pos.mpr tw) (sub_pos.mpr (tw.trans wz))) (sub_pos.mpr wz)
  exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left nz.ne')

/-- Even allowing signed coefficients for both proposed linear square
roots, their identities can hold at only finitely many power-of-two radices. -/
theorem finite_linear_roots (a b c : Nat) (ha : 0 < a) (p q r s : Int) :
    {m : Nat | ((((k a b c (2^m))^2 ^^^ (k a b c (2^m)+1)^2 : Nat) : Int) = (p*(2:Int)^m+q)^2) ∧
      ((((k a b c (2^m))^2 ^^^ (k a b c (2^m)+2)^2 : Nat) : Int) = (r*(2:Int)^m+s)^2)}.Finite := by
  by_contra infinite
  let threshold (i : Nat) := max ((c+i)^2) (max (2*b*(c+i)) (mid a b (c+i)))
  let M := max (threshold 1) (threshold 2)
  obtain ⟨m₁,hm₁,big⟩ := Set.Infinite.exists_gt infinite M
  obtain ⟨m₂,hm₂,grow₁⟩ := Set.Infinite.exists_gt infinite m₁
  obtain ⟨m₃,hm₃,grow₂⟩ := Set.Infinite.exists_gt infinite m₂
  have room (i : Nat) (valid : i = 1 ∨ i = 2) : threshold i ≤ M := by
    rcases valid with rfl | rfl
    · exact Nat.le_max_left ..
    · exact Nat.le_max_right ..
  have coeff (i : Nat) (valid : i = 1 ∨ i = 2) (u v : Int)
      (eq : ∀ m : Nat, m = m₁ ∨ m = m₂ ∨ m = m₃ →
        (((k a b c (2^m))^2 ^^^ (k a b c (2^m)+i)^2 : Nat) : Int) = (u*(2:Int)^m+v)^2) :
      IsSquare (mid a b c ^^^ (mid a b c+2*a*i)) := by
    let A := mid a b c ^^^ (mid a b c+2*a*i)
    let B := 2*b*c ^^^ 2*b*(c+i)
    let C := c^2 ^^^ (c+i)^2
    have eval (m : Nat) (hm : m = m₁ ∨ m = m₂ ∨ m = m₃) :
        (C : Int)+(2:Int)^m*((B:Int)+(2:Int)^m*(A:Int)) = (u*(2:Int)^m+v)^2 := by
      have fits : threshold i < 2^m :=
        lt_of_le_of_lt ((room i valid).trans (by rcases hm with rfl|rfl|rfl <;> omega)) Nat.lt_two_pow_self
      have h := eq m hm
      rw [xor_polynomial a b c i m fits] at h
      exact_mod_cast h
    have tw : (2:Int)^m₁ < 2^m₂ := by exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) grow₁
    have wz : (2:Int)^m₂ < 2^m₃ := by exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) grow₂
    have leading := leading_of_three tw wz (eval _ (Or.inl rfl)) (eval _ (Or.inr (Or.inl rfl)))
      (eval _ (Or.inr (Or.inr rfl)))
    refine ⟨u.natAbs,?_⟩
    change A = _
    simpa [sq,Int.natAbs_mul] using congrArg Int.natAbs leading
  have one := coeff 1 (Or.inl rfl) p q (fun m hm => by
    rcases hm with rfl|rfl|rfl
    · exact hm₁.1
    · exact hm₂.1
    · exact hm₃.1)
  have two := coeff 2 (Or.inr rfl) r s (fun m hm => by
    rcases hm with rfl|rfl|rfl
    · exact hm₁.2
    · exact hm₂.2
    · exact hm₃.2)
  apply leading_obstruction (mid a b c) (show 0 < 2*a by omega)
  exact ⟨by simpa using one,by simpa [Nat.mul_comm (2*a) 2] using two⟩

end A224241Blocks
