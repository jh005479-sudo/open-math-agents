import Mathlib

namespace StanleyFifthRoots

/-- The fifth-root example has positive, linearly growing integer exponents. -/
def fifthExponent (m : ℕ) := if 5 ∣ m then m/5 else m

theorem linear_envelope (m : ℕ) : m ≤ 5*fifthExponent m ∧ fifthExponent m ≤ m := by
  unfold fifthExponent
  split_ifs with h <;> omega

theorem exponent_diverges (B : ℕ) : ∀ m ≥ 5*(B+1), B < fifthExponent m := by
  intro m hm
  have h := (linear_envelope m).1
  omega

/-- Real part of the double pole on a ray of the coefficient circle. -/
noncomputable def profile (y : ℝ) : ℝ := (1-y^2)/(1+y^2)^2

theorem profile_interval (y : ℝ) : -(1/8:ℝ) ≤ profile y ∧ profile y ≤ 1 := by
  have p : 0 < (1+y^2)^2 := by positivity
  constructor
  · apply (le_div_iff₀ p).mpr
    nlinarith only [sq_nonneg (y^2-3)]
  · apply (div_le_iff₀ p).mpr
    nlinarith only [sq_nonneg y,sq_nonneg (y^2)]

theorem profile_min (y : ℝ) : profile y = -(1/8:ℝ) ↔ y^2=3 := by
  rw [profile,div_eq_iff (show (1+y^2)^2≠0 by positivity)]
  constructor
  · intro h
    have zero : (y^2-3)^2=0 := by nlinarith only [h]
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp zero)
  · intro h
    rw [h]
    norm_num

theorem profile_max (y : ℝ) : profile y = 1 ↔ y=0 := by
  rw [profile,div_eq_iff (show (1+y^2)^2≠0 by positivity)]
  constructor
  · intro h
    nlinarith only [h,sq_nonneg (y^2),sq_nonneg y]
  · rintro rfl
    norm_num

/-- The four primitive fifth roots give a strict maximum over all other rational angles. -/
theorem denominator_gap (k : ℕ) (hk : 0 < k) (y : ℝ) (h : k≠5) :
    ((4*((k.gcd 5:ℕ):ℝ)^3/25-1)/(k:ℝ)^3)*profile y < 19/125 := by
  have range:=profile_interval y
  have pos : 0 < (k:ℝ)^3 := by positivity
  have one : (1:ℝ) ≤ k := by exact_mod_cast hk
  by_cases hd : 5 ∣ k
  · have g : k.gcd 5=5 := Nat.gcd_eq_right_iff_dvd.mpr hd
    rw [g]
    norm_num
    have gt : (5:ℝ) < k := by
      have := Nat.le_of_dvd hk hd
      exact_mod_cast show 5 < k by omega
    have power : (5:ℝ)^3 < (k:ℝ)^3 := pow_lt_pow_left₀ gt (by norm_num) (by decide)
    have scale : 0 < 19/(k:ℝ)^3 := by positivity
    calc
      _ ≤ 19/(k:ℝ)^3*1 := mul_le_mul_of_nonneg_left range.2 scale.le
      _ < _ := by rw [mul_one];apply (div_lt_iff₀ pos).mpr;nlinarith only [power]
  · have g : k.gcd 5=1 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hd |>.symm
    rw [g]
    have s : ((4*((1:ℕ):ℝ)^3/25-1)/(k:ℝ)^3)*profile y =
        ((-21/25:ℝ)*profile y)/(k:ℝ)^3 := by push_cast;ring
    rw [s]
    apply (div_lt_iff₀ pos).mpr
    have power : (1:ℝ)^3 ≤ (k:ℝ)^3 := pow_le_pow_left₀ (by norm_num) one _
    nlinarith only [range.1,power]

/-- Strict signs survive an additive perturbation smaller than every residue margin. -/
theorem signs_after_error (A B φ : ℝ) (p : 0 < φ) (AB : A+B>0)
    (up : A<φ^2*B) (lo : B<φ^2*A) :
    ∃ δ>0, ∀ e : ℝ, |e|<δ →
      0 < 2*(A+B)+e ∧ A/φ-φ*B+e<0 ∧ B/φ-φ*A+e<0 := by
  have left : A/φ < φ*B := (div_lt_iff₀ p).mpr (by nlinarith only [up])
  have right : B/φ < φ*A := (div_lt_iff₀ p).mpr (by nlinarith only [lo])
  let δ := min (2*(A+B)) (min (φ*B-A/φ) (φ*A-B/φ))
  have d₁ : δ ≤ 2*(A+B) := min_le_left _ _
  have d₂ : δ ≤ φ*B-A/φ := (min_le_right _ _).trans (min_le_left _ _)
  have d₃ : δ ≤ φ*A-B/φ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,lt_min (by linarith) (lt_min (by linarith) (by linarith)),?_⟩
  intro e he
  have v := abs_lt.mp he
  exact ⟨by linarith,by linarith,by linarith⟩

/-- A positive sign isolated between two negative signs, followed by a full
four-term negative run, occurs beyond every cutoff. -/
theorem adjacent_runs (positive : ℕ → Prop)
    (tail : ∀ᶠ n in Filter.atTop, positive n ↔ 5 ∣ n) (B : ℕ) :
    ∃ m ≥ B, ¬positive m ∧ positive (m+1) ∧ ¬positive (m+2) ∧
      ¬positive (m+3) ∧ ¬positive (m+4) ∧ ¬positive (m+5) ∧ positive (m+6) := by
  obtain ⟨N,after⟩ := Filter.eventually_atTop.mp tail
  let m := 5*(B+N+1)+4
  have bm : B ≤ m := by dsimp [m];omega
  have nm : N ≤ m := by dsimp [m];omega
  refine ⟨m,bm,?_⟩
  rw [after m nm,after (m+1) (by omega),after (m+2) (by omega),after (m+3) (by omega),
    after (m+4) (by omega),after (m+5) (by omega),after (m+6) (by omega)]
  dsimp [m]
  omega

/-- A smooth crossing location and one unit of rounding uncertainty force
neighboring integral run lengths to differ by at most two. -/
theorem adjacent_rounding_bound (u v w : ℤ) (x y z : ℝ)
    (hu : -(1/16:ℝ) ≤ u-x ∧ u-x ≤ 17/16)
    (hv : -(1/16:ℝ) ≤ v-y ∧ v-y ≤ 17/16)
    (hw : -(1/16:ℝ) ≤ w-z ∧ w-z ≤ 17/16)
    (curvature : |z-2*y+x| < (1/4:ℝ)) : |w-2*v+u| ≤ 2 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp curvature
  have left : (-3:ℝ) < w-2*(v:ℝ)+u := by linarith
  have right : (w:ℝ)-2*v+u < 3 := by linarith
  have l : (-3:ℤ) < w-2*v+u := by exact_mod_cast left
  have r : w-2*v+u < (3:ℤ) := by exact_mod_cast right
  exact abs_le.mpr ⟨by omega,by omega⟩

end StanleyFifthRoots
