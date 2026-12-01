import Mathlib

/-!
# Four-site coverage and the exact finite cylinder calculation for OEIS A346308

The occupation argument applying the rectangle areas to limiting gap frequencies
is in GapLaw.md. The declarations below check finite coverage, the floor patterns
on the two interval partitions, and the four corresponding area sums.
-/

namespace BeattyGaps

/-- If one word misses at most one site of each triple, and the other
hits each consecutive pair, they have a common hit among four sites. -/
theorem four_sites : ∀ A B : Fin 4 → Bool,
    (∀ i : Fin 2, 2 ≤ (A ⟨i, by omega⟩).toNat +
        (A ⟨i+1, by omega⟩).toNat + (A ⟨i+2, by omega⟩).toNat) →
    (∀ i : Fin 3, 1 ≤ (B ⟨i, by omega⟩).toNat + (B ⟨i+1, by omega⟩).toNat) →
    ∃ j, A j = true ∧ B j = true := by decide +kernel

theorem count_steps (t : ℕ) :
    ⌊(t:ℝ)/Real.sqrt 2⌋ + 2 ≤ ⌊((t+3:ℕ):ℝ)/Real.sqrt 2⌋ ∧
    ⌊(t:ℝ)/Real.sqrt 3⌋ + 1 ≤ ⌊((t+2:ℕ):ℝ)/Real.sqrt 3⌋ := by
  have a : Real.sqrt 2 ≤ (3/2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have b : Real.sqrt 3 ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have a' : (2:ℝ) ≤ 3/Real.sqrt 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have b' : (1:ℝ) ≤ 2/Real.sqrt 3 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  constructor
  · rw [←Int.floor_add_intCast]
    apply Int.floor_mono
    push_cast
    rw [add_div]
    linarith
  · rw [←Int.floor_add_intCast]
    apply Int.floor_mono
    push_cast
    rw [add_div]
    linarith

end BeattyGaps

namespace BeattyGapLaw

theorem partition_2 (t : ℝ) (lo : (707:ℝ)/1000 ≤ t) (hi : t ≤ (708:ℝ)/1000) :
    0 < (3 + (-4:ℝ)*t) ∧
    (3 + (-4:ℝ)*t) < (1 + (-1:ℝ)*t) ∧
    (1 + (-1:ℝ)*t) < (4 + (-5:ℝ)*t) ∧
    (4 + (-5:ℝ)*t) < (2 + (-2:ℝ)*t) ∧
    (2 + (-2:ℝ)*t) < (3 + (-3:ℝ)*t) ∧
    (3 + (-3:ℝ)*t) < 1 := by
  repeat' apply And.intro
  all_goals linarith

theorem floors_2_0 (x t : ℝ) (lo : (707:ℝ)/1000 ≤ t) (hi : t ≤ (708:ℝ)/1000)
    (left : 0 ≤ x) (right : x < (3 + (-4:ℝ)*t)) :
    ⌊x+0*t⌋ = 0 ∧
    ⌊x+1*t⌋ = 0 ∧
    ⌊x+2*t⌋ = 1 ∧
    ⌊x+3*t⌋ = 2 ∧
    ⌊x+4*t⌋ = 2 ∧
    ⌊x+5*t⌋ = 3 := by
  repeat' apply And.intro
  all_goals apply Int.floor_eq_iff.mpr
  all_goals constructor <;> push_cast <;> linarith only [lo, hi, left, right]

theorem floors_2_1 (x t : ℝ) (lo : (707:ℝ)/1000 ≤ t) (hi : t ≤ (708:ℝ)/1000)
    (left : (3 + (-4:ℝ)*t) ≤ x) (right : x < (1 + (-1:ℝ)*t)) :
    ⌊x+0*t⌋ = 0 ∧
    ⌊x+1*t⌋ = 0 ∧
    ⌊x+2*t⌋ = 1 ∧
    ⌊x+3*t⌋ = 2 ∧
    ⌊x+4*t⌋ = 3 ∧
    ⌊x+5*t⌋ = 3 := by
  repeat' apply And.intro
  all_goals apply Int.floor_eq_iff.mpr
  all_goals constructor <;> push_cast <;> linarith only [lo, hi, left, right]

theorem floors_2_2 (x t : ℝ) (lo : (707:ℝ)/1000 ≤ t) (hi : t ≤ (708:ℝ)/1000)
    (left : (1 + (-1:ℝ)*t) ≤ x) (right : x < (4 + (-5:ℝ)*t)) :
    ⌊x+0*t⌋ = 0 ∧
    ⌊x+1*t⌋ = 1 ∧
    ⌊x+2*t⌋ = 1 ∧
    ⌊x+3*t⌋ = 2 ∧
    ⌊x+4*t⌋ = 3 ∧
    ⌊x+5*t⌋ = 3 := by
  repeat' apply And.intro
  all_goals apply Int.floor_eq_iff.mpr
  all_goals constructor <;> push_cast <;> linarith only [lo, hi, left, right]

theorem floors_2_3 (x t : ℝ) (lo : (707:ℝ)/1000 ≤ t) (hi : t ≤ (708:ℝ)/1000)
    (left : (4 + (-5:ℝ)*t) ≤ x) (right : x < (2 + (-2:ℝ)*t)) :
    ⌊x+0*t⌋ = 0 ∧
    ⌊x+1*t⌋ = 1 ∧
    ⌊x+2*t⌋ = 1 ∧
    ⌊x+3*t⌋ = 2 ∧
    ⌊x+4*t⌋ = 3 ∧
    ⌊x+5*t⌋ = 4 := by
  repeat' apply And.intro
  all_goals apply Int.floor_eq_iff.mpr
  all_goals constructor <;> push_cast <;> linarith only [lo, hi, left, right]

theorem floors_2_4 (x t : ℝ) (lo : (707:ℝ)/1000 ≤ t) (hi : t ≤ (708:ℝ)/1000)
    (left : (2 + (-2:ℝ)*t) ≤ x) (right : x < (3 + (-3:ℝ)*t)) :
    ⌊x+0*t⌋ = 0 ∧
    ⌊x+1*t⌋ = 1 ∧
    ⌊x+2*t⌋ = 2 ∧
    ⌊x+3*t⌋ = 2 ∧
    ⌊x+4*t⌋ = 3 ∧
    ⌊x+5*t⌋ = 4 := by
  repeat' apply And.intro
  all_goals apply Int.floor_eq_iff.mpr
  all_goals constructor <;> push_cast <;> linarith only [lo, hi, left, right]

theorem floors_2_5 (x t : ℝ) (lo : (707:ℝ)/1000 ≤ t) (hi : t ≤ (708:ℝ)/1000)
    (left : (3 + (-3:ℝ)*t) ≤ x) (right : x < 1) :
    ⌊x+0*t⌋ = 0 ∧
    ⌊x+1*t⌋ = 1 ∧
    ⌊x+2*t⌋ = 2 ∧
    ⌊x+3*t⌋ = 3 ∧
    ⌊x+4*t⌋ = 3 ∧
    ⌊x+5*t⌋ = 4 := by
  repeat' apply And.intro
  all_goals apply Int.floor_eq_iff.mpr
  all_goals constructor <;> push_cast <;> linarith only [lo, hi, left, right]

theorem partition_3 (t : ℝ) (lo : (577:ℝ)/1000 ≤ t) (hi : t ≤ (578:ℝ)/1000) :
    0 < (3 + (-5:ℝ)*t) ∧
    (3 + (-5:ℝ)*t) < (2 + (-3:ℝ)*t) ∧
    (2 + (-3:ℝ)*t) < (1 + (-1:ℝ)*t) ∧
    (1 + (-1:ℝ)*t) < (3 + (-4:ℝ)*t) ∧
    (3 + (-4:ℝ)*t) < (2 + (-2:ℝ)*t) ∧
    (2 + (-2:ℝ)*t) < 1 := by
  repeat' apply And.intro
  all_goals linarith

theorem floors_3_0 (x t : ℝ) (lo : (577:ℝ)/1000 ≤ t) (hi : t ≤ (578:ℝ)/1000)
    (left : 0 ≤ x) (right : x < (3 + (-5:ℝ)*t)) :
    ⌊x+0*t⌋ = 0 ∧
    ⌊x+1*t⌋ = 0 ∧
    ⌊x+2*t⌋ = 1 ∧
    ⌊x+3*t⌋ = 1 ∧
    ⌊x+4*t⌋ = 2 ∧
    ⌊x+5*t⌋ = 2 := by
  repeat' apply And.intro
  all_goals apply Int.floor_eq_iff.mpr
  all_goals constructor <;> push_cast <;> linarith only [lo, hi, left, right]

theorem floors_3_1 (x t : ℝ) (lo : (577:ℝ)/1000 ≤ t) (hi : t ≤ (578:ℝ)/1000)
    (left : (3 + (-5:ℝ)*t) ≤ x) (right : x < (2 + (-3:ℝ)*t)) :
    ⌊x+0*t⌋ = 0 ∧
    ⌊x+1*t⌋ = 0 ∧
    ⌊x+2*t⌋ = 1 ∧
    ⌊x+3*t⌋ = 1 ∧
    ⌊x+4*t⌋ = 2 ∧
    ⌊x+5*t⌋ = 3 := by
  repeat' apply And.intro
  all_goals apply Int.floor_eq_iff.mpr
  all_goals constructor <;> push_cast <;> linarith only [lo, hi, left, right]

theorem floors_3_2 (x t : ℝ) (lo : (577:ℝ)/1000 ≤ t) (hi : t ≤ (578:ℝ)/1000)
    (left : (2 + (-3:ℝ)*t) ≤ x) (right : x < (1 + (-1:ℝ)*t)) :
    ⌊x+0*t⌋ = 0 ∧
    ⌊x+1*t⌋ = 0 ∧
    ⌊x+2*t⌋ = 1 ∧
    ⌊x+3*t⌋ = 2 ∧
    ⌊x+4*t⌋ = 2 ∧
    ⌊x+5*t⌋ = 3 := by
  repeat' apply And.intro
  all_goals apply Int.floor_eq_iff.mpr
  all_goals constructor <;> push_cast <;> linarith only [lo, hi, left, right]

theorem floors_3_3 (x t : ℝ) (lo : (577:ℝ)/1000 ≤ t) (hi : t ≤ (578:ℝ)/1000)
    (left : (1 + (-1:ℝ)*t) ≤ x) (right : x < (3 + (-4:ℝ)*t)) :
    ⌊x+0*t⌋ = 0 ∧
    ⌊x+1*t⌋ = 1 ∧
    ⌊x+2*t⌋ = 1 ∧
    ⌊x+3*t⌋ = 2 ∧
    ⌊x+4*t⌋ = 2 ∧
    ⌊x+5*t⌋ = 3 := by
  repeat' apply And.intro
  all_goals apply Int.floor_eq_iff.mpr
  all_goals constructor <;> push_cast <;> linarith only [lo, hi, left, right]

theorem floors_3_4 (x t : ℝ) (lo : (577:ℝ)/1000 ≤ t) (hi : t ≤ (578:ℝ)/1000)
    (left : (3 + (-4:ℝ)*t) ≤ x) (right : x < (2 + (-2:ℝ)*t)) :
    ⌊x+0*t⌋ = 0 ∧
    ⌊x+1*t⌋ = 1 ∧
    ⌊x+2*t⌋ = 1 ∧
    ⌊x+3*t⌋ = 2 ∧
    ⌊x+4*t⌋ = 3 ∧
    ⌊x+5*t⌋ = 3 := by
  repeat' apply And.intro
  all_goals apply Int.floor_eq_iff.mpr
  all_goals constructor <;> push_cast <;> linarith only [lo, hi, left, right]

theorem floors_3_5 (x t : ℝ) (lo : (577:ℝ)/1000 ≤ t) (hi : t ≤ (578:ℝ)/1000)
    (left : (2 + (-2:ℝ)*t) ≤ x) (right : x < 1) :
    ⌊x+0*t⌋ = 0 ∧
    ⌊x+1*t⌋ = 1 ∧
    ⌊x+2*t⌋ = 2 ∧
    ⌊x+3*t⌋ = 2 ∧
    ⌊x+4*t⌋ = 3 ∧
    ⌊x+5*t⌋ = 3 := by
  repeat' apply And.intro
  all_goals apply Int.floor_eq_iff.mpr
  all_goals constructor <;> push_cast <;> linarith only [lo, hi, left, right]

theorem slopes : (707:ℝ)/1000 ≤ 1/Real.sqrt 2 ∧ 1/Real.sqrt 2 ≤ (708:ℝ)/1000 ∧ (577:ℝ)/1000 ≤ 1/Real.sqrt 3 ∧ 1/Real.sqrt 3 ≤ (578:ℝ)/1000 := by
  have hi2 : Real.sqrt 2 ≤ (1000:ℝ)/707 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have lo2 : (1000:ℝ)/708 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hi3 : Real.sqrt 3 ≤ (1000:ℝ)/577 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have lo3 : (1000:ℝ)/578 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have p2 := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have p3 := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
  rw [le_div_iff₀ p2, div_le_iff₀ p2, le_div_iff₀ p3, div_le_iff₀ p3]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith


theorem mass_1 (a b : ℝ) :
    ((1 + (-1:ℝ)*a))*((-1 + (2:ℝ)*b)) +
    ((-2 + (3:ℝ)*a))*((-1 + (2:ℝ)*b)) = 1 + (-2)*a + (-2)*b + (4)*a*b := by ring

theorem mass_2 (a b : ℝ) :
    ((3 + (-4:ℝ)*a))*((2 + (-3:ℝ)*b)) +
    ((3 + (-4:ℝ)*a))*((-1 + (2:ℝ)*b)) +
    ((-2 + (3:ℝ)*a))*((2 + (-3:ℝ)*b)) +
    ((-2 + (3:ℝ)*a))*((-1 + (2:ℝ)*b)) +
    ((-2 + (3:ℝ)*a))*((2 + (-3:ℝ)*b)) +
    ((-2 + (3:ℝ)*a))*((-1 + (2:ℝ)*b)) = -1 + (2)*a + (1)*b + (-2)*a*b := by ring

theorem mass_3 (a b : ℝ) :
    ((3 + (-4:ℝ)*a))*((-1 + (2:ℝ)*b)) +
    ((-2 + (3:ℝ)*a))*((-1 + (2:ℝ)*b)) +
    ((1 + (-1:ℝ)*a))*((-1 + (2:ℝ)*b)) = -2 + (2)*a + (4)*b + (-4)*a*b := by ring

theorem mass_4 (a b : ℝ) :
    ((1 + (-1:ℝ)*a))*((2 + (-3:ℝ)*b)) = 2 + (-2)*a + (-3)*b + (3)*a*b := by ring

end BeattyGapLaw
