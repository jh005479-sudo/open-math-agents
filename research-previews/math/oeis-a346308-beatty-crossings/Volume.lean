import Mathlib

namespace BeattyBands

private theorem sqrt_nat_irrat (n : ℕ) (h : ¬ IsSquare n) : Irrational (Real.sqrt n) :=
  irrational_sqrt_natCast_iff.mpr h

private theorem sqrt_three_outside (r s : ℚ) :
    Real.sqrt 3 ≠ (r:ℝ) + s*Real.sqrt 2 := by
  intro h
  have x := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  have y := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  have xy : Real.sqrt 6 = Real.sqrt 2*Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by positivity)]
    norm_num
  have ir3 : Irrational (Real.sqrt 3) := sqrt_nat_irrat 3 (by decide +kernel)
  have ir6 : Irrational (Real.sqrt 6) := sqrt_nat_irrat 6 (by decide +kernel)
  by_cases sr : s=0
  · subst s
    exact ir3.ne_rat _ (by simpa using h)
  by_cases rr : r=0
  · subst r
    apply ir6.ne_rat (2*s)
    push_cast
    rw [xy,h]
    push_cast
    linear_combination (s:ℝ)*x
  have ns : (s:ℝ) ≠ 0 := by exact_mod_cast sr
  have nr : (r:ℝ) ≠ 0 := by exact_mod_cast rr
  apply irrational_sqrt_two.ne_rat ((3-r^2-2*s^2)/(2*r*s))
  push_cast
  apply (eq_div_iff (by positivity : (2:ℝ)*r*s ≠ 0)).mpr
  rw [h] at y
  linear_combination y - (s:ℝ)^2*x

theorem volume_obstruction (a b c : ℚ) :
    1/Real.sqrt 6 ≠ (a:ℝ) + b / Real.sqrt 2 + c / Real.sqrt 3 := by
  intro h
  have x := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  have y := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  have xy : Real.sqrt 6 = Real.sqrt 2*Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by positivity)]
    norm_num
  rw [xy] at h
  field_simp at h
  by_cases az : a=0
  · subst a
    norm_num at h
    by_cases bz : b=0
    · subst b
      norm_num at h
      by_cases cz : c=0
      · subst c
        norm_num at h
      have cn : (c:ℝ) ≠ 0 := by exact_mod_cast cz
      apply irrational_sqrt_two.ne_rat (1/c)
      push_cast
      apply (eq_div_iff cn).mpr
      nlinarith [h]
    have bn : (b:ℝ) ≠ 0 := by exact_mod_cast bz
    apply sqrt_three_outside (1/b) (-c/b)
    push_cast
    field_simp
    nlinarith [h]
  have an : (a:ℝ) ≠ 0 := by exact_mod_cast az
  have nn : (b:ℝ)^2-2*(a:ℝ)^2 ≠ 0 := by
    intro hn
    have prod : ((b:ℝ)-(a:ℝ)*Real.sqrt 2)*((b:ℝ)+(a:ℝ)*Real.sqrt 2)=0 := by
      linear_combination hn-(a:ℝ)^2*x
    rcases mul_eq_zero.mp prod with e|e
    · apply irrational_sqrt_two.ne_rat (b/a)
      push_cast
      apply (eq_div_iff an).mpr
      linarith
    · apply irrational_sqrt_two.ne_rat (-b/a)
      push_cast
      apply (eq_div_iff an).mpr
      linarith
  apply sqrt_three_outside ((b+2*a*c)/(b^2-2*a^2)) (-(a+b*c)/(b^2-2*a^2))
  push_cast
  field_simp [nn]
  linear_combination ((a:ℝ)*Real.sqrt 2-b)*h + ((a:ℝ)^2*Real.sqrt 3+(a:ℝ)*c)*x

end BeattyBands
