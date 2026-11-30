import Mathlib

namespace SaariDisphenoid

/-- Off-diagonal modal velocities vanish when two restoring coefficients differ. -/
theorem modal_mixing {a b c d : ℝ} (orth : a + b = 0)
    (dorth : c * a + d * b = 0) (hne : c ≠ d) : a = 0 ∧ b = 0 := by
  have eq : (c - d) * a = 0 := by linear_combination dorth - d * orth
  have ha := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨ha, by linarith⟩

/-- Fourth Taylor coefficient of the satellite potential at the square;
    a=u² and b=v² are squared velocity components and l is the central restoring term. -/
noncomputable def fourth (s l a b : ℝ) : ℝ :=
  11/12 + 25*s/48 + (39/32+13*s/24)*l + (5/12+5*s/48)*l^2
  + (-13/12-7*s/16-7*l/6)*a
  + (149/32+5*s/48+(7/3-7*s/24)*l)*b
  + 3*a^2/4 - 6*a*b + (2+3*s/16)*b^2

theorem square_obstruction {s l a b : ℝ} (hs : s^2=2) (hs0 : 0 ≤ s) (hl : 0 ≤ l)
    (hvir : a + 2*b = 2+s/2+2*l)
    (hsecond : 9/8 + s/2 + (1+s/4)*l - a + (2-s/4)*b = 0) :
    fourth s l a b < 0 := by
  have hslt : s < 2 := by nlinarith
  have hs3 : s^3 = 2*s := by rw [pow_succ, hs]
  have hsum : (4-s/4)*b = 7/8 + (1-s/4)*l := by linarith
  have hinv : (2*(16+s)/127) * (4-s/4) = 1 := by nlinarith
  have hb : b = (112+7*s)/508+(31-6*s)*l/127 := by
    calc
      b = (2*(16+s)/127) * ((4-s/4)*b) := by rw [← mul_assoc, hinv, one_mul]
      _ = _ := by rw [hsum]; ring_nf; rw [hs]; ring
  have ha : a = (198+60*s+(192+12*s)*l)/127 := by linarith
  have eval : fourth s l a b =
      (-19973-110254*s)/516128 + (-108944-27891*s)*l/129032
        + (-68617+18246*s)*l^2/64516 := by
    rw [ha, hb]
    unfold fourth
    ring_nf
    simp only [hs, hs3]
    ring
  rw [eval]
  have hfirst : (-19973-110254*s)/516128 < 0 := by linarith
  have hmiddle : (-108944-27891*s)*l/129032 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hl
  have hfinal : (-68617+18246*s)*l^2/64516 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Two equal-length orthogonal circular modes with equal frequencies
    cannot have any velocity normal to their common plane. -/
theorem planar_velocities {a b c : ℝ} (h1 : a^2+b^2=a^2+c^2) (h2 : b*c=0) :
    b=0 ∧ c=0 := by
  rcases mul_eq_zero.mp h2 with h | h
  · exact ⟨h, by nlinarith [sq_nonneg c]⟩
  · exact ⟨by nlinarith [sq_nonneg b], h⟩

end SaariDisphenoid

#print axioms SaariDisphenoid.modal_mixing
#print axioms SaariDisphenoid.square_obstruction
#print axioms SaariDisphenoid.planar_velocities
