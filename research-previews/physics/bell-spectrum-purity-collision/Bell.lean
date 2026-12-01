import Mathlib

namespace BellSpectrum

/-- Four probabilities with given total weight and a cap above half the total. -/
theorem four_probability_cap (a b c d m : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hba : b ≤ a) (hca : c ≤ a) (hda : d ≤ a) (ham : a ≤ m)
    (hcap : a + b + c + d ≤ 2 * m) :
    a^2 + b^2 + c^2 + d^2 ≤ m^2 + (a+b+c+d-m)^2 := by
  by_cases h : b+c+d ≤ a
  · have hm : 0 ≤ m-(b+c+d) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ham) hm, mul_nonneg hb hc,
      mul_nonneg hb hd, mul_nonneg hc hd]
  · have htotal : 0 ≤ a+b+c+d := by positivity
    have hrest : 0 ≤ b+c+d-a := by linarith
    nlinarith [mul_nonneg htotal hrest, sq_nonneg (2*m-(a+b+c+d)),
      mul_nonneg (sub_nonneg.mpr hba) hb, mul_nonneg (sub_nonneg.mpr hca) hc,
      mul_nonneg (sub_nonneg.mpr hda) hd]

/-- Two nonzero Bell probabilities on a diagonal two-mode coefficient matrix. -/
theorem paired_collision (u v : ℝ) :
    ((u+v)^2/2)^2+((u-v)^2/2)^2 = (u^4+v^4)/2+3*u^2*v^2 := by ring

/-- The finite loss in the Bell-overlap estimate absorbs all positive corrections. -/
theorem overlap_absorption (s : ℝ) (hs : 0 ≤ s) (hm : s ≤ 1/256) :
    -(7/2:ℝ) + 672*s + 950*s^2 + 2048*s^3 < 0 := by
  calc
    _ ≤ -(7/2:ℝ)+672*(1/256)+950*(1/256)^2+2048*(1/256)^3 := by gcongr
    _ < 0 := by norm_num

/-- Uniform divided-difference margin used for the closest-fidelity curve. -/
theorem phase_margin (r y : ℝ) (hr : r ∈ Set.Icc (17/100:ℝ) (27/100))
    (hy : y ∈ Set.Icc (17/100:ℝ) (27/100)) :
    66/625 ≤ (83/2)*y+14*r-30*r*y-8*r^2-8*y^2-8 := by
  obtain ⟨hrl, hru⟩ := hr
  obtain ⟨hyl, hyu⟩ := hy
  have A : 0 ≤ 83/2-30*r-8*(y+17/100) := by linarith
  have B : 0 ≤ 14-30*(17/100:ℝ)-8*(r+17/100) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hyl) A, mul_nonneg (sub_nonneg.mpr hrl) B]

#print axioms four_probability_cap
#print axioms paired_collision
#print axioms overlap_absorption
#print axioms phase_margin

end BellSpectrum
