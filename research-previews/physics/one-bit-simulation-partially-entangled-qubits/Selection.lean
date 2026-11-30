import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace TwoCandidates

/-- Passing from the split-set integral margin to the probability that
at least one of the independent candidates lies in the target set. -/
theorem selection_bound (w m f d c L : ℝ) (hw : 0 < w) (h1 : w < 1)
    (htrim : d ≤ L*w)
    (hmargin : L ≤ (m-f)/w + (1-c-f)/(1-w)) :
    f+c*w ≤ (m-d)+w-(m-d)*w := by
  have hu : 0 < 1-w := by linarith
  have hn := mul_le_mul_of_nonneg_right hmargin (mul_nonneg hw.le hu.le)
  have he : ((m-f)/w+(1-c-f)/(1-w))*(w*(1-w)) =
      (m-f)*(1-w)+(1-c-f)*w := by
    field_simp
  rw [he] at hn
  have hd := mul_le_mul_of_nonneg_right htrim hu.le
  have hcombined : d*(1-w) ≤ (m-f)*(1-w)+(1-c-f)*w := by
    exact hd.trans (by convert hn using 1
                       ring)
  nlinarith only [hcombined]

/-- A pointwise minimum can be integrated on both sides of a measurable
partition by choosing its first or its second argument there. -/
theorem min_split (s : Bool) (a b : ℝ) : min a b ≤ if s then a else b := by
  cases s <;> simp

/-- The two one-dimensional proposal bounds imply the dominated subdensity
obtained by scaling their minimum down to the surplus mass. -/
theorem scaled_trim (u v delta mass : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : 0 ≤ delta) (hm : 0 < mass) (hcap : delta ≤ mass) :
    0 ≤ (delta/mass)*min u v ∧ (delta/mass)*min u v ≤ u ∧
    (delta/mass)*min u v ≤ v := by
  have hmin := le_min hu hv
  have hs : delta/mass ≤ 1 := (div_le_one hm).mpr hcap
  have hb := mul_le_mul_of_nonneg_right hs hmin
  rw [one_mul] at hb
  exact ⟨mul_nonneg (div_nonneg hd hm.le) hmin, hb.trans (min_le_left ..),
    hb.trans (min_le_right ..)⟩

end TwoCandidates

#print axioms TwoCandidates.selection_bound
#print axioms TwoCandidates.min_split
#print axioms TwoCandidates.scaled_trim
