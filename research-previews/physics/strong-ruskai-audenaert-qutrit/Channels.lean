import Mathlib

namespace QutritChannels

abbrev Q := Fin 3
abbrev Small := Matrix Q Q ℂ
abbrev Choi := Matrix (Q × Q) (Q × Q) ℂ

/-- The two Weyl coordinates on the nine input-output basis vectors. -/
def coordinates (x : Q × Q) : Q × Q := (x.1 + x.2, x.2 - x.1)

theorem coordinates_bijective : Function.Bijective coordinates := by
  constructor
  · decide
  · decide

/-- Three copies of a single covariance block, in the input-output basis. -/
def liftBlock (b : Small) : Choi := fun x y =>
  if (coordinates x).1 = (coordinates y).1 then b (coordinates x).2 (coordinates y).2 else 0

def traceOutput (j : Choi) : Small := fun a c => ∑ d : Q, j (a,d) (c,d)

/-- Normalization of the multiplicity matrix fixes the entire input marginal. -/
theorem partialTrace_liftBlock (b : Small) : traceOutput (liftBlock b) = b.trace • 1 := by
  have hn1 : -(1:Q) = 2 := by decide
  have hn2 : -(2:Q) = 1 := by decide
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [traceOutput, liftBlock, coordinates, Matrix.trace, Fin.sum_univ_succ, hn1, hn2] <;> abel

/-- Extract an exactly prescribed weight on a continuous path of low-rank channels. -/
theorem weight_on_path (w : ℝ → ℝ) (θ : ℝ)
    (hc : ContinuousOn w (Set.Icc 0 1)) (h0 : w 0 ≤ 1/9) (h1 : 1/3 ≤ w 1)
    (hθ0 : 1/9 ≤ θ) (hθ1 : θ ≤ 1/3) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, w t = θ :=
  intermediate_value_Icc (by norm_num) hc ⟨h0.trans hθ0, hθ1.trans h1⟩

/-- The one extracted channel plus four equal residual pieces have equal weights. -/
theorem five_from_four {E : Type*} [AddCommGroup E] [Module ℝ E]
    (j g a b c d r : E) (h : (5:ℝ) • j = g + (4:ℝ) • r)
    (hr : (4:ℝ) • r = a+b+c+d) : (5:ℝ) • j = g+a+b+c+d := by
  rw [h, hr]
  abel

end QutritChannels

#print axioms QutritChannels.coordinates_bijective
#print axioms QutritChannels.partialTrace_liftBlock
#print axioms QutritChannels.five_from_four

#print axioms QutritChannels.weight_on_path
