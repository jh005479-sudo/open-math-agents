import Mathlib

namespace HardSquareContour

/-- Branched walks with an endpoint indicator. Repeated destinations count twice. -/
def walkMass {S : Type*} (straight turn : S → S) (terminal : S → ℝ) :
    ℕ → S → ℝ
  | 0 => terminal
  | n + 1 => fun s => walkMass straight turn terminal n (straight s) +
      walkMass straight turn terminal n (turn s)

/-- A row-by-row bound on a nonnegative transfer operator bounds every walk count. -/
theorem walkMass_le {S : Type*} (straight turn : S → S) (terminal weight : S → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hzero : ∀ s, terminal s ≤ weight s)
    (hrow : ∀ s, weight (straight s) + weight (turn s) ≤ r * weight s) :
    ∀ n s, walkMass straight turn terminal n s ≤ r ^ n * weight s := by
  intro n
  induction n with
  | zero => intro s; simpa [walkMass] using hzero s
  | succ n ih =>
    intro s
    calc
      walkMass straight turn terminal (n + 1) s
        ≤ r ^ n * weight (straight s) + r ^ n * weight (turn s) :=
          add_le_add (ih (straight s)) (ih (turn s))
      _ = r ^ n * (weight (straight s) + weight (turn s)) := (mul_add ..).symm
      _ ≤ r ^ n * (r * weight s) :=
          mul_le_mul_of_nonneg_left (hrow s) (pow_nonneg hr n)
      _ = r ^ (n + 1) * weight s := by rw [pow_succ, mul_assoc]

theorem peierls_ratio {r activity : ℝ} (hr : 0 ≤ r) (h : r ^ 4 - 1 < activity) :
    0 ≤ r ^ 4 / (1 + activity) ∧ r ^ 4 / (1 + activity) < 1 := by
  have hpow : 0 ≤ r ^ 4 := pow_nonneg hr _
  have hden : 0 < 1 + activity := by linarith
  exact ⟨div_nonneg hpow hden.le, (div_lt_one hden).2 (by linarith)⟩

end HardSquareContour
