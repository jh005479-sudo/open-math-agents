import Mathlib

open Finset

namespace IsingScales

/-- An unbounded real sequence has record points above every cutoff. -/
theorem arbitrarily_large_records (f : ℕ → ℝ) (unbounded : ∀ c, ∃ n, c < f n)
    (N : ℕ) : ∃ n, N < n ∧ ∀ r ≤ n, f r ≤ f n := by
  classical
  obtain ⟨b, _, hb⟩ := exists_max_image (range (N+1)) f (by simp)
  obtain ⟨m, hm⟩ := unbounded (f b)
  obtain ⟨n, hn, hmax⟩ := exists_max_image (range (m+1)) f (by simp)
  refine ⟨n, ?_, ?_⟩
  · by_contra! h
    have hnb := hb n (mem_range.mpr (by omega))
    have hmn := hmax m (mem_range.mpr (by omega))
    linarith
  · intro r hr
    exact hmax r (mem_range.mpr (by have := mem_range.mp hn; omega))

/-- Bound the sum of min(1,A/k²) by splitting at a positive integer m.
    The proof applies to any sequence below the two envelopes. -/
theorem cutoff_sum (m n : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0 ≤ A)
    (w : ℕ → ℝ) (hone : ∀ i, w (i+1) ≤ 1)
    (hsq : ∀ i, w (i+1) ≤ A / ((i:ℝ)+1)^2) :
    ∑ i ∈ range (m+n), w (i+1) ≤ (m:ℝ) + A/m := by
  have htail : ∀ j : ℕ, ∑ i ∈ range j, w (m+i+1)
      ≤ A/(m:ℝ)-A/((m:ℝ)+j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      let t : ℝ := (m:ℝ)+j
      have ht : 0 < t := by dsimp [t]; positivity
      have htp : 0 < t+1 := by linarith
      have hs : w (m+j+1) ≤ A/(t+1)^2 := by
        simpa [t, Nat.cast_add] using hsq (m+j)
      have hden : t*(t+1) ≤ (t+1)^2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_left hA (mul_pos ht htp) hden
      have heq : A/(t*(t+1)) = A/t-A/(t+1) := by
        field_simp
        ring
      have hterm := hs.trans (hdiv.trans_eq heq)
      change (∑ i ∈ range j, w (m+i+1)) + w (m+j+1)
        ≤ A/(m:ℝ) - A/((m:ℝ)+(j+1:ℕ))
      push_cast
      rw [← add_assoc]
      change (∑ i ∈ range j, w (m+i+1)) + w (m+j+1) ≤ A/(m:ℝ)-A/(t+1)
      change (∑ i ∈ range j, w (m+i+1)) ≤ A/(m:ℝ)-A/t at ih
      linarith
  have hhead : ∑ i ∈ range m, w (i+1) ≤ (m:ℝ) := by
    simpa using sum_le_sum (s := range m) (fun i _ => hone i)
  rw [sum_range_add]
  have hrem : 0 ≤ A/((m:ℝ)+n) := by positivity
  linarith [htail n]

/-- The final power bound once the axial and layer-sum inequalities are combined. -/
theorem susceptibility_power {r x b c : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hc : 0 ≤ c) (h : c*r^3 ≤ b*x*r*Real.sqrt x) :
    c^2*r^4 ≤ b^2*x^3 := by
  have h2 : c*r^2 ≤ b*x*Real.sqrt x := by
    apply (mul_le_mul_iff_left₀ hr).mp
    nlinarith
  have hsq := pow_le_pow_left₀ (mul_nonneg hc (sq_nonneg r)) h2 2
  calc
    c^2*r^4 = (c*r^2)^2 := by ring
    _ ≤ (b*x*Real.sqrt x)^2 := hsq
    _ = b^2*x^3 := by rw [mul_pow, Real.sq_sqrt hx]; ring

end IsingScales

#print axioms IsingScales.arbitrarily_large_records
#print axioms IsingScales.cutoff_sum
#print axioms IsingScales.susceptibility_power
