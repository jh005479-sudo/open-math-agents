import Mathlib

namespace StabilizerInertia

/-- The coefficients of t,t²,t³ in the product of (1 + a t). -/
def elementary : List ℝ → ℝ × ℝ × ℝ
  | [] => (0, 0, 0)
  | a :: l =>
    let (s, u, v) := elementary l
    (s + a, u + a*s, v + a*u)

/-- The list argument includes repeated and zero eigenvalues. -/
theorem list_coefficients (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a) :
    let (s, u, v) := elementary l
    0 ≤ s ∧ 0 ≤ u ∧ 0 ≤ v ∧ u ≤ s^2 ∧ v ≤ s*u ∧ s*v ≤ u^2 := by
  induction l with
  | nil => norm_num [elementary]
  | cons a l ih =>
    obtain ⟨s,u,v,he⟩ := (show ∃ s u v, elementary l = (s,u,v) from
      ⟨(elementary l).1,(elementary l).2.1,(elementary l).2.2,rfl⟩)
    have ha := hl a (by simp)
    have h := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
    rw [he] at h
    obtain ⟨hs,hu,hv,h2,h3,h4⟩ := h
    simp only [elementary, he]
    refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg ha hs, sq_nonneg a]
    · nlinarith [mul_nonneg ha (sq_nonneg s), mul_nonneg (sq_nonneg a) hs]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr h3),
        mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h2)]

/-- A sign estimate for the third elementary symmetric sum at q ≥ 2. -/
theorem cubic_inertia (s u v ν q : ℝ) (hu : 0 ≤ u)
    (h : s*v ≤ u^2) (trace : q = 1+2*s*ν-2*u) (hq : 2 ≤ q) :
    s*(v-ν*u) ≤ -u/2 := by
  have t : 0 ≤ s*ν-1/2-u := by linarith
  nlinarith [mul_nonneg hu t]

/-- The sharp ceiling and the vanishing pair sum at the boundary. -/
theorem sharp_boundary (d s u e q t : ℝ) (hd : 1 < d)
    (hs : 0 < s) (hu : 0 ≤ u) (hiq : 2 ≤ q)
    (weighted : d*(q-2) ≤ 2*t-2*q-1) (newton : 2*t = 3*q-1+6*e)
    (inertia : s*e ≤ -u/2) : q=2 ∧ u=0 := by
  have he : e ≤ 0 := by
    by_contra! h
    nlinarith [mul_pos hs h]
  have sum : (d-1)*(q-2) ≤ 6*e := by nlinarith
  have hq : q=2 := by
    by_contra h
    have hp := mul_pos (sub_pos.mpr hd) (sub_pos.mpr (lt_of_le_of_ne hiq (Ne.symm h)))
    linarith
  have heq : e=0 := by rw [hq] at sum; linarith
  rw [heq] at inertia
  exact ⟨hq, by linarith⟩

/-- Two saturated measurement outcomes force a scalar compression. -/
theorem two_determinants (c h x : ℝ)
    (plus : (1+c)^2-h^2 = (1+x)^2)
    (minus : (1-c)^2-h^2 = (1-x)^2) : c=x ∧ h=0 := by
  have hc : c=x := by nlinarith
  rw [hc] at plus
  exact ⟨hc, by nlinarith [sq_nonneg h]⟩

end StabilizerInertia

#print axioms StabilizerInertia.list_coefficients
#print axioms StabilizerInertia.cubic_inertia
#print axioms StabilizerInertia.sharp_boundary
#print axioms StabilizerInertia.two_determinants
