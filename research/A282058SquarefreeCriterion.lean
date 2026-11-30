import OMAReductions.R_oeis_a282058_R2
import research.A282058OddLifts

/-!
The catalog statement is equivalent to its squarefree case. The final theorem
also relates the two-odd-square problem to Ben Kane's published Theorem 1.5(3)
with m=n=3 (https://hkumath.hku.hk/~bkane/papers/mixed/mixed.pdf).
The analytic theorem is an explicit hypothesis in that Lean implication.
-/
namespace A282058Lifts

open OMA.S_oeis_a282058 OMA.R_oeis_a282058_R2

theorem prime_step : H2 := by
  intro m hm p hp gt
  apply all_odd_lifts m hm p (by omega)
  exact Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))

theorem triangular_iff_square (n : ℕ) : IsTri n ↔ IsSquare (8*n+1) := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨2*k+1,by simpa only [sq] using eight_tri k⟩
  · rintro ⟨w,e⟩
    have odd : Odd (w*w) := ⟨4*n,by omega⟩
    obtain ⟨k,h⟩ := (Nat.odd_mul.mp odd).1
    refine ⟨k,?_⟩
    have E := eight_tri k
    rw [h,← sq] at e
    omega

/-- Eliminating the prime lifts makes the squarefree claim equivalent to the full conjecture. -/
theorem squarefree_iff : (type_of% @OMA.S_oeis_a282058.main) ↔ H1 := by
  constructor
  · intro full n large sf
    by_contra missed
    have nt : ¬IsTri n := by
      intro h
      obtain ⟨w,e⟩ := (triangular_iff_square n).mp h
      have one : w=1 := Nat.isUnit_iff.mp (sf w ⟨1,by simp [e]⟩)
      rw [one] at e; omega
    have known' := (full n (by omega)).mp ⟨nt,missed⟩
    have bound : ∀ t∈known, t≤1029 := by decide +kernel
    have := bound n known'; omega
  · intro h; exact OMA.R_oeis_a282058_R2.main h prime_step

/-- If the mixed triangular bound holds at B, no index beyond B+1 can be
exceptional. Kane's Theorem 1.5(3) supplies such a B mathematically. -/
theorem threshold_transfer (B : ℕ) (H : ∀ r : ℕ, B≤r → ¬IsSquare (8*r+17) →
    ∃ a b c : ℕ, r=8*(a*(a+1)/2)+8*(b*(b+1)/2)+c*(c+1)/2) :
    ∀ n : ℕ, B+2≤n → IsTri n ∨ IsTriPlusTwoOddSq n := by
  intro n lo
  by_cases t : IsTri n
  · exact .inl t
  have E : 8*(n-2)+17=8*n+1 := by omega
  obtain ⟨a,b,c,h⟩ := H (n-2) (by omega) (by rw [E]; exact fun sq => t ((triangular_iff_square n).mpr sq))
  right; exact ⟨c,a,b,by have A:=eight_tri a; have B':=eight_tri b; omega⟩

end A282058Lifts
