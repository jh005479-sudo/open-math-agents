import Mathlib
namespace A057905Ternary

/-- Cubes of the only possible roots reduce to this polynomial after removing 8 and dividing by 9. -/
def F (x : ℤ) : ℤ := 3*x^3 + 6*x^2 + 4*x

theorem cube (x : ℤ) : (3*x+2)^3 = 9*F x + 8 := by unfold F; ring

theorem kernel_factor (x y : ℤ) :
    F y-F x = (y-x)*(3*(y^2+x*y+x^2+2*y+2*x+1)+1) := by unfold F; ring

/-- Maps roots bijectively on their residue classes at each ternary precision. -/
theorem reflect (k : ℕ) (x y : ℤ) :
    F x ≡ F y [ZMOD (3:ℤ)^k] ↔ x ≡ y [ZMOD (3:ℤ)^k] := by
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,kernel_factor]
  let q := y^2+x*y+x^2+2*y+2*x+1
  have cop : IsCoprime (3:ℤ) (3*q+1) := ⟨-q,1,by ring⟩
  change (3:ℤ)^k ∣ (y-x)*(3*q+1) ↔ (3:ℤ)^k ∣ y-x
  exact ⟨fun h => cop.pow_left.dvd_of_dvd_mul_right h,fun h => dvd_mul_of_dvd_left h _⟩

/-- Lift the inverse by one ternary digit; every result is a canonical representative. -/
def inverse : ℕ → ℤ → ℤ
  | 0, _ => 0
  | k+1, b =>
    let a := inverse k b
    (a+b-F a) % (3:ℤ)^(k+1)

theorem inverse_correct (k : ℕ) (b : ℤ) : F (inverse k b) ≡ b [ZMOD (3:ℤ)^k] := by
  induction k with
  | zero => simp [inverse,Int.ModEq]
  | succ k ih =>
    let a := inverse k b
    obtain ⟨h,eqn⟩ := Int.modEq_iff_dvd.mp ih
    change b-F a=3^k*h at eqn
    have step : F (a+b-F a) ≡ b [ZMOD (3:ℤ)^(k+1)] := by
      rw [Int.modEq_iff_dvd]
      let y := a+b-F a
      let q := y^2+a*y+a^2+2*y+2*a+1
      have d : F y-F a=(y-a)*(3*q+1) := kernel_factor a y
      have delta : y-a=b-F a := by dsimp [y];ring
      rw [delta,eqn] at d
      refine ⟨-h*q,?_⟩
      rw [pow_succ]
      change b-F y = _
      nlinarith only [d,eqn]
    apply Int.ModEq.trans _ step
    apply (reflect (k+1) _ _).mpr
    simp [inverse,Int.ModEq,a]

theorem inverse_unique (k : ℕ) (x b : ℤ) (hx : F x ≡ b [ZMOD (3:ℤ)^k]) :
    x ≡ inverse k b [ZMOD (3:ℤ)^k] :=
  (reflect k _ _).mp (hx.trans (inverse_correct k b).symm)

theorem decode_second (k : ℕ) (x y s : ℤ)
    (h : F x + F y ≡ s [ZMOD (3:ℤ)^k]) :
    y ≡ inverse k (s-F x) [ZMOD (3:ℤ)^k] := by
  apply inverse_unique
  simpa using h.sub_right (F x)

theorem inverse_bounds (k : ℕ) (b : ℤ) : 0 ≤ inverse k b ∧ inverse k b < (3:ℤ)^k := by
  cases k with
  | zero => simp [inverse]
  | succ k =>
    have p : 0 < (3:ℤ)^(k+1) := by positivity
    exact ⟨Int.emod_nonneg _ p.ne', Int.emod_lt_of_pos _ p⟩

/-- Once the modulus exceeds the permitted index range, the second index
in a pair of prescribed sum residue is determined as an integer, with no search. -/
theorem decode_exact (k : ℕ) (x y s : ℤ) (hy : 0 ≤ y) (bound : y < (3:ℤ)^k)
    (h : F x+F y ≡ s [ZMOD (3:ℤ)^k]) : y = inverse k (s-F x) := by
  have eq := decode_second k x y s h
  have range := inverse_bounds k (s-F x)
  change y % (3:ℤ)^k = inverse k (s-F x) % (3:ℤ)^k at eq
  simpa [Int.emod_eq_of_lt hy bound,Int.emod_eq_of_lt range.1 range.2] using eq

end A057905Ternary
