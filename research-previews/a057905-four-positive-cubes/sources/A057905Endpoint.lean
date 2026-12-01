import A057905Ternary
namespace A057905Ternary

def endpoint : ℕ := 7373170279850

private theorem residues (a : ℕ) : (a^3 % 9 = 8 ∧ a%3=2) ∨ a^3%9≤1 := by
  have h := Nat.mod_lt a (by decide : 0<9)
  have hg := Nat.mod_mod_of_dvd a (by decide : 3 ∣ 9)
  have finite : ∀ i : Fin 9, (i.val^3 % 9 = 8 ∧ i.val%3=2) ∨ i.val^3%9≤1 := by decide +kernel
  rw [Nat.pow_mod a 3 9,←hg]
  exact finite ⟨a%9,h⟩

theorem roots_mod_three {a b c d : ℕ} (eqn : a^3+b^3+c^3+d^3=endpoint) :
    a%3=2 ∧ b%3=2 ∧ c%3=2 ∧ d%3=2 := by
  have total := congrArg (fun t : ℕ => t%9) eqn
  have eqmod : ((a^3%9)+(b^3%9)+(c^3%9)+(d^3%9))%9=5 := by
    simpa [endpoint,Nat.add_mod] using total
  rcases residues a with ⟨_,_⟩|ha <;> rcases residues b with ⟨_,_⟩|hb <;>
    rcases residues c with ⟨_,_⟩|hc <;> rcases residues d with ⟨_,_⟩|hd <;> omega

theorem root_bound {a : ℕ} (h : a^3 ≤ endpoint) : a < 19464 := by
  by_contra! g
  have v := Nat.pow_le_pow_left g 3
  norm_num [endpoint] at h v
  omega

/-- In the one admissible residue class a root index lies in [0,6488).
The largest possible index is fixed by the cube bound alone. -/
theorem root_index {a : ℕ} (h : a^3 ≤ endpoint) (hmod : a%3=2) :
    ∃ x : Fin 6488, a = 3*x.val+2 := by
  have := root_bound h
  refine ⟨⟨a/3,by omega⟩,?_⟩
  change a = 3*(a/3)+2
  omega

theorem four_terms {w x y z : ℤ} :
    (3*w+2)^3+(3*x+2)^3+(3*y+2)^3+(3*z+2)^3=(endpoint : ℤ) ↔
    F w+F x+F y+F z=819241142202 := by
  rw [cube,cube,cube,cube]
  norm_num [endpoint]
  omega
end A057905Ternary
