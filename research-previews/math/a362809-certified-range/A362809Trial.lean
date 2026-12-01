import A362809Candidate
namespace A362809FactorSearch

/-- Bounded trial division. A false result exhibits a proper factor. True can
also occur for a composite with no tested factor, which keeps that branch open. -/
def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, d => if p < d*d then true else if p%d=0 then false else trial p k (d+1)

theorem trial_prime {p : ℕ} (hp : p.Prime) (k d : ℕ) (hd : 2 ≤ d) : trial p k d=true := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    simp only [trial]
    split
    · rfl
    · rename_i bound
      have hlt : d < p := by nlinarith
      have hn : p%d ≠ 0 := by
        intro hz
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with one|eq
        · omega
        · omega
      rw [if_neg hn]
      exact ih _ (by omega)

def terminalQuick (B u s l : ℕ) : Bool :=
  let p := 3*(u-1)/(3*u-2*s)-1
  decide (l ≤ p ∧ u*p ≤ B ∧ 2*s*(p+1)=3*(u*p+1) ∧ p.Coprime 2310) && trial p 128 2

theorem quick_terminal_sound {B u s l m : ℕ} (h : Candidate B u s l m) (hp : m.Prime) :
    terminalQuick B u s l = true := by
  have certified := h.terminal hp
  simp only [terminal,decide_eq_true_eq] at certified
  obtain ⟨low,bound,eqn,rough,prime⟩ := certified
  simp only [terminalQuick,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨low,bound,eqn,rough⟩,trial_prime prime _ _ (by decide)⟩

end A362809FactorSearch
