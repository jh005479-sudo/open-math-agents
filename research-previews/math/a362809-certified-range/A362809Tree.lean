import A362809Candidate

namespace A362809FactorSearch
open ArithmeticFunction

/-- Scan exponents from i upward. A depleted work limit always leaves the branch open. -/
def powers (room p : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1,i => if room < p^i then false else f i || powers room p f k (i+1)

theorem powers_sound (room p e i k : ℕ) (f : ℕ → Bool) (hp : 0 < p)
    (hi : i ≤ e) (bound : p^e ≤ room) (accept : f e=true) :
    powers room p f k i=true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have le := (Nat.pow_le_pow_right hp hi).trans bound
    simp only [powers,if_neg (by omega : ¬room < p^i),Bool.or_eq_true]
    by_cases h : i=e
    · exact Or.inl (h ▸ accept)
    · exact Or.inr (ih _ (by omega))

/-- A bounded worklist for ordered prime powers. True means a solution or
an unexamined branch; false certifies exclusion. B is inclusive. -/
def cutVisit (ban : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k+1,B,u,s,l =>
    if ban u s l then false else if 2*s=3*(u+1) then true
    else if 3*u ≤ 2*s ∨ u.gcd s≠1 then false
    else if !enough 24 l (B/u) (2*s) (3*u) then false
    else if B/u < l*l then terminal B u s l
    else
      let next := wheel 14 (l+1)
      (decide l.Prime && powers (B/u) l (fun e =>
        cutVisit ban k B (u*l^e) (s*sigmaPower l e) next) 32 1) ||
      cutVisit ban k B u s next

abbrev visit := cutVisit (fun _ _ _ => false)

theorem cut_sound (ban : ℕ → ℕ → ℕ → Bool) (k B u s l m : ℕ)
    (sealed : ∀ x y z t, Candidate B x y z t → ban x y z = false) (hl : 2 ≤ l) (h : Candidate B u s l m) :
    cutVisit ban k B u s l=true := by
  induction k generalizing u s l m with
  | zero => rfl
  | succ k ih =>
    simp only [cutVisit,sealed u s l m h,Bool.false_eq_true,if_false]
    split
    · rfl
    · rename_i neq
      have nonempty : 1 < m := by
        by_contra! t
        have one : m=1 := by have := h.mpos; omega
        have eqn := h.equation
        simp [one,←h.sigma_eq] at eqn
        exact neq eqn
      have deficit := A362809SearchBounds.deficient_prefix u m h.upos nonempty h.cop h.equation
      rw [←h.sigma_eq] at deficit
      rw [if_neg (show ¬(3*u ≤ 2*s ∨ u.gcd s≠1) by simp [Nat.not_le.mpr deficit,h.coprime_prefix])]
      have possible := enough_sound 24 l (B/u) (2*s) (3*u) m hl h.mpos h.room h.min_rough h.starts h.ratio
      simp only [possible,Bool.not_true,Bool.false_eq_true,if_false]
      split
      · rename_i small
        apply h.terminal
        by_contra hp
        have sq := Nat.minFac_sq_le_self h.mpos hp
        have lm := h.starts m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
        have n := Nat.mul_le_mul lm lm
        rw [pow_two] at sq
        have := h.room
        omega
      · have hnext : 2 ≤ wheel 14 (l+1) := (show 2 ≤ l+1 by omega).trans (wheel_ge _ _)
        simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
        obtain ⟨p,j,r,hp,le,hmin,rpos,cp,eqn,tail⟩ := prime_step nonempty h.starts
        by_cases he : l=p
        · clear hmin
          subst p
          left
          refine ⟨hp,?_⟩
          have bound := h.room
          have lpow : l^(j+1) ≤ m := Nat.le_of_dvd h.mpos (eqn ▸ dvd_mul_right _ _)
          apply powers_sound (B/u) l (j+1) 1 32 _ hp.pos (by omega) (lpow.trans bound)
          apply ih _ _ _ r hnext
          exact h.descend hp rpos cp eqn tail
        · right
          apply ih _ _ _ m hnext
          exact h.skip (by omega)

theorem visit_sound (k B u s l m : ℕ) (hl : 2 ≤ l) (h : Candidate B u s l m) :
    visit k B u s l = true :=
  cut_sound _ k B u s l m (fun _ _ _ _ _ => rfl) hl h

theorem exclude (B fuel : ℕ) (checked : visit fuel B 1 1 13 = false) (m : ℕ)
    (hm : 0 < m) (hr : m ≤ B) (rough : m.Coprime 2310) : 2*sigma 1 m ≠ 3*(m+1) := by
  intro eqn
  have starts : Starts 13 m := by
    intro p hp hd
    by_contra! small
    have hc := rough.coprime_dvd_left hd
    have c : ∀ i : Fin 13, i.val.Prime → ¬ i.val.Coprime 2310 := by decide +kernel
    exact c ⟨p,small⟩ hp hc
  have root : Candidate B 1 1 13 m := by
    refine ⟨by decide,hm,by simp,by simp,by simpa using rough,by simpa using hr,starts,by simpa using eqn⟩
  have ok := visit_sound fuel B 1 1 13 m (by decide) root
  rw [checked] at ok
  contradiction

end A362809FactorSearch
