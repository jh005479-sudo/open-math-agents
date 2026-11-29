import research.A214791RepeatedFactors

/-!
# Cube obstructions for the odd Fibonacci first-hit problems

The local Fibonacci cycles modulo 27 and 2197 give a short test at the
two primes which could still repeat in the plus branch.
-/
namespace A214791TwicePrime
open A214791PrimePowers (state state_spec pair)
private theorem pair_ident (t : Nat) : pair t=((power t).2,(power t).1+(power t).2) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [pair,power,ih]

theorem terminal_residue {n m P t : Nat} (div : m∣n) (hit : n∣fib t+8)
    (pos : 0<P) (r : state m P=state m 0) : ((state m (t%P)).1+8)%m=0 := by
  rw [←A214791PrimePowers.index_mod m P pos r t,state_spec,pair_ident,fib_power]
  simpa only [Nat.mod_add_mod] using Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div hit)

set_option maxRecDepth 12000 in
private theorem cycle13 : state 2197 4732=state 2197 0 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem checks13 : ∀ i : Fin 28,
    ((state 2197 (169*i.val+7)).1+8)%2197≠0 ∧
    ((state 2197 (169*i.val+162)).1+8)%2197≠0 := by decide +kernel

/-- Neither terminal congruence is possible for odd multiples of 27 or 2197. -/
theorem cubic_obstruction {n t : Nat} (odd : n%2=1) (side : t=n+7 ∨ (7≤n ∧ t=n-7))
    (hit : n∣fib t+8) : ¬27∣n ∧ ¬2197∣n := by
  constructor
  · intro d
    have h:=terminal_residue d hit (by decide : 0<72) (by decide +kernel)
    have tab : ∀ i : Fin 72, i.val%2=0 → (i.val%9=7 ∨ i.val%9=2) →
        ((state 27 i.val).1+8)%27≠0 := by decide +kernel
    apply tab ⟨t%72,Nat.mod_lt _ (by decide)⟩ _ _ h
    · change t%72%2=0;rcases side with e|⟨big,e⟩ <;> omega
    · change t%72%9=7 ∨ t%72%9=2;rcases side with e|⟨big,e⟩ <;> omega
  · intro d
    have h:=terminal_residue d hit (by decide : 0<4732) cycle13
    let k:=(t%4732)/169
    have small : k<28 := by dsimp only [k];omega
    have tab:=checks13 ⟨k,small⟩
    rcases side with e|⟨big,e⟩
    · have red : t%4732=169*k+7 := by dsimp only [k];omega
      rw [red] at h;exact tab.1 h
    · have red : t%4732=169*k+162 := by dsimp only [k];omega
      rw [red] at h;exact tab.2 h

/-- Every odd term of A214791 is cube-free, even at 3 and 13. -/
theorem odd_first_hit_cube_free (n : Nat) (odd : n%2=1) (first : firstHit n (n+7)) :
    ∀ p,IsPrimeN p → ¬p^3∣n := by
  intro p pr d
  have obs:=cubic_obstruction odd (Or.inl rfl) first.2.1
  by_cases three:p=3
  · subst p;exact obs.1 d
  by_cases thirteen:p=13
  · subst p;exact obs.2 d
  have sq : p^2∣n := Nat.dvd_trans (show p^2∣p^3 from ⟨p,by rw [Nat.pow_succ]⟩) d
  obtain ⟨i,pos,lt,hit⟩:=odd_square_divisor_earlier pr ⟨three,thirteen⟩ odd sq first.2.1
  exact first.2.2 i pos lt hit

end A214791TwicePrime
#print axioms A214791TwicePrime.odd_first_hit_cube_free
