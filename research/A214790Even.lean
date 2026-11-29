import research.A214791EvenPeriods

/-!
# The complete even case of the sister Fibonacci conjecture A214790

Here the proposed first hit is n−7. The common-period bound used for A214791
gives a reflected earlier hit when n>343. The finite range and the remaining
prime-power shapes are handled using their exact Fibonacci residues.
-/
namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private theorem hit_mod {n m T t : Nat} [NeZero m] (d : m∣n) (ret : phase m T=(1,0))
    (hit : n∣fib t+8) : (phase m (t%T)).2+8=0 := by
  have z:=cast_zero (Nat.dvd_trans d hit)
  rw [natCast_add,← fib_power] at z
  change (phase m t).2+8=0 at z
  rwa [index_mod ret] at z

private theorem minus_shape {n : Nat} (hn : 8≤n) (even : n%2=0) (hit : n∣fib (n-7)+8) :
    n%3=1 ∧ ∃ b m, (b=2 ∨ b=10) ∧ 0<m ∧ Clean m ∧ n=b*m := by
  have h2:=hit_mod (Nat.dvd_of_mod_eq_zero even) (show phase 2 3=(1,0) by decide +kernel) hit
  have tab : ∀ i : Fin 3, (phase 2 i.val).2+8=0 → i.val=0 := by decide +kernel
  have t:=tab ⟨(n-7)%3,Nat.mod_lt _ (by decide)⟩ h2
  change (n-7)%3=0 at t
  have nn : ¬4∣n := by
    intro d
    have h:=hit_mod d (show phase 4 6=(1,0) by decide +kernel) hit
    rw [show (n-7)%6=3 by omega] at h
    exact (by decide +kernel : (phase 4 3).2+8≠0) h
  have n25 : ¬25∣n := by
    intro d
    have h:=hit_mod d (show phase 25 100=(1,0) by decide +kernel) hit
    rw [show (n-7)%100=43 by omega] at h
    exact (by decide +kernel : (phase 25 43).2+8≠0) h
  refine ⟨by omega,?_⟩
  by_cases five : 5∣n
  · exact ⟨10,n/10,Or.inr rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩
  · exact ⟨2,n/2,Or.inl rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩

theorem minus_cofactor {p : Nat} (hp : PrimeFactor p) (c e : Nat) (big : 7≤2*c*p^e)
    (hit : p∣fib (2*c*p^e-7)+8) :
    p∣5 ∨ p∣fib (2*c+7)+8 ∨ p∣fib (if 2*c≤7 then 7-2*c else 2*c-7)+8 := by
  have pos:=hp.1
  letI : NeZero p := ⟨by omega⟩
  let i:=2*c*p^e-7
  have hi : i+7=2*c*p^e := by dsimp [i];omega
  have atpos (T u : Nat) (ret : phase p T=(1,0)) (eq : 2*c*p^e=T*u+2*c) :
      p∣fib (if 2*c≤7 then 7-2*c else 2*c-7)+8 := by
    by_cases short : 2*c≤7
    · rw [if_pos short]
      have idx : i+(7-2*c)=T*u+0 := by omega
      exact residue_transfer (t:=i) hit (inverse_odd i _ (by omega)
        (by rw [idx,period ret];rfl))
    · rw [if_neg short]
      have idx : i=T*u+(2*c-7) := by omega
      exact residue_transfer (t:=i) hit (by rw [idx,period ret])
  rcases roots hp with five|split|inert
  · exact Or.inl five
  · obtain ⟨u,hu⟩:=split_index pos e
    exact Or.inr (Or.inr (atpos (p-1) (2*c*u) (split_period pos split) (by rw [hu];grobner)))
  · have ret:=inert_period inert
    rcases inert_index pos e with ⟨u,hu⟩|⟨u,hu⟩
    · exact Or.inr (Or.inr (atpos _ (c*u) ret (by rw [hu];grobner)))
    · have eq : 2*c*p^e+2*c=2*(p+1)*(c*u+c) := by rw [hu];grobner
      have idx : i+(2*c+7)=2*(p+1)*(c*u+c)+0 := by omega
      exact Or.inr (Or.inl (residue_transfer (t:=i) hit (inverse_odd i _ (by omega)
        (by rw [idx,period ret];rfl))))

private theorem pow_one_mod3 (p j : Nat) (h : p%3=1) : p^j%3=1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih,h]

private theorem exceptional107 (j : Nat) (big : 7≤10*107^(j+1)) :
    ¬10*107^(j+1)∣fib (10*107^(j+1)-7)+8 := by
  intro hit
  have dv : 214∣10*107^(j+1) := ⟨5*107^j,by rw [Nat.pow_succ];grobner⟩
  have h:=hit_mod dv (show phase 214 72=(1,0) by decide +kernel) hit
  have r (k : Nat) : 107^(k+1)%72=35 ∨ 107^(k+1)%72=1 := by
    induction k with
    | zero => exact Or.inl (by decide)
    | succ k ih =>
      rw [Nat.pow_succ,Nat.mul_mod]
      rcases ih with a|a <;> rw [a] <;> decide
  have mods := r j
  have rem : (10*107^(j+1)-7)%72=55 ∨ (10*107^(j+1)-7)%72=3 := by omega
  rcases rem with k|k <;> rw [k] at h
  · exact (by decide +kernel : (phase 214 55).2+8≠0) h
  · exact (by decide +kernel : (phase 214 3).2+8≠0) h

private theorem smallprime_shape (b p j : Nat) (base : b=2 ∨ b=10) (hp : PrimeFactor p)
    (ok : Clean (p^(j+1))) (hn : 8≤b*p^(j+1)) (mod3 : (b*p^(j+1))%3=1)
    (hit : b*p^(j+1)∣fib (b*p^(j+1)-7)+8) : False := by
  have pd : p∣p^(j+1) := ⟨p^j,by rw [Nat.pow_succ,Nat.mul_comm]⟩
  have cp : Clean p := ⟨fun h=>ok.1 (Nat.dvd_trans h pd),
    fun h=>ok.2.1 (Nat.dvd_trans h pd),fun h=>ok.2.2 (Nat.dvd_trans h pd)⟩
  have div := Nat.dvd_trans (Nat.dvd_mul_left_of_dvd pd b) hit
  rcases base with h|h <;> subst b
  · have opts:=minus_cofactor hp 1 (j+1) (by omega) div
    change p∣5 ∨ p∣42 ∨ p∣13 at opts
    have le : p≤42 := by rcases opts with h|h|h <;> have :=Nat.le_of_dvd (by decide) h <;> omega
    have tbl : ∀ i : Fin 43, 1<i.val → ¬2∣i.val → ¬3∣i.val → ¬5∣i.val →
        (i.val∣5 ∨ i.val∣42 ∨ i.val∣13) → i.val%3=1 := by decide +kernel
    have pr:=tbl ⟨p,by omega⟩ hp.1 cp.1 cp.2.1 cp.2.2 opts
    rw [Nat.mul_mod,pow_one_mod3 p (j+1) pr] at mod3
    contradiction
  · have opts:=minus_cofactor hp 5 (j+1) (by omega) div
    change p∣5 ∨ p∣1605 ∨ p∣10 at opts
    have sel : p∣2 ∨ p∣3 ∨ p∣5 ∨ p∣107 := by
      rcases opts with five|x|y
      · exact Or.inr (Or.inr (Or.inl five))
      · rcases hp.2 3 535 x with three|rest
        · exact Or.inr (Or.inl three)
        rcases hp.2 5 107 rest with five|larger
        · exact Or.inr (Or.inr (Or.inl five))
        · exact Or.inr (Or.inr (Or.inr larger))
      · rcases hp.2 2 5 y with two|five
        · exact Or.inl two
        · exact Or.inr (Or.inr (Or.inl five))
    have le : p≤107 := by rcases sel with h|h|h|h <;> have :=Nat.le_of_dvd (by decide) h <;> omega
    have tbl : ∀ i : Fin 108, 1<i.val → ¬2∣i.val → ¬3∣i.val → ¬5∣i.val →
        (i.val∣2 ∨ i.val∣3 ∨ i.val∣5 ∨ i.val∣107) → i.val=107 := by decide +kernel
    have fin:=tbl ⟨p,by omega⟩ hp.1 cp.1 cp.2.1 cp.2.2 sel
    change p=107 at fin
    subst p
    exact exceptional107 j (by omega) hit

/-- 10 is the only possible even A214790 term. -/
theorem minus_even_earlier (n : Nat) (start : 8≤n) (even : n%2=0) (neq : n≠10)
    (hit : n∣fib (n-7)+8) : ∃ i, 0<i ∧ i<n-7 ∧ n∣fib i+8 := by
  by_cases small : n≤343
  · have tab : ∀ i : Fin 344, 8≤i.val → i.val%2=0 →
        i.val∣(power (i.val-7)).2+8 → i.val=10 := by decide +kernel
    have eq:=tab ⟨n,by omega⟩ start even (by simpa only [fib_power] using hit)
    exact False.elim (neq eq)
  obtain ⟨mod3,b,m,base,pos,ok,eq⟩:=minus_shape start even hit
  rcases even_shape b m base pos ok with one|⟨p,j,hp,hj⟩|⟨T,positive,ev,ret,short⟩
  · subst m;rcases base with h|h <;> omega
  · subst m;subst n;exact False.elim (smallprime_shape b p j base hp ok start mod3 hit)
  · rw [←eq] at ret short
    exact earlier_of_period (by omega) (by omega) positive ev (by omega) ret hit

def firstHit (n t : Nat) : Prop := 0<t ∧ n∣fib t+8 ∧ ∀ i, 0<i → i<t → ¬ n∣fib i+8

theorem minus_even_iff (n : Nat) (start : 8≤n) (even : n%2=0) : firstHit n (n-7) ↔ n=10 := by
  constructor
  · intro h
    by_cases good : n=10
    · exact good
    obtain ⟨i,hi,lt,d⟩:=minus_even_earlier n start even good h.2.1
    exact False.elim (h.2.2 i hi lt d)
  · rintro rfl
    refine ⟨by decide,by decide +kernel,?_⟩
    intro i hi lt
    have tab : ∀ k : Fin 3, 0<k.val → ¬10∣(power k.val).2+8 := by decide +kernel
    simpa only [fib_power] using tab ⟨i,lt⟩ hi

theorem plus_even_iff (n : Nat) (even : n%2=0) : firstHit n (n+7) ↔ n=26 := by
  constructor
  · intro h
    by_cases good : n=26
    · exact good
    obtain ⟨i,hi,lt,d⟩:=even_earlier n even good h.2.1
    exact False.elim (h.2.2 i hi lt d)
  · rintro rfl
    refine ⟨by decide,by rw [←fib_power];decide +kernel,?_⟩
    intro i hi lt
    have tab : ∀ k : Fin 33, 0<k.val → ¬26∣(power k.val).2+8 := by decide +kernel
    simpa only [fib_power] using tab ⟨i,lt⟩ hi

end A214791TwicePrime
