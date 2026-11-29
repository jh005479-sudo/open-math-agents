import research.A214791TwicePrime

/-!
# Twice a prime power in the Fibonacci first-hit problem

The p-th power of the Fibonacci companion matrix is either the matrix itself
or its conjugate modulo p, except at the ramified prime 5. Therefore the
index 2*p^e+7 has the same Fibonacci residue as index 5 or index 9. Local
periods modulo prime squares eliminate the remaining higher powers.
-/
namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

def phase (m : Nat) [NeZero m] (k : Nat) : Fin m × Fin m :=
  ((power k).1,(power k).2)

private def mul {m : Nat} (x y : Fin m × Fin m) :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)

private theorem ph_add (m : Nat) [NeZero m] (i j : Nat) :
    phase m (i+j)=mul (phase m i) (phase m j) := by
  simp only [phase,power_add,product,mul,natCast_add,natCast_mul]

private theorem period {m T : Nat} [NeZero m] (ret : phase m T=(1,0)) (k j : Nat) :
    phase m (T*k+j)=phase m j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show T*(k+1)+j=T+(T*k+j) by grobner,ph_add,ret,ih]
    apply Prod.ext <;> simp only [mul] <;> grobner

private theorem index_mod {m T : Nat} [NeZero m] (ret : phase m T=(1,0)) (j : Nat) :
    phase m j = phase m (j%T) := by
  conv => lhs; rw [← Nat.div_add_mod j T]
  exact period ret (j/T) (j%T)

private theorem roots {p : Nat} (hp : PrimeFactor p) [NeZero p] :
    p∣5 ∨ phase p p=(0,1) ∨ phase p p=(1,-1) := by
  let a : Fin p := (power p).1
  let b : Fin p := (power p).2
  have dbl : power (2*p) = product (power p) (power p) := by
    rw [show 2*p=p+p by omega,power_add]
  have h0 := cast_frobenius hp 0
  simp only [Nat.add_zero,← fib_power,dbl,show power 0=(1,0) from rfl,
    product,natCast_add,natCast_mul,natCast_zero] at h0
  have v : 2*a*b+b^2=b := by dsimp [a,b]; grobner
  have h1 := cast_frobenius hp 1
  have fs (j : Nat) : fib (j+1)=(power j).1+(power j).2 := (fib_power (j+1)).symm
  simp only [fs,dbl,show power 0=(1,0) from rfl,product,natCast_add,natCast_mul,natCast_one,natCast_zero] at h1
  have u : a^2+b^2=a+1 := by dsimp [a,b] at *; grobner
  have det : (a^2+a*b-b^2)^2=1 := det_sq p p
  change p∣5 ∨ (a,b)=(0,1) ∨ (a,b)=(1,-1)
  clear h0 h1 dbl fs
  have split : b*(2*a+b-1)=0 := by clear det u hp; grobner
  rcases zero_product hp _ _ split with hb|ht
  · apply Or.inl
    apply divides_cast 5
    have eq : a^2=a+1 := by clear det v split hp; grobner
    have sq : (a^2)^2=1 := by clear u v split hp eq; grobner
    clear det u v split hp hb
    rw [eq] at sq
    have lin : 3*a+1=0 := by grobner
    have k : (3*a)^2=1 := by clear eq sq; grobner
    clear sq
    grobner
  · clear det split v
    have q : (5:Fin p)*(a*(a-1))=0 := by clear hp; grobner
    rcases zero_product hp _ _ q with h|h
    · exact Or.inl (divides_cast 5 h)
    rcases zero_product hp _ _ h with ha|ha
    · apply Or.inr;apply Or.inl;apply Prod.ext
      · exact ha
      · change b=1;clear u q hp h; grobner
    · apply Or.inr;apply Or.inr;apply Prod.ext
      · change a=1;clear u q hp h;grobner
      · change b= -1;clear u q hp h;grobner

private theorem split_period {p : Nat} [NeZero p] (pos : 1<p) (r : phase p p=(0,1)) :
    phase p (p-1)=(1,0) := by
  have step := ph_add p (p-1) 1
  rw [show p-1+1=p by omega,r,show phase p 1=(0,1) from rfl] at step
  have f:=congrArg Prod.fst step
  have g:=congrArg Prod.snd step
  apply Prod.ext <;> dsimp [mul] at * <;> grobner

private theorem inert_period {p : Nat} [NeZero p] (r : phase p p=(1,-1)) :
    phase p (2*(p+1))=(1,0) := by
  have half : phase p (p+1)=(-1,0) := by
    rw [ph_add,r,show phase p 1=(0,1) from rfl]
    apply Prod.ext <;> dsimp [mul] <;> grobner
  rw [show 2*(p+1)=(p+1)+(p+1) by omega,ph_add,half]
  apply Prod.ext <;> dsimp [mul] <;> grobner

private theorem split_index {p : Nat} (pos : 1<p) (e : Nat) : ∃ u, p^e=(p-1)*u+1 := by
  have eq : p=(p-1)+1 := by omega
  induction e with
  | zero => exact ⟨0,by simp⟩
  | succ e ih => obtain ⟨u,hu⟩:=ih;exact ⟨u*p+1,by rw [Nat.pow_succ,hu];grobner⟩

private theorem inert_index {p : Nat} (pos : 1<p) (e : Nat) :
    (∃ u, p^e=(p+1)*u+1) ∨ (∃ u, p^e=(p+1)*u+p) := by
  have eq : p=(p-1)+1 := by omega
  induction e with
  | zero => exact Or.inl ⟨0,by simp⟩
  | succ e ih =>
    rw [Nat.pow_succ]
    rcases ih with ⟨u,hu⟩|⟨u,hu⟩
    · exact Or.inr ⟨u*p,by rw [hu];grobner⟩
    · exact Or.inl ⟨u*p+(p-1),by rw [hu];grobner⟩

/-- A candidate prime divides 5, 13 or 42, uniformly in the exponent. -/
theorem restrict_prime {p : Nat} (hp : PrimeFactor p) (e : Nat)
    (hit : p∣fib (2*p^e+7)+8) : p∣5 ∨ p∣13 ∨ p∣42 := by
  have pos:=hp.1
  letI : NeZero p := ⟨by omega⟩
  have lift (j : Nat) (h : phase p (2*p^e+7)=phase p j) : p∣fib j+8 := by
    apply divides_cast (fib j+8)
    have eq := congrArg Prod.snd h
    change ((power (2*p^e+7)).2:Fin p)=((power j).2:Fin p) at eq
    rw [fib_power,fib_power] at eq
    have z := cast_zero hit
    rw [natCast_add,eq] at z
    simpa only [natCast_add] using z
  rcases roots hp with hp5|split|inert
  · exact Or.inl hp5
  · obtain ⟨u,hu⟩:=split_index pos e
    have idx : 2*p^e+7=(p-1)*(2*u)+9 := by rw [hu];grobner
    exact Or.inr (Or.inr (lift 9 (by rw [idx,period (split_period pos split)])))
  · have ret:=inert_period inert
    rcases inert_index pos e with ⟨u,hu⟩|⟨u,hu⟩
    · have idx : 2*p^e+7=2*(p+1)*u+9 := by rw [hu];grobner
      exact Or.inr (Or.inr (lift 9 (by rw [idx,period ret])))
    · have idx : 2*p^e+7=2*(p+1)*(u+1)+5 := by rw [hu];grobner
      exact Or.inr (Or.inl (lift 5 (by rw [idx,period ret])))


private theorem high_residues (p T k : Nat) (cycle : p^4%T=p^2%T) :
    p^(2+k)%T = p^2%T ∨ p^(2+k)%T=p^3%T := by
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | k+2 =>
    have recurs : p^(2+(k+2))%T=p^(2+k)%T := by
      rw [show 2+(k+2)=4+k by omega,Nat.pow_add p 4 k,Nat.mul_mod,cycle,← Nat.mul_mod,← Nat.pow_add]
    rw [recurs]
    exact high_residues p T k cycle

private theorem small_power (p m T : Nat) [NeZero m] (k : Nat)
    (ret : phase m T=(1,0)) (cycle : p^4%T=p^2%T)
    (fail2 : (phase m ((2*(p^2%T)+7)%T)).2+8≠0)
    (fail3 : (phase m ((2*(p^3%T)+7)%T)).2+8≠0) :
    ¬ m∣fib (2*p^(2+k)+7)+8 := by
  intro hit
  have z:=cast_zero hit
  rw [natCast_add,← fib_power] at z
  change (phase m (2*p^(2+k)+7)).2+8=0 at z
  rw [index_mod ret] at z
  have rem : (2*p^(2+k)+7)%T=(2*(p^(2+k)%T)+7)%T := by
    rw [Nat.add_mod (2*p^(2+k)),Nat.add_mod (2*(p^(2+k)%T)),
      Nat.mul_mod 2 (p^(2+k)),Nat.mul_mod 2 (p^(2+k)%T),Nat.mod_mod]
  rw [rem] at z
  rcases high_residues p T k cycle with h|h
  · rw [h] at z; exact fail2 z
  · rw [h] at z; exact fail3 z

private theorem sq_div (p k : Nat) : p^2 ∣ 2*p^(2+k) :=
  ⟨2*p^k,by rw [Nat.pow_add];grobner⟩

private theorem local_exclusion (p k : Nat) (options : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=13) :
    ¬ 2*p^(2+k)∣fib (2*p^(2+k)+7)+8 := by
  intro hit
  have square := Nat.dvd_trans (sq_div p k) hit
  rcases options with h|h|h|h|h <;> subst p
  · exact small_power 2 4 6 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square
  · have even := Nat.dvd_trans (Nat.dvd_mul_right 2 (3^(2+k))) hit
    exact small_power 3 2 3 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) even
  · exact small_power 5 25 100 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square
  · exact small_power 7 49 112 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square
  · exact small_power 13 169 364 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square

/-- Among twice prime powers, only 2*13^1 passes the necessary Fibonacci congruence. -/
theorem twice_prime_power {p e : Nat} (hp : PrimeFactor p) (positive : 0<e)
    (hit : 2*p^e ∣ fib (2*p^e+7)+8) : p=13 ∧ e=1 := by
  cases e with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact ⟨twice_prime hp (by simpa using hit),rfl⟩
    | succ k =>
      have changeExp : k+1+1=2+k := by omega
      rw [changeExp] at hit
      have divides : p∣2*p^(2+k) := ⟨2*p^(1+k),by rw [show 2+k=(1+k)+1 by omega,Nat.pow_succ];grobner⟩
      have bound := restrict_prime hp (2+k) (Nat.dvd_trans divides hit)
      have picks : p∣2 ∨ p∣3 ∨ p∣5 ∨ p∣7 ∨ p∣13 := by
        rcases bound with h|h|h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        rcases hp.2 2 21 h with two|rest
        · exact Or.inl two
        rcases hp.2 3 7 rest with three|seven
        · exact Or.inr (Or.inl three)
        · exact Or.inr (Or.inr (Or.inr (Or.inl seven)))
      have upper : p≤13 := by
        rcases picks with h|h|h|h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
      have table : ∀ i : Fin 14, 1<i.val →
          (i.val∣2 ∨ i.val∣3 ∨ i.val∣5 ∨ i.val∣7 ∨ i.val∣13) →
          i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=13 := by decide +kernel
      exact False.elim (local_exclusion p k (table ⟨p,by omega⟩ hp.1 picks) hit)

end A214791TwicePrime
