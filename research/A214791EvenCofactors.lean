import research.A214791TwicePower

/-!
# Prime factors of even Fibonacci-congruence candidates at fixed cofactors

If k is even and k*p^e divides F_(k*p^e+7)+8, the prime p divides one
of 5, F_(k+7)+8 and F_|k-7|+8. For any fixed k only finitely many primes
can occur, irrespective of the exponent.
-/
namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private def det {m : Nat} [NeZero m] (v : Fin m × Fin m) :=
  v.1^2+v.1*v.2-v.2^2

private theorem odd_det (m : Nat) [NeZero m] (j : Nat) : det (phase m (2*j+1))= -1 := by
  induction j with
  | zero => change det ((0,1):Fin m × Fin m)= -1; dsimp [det];grobner
  | succ j ih =>
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega,ph_add,show phase m 2=(1,1) from rfl]
    dsimp [mul,det] at *;grobner

private theorem inverse_odd {m : Nat} [NeZero m] (i j : Nat) (odd : j%2=1)
    (ret : phase m (i+j)=(1,0)) : (phase m i).2=(phase m j).2 := by
  rw [ph_add] at ret
  have u:=congrArg Prod.fst ret
  have v:=congrArg Prod.snd ret
  have d:=odd_det m (j/2)
  rw [show 2*(j/2)+1=j by omega] at d
  dsimp [mul,det] at u v d
  grobner

/-- A fixed even cofactor gives a finite list of primes that applies at all exponents. -/
theorem even_cofactor {p : Nat} (hp : PrimeFactor p) (c e : Nat)
    (hit : p∣fib ((2*c)*p^e+7)+8) :
    p∣5 ∨ p∣fib (2*c+7)+8 ∨ p∣fib (if 2*c≤7 then 7-2*c else 2*c-7)+8 := by
  have pos:=hp.1
  letI : NeZero p := ⟨by omega⟩
  let i:=(2*c)*p^e+7
  have lift (j : Nat) (h : (phase p i).2=(phase p j).2) : p∣fib j+8 := by
    apply divides_cast (fib j+8)
    change ((power i).2:Fin p)=((power j).2:Fin p) at h
    rw [fib_power,fib_power] at h
    have z:=cast_zero hit
    change ((fib i+8:Nat):Fin p)=0 at z
    rw [natCast_add,h] at z
    simpa only [natCast_add] using z
  rcases roots hp with five|split|inert
  · exact Or.inl five
  · obtain ⟨u,hu⟩:=split_index pos e
    have idx : i=(p-1)*(2*c*u)+(2*c+7) := by dsimp [i];rw [hu];grobner
    exact Or.inr (Or.inl (lift _ (by rw [idx,period (split_period pos split)])))
  · have ret:=inert_period inert
    rcases inert_index pos e with ⟨u,hu⟩|⟨u,hu⟩
    · have idx : i=(2*(p+1))*(c*u)+(2*c+7) := by dsimp [i];rw [hu];grobner
      exact Or.inr (Or.inl (lift _ (by rw [idx,period ret])))
    · apply Or.inr;apply Or.inr
      by_cases short : 2*c≤7
      · rw [if_pos short]
        have diff : 7-2*c+2*c=7 := by omega
        have idx : i=(2*(p+1))*(c*u+c)+(7-2*c) := by dsimp [i];rw [hu];grobner
        exact lift _ (by rw [idx,period ret])
      · rw [if_neg short]
        have diff : 2*c-7+7=2*c := by omega
        have idx : i+(2*c-7)=(2*(p+1))*(c*u+c)+0 := by dsimp [i];rw [hu];grobner
        exact lift _ (inverse_odd i _ (by omega) (by rw [idx,period ret];rfl))


private def primeTable : List Nat → Prop
  | [] => True
  | q::qs => (∀ i : Fin (q+1), 1<i.val → i.val∣q → i.val=q) ∧ primeTable qs

private theorem prime_from_small (q cut : Nat) (big : q<(cut+1)^2)
    (trial : ∀ i : Fin (cut+1), 1<i.val → ¬ i.val∣q) :
    ∀ i : Fin (q+1), 1<i.val → i.val∣q → i.val=q := by
  intro i hi ⟨j,hj⟩
  by_cases one : j=1
  · simpa [one] using hj.symm
  have pos : 1<j := by
    by_cases zero : j=0
    · simp [zero] at hj;omega
    · omega
  have a : cut<i.val := by
    by_cases small : i.val≤cut
    · exact False.elim (trial ⟨i.val,Nat.lt_succ_of_le small⟩ hi ⟨j,hj⟩)
    · omega
  have b : cut<j := by
    by_cases small : j≤cut
    · exact False.elim (trial ⟨j,Nat.lt_succ_of_le small⟩ pos ⟨i.val,hj.trans (Nat.mul_comm _ _)⟩)
    · omega
  have lower:=Nat.mul_le_mul (show cut+1≤i.val by omega) (show cut+1≤j by omega)
  rw [hj,Nat.pow_two] at big
  omega

private theorem factor_mem {p : Nat} (hp : PrimeFactor p) (qs : List Nat)
    (tab : primeTable qs) (h : p∣qs.prod) (pos : ∀ q∈qs, 0<q) : p∈qs := by
  induction qs with
  | nil =>
    have hl:=hp.1;have bad:=Nat.le_of_dvd (by decide : 0<1) (show p∣1 from h)
    omega
  | cons q qs ih =>
    rcases hp.2 q qs.prod h with a|b
    · have bound := Nat.le_of_dvd (pos q (by simp)) a
      have heq := tab.1 ⟨p,by omega⟩ hp.1 a
      exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons.mpr (Or.inr (ih tab.2 b (by intro r hr; exact pos r (List.mem_cons_of_mem _ hr))))

private theorem prime_candidates {p : Nat} (hp : PrimeFactor p) (c j : Nat)
    (left right : List Nat) (ltab : primeTable left) (rtab : primeTable right)
    (positive : ∀ q∈left++right, 0<q)
    (lprod : fib (2*c+7)+8=left.prod)
    (rprod : fib (if 2*c≤7 then 7-2*c else 2*c-7)+8=right.prod)
    (hit : (2*c)*p^(j+1) ∣ fib ((2*c)*p^(j+1)+7)+8) : p=5 ∨ p∈left ∨ p∈right := by
  have pd : p∣(2*c)*p^(j+1) := ⟨(2*c)*p^j,by rw [Nat.pow_succ]; grobner⟩
  rcases even_cofactor hp c (j+1) (Nat.dvd_trans pd hit) with h|h|h
  · have hm:=factor_mem hp [5] (by simp only [primeTable];decide +kernel) h (by simp)
    exact Or.inl (by simpa using hm)
  · rw [lprod] at h
    exact Or.inr (Or.inl (factor_mem hp left ltab h (by intro q hq;exact positive q (by simp [hq]))))
  · rw [rprod] at h
    exact Or.inr (Or.inr (factor_mem hp right rtab h (by intro q hq;exact positive q (by simp [hq]))))

/-- A certified cycle of exponent residues modulo a Fibonacci period. -/
private theorem orbit_exclusion (k p m T : Nat) [NeZero m] (rs : List Nat) (j : Nat)
    (positive : 0<T) (md : m∣k*p) (ret : phase m T=(1,0)) (seed : p%T∈rs)
    (closed : ∀ i : Fin T, i.val∈rs → (i.val*p)%T∈rs)
    (excluded : ∀ i : Fin T, i.val∈rs → (phase m ((k*i.val+7)%T)).2+8≠0) :
    ¬ k*p^(j+1)∣fib (k*p^(j+1)+7)+8 := by
  have reach (b : Nat) : p^(b+1)%T∈rs := by
    induction b with
    | zero => simpa using seed
    | succ b ih =>
      rw [Nat.pow_succ]
      have c:=closed ⟨p^(b+1)%T,Nat.mod_lt _ positive⟩ ih
      simpa only [Nat.mod_mul_mod] using c
  intro hit
  have hdiv : k*p∣k*p^(j+1) := ⟨p^j,by rw [Nat.pow_succ];grobner⟩
  have z := cast_zero (Nat.dvd_trans (Nat.dvd_trans md hdiv) hit)
  rw [natCast_add,← fib_power] at z
  change (phase m (k*p^(j+1)+7)).2+8=0 at z
  rw [index_mod ret] at z
  have rem : (k*p^(j+1)+7)%T=(k*(p^(j+1)%T)+7)%T := by
    rw [Nat.add_mod (k*p^(j+1)),Nat.add_mod (k*(p^(j+1)%T)),
        Nat.mul_mod k (p^(j+1)),Nat.mul_mod k (p^(j+1)%T),Nat.mod_mod]
  rw [rem] at z
  exact excluded ⟨_,Nat.mod_lt _ positive⟩ (reach j) z

set_option maxRecDepth 50000 in
/-- No power of a prime works with cofactor 10. -/
theorem cofactor10 {p : Nat} (hp : PrimeFactor p) (j : Nat) :
    ¬ 10*p^(j+1) ∣ fib (10*p^(j+1)+7)+8 := by
  intro hit
  have cases := prime_candidates hp 5 j [3, 5, 107] [2, 5]
    ⟨prime_from_small 3 1 (by decide) (by decide +kernel),prime_from_small 5 2 (by decide) (by decide +kernel),prime_from_small 107 10 (by decide) (by decide +kernel),True.intro⟩
    ⟨prime_from_small 2 1 (by decide) (by decide +kernel),prime_from_small 5 2 (by decide) (by decide +kernel),True.intro⟩
    (by simp)
    (by rw [← fib_power]; decide +kernel)
    (by rw [← fib_power]; decide +kernel) hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with h|(h|h|h)|(h|h) <;> subst p
  · exact orbit_exclusion 10 5 25 100 [5, 25] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 10 3 2 3 [0] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 10 5 25 100 [5, 25] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 10 107 214 72 [35, 1] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 10 2 4 6 [2, 4] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 10 5 25 100 [5, 25] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit

set_option maxRecDepth 50000 in
/-- No power of a prime works with cofactor 14. -/
theorem cofactor14 {p : Nat} (hp : PrimeFactor p) (j : Nat) :
    ¬ 14*p^(j+1) ∣ fib (14*p^(j+1)+7)+8 := by
  intro hit
  have cases := prime_candidates hp 7 j [2, 5477] [3, 7]
    ⟨prime_from_small 2 1 (by decide) (by decide +kernel),prime_from_small 5477 74 (by decide) (by decide +kernel),True.intro⟩
    ⟨prime_from_small 3 1 (by decide) (by decide +kernel),prime_from_small 7 2 (by decide) (by decide +kernel),True.intro⟩
    (by simp)
    (by rw [← fib_power]; decide +kernel)
    (by rw [← fib_power]; decide +kernel) hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with h|(h|h)|(h|h) <;> subst p
  · exact orbit_exclusion 14 5 7 16 [5, 9, 13, 1] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 14 2 4 6 [2, 4] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 14 5477 7 16 [5, 9, 13, 1] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 14 3 2 3 [0] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 14 7 49 112 [7, 49] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit

set_option maxRecDepth 50000 in
/-- No power of a prime works with cofactor 22. -/
theorem cofactor22 {p : Nat} (hp : PrimeFactor p) (j : Nat) :
    ¬ 22*p^(j+1) ∣ fib (22*p^(j+1)+7)+8 := by
  intro hit
  have cases := prime_candidates hp 11 j [43, 11959] [2, 3, 103]
    ⟨prime_from_small 43 6 (by decide) (by decide +kernel),prime_from_small 11959 109 (by decide) (by decide +kernel),True.intro⟩
    ⟨prime_from_small 2 1 (by decide) (by decide +kernel),prime_from_small 3 1 (by decide) (by decide +kernel),prime_from_small 103 10 (by decide) (by decide +kernel),True.intro⟩
    (by simp)
    (by rw [← fib_power]; decide +kernel)
    (by rw [← fib_power]; decide +kernel) hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with h|(h|h)|(h|h|h) <;> subst p
  · exact orbit_exclusion 22 5 11 10 [5] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 22 43 2 3 [1] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 22 11959 2 3 [1] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 22 2 4 6 [2, 4] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 22 3 2 3 [0] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
  · exact orbit_exclusion 22 103 2 3 [1] j (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit

end A214791TwicePrime
