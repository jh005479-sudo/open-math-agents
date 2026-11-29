import Std

/-!
# Composite prime powers and the first occurrence of −8 in Fibonacci numbers
Art DuPre asks whether 26 is the only composite n for which the first positive
index t with F_t ≡ −8 modulo n is t = n+7. The project's index k = t+1
starts at 2. The result here excludes every composite prime power and gives
a restriction on repeated factors of more general odd candidates.
https://oeis.org/A214791

Write π(m) for the least period of the pair (F_j,F_(j+1)) modulo m. The step
(a,b) ↦ (b,a+b) is invertible. A return of (0,1) at T gives π(m) | T, and
π(p) ≤ p² because there are only p² residue pairs. If the first positive hit
occurs at t = n+7, then π(n)>n: otherwise t−π(n) is an earlier positive hit.

Suppose first that n is odd and a prime power q = p^e divides n, where p≥5.
Cassini gives z² − F_t z − F_t² = 1 for z = F_(t+1), since t is even.
Consequently q divides (z−5)(z+13). The factors differ by 18, so p cannot
divide both and a whole factor vanishes modulo q. In the first case the pair
at t equals (−8,5), the pair at −6. Hence π(q) divides t+6 = n+13.
In the other case the pair equals (−8,−13), the negative of the pair at 6.
Invert six steps to see that the pair at t−6 is the negative of (0,1).
Linearity then gives a return at 2(t−6) = 2(n+1). The Lean theorem
prime_power_returns proves precisely this disjunction.

For p≥5, p≠13, both candidate return times are coprime to p. Therefore
π(q) is coprime to p. Reduction modulo p shows π(p) | π(q), and the
prime-power lifting bound gives π(q) | p^(e−1) π(p); hence π(q)=π(p).
For the lifting bound, take the Fibonacci matrix A. A return fixes the
initial vector and its image under A, which form a basis, so
A^π(p) ≡ I modulo p. If B = I + p^j C with j≥1, the binomial expansion
shows B^p ≡ I modulo p^(j+1). Iterate this e−1 times. This proves the
bound unconditionally. See also D. D. Wall, Fibonacci Series Modulo m
(1960). https://doi.org/10.1080/00029890.1960.11989541

In particular, if n=p^e with e≥2 and p≥5, p≠13, then π(n)=π(p)≤p²≤n,
contradicting the first-hit condition. For the three remaining primes the
required congruence itself fails, as verified by exception_primes:
* For 2^e, e≥2, use Fibonacci period 6 modulo 4 and 2^e ≡ 4 or 2 modulo 6.
* Check 3² directly. For e≥3, 3^e ≡ 27 or 9 modulo 72. The time 72
  is a period modulo 27, and neither index 34 nor 16 is a hit modulo 27.
* For e≥2, 13^e ≡ 169 or 13 modulo 364, a period modulo 169.
  Neither index 176 nor 20 is a hit modulo 169.

Thus every composite term would have at least two distinct prime factors.
There is also a restriction before the first-hit test: for any odd n with
F_(n+7) ≡ −8 modulo n, if p² divides n and p≥5, p≠13, the above argument
already forces π(p²)=π(p). The congruence alone rules out any repeated factor
p for which the period grows at p².

Lean checks the Cassini factorization, the two modular phases, the indivisibility
step for prime powers, and the exceptional-prime cases. The period-lifting
argument and its final implications are proved in prose above.
Credit: @jh005479-sudo.
-/
namespace A214791PrimePowers

def pair : Nat → Nat × Nat
  | 0 => (0,1)
  | i+1 => let (a,b) := pair i; (b,a+b)

/-- Adjacent Fibonacci residues, with reduction after each addition. -/
def state (m : Nat) : Nat → Nat × Nat
  | 0 => (0,1%m)
  | i+1 => let (a,b) := state m i; (b,(a+b)%m)

theorem state_spec (m i : Nat) :
    state m i = ((pair i).1%m, (pair i).2%m) := by
  induction i with
  | zero => simp [state,pair]
  | succ i ih =>
    simp only [state, pair, ih, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem shift (m T : Nat) (eq : state m T = state m 0) (i : Nat) :
    state m (T+i) = state m i := by
  induction i with
  | zero => exact eq
  | succ i ih =>
    exact congrArg (fun v : Nat × Nat => (v.2,(v.1+v.2)%m)) ih

theorem index_mod (m T : Nat) (hT : 0<T) (eq : state m T = state m 0) (i : Nat) :
    state m i = state m (i%T) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i<T
    · rw [Nat.mod_eq_of_lt small]
    · have split : i = T+(i-T) := by omega
      have hm : i%T = (i-T)%T := by
        calc _ = (T+(i-T))%T := congrArg (· % T) split
             _ = _ := Nat.add_mod_left _ _
      calc
        _ = state m (i-T) := by conv => lhs; rw [split, shift m T eq]
        _ = _ := by rw [hm]; exact ih _ (by omega)

private theorem divides_hit {n m i : Nat} (hm : m ∣ n) (hit : n ∣ (pair i).1+8) :
    ((state m i).1+8)%m=0 := by
  rw [state_spec, Nat.mod_add_mod]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hm hit)

private theorem pow_period (base modulus step start : Nat)
    (anchor : base^(start+step)%modulus = base^start%modulus) (k : Nat) :
    base^(start+step+k)%modulus = base^(start+k)%modulus := by
  rw [Nat.pow_add base (start+step) k, Nat.pow_add base start k, Nat.mul_mod, anchor, ← Nat.mul_mod]

private theorem pow_residues (p T e : Nat) (h : p^(e+2)%T=p^e%T) (j : Nat) :
    p^(e+j)%T=p^e%T ∨ p^(e+j)%T=p^(e+1)%T := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
    | j+2 =>
      have eq := pow_period p T 2 e h j
      rw [show e+(j+2)=e+2+j by omega, eq]
      exact ih j (by omega)

private theorem mod_hit_from_phase {n m T : Nat} (hT : 0 < T) (ret : state m T=state m 0)
    (hm : m ∣ n) (hit : n ∣ (pair (n+7)).1+8) :
    ((state m ((n%T+7)%T)).1+8)%m=0 := by
  have witness := divides_hit hm hit
  rw [index_mod m T hT ret (n+7), ← Nat.mod_add_mod n T 7] at witness
  exact witness

set_option maxRecDepth 6000 in
/-- Powers 2^e, 3^e and 13^e with e ≥ 2 fail even the congruence required at the proposed index. -/
theorem exception_primes (p e : Nat) (hp : p=2 ∨ p=3 ∨ p=13) (he : 2≤e) :
    ¬ p^e ∣ (pair (p^e+7)).1+8 := by
  obtain ⟨j,rfl⟩ : ∃ j, e=2+j := ⟨e-2,by omega⟩
  intro hit
  rcases hp with rfl | rfl | rfl
  · have hm : 4 ∣ 2^(2+j) := ⟨2^j,Nat.pow_add 2 2 j⟩
    have h := mod_hit_from_phase (T:=6) (by decide) (by decide) hm hit
    rcases pow_residues 2 6 2 (by decide) j with r|r <;> rw [r] at h <;> revert h <;> decide
  · cases j with
    | zero => revert hit; decide
    | succ j =>
      have hm : 27 ∣ 3^(2+(j+1)) := ⟨3^j,by rw [show 2+(j+1)=3+j by omega, Nat.pow_add]⟩
      have h := mod_hit_from_phase (T:=72) (by decide) (by decide) hm hit
      have rs := pow_residues 3 72 3 (by decide) j
      rw [show 2+(j+1)=3+j by omega] at h
      rcases rs with r|r <;> rw [r] at h <;> revert h <;> decide
  · have hm : 169 ∣ 13^(2+j) := ⟨13^j,Nat.pow_add 13 2 j⟩
    have h := mod_hit_from_phase (T:=364) (by decide) (by decide) hm hit
    rcases pow_residues 13 364 2 (by decide) j with r|r <;> rw [r] at h <;> revert h <;> decide

private def disc (v : Nat × Nat) : Int :=
  (v.2:Int)^2 - (v.1:Int)*v.2 - (v.1:Int)^2

private theorem cassini (j : Nat) : disc (pair (2*j)) = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, pair, pair]
    simp only [disc, Int.natCast_add] at *
    grind

/-- For an odd candidate n, the neighboring Fibonacci number z satisfies
    (z−5)(z+13) ≡ 0 modulo n. The roots differ by exactly 18. -/
theorem root_constraint (n : Nat) (odd : n%2=1) (hit : n ∣ (pair (n+7)).1+8) :
    let z := ((pair (n+7)).2 : Int)
    (n:Int) ∣ (z-5)*(z+13) := by
  let f := ((pair (n+7)).1 : Int)
  let z := ((pair (n+7)).2 : Int)
  have cass := cassini ((n+7)/2)
  rw [show 2*((n+7)/2)=n+7 by omega] at cass
  change z^2 - f*z - f^2 = 1 at cass
  obtain ⟨u,hu⟩ := hit
  have e : f+8 = (n:Int)*u := by
    change ((pair (n+7)).1 : Int) + (8:Nat) = (n:Int)*(u:Int)
    rw [← Int.natCast_add, ← Int.natCast_mul, hu]
  refine ⟨(u:Int)*(z+f-8),?_⟩
  change (z-5)*(z+13) = _
  calc _ = (f+8)*(z+f-8) := by grind
       _ = _ := by rw [e, Int.mul_assoc]


private def next (v : Int × Int) : Int × Int := (v.2,v.1+v.2)
private def prev (v : Int × Int) : Int × Int := (v.2-v.1,v.1)
private def minus (v : Int × Int) : Int × Int := (-v.1,-v.2)
private def walk (k : Nat) (v : Int × Int) : Int × Int :=
  match k with
  | 0 => v
  | j+1 => next (walk j v)

private def EqMod (m : Nat) (a b : Int × Int) : Prop :=
  (m:Int) ∣ a.1-b.1 ∧ (m:Int) ∣ a.2-b.2

private theorem eq_trans {m : Nat} {a b c : Int × Int} (h : EqMod m a b) (g : EqMod m b c) :
    EqMod m a c := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  obtain ⟨⟨w,hw⟩,⟨z,hz⟩⟩ := g
  exact ⟨⟨u+w,by grind⟩,⟨v+z,by grind⟩⟩

private theorem next_mod {m : Nat} {a b : Int × Int} (h : EqMod m a b) :
    EqMod m (next a) (next b) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  exact ⟨⟨v,hv⟩,⟨u+v,by dsimp [next]; grind⟩⟩

private theorem prev_mod {m : Nat} {a b : Int × Int} (h : EqMod m a b) :
    EqMod m (prev a) (prev b) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  exact ⟨⟨v-u,by dsimp [prev]; grind⟩,⟨u,hu⟩⟩

private theorem walk_add (a b : Nat) (v : Int × Int) : walk (a+b) v = walk b (walk a v) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg next ih

private theorem walk_mod {a b : Int × Int} {m : Nat} (k : Nat) :
    EqMod m (walk k a) (walk k b) ↔ EqMod m a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    constructor
    · intro h
      have cancel (v : Int × Int) : prev (next v) = v := by
        cases v; simp [prev,next]
      apply ih.mp
      have e := prev_mod h
      change EqMod m (prev (next (walk k a))) (prev (next (walk k b))) at e
      rwa [cancel,cancel] at e
    · intro h
      exact next_mod (ih.mpr h)

private theorem walk_minus (k : Nat) (a : Int × Int) : walk k (minus a) = minus (walk k a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change next (walk k (minus a)) = minus (next (walk k a))
    rw [ih]
    simp [minus,next] <;> omega

private theorem minus_mod {m : Nat} {a b : Int × Int} (h : EqMod m a b) :
    EqMod m (minus a) (minus b) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  exact ⟨⟨-u,by dsimp [minus]; grind⟩,⟨-v,by dsimp [minus]; grind⟩⟩

private theorem walk_nat (k : Nat) :
    walk k (0,1) = (((pair k).1:Int),((pair k).2:Int)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [walk, next, ih, pair, Int.natCast_add]

/-- Return of the consecutive Fibonacci residues to (0,1). -/
def Returns (m T : Nat) : Prop :=
  (m:Int) ∣ ((pair T).1:Int) ∧ (m:Int) ∣ ((pair T).2:Int)-1

private theorem ret_iff (m T : Nat) : EqMod m (walk T (0,1)) (0,1) ↔ Returns m T := by
  simp [EqMod,walk_nat,Returns]

/-- At index s+6 the two roots for the neighboring residue give return times
    s+12 or 2s. This implication is valid for every modulus m. -/
theorem phase_returns (m s : Nat)
    (hit : (m:Int) ∣ ((pair (s+6)).1:Int)+8)
    (root : (m:Int) ∣ ((pair (s+6)).2:Int)-5 ∨ (m:Int) ∣ ((pair (s+6)).2:Int)+13) :
    Returns m (s+12) ∨ Returns m (2*s) := by
  rcases root with plus | neg
  · have h : EqMod m (walk (s+6) (0,1)) (-8,5) := by
      rw [walk_nat]
      exact ⟨by simpa using hit,plus⟩
    have e := (walk_mod 6).mpr h
    rw [← walk_add] at e
    exact Or.inl ((ret_iff m _).mp e)
  · have h : EqMod m (walk (s+6) (0,1)) (walk 6 (minus (0,1))) := by
      rw [walk_nat]
      change EqMod m _ (-8,-13)
      exact ⟨by simpa using hit,by simpa using neg⟩
    rw [walk_add] at h
    have half := (walk_mod 6).mp h
    have e := (walk_mod s).mpr half
    rw [walk_minus] at e
    have both := eq_trans e (minus_mod half)
    rw [← walk_add] at both
    apply Or.inr
    rw [Nat.two_mul]
    exact (ret_iff m _).mp (by simpa [minus] using both)


private theorem cancel_power (p a : Int) (nz : p ≠ 0)
    (prime : ∀ x y : Int, p ∣ x*y → p ∣ x ∨ p ∣ y) (unit : ¬p ∣ a)
    (e : Nat) (b : Int) (h : p^e ∣ a*b) : p^e ∣ b := by
  induction e generalizing b with
  | zero => simp
  | succ e ih =>
    obtain ⟨k,hk⟩ := h
    rw [Int.pow_succ] at hk
    have hb := (prime a b ⟨p^e*k, by rw [hk]; ac_rfl⟩).resolve_left unit
    obtain ⟨w,rfl⟩ := hb
    have hcancel : a*w = p^e*k := Int.eq_of_mul_eq_mul_left nz (by
      calc p*(a*w) = a*(p*w) := by ac_rfl
           _ = _ := hk
           _ = _ := by ac_rfl)
    obtain ⟨v,hv⟩ := ih w ⟨k,hcancel⟩
    exact ⟨v,by rw [hv,Int.pow_succ]; ac_rfl⟩

/-- For each prime power dividing an odd candidate, away from 2 and 3, one of
    the two explicit times is a period. The prime hypothesis is Euclid's lemma. -/
theorem prime_power_returns (p e n : Nat) (nz : (p:Int) ≠ 0)
    (prime : ∀ x y : Int, (p:Int) ∣ x*y → (p:Int) ∣ x ∨ (p:Int) ∣ y)
    (away : ¬ (p:Int) ∣ 18) (divides : p^e ∣ n)
    (odd : n%2=1) (hit : n ∣ (pair (n+7)).1+8) :
    Returns (p^e) (n+13) ∨ Returns (p^e) (2*(n+1)) := by
  let z := ((pair (n+7)).2:Int)
  have iq := Int.ofNat_dvd.mpr divides
  have factors := Int.dvd_trans iq (root_constraint n odd hit)
  have ihit := Int.ofNat_dvd.mpr (Nat.dvd_trans divides hit)
  rw [Int.natCast_add] at ihit
  have roots : (↑(p^e):Int) ∣ z-5 ∨ (↑(p^e):Int) ∣ z+13 := by
    rw [Int.natCast_pow] at factors ⊢
    change (p:Int)^e ∣ (z-5)*(z+13) at factors
    by_cases h : (p:Int) ∣ z-5
    · have h' : ¬ (p:Int) ∣ z+13 := by
        intro hh
        have diff := Int.dvd_sub hh h
        rw [show z+13-(z-5)=18 by omega] at diff
        exact away diff
      rw [Int.mul_comm] at factors
      exact Or.inl (cancel_power _ _ nz prime h' e _ factors)
    · exact Or.inr (cancel_power _ _ nz prime h e _ factors)
  exact phase_returns (p^e) (n+1) ihit roots

end A214791PrimePowers
