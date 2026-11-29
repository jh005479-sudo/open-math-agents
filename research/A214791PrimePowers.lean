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

Lean checks the prime-power exclusion and the unchanged-return theorem. For
the lifting step it expands the Fibonacci recurrence after rT steps. If r
already gives a return modulo d = p^j and T gives a return modulo p*d,
the first-order term at rT is T times the error at r modulo d². Since T
is coprime to p and p divides d, the error at r vanishes modulo p*d.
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


/-- The two columns of the Fibonacci transfer matrix are determined by its
    second column. This identity works over the integers without reduction. -/
private theorem walk_formula (r : Nat) (v : Int × Int) :
    walk r v =
      ((((pair r).2:Int) - (pair r).1)*v.1 + (pair r).1*v.2,
       ((pair r).1:Int)*v.1 + (pair r).2*v.2) := by
  induction r with
  | zero => simp [walk,pair]
  | succ r ih =>
    simp only [walk,next,ih,pair,Int.natCast_add]
    apply Prod.ext <;> dsimp <;> grind

/-- First-order expansion of a power of a matrix congruent to the identity.
    Both discarded coordinates are explicitly multiples of d². -/
private theorem linearized (r : Nat) (d u v : Int)
    (ha : ((pair r).1:Int) = d*u) (hb : ((pair r).2:Int) = 1+d*v) (t : Nat) :
    ∃ c b : Int, ((pair (r*t)).1:Int) = (t:Int)*d*u + d*d*c ∧
      ((pair (r*t)).2:Int) = 1+(t:Int)*d*v+d*d*b := by
  induction t with
  | zero => exact ⟨0,0,by simp [pair],by simp [pair]⟩
  | succ t ih =>
    obtain ⟨c,b,hc,hb'⟩ := ih
    have h := walk_add (r*t) r (0,1)
    rw [walk_nat,walk_nat,walk_formula,ha,hb,hc,hb'] at h
    refine ⟨c+(v-u)*((t:Int)*u+d*c)+u*((t:Int)*v+d*b),
      b+u*((t:Int)*u+d*c)+v*((t:Int)*v+d*b), ?_, ?_⟩
    · have h' := congrArg Prod.fst h
      dsimp at h'
      rw [Nat.mul_succ,Int.natCast_succ,h']
      grind
    · have h' := congrArg Prod.snd h
      dsimp at h'
      rw [Nat.mul_succ,Int.natCast_succ,h']
      grind

private theorem returns_multiple {m T : Nat} (h : Returns m T) (r : Nat) :
    Returns m (T*r) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  obtain ⟨c,b,hc,hb⟩ := linearized T m u v hu (by omega) r
  exact ⟨⟨(r:Int)*u+m*c,by grind⟩,⟨(r:Int)*v+m*b,by grind⟩⟩

private theorem reduce_return {m n t : Nat} (dvd : m ∣ n) (h : Returns n t) : Returns m t :=
  ⟨Int.dvd_trans (Int.ofNat_dvd.mpr dvd) h.1, Int.dvd_trans (Int.ofNat_dvd.mpr dvd) h.2⟩

private theorem lift_coordinate {p d T u coeff z : Int} (nz : d ≠ 0)
    (prime : ∀ x y : Int, p ∣ x*y → p ∣ x ∨ p ∣ y) (cop : ¬ p ∣ T)
    (pd : p ∣ d) (dz : p*d ∣ z) (eq : z = T*d*u+d*d*coeff) : p ∣ u := by
  obtain ⟨k,hk⟩ := dz
  obtain ⟨w,hw⟩ := pd
  apply (Or.resolve_left · cop)
  apply prime T u
  refine ⟨k-w*coeff,?_⟩
  apply Int.eq_of_mul_eq_mul_left nz
  calc d*(T*u) = z-d*d*coeff := by rw [eq]; grind
       _ = d*(p*(k-w*coeff)) := by rw [hk,hw]; grind

/-- A return time prime to p at p^e makes every return at p lift unchanged.
    The prime hypothesis is Euclid's lemma for p. -/
theorem lift_return (p e T r : Nat) (pos : 0<p)
    (prime : ∀ x y : Int, (p:Int) ∣ x*y → (p:Int) ∣ x ∨ (p:Int) ∣ y)
    (cop : ¬ (p:Int) ∣ (T:Int)) (high : Returns (p^e) T) (base : Returns p r) :
    Returns (p^e) r := by
  cases e with
  | zero => exact ⟨Int.one_dvd _,Int.one_dvd _⟩
  | succ e =>
    induction e with
    | zero => simpa using base
    | succ e ih =>
      let d := p^(e+1)
      have dd : d ∣ p^(e+1+1) := ⟨p,Nat.pow_succ _ _⟩
      obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih (reduce_return dd high)
      change ((pair r).1:Int) = (d:Int)*u at hu
      change ((pair r).2:Int)-1 = (d:Int)*v at hv
      have nz : (d:Int) ≠ 0 := by
        have hd : 0 < d := Nat.pow_pos pos
        exact Int.natCast_ne_zero_iff_pos.mpr hd
      have pd : (p:Int) ∣ (d:Int) := Int.ofNat_dvd.mpr
        ⟨p^e,by dsimp [d]; rw [Nat.pow_succ,Nat.mul_comm]⟩
      have h := returns_multiple high r
      rw [Nat.mul_comm T r] at h
      obtain ⟨c,b,hc,hb⟩ := linearized r d u v hu (by omega) T
      change (↑(p^(e+1+1)):Int) ∣ _ ∧ (↑(p^(e+1+1)):Int) ∣ _ at h ⊢
      have cast : (↑(p^(e+1+1)):Int) = (p:Int)*d := by
        rw [Nat.pow_succ,Int.natCast_mul,Int.mul_comm]
      rw [cast] at h ⊢
      obtain ⟨k,hk⟩ := lift_coordinate nz prime cop pd h.1 hc
      obtain ⟨w,hw⟩ := lift_coordinate (u:=v) (coeff:=b) nz prime cop pd h.2 (by omega)
      exact ⟨⟨k,by rw [hu,hk]; ac_rfl⟩,⟨w,by rw [hv,hw]; ac_rfl⟩⟩


private theorem equal_states (m i j : Nat) :
    EqMod m (walk i (0,1)) (walk j (0,1)) ↔ state m i = state m j := by
  have coord (x y : Nat) : ((m:Int) ∣ (x:Int)-y) ↔ x%m=y%m := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ← Int.natCast_emod, ← Int.natCast_emod]
    exact Int.ofNat_inj
  simp only [EqMod, walk_nat,state_spec,Prod.mk.injEq,coord]

private theorem bounded_return (p : Nat) (hp : 0<p) :
    ∃ r, 0<r ∧ r≤p*p ∧ Returns p r := by
  let box := (List.range p).flatMap fun a => (List.range p).map (a, ·)
  have size : box.length = p*p := by
    simp [box, List.length_flatMap, List.map_const', List.sum_replicate_nat]
  have inside (i : Nat) : state p i ∈ box := by
    simp only [box,state_spec,List.mem_flatMap,List.mem_map,List.mem_range]
    exact ⟨_,Nat.mod_lt _ hp,_,Nat.mod_lt _ hp,rfl⟩
  suffices dup : ∃ i j, i<j ∧ j≤p*p ∧ state p j=state p i by
    obtain ⟨i,j,lt,le,eq⟩ := dup
    have e := (equal_states p j i).mpr eq
    rw [show j = (j-i)+i by omega,walk_add] at e
    exact ⟨j-i,by omega,by omega,(ret_iff _ _).mp ((walk_mod i).mp e)⟩
  apply Classical.byContradiction
  intro none
  let indices := List.range (p*p+1)
  have nd : (indices.map (state p)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt eq
    exact none ⟨i,j,lt,by have := List.mem_range.mp hj; omega,eq.symm⟩
  have subset : indices.map (state p) ⊆ box := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact inside i
  have bound := nd.length_le_of_subset subset
  simp [indices,size] at bound
  omega

private theorem earlier_hit {n r : Nat} (pos : 0<r) (small : r≤n) (ret : Returns n r)
    (hit : n ∣ (pair (n+7)).1+8) :
    ∃ i, 0<i ∧ i<n+7 ∧ n ∣ (pair i).1+8 := by
  let i := n+7-r
  have back : r+i=n+7 := by dsimp [i]; omega
  have e := shift n r ((equal_states n r 0).mp ((ret_iff n r).mpr ret)) i
  rw [back] at e
  have h := divides_hit (Nat.dvd_refl n) hit
  rw [e, state_spec, Nat.mod_add_mod] at h
  exact ⟨i,by dsimp [i];omega,by dsimp [i];omega,Nat.dvd_of_mod_eq_zero h⟩


private theorem euclid (p : Nat) (divisors : ∀ d, d ∣ p → d=1 ∨ d=p)
    (x y : Int) (h : (p:Int) ∣ x*y) : (p:Int) ∣ x ∨ (p:Int) ∣ y := by
  rw [Int.ofNat_dvd_left,Int.natAbs_mul] at h
  rw [Int.ofNat_dvd_left,Int.ofNat_dvd_left]
  rcases divisors _ (Nat.gcd_dvd_left p x.natAbs) with h1 | h2
  · exact Or.inr ((Nat.coprime_iff_gcd_eq_one.mpr h1).dvd_of_dvd_mul_left h)
  · exact Or.inl (h2 ▸ Nat.gcd_dvd_right p x.natAbs)

private theorem prime_conditions (p : Nat) (hp : 1<p) (ne : ¬ (p=2 ∨ p=3 ∨ p=13))
    (divisors : ∀ d, d ∣ p → d=1 ∨ d=p) :
    p%2=1 ∧ ¬ (p:Int) ∣ 18 ∧ ¬ p ∣ 13 := by
  have odd : p%2=1 := by
    by_cases h : p%2=0
    · rcases divisors 2 (Nat.dvd_of_mod_eq_zero h) with bad|e <;> omega
    · omega
  refine ⟨odd,?_,?_⟩
  · intro h
    have hd : p ∣ 18 := Int.ofNat_dvd.mp h
    have possible := (by decide : ∀ x < 19, x ∣ 18 →
      x=1 ∨ x=2 ∨ x=3 ∨ x=6 ∨ x=9 ∨ x=18) p (by have := Nat.le_of_dvd (by decide) hd; omega) hd
    rcases possible with h|h|h|h|h|h <;> subst p <;> simp_all
    have := divisors 3 (by decide)
    omega
  · intro h
    have := (by decide : ∀ x < 14, x ∣ 13 → x=1 ∨ x=13) p
      (by have := Nat.le_of_dvd (by decide) h; omega) h
    omega

/-- A prime power dividing an odd congruence candidate has the same return
    times as its base prime, provided p is outside {2,3,13}. -/
theorem unchanged_returns (p e n r : Nat) (hp : 1<p)
    (divisors : ∀ d, d ∣ p → d=1 ∨ d=p) (ne : ¬ (p=2 ∨ p=3 ∨ p=13))
    (pd : p ∣ n) (qd : p^e ∣ n) (odd : n%2=1) (hit : n ∣ (pair (n+7)).1+8)
    (base : Returns p r) : Returns (p^e) r := by
  obtain ⟨_,away,not13⟩ := prime_conditions p hp ne divisors
  have prime := euclid p divisors
  rcases prime_power_returns p e n (Int.natCast_ne_zero_iff_pos.mpr (by omega))
    prime away qd odd hit with pos | neg
  · apply lift_return p e (n+13) r (by omega) prime _ pos base
    intro h
    exact not13 ((Nat.dvd_add_iff_right pd).mpr (Int.ofNat_dvd.mp h))
  · apply lift_return p e (2*(n+1)) r (by omega) prime _ neg base
    intro h
    rw [Int.natCast_mul] at h
    rcases prime _ _ h with h2 | h1
    · have := Nat.le_of_dvd (by decide : 0<2) (Int.ofNat_dvd.mp h2)
      omega
    · have := Nat.dvd_one.mp ((Nat.dvd_add_iff_right pd).mpr (Int.ofNat_dvd.mp h1))
      omega

/-- No composite prime power has its first positive Fibonacci hit of −8 at
    index p^e+7. If it is a hit at all, a strictly earlier positive hit exists. -/
theorem prime_power_excluded (p e : Nat) (hp : 1<p) (he : 2≤e)
    (divisors : ∀ d, d ∣ p → d=1 ∨ d=p) (hit : p^e ∣ (pair (p^e+7)).1+8) :
    ∃ i, 0<i ∧ i<p^e+7 ∧ p^e ∣ (pair i).1+8 := by
  by_cases special : p=2 ∨ p=3 ∨ p=13
  · exact False.elim (exception_primes p e special he hit)
  obtain ⟨r,pos,bound,base⟩ := bounded_return p (by omega)
  have pd : p ∣ p^e := by
    obtain ⟨k,rfl⟩ : ∃ k, e=k+1 := ⟨e-1,by omega⟩
    exact ⟨p^k,by rw [Nat.pow_succ,Nat.mul_comm]⟩
  have odd := (prime_conditions p hp special divisors).1
  have lifted := unchanged_returns p e (p^e) r hp divisors special pd (Nat.dvd_refl _)
    (by rw [Nat.pow_mod,odd]; simp) hit base
  apply earlier_hit pos _ lifted hit
  exact Nat.le_trans bound ((show p^2 = p*p by simp [Nat.pow_succ]) ▸
    Nat.pow_le_pow_right (n:=p) (by omega) he)

end A214791PrimePowers
