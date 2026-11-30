import OMAStatements.S_mo_508114

/-!
# Common exponents and square terms in prime-power triples

MathOverflow 508114 asks whether infinitely many primitive triples x+y=z consist entirely of prime powers. This reduction classifies two potentially infinite families of exceptions and proves an equivalence with the remaining infinitude problem.

1. If the two odd terms can both be written as d-th powers for any common exponent d≥2, the only triples, up to exchanging summands, are 9+16=25 and 49+32=81. The classification for shared odd exponents uses the fact that the odd-power difference has an odd cofactor; a power of two forces that cofactor to be one. The square case reduces to simultaneous prime powers 2^k−1 and 2^k+1, forcing k=2 or 3 by coprime factorization and the 3-adic lifting-the-exponent lemma.
2. If the result and at least one summand are squares, the complete list up to exchanging summands is 4+5=9, 7+9=16, 9+16=25, 17+64=81, and 32+49=81. For opposite-parity square roots, factoring their difference of squares shows the roots must be consecutive, leading to the adjacent Fermat/Mersenne neighbor tests.
3. Thus either exception forces z≤81. Removing the finite cube leaves an equivalent infinitude problem. The residual set contains 2+101=103, discharging the seed hypothesis H1. Only H2, existence of a residual triple with larger sum after every residual triple, remains open.

The unrestricted infinitude remains open. Original question https://mathoverflow.net/questions/508114/sum-of-two-prime-powers-equals-a-third . The proof uses pinned Mathlib's lifting-the-exponent theorem. We make no claim of historical priority for the elementary classifications.
-/

namespace OMA.MO508114

/-- A prime divisor identifies the base of a number known to be a prime power. -/
theorem identified_prime_power {n p : ℕ} (h : IsPrimePow n) (hp : p.Prime) (hd : p ∣ n) :
    ∃ e, 0 < e ∧ n = p ^ e := by
  obtain ⟨q,e,hq,he,rfl⟩ := (isPrimePow_nat_iff n).1 h
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  exact ⟨e, he, by rw [heq]⟩

theorem exponential_dominates_three {k : ℕ} (hk : 4 ≤ k) : 3*k < 2^k+1 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

/-- For odd k the 3-adic lifting theorem bounds a prime power 2^k+1 by 3k. -/
theorem odd_fermat_neighbor {k : ℕ} (hk : Odd k) (hf : IsPrimePow (2^k+1 : ℕ)) :
    k = 1 ∨ k = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hl := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide)
    (by decide) (by decide) hk
  simp only [one_pow] at hl
  have h3 : 3 ∣ (2^k+1 : ℕ) := by
    simpa only [one_pow] using (hk.nat_add_dvd_pow_add_pow 2 1)
  obtain ⟨e,he,h⟩ := identified_prime_power hf (by decide : Nat.Prime 3) h3
  rw [h, padicValNat.prime_pow] at hl
  have self : padicValNat 3 (2+1) = 1 := padicValNat.self (by decide)
  rw [self] at hl
  have hkpos : 0 < k := by obtain ⟨j,hj⟩ := hk; omega
  have hbound : 3 ^ padicValNat 3 k ≤ k := Nat.le_of_dvd hkpos pow_padicValNat_dvd
  have hbound' : 2^k+1 ≤ 3*k := by
    rw [h,hl,pow_add]; simpa using Nat.mul_le_mul_left 3 hbound
  have hsmall : k < 4 := by by_contra! hbig; exact (exponential_dominates_three hbig).not_ge hbound'
  obtain ⟨j,hj⟩ := hk
  omega

/-- No product of coprime integers greater than one is a prime power. -/
theorem coprime_factors {x y : ℕ} (hc : x.Coprime y) (hp : IsPrimePow (x*y)) :
    x = 1 ∨ y = 1 := by
  have h := (hc.isPrimePow_dvd_mul hp).mp (dvd_refl (x*y))
  have hx : 0 < x := Nat.pos_of_mul_pos_right hp.pos
  have hy : 0 < y := Nat.pos_of_mul_pos_left hp.pos
  rcases h with h|h
  · right; have := Nat.le_of_dvd hx h; nlinarith
  · left; have := Nat.le_of_dvd hy h; nlinarith

/-- The only even positive exponent for which 2^k-1 is a prime power is 2. -/
theorem even_mersenne_neighbor {k : ℕ} (hk : Even k) (hp : IsPrimePow (2^k-1 : ℕ)) :
    k = 2 := by
  obtain ⟨j,rfl⟩ := hk
  by_cases hzero : j = 0
  · subst j; exact (hp.ne_zero (by norm_num)).elim
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  let t := 2^(r+1)
  have he : 2 ∣ t := by dsimp [t]; rw [pow_succ]; exact dvd_mul_left _ _
  have ht : 2 ≤ t := Nat.le_of_dvd (by positivity) he
  have hfac : 2 ^ (r+1+(r+1)) - 1 = (t-1)*(t+1) := by
    rw [pow_add]
    change t*t-1=(t-1)*(t+1)
    have hpred : t-1+1=t := by omega
    have hsq : 1 ≤ t*t := by nlinarith
    have htid : (t-1)*(t+1)+1=t*t := by nlinarith [congrArg (· * (t+1)) hpred]
    omega
  rw [hfac] at hp
  have hc : (t-1).Coprime (t+1) := by
    rw [show t+1 = 2+(t-1) by omega,Nat.coprime_add_self_right]
    exact Nat.coprime_two_right.mpr (by rw [Nat.odd_iff]; omega)
  rcases coprime_factors hc hp with h|h
  · have ht2 : t = 2 := by omega
    have hh : r+1 = 1 := Nat.pow_right_injective (a:=2) (by decide) (by simpa [t] using ht2)
    omega
  · omega

theorem simultaneous_neighbors {k : ℕ} (hm : IsPrimePow (2^k-1 : ℕ))
    (hp : IsPrimePow (2^k+1 : ℕ)) : k = 2 ∨ k = 3 := by
  rcases Nat.even_or_odd k with e|o
  · exact Or.inl (even_mersenne_neighbor e hm)
  · rcases odd_fermat_neighbor o hp with rfl|h
    · exact (hm.ne_one (by decide)).elim
    · exact Or.inr h

end OMA.MO508114

namespace OMA.MO508114

theorem four_dvd_large_two_power {n a : ℕ} (h : n ∣ 2^a) (hg : 2 < n) : 4 ∣ n := by
  obtain ⟨e,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  have he : 2 ≤ e := by
    by_contra! small
    interval_cases e <;> norm_num at hg
  exact pow_dvd_pow 2 he

theorem square_difference {u v a : ℕ} (h : u^2+2^a=v^2) :
    u < v ∧ (v-u)*(v+u)=2^a := by
  have hp : 0 < 2^a := by positivity
  have huv : u < v := by by_contra! bad; nlinarith [Nat.pow_le_pow_left bad 2]
  refine ⟨huv,?_⟩
  have hv : v-u+u=v := by omega
  nlinarith [congrArg (· * (v+u)) hv]

/-- The only two squares of odd prime powers that differ by a power of two. -/
theorem odd_square_gap {u v a : ℕ} (hu : Odd u) (hv : Odd v)
    (hpu : IsPrimePow u) (hpv : IsPrimePow v) (h : u^2+2^a=v^2) :
    (u=3 ∧ v=5 ∧ a=4) ∨ (u=7 ∧ v=9 ∧ a=5) := by
  obtain ⟨hlt,hprod⟩ := square_difference h
  have hd : v-u ∣ 2^a := hprod ▸ dvd_mul_right _ _
  have hs : v+u ∣ 2^a := hprod ▸ dvd_mul_left _ _
  have hug := hpu.two_le
  have hg : 2 < v+u := by omega
  have four := four_dvd_large_two_power hs hg
  have diff : v-u=2 := by
    obtain ⟨b,hb⟩ := hu
    obtain ⟨c,hc⟩ := hv
    by_contra ne
    have hh : 2 < v-u := by omega
    have := four_dvd_large_two_power hd hh
    omega
  obtain ⟨e,_,hsum⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hs
  cases e with
  | zero => simp at hsum; omega
  | succ k =>
    rw [pow_succ] at hsum
    have ux : 2^k-1=u := by omega
    have vx : 2^k+1=v := by omega
    have hm : IsPrimePow (2^k-1 : ℕ) := ux ▸ hpu
    have hf : IsPrimePow (2^k+1 : ℕ) := vx ▸ hpv
    rcases simultaneous_neighbors hm hf with rfl|rfl
    · norm_num at ux vx
      left; refine ⟨by omega, by omega, Nat.pow_right_injective (a:=2) (by decide) ?_⟩
      norm_num; nlinarith
    · norm_num at ux vx
      right; refine ⟨by omega, by omega, Nat.pow_right_injective (a:=2) (by decide) ?_⟩
      norm_num; nlinarith

end OMA.MO508114

namespace OMA.MO508114

/-- At an odd exponent, the difference of odd integer powers has an odd cofactor.
The second base may be negative, covering sums of odd powers as well. -/
theorem odd_cofactor {v u : ℤ} (hv : Odd v) (hu : Odd u) {d : ℕ} (hd : Odd d) :
    ∃ q : ℤ, Odd q ∧ v^d-u^d=(v-u)*q := by
  obtain ⟨j,rfl⟩ := hd
  induction j with
  | zero => exact ⟨1,by decide,by ring⟩
  | succ j ih =>
    obtain ⟨q,hq,eq⟩ := ih
    refine ⟨v^2*q+u^(2*j+1)*(v+u), ?_, ?_⟩
    · exact (hv.pow.mul hq).add_even ((hv.add_odd hu).mul_left _)
    · rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add, pow_add]
      linear_combination v^2*eq

theorem odd_power_two_difference {v u : ℤ} (hv : Odd v) (hu : Odd u) {d a : ℕ}
    (hd : Odd d) (hpos : u<v) (he : v^d-u^d=2^a) : (2:ℤ)^a=v-u := by
  obtain ⟨q,hq,eq⟩ := odd_cofactor hv hu hd
  rw [he] at eq
  have hpow : (0:ℤ)<2^a := by positivity
  have hp : 0 ≤ q := by by_contra! bad; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hpos.le) bad.le]
  lift q to ℕ using hp
  have hdvd : (q:ℤ) ∣ 2^a := ⟨v-u,by linarith only [eq, mul_comm (v-u) (q:ℤ)]⟩
  have hnat : q ∣ 2^a := by exact_mod_cast hdvd
  obtain ⟨e,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hnat
  cases e with
  | zero => simpa using eq
  | succ e =>
    simp only [pow_succ,Nat.cast_mul,Nat.cast_ofNat] at hq
    obtain ⟨t,ht⟩ := hq; omega

/-- Positive integer powers of adjacent or more distant bases increase their separation. -/
theorem separation_of_powers {v u d : ℕ} (hu : 1 ≤ u) (huv : u<v) (hd : 2 ≤ d) :
    v-u < v^d-u^d := by
  induction d,hd using Nat.le_induction with
  | base =>
    have h := Nat.sub_add_cancel huv.le
    have hg : u^2 ≤ v^2 := Nat.pow_le_pow_left huv.le _
    have hs := Nat.sub_add_cancel hg
    nlinarith [mul_le_mul_of_nonneg_right (show u+1 ≤ v by omega) (show 0 ≤ v-u by omega),
      congrArg (· * (v+u)) h]
  | succ n hn ih =>
    have hg := Nat.pow_le_pow_left huv.le n
    have hs := Nat.sub_add_cancel hg
    have hv : 0 < v^n := pow_pos (by omega) _
    have h0 : 0 < u^n := pow_pos hu _
    rw [pow_succ, pow_succ]
    have hmul : (u^n)*u ≤ (v^n)*v := Nat.mul_le_mul hg huv.le
    have hp := Nat.sub_add_cancel hmul
    nlinarith [Nat.mul_le_mul hg (show u-1 ≤ v-1 by omega),
      congrArg (fun t => (v^n)*t) (Nat.sub_add_cancel (show 1≤v by omega)),
      congrArg (fun t => (u^n)*t) (Nat.sub_add_cancel hu)]

theorem no_odd_power_difference {u v d a : ℕ} (hu : Odd u) (hv : Odd v)
    (hd : Odd d) (hd' : 2 ≤ d) (h : u^d+2^a=v^d) : False := by
  have hpos : 0 < (2:ℕ)^a := by positivity
  have huv : u < v := by by_contra! bad; have := Nat.pow_le_pow_left bad d; omega
  have he : (v:ℤ)^d-(u:ℤ)^d=2^a := by
    have hh : (u:ℤ)^d+2^a=(v:ℤ)^d := by exact_mod_cast h
    linarith
  have eqn := odd_power_two_difference (show Odd (v:ℤ) by exact_mod_cast hv)
    (show Odd (u:ℤ) by exact_mod_cast hu) hd (by exact_mod_cast huv) he
  have sep := separation_of_powers (u:=u) (by have := hu.pos; omega) huv hd'
  have vrel : (2:ℕ)^a + u = v := by exact_mod_cast (show (2:ℤ)^a + u = v by linarith)
  omega

theorem no_odd_power_sum {u v d a : ℕ} (hu : Odd u) (hv : Odd v) (hu' : 2 ≤ u)
    (hd : Odd d) (hd' : 2 ≤ d) (h : u^d+v^d=2^a) : False := by
  have hvpos : 0 < v := hv.pos
  have he : (v:ℤ)^d-(-(u:ℤ))^d=2^a := by
    rw [hd.neg_pow]; have hh : (u:ℤ)^d+(v:ℤ)^d=2^a := by exact_mod_cast h
    linarith
  have e := odd_power_two_difference (show Odd (v:ℤ) by exact_mod_cast hv)
    (show Odd (-(u:ℤ)) from (show Odd (u:ℤ) by exact_mod_cast hu).neg)
    hd (by omega) he
  have hu₂ : u < u^d := by
    calc
      u = u^1 := by simp
      _ < u^d := Nat.pow_lt_pow_right (by omega) hd'
  have hv₂ : v ≤ v^d := by simpa using (Nat.pow_le_pow_right hvpos (show 1≤d by omega))
  have vrel : (2:ℕ)^a = v+u := by exact_mod_cast (show (2:ℤ)^a = v+u by linarith)
  omega

end OMA.MO508114

namespace OMA.MO508114

/-- Two entries can be written as powers to the same nontrivial exponent. -/
private def shared (x y : ℕ) : Prop := ∃ d u v : ℕ, 2 ≤ d ∧ x=u^d ∧ y=v^d

theorem odd_summand_result {x y z : ℕ} (hx : Odd x) (hz : Odd z)
    (px : IsPrimePow x) (py : IsPrimePow y) (pz : IsPrimePow z) (sum : x+y=z)
    (hs : shared x z) :
    (x=9 ∧ y=16 ∧ z=25) ∨ (x=49 ∧ y=32 ∧ z=81) := by
  obtain ⟨d,u,v,hd,rfl,rfl⟩ := hs
  have hu := (Nat.odd_pow_iff (by omega)).mp hx
  have hv := (Nat.odd_pow_iff (by omega)).mp hz
  have hy : 2 ∣ y := by rw [Nat.odd_iff] at hx hz; omega
  obtain ⟨a,_,rfl⟩ := identified_prime_power py Nat.prime_two hy
  rcases Nat.even_or_odd d with even|odd
  · obtain ⟨j,rfl⟩ := even
    have he (t : ℕ) : t^(j+j)=(t^j)^2 := by rw [pow_add,pow_two]
    rw [he] at px pz hx hz
    rw [he,he v] at sum ⊢
    have out := odd_square_gap ((Nat.odd_pow_iff (by decide : 2≠0)).mp hx)
      ((Nat.odd_pow_iff (by decide : 2≠0)).mp hz)
      ((isPrimePow_pow_iff (by decide : 2≠0)).mp px)
      ((isPrimePow_pow_iff (by decide : 2≠0)).mp pz) sum
    rcases out with ⟨h₁,h₂,rfl⟩|⟨h₁,h₂,rfl⟩ <;> simp [h₁,h₂]
  · exact (no_odd_power_difference hu hv odd hd sum).elim

theorem odd_square_mod_four {u : ℕ} (h : Odd u) : u^2 % 4 = 1 := by
  obtain ⟨j,rfl⟩ := h
  rw [show (2*j+1)^2 = 4*(j^2+j)+1 by ring]; omega

theorem odd_summands {x y z : ℕ} (hx : Odd x) (hy : Odd y)
    (px : IsPrimePow x) (py : IsPrimePow y) (pz : IsPrimePow z) (sum : x+y=z) :
    ¬ shared x y := by
  rintro ⟨d,u,v,hd,rfl,rfl⟩
  have hu := (Nat.odd_pow_iff (by omega)).mp hx
  have hv := (Nat.odd_pow_iff (by omega)).mp hy
  have hu' := ((isPrimePow_pow_iff (by omega : d≠0)).mp px).two_le
  have hz : 2 ∣ z := by rw [Nat.odd_iff] at hx hy; omega
  obtain ⟨a,_,rfl⟩ := identified_prime_power pz Nat.prime_two hz
  rcases Nat.even_or_odd d with even|odd
  · obtain ⟨j,rfl⟩ := even
    have he (t : ℕ) : t^(j+j)=(t^j)^2 := by rw [pow_add,pow_two]
    have h₁ := odd_square_mod_four (show Odd (u^j) from hu.pow)
    have h₂ := odd_square_mod_four (show Odd (v^j) from hv.pow)
    have large : 2 < 2^a := by have := px.two_le; have := py.two_le; omega
    have four := four_dvd_large_two_power (dvd_refl (2^a)) large
    rw [he,he v] at sum; omega
  · exact no_odd_power_sum hu hv hu' odd hd sum

/-- The odd terms have a common exponent exactly in the two displayed triples, up to swapping
the summands. Both exceptions are primitive. -/
theorem shared_odd_terms_iff {x y z : ℕ} (px : IsPrimePow x) (py : IsPrimePow y)
    (pz : IsPrimePow z) (sum : x+y=z) :
    ((Odd x ∧ Odd y ∧ shared x y) ∨ (Odd x ∧ Odd z ∧ shared x z) ∨
     (Odd y ∧ Odd z ∧ shared y z)) ↔
    ((x=9 ∧ y=16 ∧ z=25) ∨ (x=49 ∧ y=32 ∧ z=81) ∨
     (y=9 ∧ x=16 ∧ z=25) ∨ (y=49 ∧ x=32 ∧ z=81)) := by
  constructor
  · rintro (⟨hx,hy,h⟩|⟨hx,hz,h⟩|⟨hy,hz,h⟩)
    · exact (odd_summands hx hy px py pz sum h).elim
    · have := odd_summand_result hx hz px py pz sum h; tauto
    · have := odd_summand_result hy hz py px pz (by omega) h; tauto
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨by decide,by decide,2,3,5,by decide,rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨by decide,by decide,2,7,9,by decide,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨by decide,by decide,2,3,5,by decide,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨by decide,by decide,2,7,9,by decide,rfl,rfl⟩)

end OMA.MO508114

namespace OMA.MO508114

theorem odd_divisor_two_power {q a : ℕ} (ho : Odd q) (hd : q ∣ 2^a) : q=1 := by
  obtain ⟨e,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  cases e with
  | zero => rfl
  | succ e => rw [pow_succ] at ho; obtain ⟨t,ht⟩ := ho; omega

/-- If a prime power is the difference between two squares of opposite parity,
and one root is a power of two, the roots are consecutive. -/
theorem consecutive_roots {u v n b : ℕ} (h : u^2+n=v^2) (pn : IsPrimePow n)
    (oddn : Odd n) (two : u=2^b ∨ v=2^b) : v=u+1 := by
  have positive := pn.pos
  have huv : u<v := by by_contra! bad; nlinarith [Nat.pow_le_pow_left bad 2]
  have hv : v-u+u=v := by omega
  have eqn : (v-u)*(v+u)=n := by nlinarith [congrArg (· * (v+u)) hv]
  have oddf : Odd (v-u) := (Nat.odd_mul.mp (eqn ▸ oddn)).1
  let g := (v-u).gcd (v+u)
  have gd : g ∣ v-u := Nat.gcd_dvd_left _ _
  have gs : g ∣ v+u := Nat.gcd_dvd_right _ _
  have go : Odd g := by obtain ⟨c,hc⟩ := gd; rw [hc] at oddf; exact (Nat.odd_mul.mp oddf).1
  have hdiv : g ∣ 2^(b+1) := by
    rcases two with e|e
    · have diff := Nat.dvd_sub gs gd
      rwa [show v+u-(v-u)=2^(b+1) by rw [pow_succ,← e]; omega] at diff
    · have add := dvd_add gs gd
      rwa [show v+u+(v-u)=2^(b+1) by rw [pow_succ,← e]; omega] at add
  have hg : (v-u).Coprime (v+u) := odd_divisor_two_power go hdiv
  have hp := coprime_factors hg (eqn ▸ pn)
  rcases hp with h|h <;> omega

theorem consecutive_fermat_neighbors {b : ℕ} (hb : 0<b) (h₁ : IsPrimePow (2^b+1 : ℕ))
    (h₂ : IsPrimePow (2^(b+1)+1 : ℕ)) : b=1 ∨ b=2 ∨ b=3 := by
  rcases Nat.even_or_odd b with e|o
  · have ho : Odd (b+1) := by obtain ⟨j,hj⟩ := e; exact ⟨j,by omega⟩
    have := odd_fermat_neighbor ho h₂; omega
  · have := odd_fermat_neighbor o h₁; omega

theorem consecutive_mersenne_neighbors {b : ℕ} (h₁ : IsPrimePow (2^b-1 : ℕ))
    (h₂ : IsPrimePow (2^(b+1)-1 : ℕ)) : b=2 := by
  rcases Nat.even_or_odd b with e|o
  · exact even_mersenne_neighbor e h₁
  · have he : Even (b+1) := by obtain ⟨j,hj⟩ := o; exact ⟨j+1,by omega⟩
    have eqn := even_mersenne_neighbor he h₂
    have low : b=1 := by omega
    subst b; exact (h₁.ne_one rfl).elim

theorem largest_odd_with_even_square {u v n : ℕ} (h : u^2+n=v^2) (pu : IsPrimePow u)
    (pv : IsPrimePow v) (pn : IsPrimePow n) (evenu : Even u) (oddn : Odd n) :
    (u=2 ∧ n=5 ∧ v=3) ∨ (u=4 ∧ n=9 ∧ v=5) ∨ (u=8 ∧ n=17 ∧ v=9) := by
  obtain ⟨b,hb,rfl⟩ := identified_prime_power pu Nat.prime_two (even_iff_two_dvd.mp evenu)
  have hv := consecutive_roots h pn oddn (Or.inl (rfl : 2^b=2^b))
  rw [hv] at h pv ⊢
  have hn : n=2^(b+1)+1 := by rw [pow_succ]; nlinarith
  rw [hn] at pn ⊢
  rcases consecutive_fermat_neighbors hb pv pn with rfl|rfl|rfl <;> norm_num

theorem largest_even_with_odd_square {u v n : ℕ} (h : u^2+n=v^2) (pu : IsPrimePow u)
    (pv : IsPrimePow v) (pn : IsPrimePow n) (evenv : Even v) (oddn : Odd n) :
    u=3 ∧ n=7 ∧ v=4 := by
  obtain ⟨b,_,rfl⟩ := identified_prime_power pv Nat.prime_two (even_iff_two_dvd.mp evenv)
  have hv := consecutive_roots h pn oddn (Or.inr (rfl : 2^b=2^b))
  have h₁ : 2^b-1=u := by omega
  have h₂ : 2^(b+1)-1=n := by
    rw [hv] at h
    have hh : n=2*u+1 := by nlinarith
    rw [pow_succ,hv]; omega
  have eqn := consecutive_mersenne_neighbors (h₁ ▸ pu) (h₂ ▸ pn)
  subst b; norm_num at h₁ h₂ ⊢; omega

end OMA.MO508114

namespace OMA.MO508114

/-- All oriented cases with the first summand and the sum both square, written without repeats. -/
theorem two_squares_with_sum {x y z : ℕ} (px : IsPrimePow x) (py : IsPrimePow y)
    (pz : IsPrimePow z) (cop : x.Coprime y) (s : x+y=z) (sx : IsSquare x) (sz : IsSquare z) :
    (x,y,z) ∈ ([(4,5,9),(9,7,16),(9,16,25),(16,9,25),(64,17,81),(49,32,81)] :
      List (ℕ × ℕ × ℕ)) := by
  obtain ⟨u,rfl⟩ := (isSquare_iff_exists_sq _).mp sx
  obtain ⟨v,rfl⟩ := (isSquare_iff_exists_sq _).mp sz
  have pu := (isPrimePow_pow_iff (by decide : 2≠0)).mp px
  have pv := (isPrimePow_pow_iff (by decide : 2≠0)).mp pz
  rcases Nat.even_or_odd u with eu|ou
  · have e₂ : 2 ∣ u^2 := (even_iff_two_dvd.mp eu).trans (dvd_pow_self _ (by decide))
    have oy : Odd y := by
      by_contra notodd
      have ey := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp notodd)
      have h := Nat.dvd_gcd e₂ ey
      rw [show (u^2).gcd y=1 from cop] at h
      exact (by decide : ¬2∣1) h
    have cases := largest_odd_with_even_square s pu pv py eu oy
    rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
  · rcases Nat.even_or_odd v with ev|ov
    · have oy : Odd y := by
        have ex : Odd (u^2) := ou.pow
        have ez : 2 ∣ v^2 := (even_iff_two_dvd.mp ev).trans (dvd_pow_self _ (by decide))
        rw [Nat.odd_iff] at ex ⊢; omega
      obtain ⟨rfl,rfl,rfl⟩ := largest_even_with_odd_square s pu pv py ev oy
      decide
    · have sh : shared (u^2) (v^2) := ⟨2,u,v,by decide,rfl,rfl⟩
      rcases odd_summand_result ou.pow ov.pow px py pz s sh with ⟨h₁,rfl,h₂⟩|⟨h₁,rfl,h₂⟩ <;>
        rw [h₁,h₂] <;> decide

end OMA.MO508114

namespace OMA.R_mo_508114_R1
open OMA.MO508114

private def original (t : ℕ × ℕ × ℕ) : Prop := IsPrimePow t.1 ∧ IsPrimePow t.2.1 ∧
  IsPrimePow t.2.2 ∧ t.1+t.2.1=t.2.2 ∧ Nat.gcd t.1 t.2.1=1

private def exceptional (x y z : ℕ) : Prop :=
  ((Odd x ∧ Odd y ∧ shared x y) ∨ (Odd x ∧ Odd z ∧ shared x z) ∨
   (Odd y ∧ Odd z ∧ shared y z)) ∨ ((IsSquare x ∨ IsSquare y) ∧ IsSquare z)

private def residual : Set (ℕ × ℕ × ℕ) := {t | original t ∧ ¬exceptional t.1 t.2.1 t.2.2}

/-- A starting triple outside the classified exceptions, explicitly exhibited below. -/
def H1 : Prop := residual.Nonempty

/-- Each residual primitive triple admits a residual triple with a strictly greater sum. -/
def H2 : Prop := ∀ t ∈ residual, ∃ w ∈ residual, t.2.2 < w.2.2

theorem bounded_exceptions {x y z : ℕ} (p : original (x,y,z)) (h : exceptional x y z) : z ≤ 81 := by
  obtain ⟨px,py,pz,s,cop⟩ := p
  change IsPrimePow x at px
  change IsPrimePow y at py
  change IsPrimePow z at pz
  change x.Coprime y at cop
  change x+y=z at s
  rcases h with h|⟨hs,hz⟩
  · have := (shared_odd_terms_iff px py pz s).mp h; omega
  · have bound {a b c : ℕ} (h : (a,b,c) ∈ ([(4,5,9),(9,7,16),(9,16,25),(16,9,25),(64,17,81),(49,32,81)] : List (ℕ × ℕ × ℕ))) : c≤81 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h; omega
    rcases hs with hx|hy
    · exact bound (two_squares_with_sum px py pz cop s hx hz)
    · exact bound (two_squares_with_sum py px pz (Nat.Coprime.symm cop) (by omega) hy hz)

theorem residual_infinite (h : type_of% @OMA.S_mo_508114.main) : residual.Infinite := by
  let cube := (Set.Iic (81:ℕ)) ×ˢ ((Set.Iic (81:ℕ)) ×ˢ (Set.Iic (81:ℕ)))
  have finite : cube.Finite := (Set.finite_Iic _).prod ((Set.finite_Iic _).prod (Set.finite_Iic _))
  change {t | original t}.Infinite at h
  apply (h.sdiff finite).mono
  rintro ⟨x,y,z⟩ ⟨hp,out⟩
  refine ⟨hp,fun bad => out ?_⟩
  have hle := bounded_exceptions hp bad
  have hs : x+y=z := hp.2.2.2.1
  exact ⟨by change x≤81; omega,by change y≤81; omega,hle⟩

theorem seed : H1 := by
  have good : original (2,101,103) := ⟨Nat.prime_two.isPrimePow,
    (by decide : Nat.Prime 101).isPrimePow,(by decide : Nat.Prime 103).isPrimePow,rfl,by decide⟩
  exact ⟨(2,101,103),good,fun bad => (by decide : ¬103≤81) (bounded_exceptions good bad)⟩

theorem necessary (h : type_of% @OMA.S_mo_508114.main) : H2 := by
  intro t _
  by_contra! none
  have inf := residual_infinite h
  let box := (Set.Iic t.2.2) ×ˢ ((Set.Iic t.2.2) ×ˢ (Set.Iic t.2.2))
  have f : box.Finite := (Set.finite_Iic _).prod ((Set.finite_Iic _).prod (Set.finite_Iic _))
  apply inf (f.subset ?_)
  rintro ⟨x,y,z⟩ hp
  have hl : z≤t.2.2 := none _ hp
  have hs : x+y=z := hp.1.2.2.2.1
  exact ⟨by change x≤t.2.2; omega,by change y≤t.2.2; omega,hl⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_508114.main := by
  intro h₁ h₂
  have inf : residual.Infinite := by
    intro finite
    obtain ⟨t,ht,top⟩ := Set.exists_max_image residual (fun t => t.2.2) finite h₁
    obtain ⟨w,hw,larger⟩ := h₂ t ht
    exact larger.not_ge (top _ hw)
  exact inf.mono fun _ ht => ht.1

end OMA.R_mo_508114_R1
