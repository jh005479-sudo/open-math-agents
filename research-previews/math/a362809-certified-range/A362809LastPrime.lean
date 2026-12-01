import A362809ComponentProof

namespace A362809LastPrime
open ArithmeticFunction Finset

/-- A complete test for extending a coprime cofactor by a prime power in A063906.
The right side determines the power from the prime and the cofactor alone. -/
theorem prime_power_test (u p e : ℕ) (hu : 0 < u) (hp : p.Prime) (cop : u.Coprime p) :
    2 * sigma 1 (u * p^e) = 3 * (u * p^e + 1) ↔
      3*u*(p-1) < 2*sigma 1 u*p ∧
      (2*sigma 1 u*p - 3*u*(p-1)) * p^e = 2*sigma 1 u + 3*(p-1) := by
  let S := sigma 1 u
  let Q := sigma 1 (p^e)
  have hgeom : Q*(p-1)+1 = p^e*p := by
    dsimp [Q]
    rw [sigma_one_apply_prime_pow hp]
    simpa [pow_succ] using A362809Obstruction.geom p hp.one_lt.le e
  have factor : (2*S*Q)*(p-1)+2*S = (2*S*p)*p^e := by
    calc _ = 2*S*(Q*(p-1)+1) := by ring
         _ = _ := by rw [hgeom]; ring
  rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right e)]
  change 2*(S*Q) = 3*(u*p^e+1) ↔ _
  have hp1 : 0 < p-1 := by have := hp.one_lt; omega
  have spos : 0 < S := sigma_pos 1 u hu.ne'
  constructor
  · intro h
    have eq : (2*S*p)*p^e = (3*u*(p-1))*p^e + 2*S+3*(p-1) := by
      calc _ = (2*(S*Q))*(p-1)+2*S := by simpa [mul_assoc] using factor.symm
           _ = _ := by rw [h]; ring
    have lt : 3*u*(p-1) < 2*S*p := Nat.lt_of_mul_lt_mul_right (by omega : (3*u*(p-1))*p^e < (2*S*p)*p^e)
    refine ⟨lt, ?_⟩
    change (2*S*p-3*u*(p-1))*p^e = _
    rw [Nat.sub_mul]
    change (2*S*p)*p^e - (3*u*(p-1))*p^e = 2*S + 3*(p-1)
    omega
  · rintro ⟨lt,eq⟩
    change 3*u*(p-1)<2*S*p at lt
    change (2*S*p-3*u*(p-1))*p^e = 2*S+3*(p-1) at eq
    have le := Nat.mul_le_mul_right (p^e) lt.le
    rw [Nat.sub_mul] at eq
    apply Nat.eq_of_mul_eq_mul_right hp1
    calc (2*(S*Q))*(p-1) = (2*S*Q)*(p-1) := by ring
         _ = (3*u*(p-1))*p^e + 3*(p-1) := by omega
         _ = (3*(u*p^e+1))*(p-1) := by ring

/-- With the cofactor and remaining prime fixed, at most one exponent can solve the equation. -/
theorem unique_exponent (u p e f : ℕ) (hu : 0<u) (hp : p.Prime) (cop : u.Coprime p)
    (he : 2*sigma 1 (u*p^e)=3*(u*p^e+1)) (hf : 2*sigma 1 (u*p^f)=3*(u*p^f+1)) : e=f := by
  obtain ⟨lt, h⟩ := (prime_power_test u p e hu hp cop).mp he
  obtain ⟨_, h'⟩ := (prime_power_test u p f hu hp cop).mp hf
  have powers := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt lt) (h.trans h'.symm)
  exact (Nat.pow_right_injective hp.one_lt) powers

/-- For a prime occurring exactly once, the cofactor determines that prime explicitly. -/
theorem one_prime_test (u p : ℕ) (hu : 1 < u) (hp : p.Prime) (cop : u.Coprime p) :
    2*sigma 1 (u*p)=3*(u*p+1) ↔
    2*sigma 1 u<3*u ∧ (3*u-2*sigma 1 u)*(p+1)=3*(u-1) := by
  have hprime : sigma 1 p=p+1 := by
    simpa [sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i := 1) hp
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,hprime]
  let S := sigma 1 u
  change 2*(S*(p+1))=3*(u*p+1) ↔ 2*S<3*u ∧ (3*u-2*S)*(p+1)=3*(u-1)
  have aux : 3*u*(p+1)=3*(u*p+1)+3*(u-1) := by
    rw [Nat.mul_sub_left_distrib]; have hle : 3 ≤ 3*u := by omega
    calc 3*u*(p+1) = 3*(u*p+1)+(3*u-3) := by
           have h : 3*(u*p+1)+3*u = 3*u*(p+1)+3 := by ring
           omega
         _ = _ := by simp
  have fact : 2*(S*(p+1))=(2*S)*(p+1) := by ring
  rw [fact]
  constructor
  · intro h
    have lt := Nat.lt_of_mul_lt_mul_right (show (2*S)*(p+1)<(3*u)*(p+1) by omega)
    refine ⟨lt,?_⟩
    rw [Nat.sub_mul]
    omega
  · rintro ⟨lt,eq⟩
    have hle := Nat.mul_le_mul_right (p+1) lt.le
    rw [Nat.sub_mul] at eq
    omega

/-- The remaining prime must divide a fixed nonzero odd integer. For positive
exponents this gives a finite candidate set even before a search cutoff. -/
theorem candidate_prime (u p e : ℕ) (hu : 0<u) (hp : p.Prime) (cop : u.Coprime p)
    (he : 0<e) (sol : 2*sigma 1 (u*p^e)=3*(u*p^e+1)) :
    (p : ℤ) ∣ 2*(sigma 1 u : ℤ)-3 := by
  obtain ⟨j,rfl⟩ : ∃ j, e=j+1 := ⟨e-1,by omega⟩
  obtain ⟨lt,eq⟩ := (prime_power_test u p (j+1) hu hp cop).mp sol
  let c := 2*sigma 1 u*p-3*u*(p-1)
  change c*p^(j+1)=2*sigma 1 u+3*(p-1) at eq
  have ep : 1 ≤ p := hp.one_lt.le
  have Z := congrArg (fun x : ℕ => (x : ℤ)) eq
  push_cast [Nat.cast_sub ep] at Z
  refine ⟨(c : ℤ)*(p:ℤ)^j-3,?_⟩
  rw [pow_succ] at Z
  linarith [show (p : ℤ)*((c : ℤ)*p^j-3) = (c : ℤ)*(p^j*p)-3*p by ring]

end A362809LastPrime
