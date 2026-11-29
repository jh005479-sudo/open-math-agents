import research.A214790SquareCofactors

/-!
# Repeated primes in A214790

At an odd hit at n−7, a prime power dividing n away from 3 or 13
retains the periods of its base prime. This puts an upper bound on the
period modulo n and gives an earlier positive hit.
-/
namespace A214791PrimePowers
private theorem minus_root_constraint (n : Nat) (big : 13≤n) (odd : n%2=1) (hit : n ∣ (pair (n-7)).1+8) :
    let z := ((pair (n-7)).2 : Int)
    (n:Int) ∣ (z-5)*(z+13) := by
  let f := ((pair (n-7)).1 : Int)
  let z := ((pair (n-7)).2 : Int)
  have cass := cassini ((n-7)/2)
  rw [show 2*((n-7)/2)=n-7 by omega] at cass
  change z^2 - f*z - f^2 = 1 at cass
  obtain ⟨u,hu⟩ := hit
  have e : f+8 = (n:Int)*u := by
    change ((pair (n-7)).1 : Int) + (8:Nat) = (n:Int)*(u:Int)
    rw [← Int.natCast_add, ← Int.natCast_mul, hu]
  refine ⟨(u:Int)*(z+f-8),?_⟩
  change (z-5)*(z+13) = _
  calc _ = (f+8)*(z+f-8) := by grind
       _ = _ := by rw [e, Int.mul_assoc]

private theorem minus_power_returns (p e n : Nat) (nz : (p:Int) ≠ 0)
    (prime : ∀ x y : Int, (p:Int) ∣ x*y → (p:Int) ∣ x ∨ (p:Int) ∣ y)
    (away : ¬ (p:Int) ∣ 18) (divides : p^e ∣ n)
    (big : 13≤n) (odd : n%2=1) (hit : n ∣ (pair (n-7)).1+8) :
    Returns (p^e) (n-1) ∨ Returns (p^e) (2*(n-13)) := by
  let z := ((pair (n-7)).2:Int)
  have iq := Int.ofNat_dvd.mpr divides
  have factors := Int.dvd_trans iq (minus_root_constraint n big odd hit)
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
  have idx : (n-13)+6=n-7 := by omega
  have res:=phase_returns (p^e) (n-13) (by rw [idx];exact ihit) (by rw [idx];exact roots)
  rwa [show n-13+12=n-1 by omega] at res
theorem minus_unchanged (p e n r : Nat) (hp : 1<p) (divs : ∀ d,d∣p → d=1 ∨ d=p)
    (ne : ¬(p=2 ∨ p=3 ∨ p=13)) (pd : p∣n) (qd : p^e∣n)
    (big : 13≤n) (odd : n%2=1) (hit : n∣(pair (n-7)).1+8) (base : Returns p r) :
    Returns (p^e) r := by
  obtain ⟨_,away,not13⟩:=prime_conditions p hp ne divs
  have prime:=euclid p divs
  rcases minus_power_returns p e n (Int.natCast_ne_zero_iff_pos.mpr (by omega)) prime away qd big odd hit with plus|neg
  · apply lift_return p e (n-1) r (by omega) prime _ plus base
    intro h
    have d:=Nat.dvd_sub pd (Int.ofNat_dvd.mp h);rw [show n-(n-1)=1 by omega] at d
    have :=Nat.dvd_one.mp d;omega
  · apply lift_return p e (2*(n-13)) r (by omega) prime _ neg base
    intro h
    rw [Int.natCast_mul] at h
    rcases prime _ _ h with h2|h13
    · have p2 : p∣2 := Int.ofNat_dvd.mp h2
      have bd:=Nat.le_of_dvd (by decide : 0<2) p2;omega
    · have d:=Nat.dvd_sub pd (Int.ofNat_dvd.mp h13)
      rw [show n-(n-13)=13 by omega] at d
      exact not13 d

end A214791PrimePowers

namespace A214791TwicePrime
private theorem minus_no_five {n : Nat} (big : 7≤n) (odd : n%2=1) (hit : n∣fib (n-7)+8) : ¬5∣n := by
  intro d
  have z:=terminal_residue d hit (by decide : 0<20) (by decide +kernel)
  have cases : (n-7)%20=8 ∨ (n-7)%20=18 := by omega
  rcases cases with r|r <;> rw [r] at z
  · exact (by decide +kernel : ((A214791PrimePowers.state 5 8).1+8)%5≠0) z
  · exact (by decide +kernel : ((A214791PrimePowers.state 5 18).1+8)%5≠0) z

theorem minus_square_divisor_earlier {p n : Nat} (pr : IsPrimeN p) (away : p≠3 ∧ p≠13)
    (start : 8≤n) (odd : n%2=1) (square : p^2∣n) (hit : n∣fib (n-7)+8) :
    ∃ i,0<i ∧ i<n-7 ∧ n∣fib i+8 := by
  have nz : 0<n := by omega
  have p2 : p∣p^2 := ⟨p,by rw [Nat.pow_succ,Nat.pow_one]⟩
  have pd:=Nat.dvd_trans p2 square
  have no2 : ¬2∣n := by omega
  have oddp : ¬2∣p := fun d=>no2 (Nat.dvd_trans d pd)
  have large : 4<p := by have:=pr.1;omega
  have nf:=minus_no_five (by omega) odd hit
  have p5 : p≠5 := fun e=>nf (e ▸ pd)
  have six : 6≤p := by omega
  have mr:=Nat.le_of_dvd nz square
  have ge:=Nat.mul_le_mul six six
  rw [Nat.pow_succ,Nat.pow_one] at mr
  have big13 : 13≤n := by omega
  obtain ⟨e,m,eq,nd⟩:=peel pr.1 n nz
  have e2 : 2≤e := by
    cases e with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ pd))
    | succ e =>
      cases e with
      | zero =>
        rw [Nat.pow_one] at eq
        rw [eq,show p^2=p*p by rw [Nat.pow_succ,Nat.pow_one]] at square
        exact False.elim (nd (Nat.dvd_of_mul_dvd_mul_left (by omega : 0<p) square))
      | succ e => omega
  have md : m∣n := ⟨p^e,eq.trans (Nat.mul_comm _ _)⟩
  have qd : p^e∣n := ⟨m,eq⟩
  have pm : 0<m := by by_cases z:m=0 <;> simp_all <;> omega
  obtain ⟨u,pu,bu,ru⟩:=base_period pr oddp
  obtain ⟨v,pv,bv,rv⟩:=all_periods m pm (fun d=>no2 (Nat.dvd_trans d md))
  have hit' : n∣(A214791PrimePowers.pair (n-7)).1+8 := by simpa only [pair_ident,fib_power] using hit
  have kept:=A214791PrimePowers.minus_unchanged p e n (4*u) pr.1 pr.2 (by omega) pd qd big13 odd hit' (to_pair_return ru)
  have lift:=from_pair_return (by omega) kept
  have a:=ret_multiple lift v
  have b:=ret_multiple rv u
  rw [Nat.mul_assoc] at a
  rw [show 4*v*u=4*(u*v) by grobner] at b
  have r : ReturnsN n (4*(u*v)) := eq ▸ coprime_ret ((cp_of_prime pr nd).pow_left e) a b
  have pbound : 4*p+8≤p^e := by
    have lhs:=Nat.mul_le_mul_right p six
    have rhs:=Nat.pow_le_pow_right (n:=p) (by omega) e2
    rw [Nat.pow_succ p 1,Nat.pow_one] at rhs;omega
  have b1:=Nat.mul_le_mul (Nat.mul_le_mul_left 4 bu) bv
  have b2:=Nat.mul_le_mul_right m pbound
  have me : (4*p+8)*m=4*p*m+8*m := by grobner
  have order : 4*(u*v)<n-7 := by rw [←Nat.mul_assoc,eq];omega
  have big : 8<n := by omega
  letI : NeZero n := ⟨by omega⟩
  let T:=4*(u*v)
  have pos : 0<T := Nat.mul_pos (by decide) (Nat.mul_pos pu pv)
  have z:=residue_transfer hit (congrArg Prod.snd (index_mod (phase_of_ret r) (n-7)))
  have gt : 0<(n-7)%T := by
    by_cases zero : (n-7)%T=0
    · change n∣fib ((n-7)%T)+8 at z
      rw [zero,show fib 0=0 from rfl,Nat.zero_add] at z
      have :=Nat.le_of_dvd (by decide : 0<8) z;omega
    · omega
  exact ⟨(n-7)%T,gt,Nat.lt_trans (Nat.mod_lt _ pos) order,z⟩

end A214791TwicePrime
#print axioms A214791TwicePrime.minus_square_divisor_earlier
