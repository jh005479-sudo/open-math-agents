import research.A214791Semiprimes
import research.A214791PrimePowers

/-!
# Repeated prime factors on the odd branch of A214791

At a terminal hit a prime outside {2,3,13} retains its Fibonacci periods
at every prime power dividing n. A period for the entire odd cofactor can
be chosen divisible by four and at most four times the cofactor.
-/
namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private theorem pair_ident (t : Nat) :
    A214791PrimePowers.pair t=((power t).2,(power t).1+(power t).2) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [A214791PrimePowers.pair,power,ih]

private theorem to_pair_return {m t : Nat} (r : ReturnsN m t) : A214791PrimePowers.Returns m t := by
  obtain ⟨a,b,x,y⟩:=r
  unfold A214791PrimePowers.Returns
  rw [pair_ident]
  constructor
  · exact Int.ofNat_dvd.mpr ⟨b,y⟩
  · refine ⟨(a:Int)+(b:Int),?_⟩
    rw [x,y];push_cast;grobner

private theorem from_pair_return {m t : Nat} (ht : 2≤t) (r : A214791PrimePowers.Returns m t) :
    ReturnsN m t := by
  unfold A214791PrimePowers.Returns at r
  rw [pair_ident] at r
  have y : m∣(power t).2 := Int.ofNat_dvd.mp r.1
  have pos (s : Nat) : 0<(power (s+1)).2 := by
    induction s with
    | zero => decide
    | succ s ih => change 0<(power (s+1)).1+(power (s+1)).2;omega
  have one : 1≤(power t).1 := by
    obtain ⟨s,rfl⟩ : ∃ s,t=s+2 := ⟨t-2,by omega⟩
    exact pos s
  have first : (m:Int)∣((power t).1:Int)-1 := by
    have z:=Int.dvd_sub r.2 r.1
    change (m:Int)∣(((power t).1+(power t).2:Nat):Int)-1-((power t).2:Int) at z
    rw [Int.natCast_add] at z
    rwa [show ((power t).1:Int)+(power t).2-1-(power t).2=((power t).1:Int)-1 by omega] at z
  have z : m∣(power t).1-1 := Int.ofNat_dvd.mp (by rw [Int.natCast_sub one];exact first)
  obtain ⟨a,ha⟩:=z;obtain ⟨b,hb⟩:=y
  exact ⟨a,b,by omega,hb⟩

private theorem base_period {p : Nat} (pr : IsPrimeN p) (odd : ¬2∣p) :
    ∃ h,0<h ∧ h≤p ∧ ReturnsN p (4*h) := by
  by_cases three:p=3
  · subst p;exact ⟨2,by decide,by decide,ret_of_phase (by decide) (by decide +kernel)⟩
  by_cases five:p=5
  · subst p;exact ⟨5,by decide,by decide,ret_of_phase (by decide) (by decide +kernel)⟩
  have clean : Clean p := ⟨odd,fun d=>by rcases pr.2 3 d with e|e <;> omega,
    fun d=>by rcases pr.2 5 d with e|e <;> omega⟩
  obtain ⟨h,pos,ret,bound⟩:=pp_period pr clean 0
  have boundp : 7*h≤4*p := by simpa using bound
  have retp : ReturnsN p (4*h) := by simpa using ret
  exact ⟨h,pos,by omega,retp⟩

private theorem all_periods (n : Nat) (nz : 0<n) (odd : ¬2∣n) :
    ∃ h,0<h ∧ h≤n ∧ ReturnsN n (4*h) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one:n=1
    · subst n;exact ⟨1,by decide,by decide,1,3,by decide,by decide⟩
    obtain ⟨p,pr,pd⟩:=choose_prime n (by omega)
    obtain ⟨e,m,eq,nd⟩:=peel pr.1 n nz
    cases e with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ pd))
    | succ e =>
      obtain ⟨u,pu,bu,ru⟩:=base_period pr (fun z=>odd (Nat.dvd_trans z pd))
      have lifted (e : Nat) : ReturnsN (p^(e+1)) (4*(u*p^e)) := by
        induction e with
        | zero => simpa using ru
        | succ e h =>
          have z:=lift h (show p∣p^(e+1) from ⟨p^e,by rw [Nat.pow_succ,Nat.mul_comm]⟩)
          rw [Nat.pow_succ p (e+1),Nat.pow_succ p e]
          rw [Nat.pow_succ p e] at z
          simpa only [Nat.mul_assoc] using z
      have pm : 0<m := by by_cases z:m=0 <;> simp_all <;> omega
      have exp : 1<p^(e+1) := Nat.one_lt_pow (by omega) pr.1
      have lt : m<n := by rw [eq];simpa using Nat.mul_lt_mul_of_pos_right exp pm
      have md : m∣n := ⟨p^(e+1),eq.trans (Nat.mul_comm _ _)⟩
      obtain ⟨v,pv,bv,rv⟩:=ih m lt pm (fun z=>odd (Nat.dvd_trans z md))
      have cop:=(cp_of_prime pr nd).pow_left (e+1)
      have holder:=ret_multiple (lifted e) v
      have other:=ret_multiple rv (u*p^e)
      rw [show 4*v*(u*p^e)=4*((u*p^e)*v) by grobner] at other
      rw [Nat.mul_assoc] at holder
      have bound:=Nat.mul_le_mul (Nat.mul_le_mul_right (p^e) bu) bv
      refine ⟨u*p^e*v,Nat.mul_pos (Nat.mul_pos pu (Nat.pow_pos (by have:=pr.1;omega))) pv,?_,eq ▸ coprime_ret cop holder other⟩
      rw [eq,Nat.pow_succ,Nat.mul_comm (p^e) p];exact bound

/-- An odd first-hit term has no repeated prime factor other than 3 or 13. -/
theorem odd_square_divisor_earlier {p n : Nat} (pr : IsPrimeN p) (away : p≠3 ∧ p≠13)
    (odd : n%2=1) (square : p^2∣n) (hit : n∣fib (n+7)+8) :
    ∃ i,0<i ∧ i<n+7 ∧ n∣fib i+8 := by
  have nz : 0<n := by omega
  have p2 : p∣p^2 := ⟨p,by rw [Nat.pow_succ,Nat.pow_one]⟩
  have pd:=Nat.dvd_trans p2 square
  have no2 : ¬2∣n := by omega
  have oddp : ¬2∣p := fun d=>no2 (Nat.dvd_trans d pd)
  have large : 4<p := by have:=pr.1;omega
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
  have hit' : n∣(A214791PrimePowers.pair (n+7)).1+8 := by simpa only [pair_ident,fib_power] using hit
  have kept:=A214791PrimePowers.unchanged_returns p e n (4*u) pr.1 pr.2 (by omega) pd qd odd hit' (to_pair_return ru)
  have lift:=from_pair_return (by omega) kept
  have a:=ret_multiple lift v
  have b:=ret_multiple rv u
  rw [Nat.mul_assoc] at a
  rw [show 4*v*u=4*(u*v) by grobner] at b
  have r : ReturnsN n (4*(u*v)) := eq ▸ coprime_ret ((cp_of_prime pr nd).pow_left e) a b
  have pbound : 4*p≤p^e := by
    have b:=Nat.mul_le_mul_right p (show 4≤p by omega)
    have c:=Nat.pow_le_pow_right (n:=p) (by omega) e2
    rw [Nat.pow_succ p 1,Nat.pow_one] at c;omega
  have bd : 4*(u*v)≤n := by
    rw [eq,←Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_left 4 bu) pbound) bv
  have big : 8<n := by
    have bound:=Nat.le_of_dvd nz square
    have pp:=Nat.mul_le_mul (show 5≤p by omega) (show 5≤p by omega)
    rw [Nat.pow_succ,Nat.pow_one] at bound;omega
  letI : NeZero n := ⟨by omega⟩
  let T:=4*(u*v)
  have pos : 0<T := Nat.mul_pos (by decide) (Nat.mul_pos pu pv)
  have z:=residue_transfer hit (congrArg Prod.snd (index_mod (phase_of_ret r) (n+7)))
  have gt : 0<(n+7)%T := by
    by_cases zero : (n+7)%T=0
    · change n∣fib ((n+7)%T)+8 at z
      rw [zero,show fib 0=0 from rfl,Nat.zero_add] at z
      have :=Nat.le_of_dvd (by decide : 0<8) z;omega
    · omega
  exact ⟨(n+7)%T,gt,by have :=Nat.mod_lt (n+7) pos;dsimp only [T] at *;omega,z⟩

end A214791TwicePrime
#print axioms A214791TwicePrime.odd_square_divisor_earlier
