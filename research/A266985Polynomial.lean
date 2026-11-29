import Std

/-!
# Polynomial representations by a square plus a fifth power minus a cube

Sun's A266985 asks for positive integer coordinates for every integer m.
Two polynomial identities give positive rational points for every rational
m, two arithmetic progressions of integral values and one uniform dilation
of all integers with positive integral points. The first identity also gives
solvability modulo every odd integer. A parity lift supplies every even modulus.
Source: https://oeis.org/A266985
-/
namespace A266985Polynomial

def represented (m : Int) : Prop :=
  ∃ x y z : Int, 0<x ∧ 0<y ∧ 0<z ∧ m+x^3=y^2+z^5

theorem decreasing (t : Rat) :
    (t^3+t^2+t-1/2)^2+t^5-(t^2+t)^3=1/4-t := by grind

theorem increasing (t : Rat) :
    (t^3+t^2+7*t+11/2)^2+t^5-(t^2+t+4)^3=29*t-135/4 := by grind

/-- The same two polynomial sections work over the entire rational line.
At integer inputs their only possible denominator primes are 2 and 29. -/
theorem rational_points (m : Rat) :
    ∃ x y z : Rat, 0<x ∧ 0<y ∧ 0<z ∧ m+x^3=y^2+z^5 := by
  by_cases neg : m < -1
  · let t := 1/4-m
    have pos : 1<t := by dsimp [t];grind
    have sq := Rat.mul_pos (show 0<t by grind) (show 0<t by grind)
    have cu := Rat.mul_pos sq (show 0<t by grind)
    refine ⟨t^2+t,t^3+t^2+t-1/2,t,by grind,by grind,by grind,?_⟩
    have id := decreasing t
    have eq : 1/4-t=m := by dsimp [t];grind
    grind
  · let t := (m+135/4)/29
    have pos : 0<t := by dsimp [t];grind
    have sq := Rat.mul_pos pos pos
    have cu := Rat.mul_pos sq pos
    refine ⟨t^2+t+4,t^3+t^2+7*t+11/2,t,by grind,by grind,pos,?_⟩
    have id := increasing t
    have eq : 29*t-135/4=m := by dsimp [t];grind
    grind

/-- Every nonpositive multiple of 2^25 has a positive integral representation. -/
theorem negative_progression (n : Nat) : represented (-(2^25)*(n:Int)) := by
  -- In the first identity scale coordinates by 2^10, 2^15, 2^6 and take z=2t.
  let t : Int := 8+n
  let x := t^2+32*t
  let y := t^3+32*t^2+1024*t-16384
  have pt : 8≤t := by dsimp [t];omega
  have ysq := Int.sq_nonneg t
  have nz : y≠0 := by
    by_cases small : t<11
    · have cases : t=8 ∨ t=9 ∨ t=10 := by omega
      rcases cases with ht|ht|ht <;> dsimp [y] <;> rw [ht] <;> decide
    · have z : 0≤t-11 := by omega
      have sq := Int.sq_nonneg (t-11)
      have cu := Int.mul_nonneg sq z
      have exp : y=(t-11)^2*(t-11)+65*(t-11)^2+2091*(t-11)+83 := by dsimp [y];grind
      omega
  have knot : -(2^25)*(n:Int)+x^3=y^2+(2*t)^5 := by
    dsimp [x,y,t];grind
  by_cases p : 0<y
  · exact ⟨x,y,2*t,by dsimp [x];omega,p,by omega,knot⟩
  · exact ⟨x,-y,2*t,by dsimp [x];omega,by omega,by omega,by rw [show (-y)^2=y^2 by grind];exact knot⟩

/-- All positive multiples of 2^25 whose quotient is 22 modulo 29. -/
theorem positive_progression (n : Nat) : represented (2^25*(29*(n:Int)+22)) := by
  let t : Int := 38+n
  have pt : 0<t := by dsimp [t];omega
  have sq := Int.sq_nonneg t
  have cu := Int.mul_nonneg sq (show 0≤t by omega)
  refine ⟨t^2+32*t+4096,t^2*t+32*t^2+7168*t+180224,2*t,by omega,by omega,by omega,?_⟩
  dsimp [t];grind

/-- One fixed multiplier works for every input of either sign. -/
theorem uniform_dilation (m : Int) : represented (29*58^25*m) := by
  by_cases neg : m≤0
  · have e := negative_progression ((-m).toNat*29^26)
    have em : ((-m).toNat:Int)= -m := by omega
    simp only [Int.natCast_mul,Int.natCast_pow] at e
    rw [em] at e
    have same : -(2^25)*(-m*(29:Nat)^26) = 29*58^25*m := by grind
    rwa [same] at e
  · -- The shift below is 135*58^5/(4*29), from the second polynomial identity.
    let t := m+763863480
    have pt : 0<t := by dsimp [t];omega
    have sq := Int.sq_nonneg t
    have cu := Int.mul_nonneg sq (show 0≤t by omega)
    refine ⟨t^2+58^5*t+4*58^10,t^2*t+58^5*t^2+7*58^10*t+11*(58^15/2),
      58*t,by omega,by omega,by omega,?_⟩
    dsimp [t];grind

-- Keeping x odd provides a nonsingular variable for the 2-adic lift.
private def Local (d m : Int) : Prop :=
  ∃ x y z h : Int, x%2=1 ∧ m+x^3-y^2-z^5=d*h

private theorem pair_even (t : Int) : (t^2+t)%2=0 := by
  rw [show t^2=t*t by grind,Int.add_emod,Int.mul_emod]
  have bits : t%2=0 ∨ t%2=1 := by omega
  rcases bits with h|h <;> rw [h] <;> decide

private theorem odd_modulus (m d : Int) (odd : d%2=1) : Local d m := by
  let b := d/2+1
  let t := b^2-m
  let w := t^2+t
  let c := t^3+t^2+t
  have den : 2*b-1=d := by dsimp [b];omega
  have id : m+w^3-(c-b)^2-t^5=(2*b-1)*c := by dsimp [w,t,c];grind
  rw [den] at id
  refine ⟨w+d,c-b,t,c+3*w^2+3*w*d+d^2,?_,?_⟩
  · rw [Int.add_emod,pair_even,odd];decide
  · grind

private theorem double_modulus (m d : Int) (prev : Local d m) : Local (2*d) m := by
  obtain ⟨x,y,z,k,px,eq⟩ := prev
  have finish (X Y q : Int) (px' : X%2=1) (eq' : m+X^3-Y^2-z^5=d*q)
      (even : q%2=0) : Local (2*d) m := by
    refine ⟨X,Y,z,q/2,px',?_⟩
    have h : q=2*(q/2) := by omega
    calc m+X^3-Y^2-z^5=d*q := eq'
         _ = d*(2*(q/2)) := congrArg (fun w => d*w) h
         _ = _ := by ac_rfl
  by_cases ke : k%2=0
  · exact finish x y k px eq ke
  have ko : k%2=1 := by omega
  by_cases de : d%2=0
  · let w := k+3*x^2+3*x*d+d^2
    refine finish (x+d) y w ?_ ?_ ?_
    · rw [Int.add_emod,px,de];decide
    · dsimp [w];grind
    · have ex : x=2*(x/2)+1 := by omega
      have ed : d=2*(d/2) := by omega
      have ek : k=2*(k/2)+1 := by omega
      let a := x/2
      let b := d/2
      let c := k/2
      have even : w=2*(c+6*a^2+6*a+2+6*a*b+3*b+2*b^2) := by
        dsimp only [w];change x=2*a+1 at ex;change d=2*b at ed;change k=2*c+1 at ek
        rw [ex,ed,ek];grind
      rw [even];omega
  · have odd : d%2=1 := by omega
    apply finish x (y+d) (k-2*y-d) px
    · grind
    · omega

private theorem local_all (n : Nat) (pos : 0<n) (m : Int) : Local n m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases even : n%2=0
    · have prev := ih (n/2) (by omega) (by omega)
      have e : (n:Int)=2*((n/2:Nat):Int) := by omega
      rw [e];exact double_modulus m _ prev
    · exact odd_modulus m _ (by omega)

/-- The equation has a solution modulo every positive integer. -/
theorem all_moduli (m : Int) (n : Nat) (pos : 0<n) :
    ∃ x y z : Int, (n:Int) ∣ m+x^3-y^2-z^5 := by
  obtain ⟨x,y,z,h,_,eq⟩ := local_all n pos m
  exact ⟨x,y,z,h,eq⟩

end A266985Polynomial
