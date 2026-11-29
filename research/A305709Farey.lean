import research.A305709CoreThree

/-!
# Square-product triples from adjacent fractions

For neighboring fractions u/v < √p < w/z with vw−uz=1, set t=uz.
The two allowable multiplier intervals at t have lengths pv²−u² and
w²−pz². Passing to the mediant keeps one fraction fixed. Its multiplier
gap is a strictly concave quadratic in a, so it covers the interior
between the old and new cross-products. A simultaneous pair of unit
norms is handled separately.
-/
namespace A305709Farey
open A305709Pell A305709CoreThree

private def gap (p L H a : Int) := p*(a+1)^2*L-(p*a^2+L)*H

private theorem from_gap {p a L H u v : Int} (pp : 0<p) (lp : 0<L) (lt : L<H)
    (prod : L*H=p*(u*v)^2) (g : 0<gap p L H a) : Good p a := by
  let D := H-L
  have dp : 0<D := by dsimp [D];omega
  apply window_test (D:=D) pp lp dp (show H=L+D by dsimp [D];omega) prod
  have id : D*gap p L H a = p*((p-D)*(u*v)^2-(D*a-L)^2) := by
    calc _ = (p-D)*(L*H)-p*(D*a-L)^2 := by dsimp [D,gap];grind
         _ = _ := by rw [prod];grind
  have pos := Int.mul_pos dp g
  apply Classical.byContradiction
  intro h
  have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤p by omega)
    (show (p-D)*(u*v)^2-(D*a-L)^2≤0 by omega)
  omega

private theorem interior {p L H b c a : Int} (pp : 0<p) (lt : L<H)
    (l : b<a) (r : a<c) (gb : 0≤gap p L H b) (gc : 0≤gap p L H c) :
    0<gap p L H a := by
  have id : (c-b)*gap p L H a = (c-a)*gap p L H b + (a-b)*gap p L H c +
      p*(H-L)*(c-b)*(a-b)*(c-a) := by unfold gap;grind
  have left := Int.mul_nonneg (show 0≤c-a by omega) gb
  have right := Int.mul_nonneg (show 0≤a-b by omega) gc
  have extra := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos pp (show 0<H-L by omega))
    (show 0<c-b by omega)) (show 0<a-b by omega)) (show 0<c-a by omega)
  apply Classical.byContradiction
  intro h
  have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤c-b by omega) (show gap p L H a≤0 by omega)
  omega

private def Adj (p u v w z : Int) := 0<u ∧ 0<v ∧ 0<w ∧ 0<z ∧
  u^2 < p*v^2 ∧ p*z^2 < w^2 ∧ u*z+1=v*w

private theorem left_gap {p u v w z : Int} (h : Adj p u v w z) :
    gap p (u^2) (p*v^2) (u*z) = (u^2*(p*v^2))*(w^2-p*z^2-1) := by
  obtain ⟨_,_,_,_,_,_,det⟩ := h
  unfold gap;rw [det];grind

private theorem right_gap {p u v w z : Int} (h : Adj p u v w z) :
    gap p (p*z^2) (w^2) (u*z) = (p*z^2*w^2)*(p*v^2-u^2-1) := by
  obtain ⟨_,_,_,_,_,_,det⟩ := h
  unfold gap;rw [det];grind

private theorem sqpos {x : Int} (h : 0<x) : 0<x^2 := by have := Int.mul_pos h h;grind

private theorem left_cap {p u v w z : Int} (pp : 0<p) (h : Adj p u v w z) :
    0≤gap p (u^2) (p*v^2) (u*z) := by
  have r := h.2.2.2.2.2.1
  rw [left_gap h]
  exact Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (sqpos h.1) (Int.mul_pos pp (sqpos h.2.1))))
    (by omega)

private theorem right_cap {p u v w z : Int} (pp : 0<p) (h : Adj p u v w z) :
    0≤gap p (p*z^2) (w^2) (u*z) := by
  have l := h.2.2.2.2.1
  rw [right_gap h]
  exact Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (Int.mul_pos pp (sqpos h.2.2.2.1)) (sqpos h.2.2.1)))
    (by omega)

/-- At a cross-product with two unit norms the difference vector takes over,
provided p≥3. Its norm is ±2r where r²=p−1. -/
private theorem unit_corner {p u v w z : Int} (hp : 3≤p)
    (h : Adj p u v w z) (l : p*v^2=u^2+1) (r : w^2=p*z^2+1) : Good p (u*z) := by
  obtain ⟨pu,pv,pw,pz,_,_,det⟩ := h
  let B := u*w-p*v*z
  have unit : B^2=p-1 := by
    calc B^2 = (u^2-p*v^2)*(w^2-p*z^2)+p*(v*w-u*z)^2 := by dsimp [B];grind
         _ = p-1 := by rw [show u^2-p*v^2 = -1 by omega,show w^2-p*z^2=1 by omega,
                             show v*w-u*z=1 by omega];grind
  have wu : w = -B*u+p*v := by
    calc w = (p*v^2-u^2)*w := by rw [show p*v^2-u^2=1 by omega];simp
         _ = -B*u+p*v*(v*w-u*z) := by dsimp [B];grind
         _ = _ := by rw [show v*w-u*z=1 by omega];grind
  have zu : z = -B*v+u := by
    calc z = (p*v^2-u^2)*z := by rw [show p*v^2-u^2=1 by omega];simp
         _ = -B*v+u*(v*w-u*z) := by dsimp [B];grind
         _ = _ := by rw [show v*w-u*z=1 by omega];grind
  have uw : u = B*w+p*z := by
    calc u = (w^2-p*z^2)*u := by rw [show w^2-p*z^2=1 by omega];simp
         _ = B*w+p*z*(v*w-u*z) := by dsimp [B];grind
         _ = _ := by rw [show v*w-u*z=1 by omega];grind
  have vw : v = B*z+w := by
    calc v = (w^2-p*z^2)*v := by rw [show w^2-p*z^2=1 by omega];simp
         _ = B*z+w*(v*w-u*z) := by dsimp [B];grind
         _ = _ := by rw [show v*w-u*z=1 by omega];grind
  have separated : B ≤ -2 ∨ 2 ≤ B := by
    by_cases q : B ≤ -2
    · exact Or.inl q
    · apply Or.inr
      by_cases f : B= -1 ∨ B=0 ∨ B=1
      · rcases f with t|t|t <;> rw [t] at unit <;> grind
      · omega
  have vsmall : v≤u := by
    apply Classical.byContradiction
    intro bad
    have e := Int.mul_nonneg (show 0≤v-u by omega) (show 0≤v+u by omega)
    have big := Int.mul_le_mul_of_nonneg_right hp (Int.le_of_lt (sqpos pv))
    have pos := sqpos pv
    grind
  have zsmall : z≤w := by
    apply Classical.byContradiction
    intro bad
    have e := Int.mul_nonneg (show 0≤z-w by omega) (show 0≤z+w by omega)
    have big := Int.mul_le_mul_of_nonneg_right hp (Int.le_of_lt (sqpos pz))
    have pos := sqpos pz
    grind
  have margin (t x y : Int) (ht : 2≤t) (py : 0<y) (xy : y≤x) :
      let U := (t-1)*x+p*y
      let V := x+(t-1)*y
      0<U ∧ 0<V ∧ t*x*y < (t-1)*U*V := by
    dsimp
    have px : 0<x := by omega
    have py' := Int.mul_pos (show 0<p by omega) py
    have tx := Int.mul_le_mul_of_nonneg_right (show 1≤t-1 by omega) (show 0≤x by omega)
    have ty := Int.mul_pos (show 0<t by omega) py
    let U := (t-1)*x+p*y
    let V := x+(t-1)*y
    have ux : x<U := by dsimp [U];grind
    have vy : t*y≤V := by dsimp [V];grind
    have uv := Int.mul_lt_mul_of_pos_right ux ty
    have uv' := Int.mul_le_mul_of_nonneg_left vy (show 0≤U by omega)
    have uv'' := Int.mul_le_mul_of_nonneg_right (show 1≤t-1 by omega)
      (Int.mul_nonneg (show 0≤U by omega) (show 0≤V by omega))
    change 0<U ∧ 0<V ∧ t*x*y < (t-1)*U*V
    exact ⟨by omega,by omega,by grind⟩
  rcases separated with neg | pos
  · let t := -B
    let U := (t-1)*u+p*v
    let V := u+(t-1)*v
    have ht : 2≤t := by dsimp [t];omega
    have normp : p=t^2+1 := by dsimp [t];grind
    have bounds := margin t u v ht pv vsmall
    change 0<U ∧ 0<V ∧ t*u*v < (t-1)*U*V at bounds
    have Ueq : U=w-u := by dsimp [U,t];grind
    have Veq : V=z-v := by dsimp [V,t];grind
    have eq : U^2=p*V^2+2*t := by rw [Ueq,Veq];dsimp [t,B];grind
    have id : p*V-(t-1)*U=2*t*u := by dsimp [U,V];rw [normp];grind
    have aeq : 2*t*(u*z)-p*V^2+(t-1)*U*V=2*t*u*v := by
      calc _ = 2*t*(u*z)-(p*V-(t-1)*U)*V := by grind
           _ = 2*t*u*v := by rw [id,Veq];grind
    have po := Int.mul_pos (Int.mul_pos (show 0<2*t by omega) pu) pv
    have inside := Int.mul_pos (show 0<(t-1)*U*V+(2*t*(u*z)-p*V^2) by grind)
      (show 0<(t-1)*U*V-(2*t*(u*z)-p*V^2) by grind)
    apply window_test (u:=U) (v:=V) (D:=2*t) (H:=U^2) (by omega)
      (Int.mul_pos (show 0<p by omega) (sqpos bounds.2.1)) (by omega) eq (by grind)
    have rad : p-2*t=(t-1)^2 := by rw [normp];grind
    rw [rad];grind
  · let t := B
    let U := (t-1)*w+p*z
    let V := w+(t-1)*z
    have normp : p=t^2+1 := by dsimp [t];omega
    have bounds := margin t w z pos pz zsmall
    change 0<U ∧ 0<V ∧ t*w*z < (t-1)*U*V at bounds
    have Ueq : U=u-w := by dsimp [U,t];grind
    have Veq : V=v-z := by dsimp [V,t];grind
    have eq : p*V^2=U^2+2*t := by rw [Ueq,Veq];dsimp [t,B];grind
    have id : U-(t-1)*V=2*t*z := by dsimp [U,V];rw [normp];grind
    have aeq : 2*t*(u*z)-U^2+(t-1)*U*V=2*t*w*z := by
      calc _ = 2*t*(u*z)-(U-(t-1)*V)*U := by grind
           _ = 2*t*w*z := by rw [id,Ueq];grind
    have po := Int.mul_pos (Int.mul_pos (show 0<2*t by omega) pw) pz
    have inside := Int.mul_pos (show 0<(t-1)*U*V+(2*t*(u*z)-U^2) by grind)
      (show 0<(t-1)*U*V-(2*t*(u*z)-U^2) by grind)
    apply window_test (u:=U) (v:=V) (D:=2*t) (H:=p*V^2) (by omega)
      (sqpos bounds.1) (by omega) eq (by grind)
    have rad : p-2*t=(t-1)^2 := by rw [normp];grind
    rw [rad];grind

private def SquareAlternative (p a : Int) :=
  Good p a ∨ (p=2 ∧ ∃ b : Int, 8*a*(a+1)+1=b^2)

private theorem corner {p u v w z : Int} (hp : 2≤p) (h : Adj p u v w z) : SquareAlternative p (u*z) := by
  have pp : 0<p := by omega
  have lt := h.2.2.2.2.1
  have rt := h.2.2.2.2.2.1
  by_cases big : 1<w^2-p*z^2
  · left
    apply from_gap (u:=u) (v:=v) pp (sqpos h.1) lt (by grind)
    rw [left_gap h]
    exact Int.mul_pos (Int.mul_pos (sqpos h.1) (Int.mul_pos pp (sqpos h.2.1))) (by omega)
  by_cases other : 1<p*v^2-u^2
  · left
    apply from_gap (u:=w) (v:=z) pp (Int.mul_pos pp (sqpos h.2.2.2.1)) rt (by grind)
    rw [right_gap h]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos pp (sqpos h.2.2.2.1)) (sqpos h.2.2.1)) (by omega)
  by_cases large : 3≤p
  · exact Or.inl (unit_corner large h (by omega) (by omega))
  have p2 : p=2 := by omega
  subst p
  obtain ⟨_,_,_,_,_,_,det⟩ := h
  have l : u^2-2*v^2 = -1 := by omega
  have r : w^2-2*z^2 = 1 := by omega
  have norm : (u*w-2*v*z)^2 = 1 := by
    calc _ = (u^2-2*v^2)*(w^2-2*z^2)+2*(v*w-u*z)^2 := by grind
         _ = 1 := by rw [l,r,show v*w-u*z=1 by omega];decide
  right
  exact ⟨rfl,u*w+2*v*z,by
    calc 8*(u*z)*(u*z+1)+1 = 8*(u*z)*(v*w)+(u*w-2*v*z)^2 := by rw [norm,det]
         _ = _ := by grind⟩

private theorem cover {p a : Int} (hp : 2≤p)
    (irr : ∀ x y : Int, 0<y → x^2 ≠ p*y^2) (fuel : Nat)
    (u v w z : Int) (adj : Adj p u v w z) (left : u*z≤a) (reach : a≤u*z+fuel) : SquareAlternative p a := by
  induction fuel generalizing u v w z with
  | zero =>
    have eq : a=u*z := by omega
    rw [eq];exact corner hp adj
  | succ k ih =>
    by_cases same : a=u*z
    · rw [same];exact corner hp adj
    have old := adj
    obtain ⟨pu,pv,pw,pz,l,r,det⟩ := adj
    have pp : 0<p := by omega
    by_cases low : (u+w)^2 < p*(v+z)^2
    · have next : Adj p (u+w) (v+z) w z := ⟨by omega,by omega,pw,pz,low,r,by grind⟩
      have inc : u*z<(u+w)*z := by have := Int.mul_pos pw pz;grind
      by_cases early : a<(u+w)*z
      · left
        apply from_gap (u:=w) (v:=z) pp (Int.mul_pos pp (sqpos pz)) r (by grind)
        exact interior pp r (by omega) early (right_cap pp old) (right_cap pp next)
      · exact ih (u+w) (v+z) w z next (by omega) (by omega)
    · have ne := irr (u+w) (v+z) (by omega)
      have high : p*(v+z)^2<(u+w)^2 := by omega
      have next : Adj p u v (u+w) (v+z) := ⟨pu,pv,by omega,by omega,l,high,by grind⟩
      have inc : u*z<u*(v+z) := by have := Int.mul_pos pu pv;grind
      by_cases early : a<u*(v+z)
      · left
        apply from_gap (u:=u) (v:=v) pp (sqpos pu) l (by grind)
        exact interior pp l (by omega) early (left_cap pp old) (left_cap pp next)
      · exact ih u v (u+w) (v+z) next (by omega) (by omega)

private theorem no_ratio {p : Nat} (ns : ∀ k : Nat, p≠k^2) (u v : Int) (pv : 0<v) :
    u^2 ≠ (p:Int)*v^2 := by
  intro eq
  have eq' := congrArg Int.natAbs eq
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at eq'
  have pos : 0<v.natAbs := by have := Int.natAbs_of_nonneg (show 0≤v by omega);omega
  have dvd : v.natAbs ∣ u.natAbs := (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
    ⟨p,by rw [eq',Nat.mul_comm]⟩
  obtain ⟨m,hm⟩ := dvd
  apply ns m
  apply Nat.mul_left_cancel (Nat.pow_pos (n:=2) pos)
  calc v.natAbs^2*p = u.natAbs^2 := by rw [eq',Nat.mul_comm]
       _ = v.natAbs^2*m^2 := by rw [hm,Nat.mul_pow]

/-- Every possible exception has core 2 and satisfies a square condition. -/
private theorem core_dichotomy {p : Nat} (hp : 2≤p) (ns : ∀ k : Nat, p≠k^2) (a : Nat) (pa : 0<a)
    (r : Nat) (lower : r^2 < p) (upper : p < (r+1)^2) : SquareAlternative p a := by
  have ir := no_ratio ns
  have hp' : 2≤(p:Int) := by omega
  have pp : 0<(p:Int) := by omega
  have lo : (r:Int)^2 < p := by simpa only [← Int.natCast_pow] using Int.ofNat_lt.mpr lower
  have hi : (p:Int) < ((r:Int)+1)^2 := by
    simpa only [Int.natCast_pow,Int.natCast_succ] using Int.ofNat_lt.mpr upper
  have pr : 0<(r:Int) := by
    by_cases z : r=0
    · subst r; simp at hi;omega
    · omega
  have adj : Adj p r 1 (r+1) 1 := ⟨pr,by decide,by omega,by decide,by simpa using lo,
    by simpa using hi,by grind⟩
  by_cases start : (r:Int) ≤ a
  · exact cover hp' ir a r 1 (r+1) 1 adj (by simpa using start) (by grind)
  have bound : ((r:Int)+1)^2 < 2*(p:Int) := by
    by_cases small : r=1
    · subst r;omega
    · have x : 2≤(r:Int) := by omega
      have ineq := Int.mul_nonneg (show 0≤(r:Int)-2 by omega) (show 0≤(r:Int) by omega)
      grind
  have one : 0<gap p ((p:Int)*1^2) (((r:Int)+1)^2) 1 := by
    have extra := Int.mul_pos (show 0<2*(p:Int) by omega) (show 0<2*(p:Int)-((r:Int)+1)^2 by omega)
    unfold gap;grind
  left
  apply from_gap (L:=(p:Int)*1^2) (H:=((r:Int)+1)^2) (u:=(r:Int)+1) (v:=1) pp (by simpa using pp) (by simpa using hi) (by grind)
  by_cases first : a=1
  · subst a;exact one
  · exact interior pp (by simpa using hi) (by omega) (show (a:Int)<(r:Int)*1 by omega)
      (Int.le_of_lt one) (right_cap pp adj)

/-- For any nonsquare p≥2 and a>0, the open interval has square-product
witnesses, or p=2 and 8a(a+1)+1 is a square. -/
theorem natural_dichotomy (p a : Nat) (hp : 2≤p) (ha : 0<a) (ns : ∀ k : Nat, p≠k^2) :
    (∃ x y z : Nat, p*a^2 < x ∧ x < y ∧ y < p*(a+1)^2 ∧ p*a^2*x*y=z^2) ∨
      (p=2 ∧ ∃ b : Nat, 8*a*(a+1)+1=b^2) := by
  have choose := core_dichotomy hp ns a ha (Nat.sqrt p) (by
    have le := Nat.sqrt_le p
    have ne := ns (Nat.sqrt p)
    rw [Nat.pow_two] at ne ⊢
    omega) (by simpa only [Nat.pow_two] using Nat.lt_succ_sqrt p)
  rcases choose with good | ⟨p2,b,hb⟩
  · exact Or.inl (natural_witnesses good)
  · right
    refine ⟨by omega,b.natAbs,?_⟩
    have eq : ((8*a*(a+1)+1:Nat):Int) = b^2 := by
      rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_add]
      exact hb
    simpa only [Int.natAbs_natCast,Int.natAbs_pow] using congrArg Int.natAbs eq

end A305709Farey
