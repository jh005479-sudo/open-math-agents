import OMAStatements.S_oeis_a392548

/-!
# Integral points on y² + k² = x³ and the least coefficient with a prescribed count

This file proves the complete coefficient for count two and classifies all
power-of-two coefficients. For every positive coefficient supported on
primes congruent to three modulo four it gives a finite test for every
integral point, including repeated prime factors of arbitrary multiplicity.
All solutions with y ≥ 0 satisfy 3x ≤ 4k²+k. For an inert prime p there is
one solution precisely when p=7 or p=3a²−1, and otherwise none.

Tin Wai Lau's Investigation on Mordell's Equation, Theorems 21 and 23, and
the reviewer's Theorem 30 cover inert primes and cubefree products of them.
The Gaussian primitive factorization below is classical. The power-of-two
subfamily is also covered for primitive solutions by K. Chakraborty,
A. Hoque and R. Sharma, arXiv:2011.01099. Elementary proofs are included here. A descent modulo
28 in the Pell equation removes the extra prime condition in Theorem 21.
The inert-prime descent extracts x by p² and y,k by p³, and makes the
search effective without a cubefree hypothesis.

Source: Zhining Yang, https://oeis.org/A392548 .
Lau: https://hlma.hanglung.com/getattachment/d3a07f65-8445-4709-ae17-16fe0c282cb8/011.pdf .
The Lean catalog statement was contributed by @gblacher2 in #35828.
The evenness of every later least coefficient is still open.
-/

namespace ParallelMordell

open OMA.S_oeis_a392548 Finset

theorem odd_cube_root {x y k : ℤ} (hk : Odd k) (eqn : y^2+k^2=x^3) : Odd x := by
  by_contra h
  obtain ⟨a,ha⟩ := (Int.even_or_odd x).resolve_right h
  obtain ⟨c,hc⟩ := hk
  rcases Int.even_or_odd y with ⟨b,hb⟩|⟨b,hb⟩ <;>
    rw [ha,hb,hc] at eqn <;> ring_nf at eqn <;> omega

theorem unit_fourth {z : GaussianInt} (hz : IsUnit z) : z^4=1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (d:=-1) (by decide) z).mpr hz
  obtain ⟨a,b⟩ := z
  change a*a-(-1)*b*b=1 at hn
  have amin : -1≤a := by nlinarith [sq_nonneg (a+1),sq_nonneg b]
  have amax : a≤1 := by nlinarith [sq_nonneg (a-1),sq_nonneg b]
  have bmin : -1≤b := by nlinarith [sq_nonneg (b+1),sq_nonneg a]
  have bmax : b≤1 := by nlinarith [sq_nonneg (b-1),sq_nonneg a]
  interval_cases a <;> interval_cases b <;> first | decide | norm_num at hn

theorem factors_coprime {x y k : ℤ} (xo : Odd x) (hcop : IsCoprime y k)
    (eqn : y^2+k^2=x^3) :
    IsCoprime (⟨y,k⟩ : GaussianInt) (⟨y,-k⟩ : GaussianInt) := by
  let u : GaussianInt := ⟨y,k⟩
  let v : GaussianInt := ⟨y,-k⟩
  change IsCoprime u v
  apply IsRelPrime.isCoprime
  intro d du dv
  have ys : d ∣ 2*(y : GaussianInt) := by
    convert dvd_add du dv using 1
    ext <;> simp [u,v]
    ring
  have ks : d ∣ 2*(k : GaussianInt) := by
    have h := dvd_mul_of_dvd_left (dvd_sub du dv) (⟨0,-1⟩ : GaussianInt)
    convert h using 1
    ext <;> simp [u,v]
    ring
  obtain ⟨a,b,ab⟩ := hcop
  have dtwo : d ∣ 2 := by
    have h := dvd_add (dvd_mul_of_dvd_right ys (a : GaussianInt))
      (dvd_mul_of_dvd_right ks (b : GaussianInt))
    have ab' : (a : GaussianInt)*y+(b : GaussianInt)*k=1 := by exact_mod_cast ab
    convert h using 1
    linear_combination -2*ab'
  have xy : u*v=(x : GaussianInt)^3 := by
    have eq' : u*v=((y^2+k^2 : ℤ) : GaussianInt) := by
      ext <;> simp [u,v,sq]
      ring
    rw [eq',eqn,Int.cast_pow]
  have dx : d ∣ (x : GaussianInt)^3 := xy ▸ dvd_mul_of_dvd_left du v
  have pp : IsCoprime (2 : ℤ) (x^3) := Int.isCoprime_two_left.mpr (xo.pow)
  have gg := pp.map (Int.castRingHom GaussianInt)
  simp only [map_pow, map_ofNat, Int.coe_castRingHom] at gg
  exact gg.isUnit_of_dvd' dtwo dx

theorem cubic_form_odd_x {x y k : ℤ} (xo : Odd x) (hcop : IsCoprime y k)
    (eqn : y^2+k^2=x^3) : ∃ a b : ℤ, k=b*(3*a^2-b^2) ∧
    y=a*(a^2-3*b^2) ∧ x=a^2+b^2 := by
  let u : GaussianInt := ⟨y,k⟩
  let v : GaussianInt := ⟨y,-k⟩
  have uv : u*v=(x : GaussianInt)^3 := by
    have h : u*v=((y^2+k^2 : ℤ) : GaussianInt) := by
      ext <;> simp [u,v,sq]
      ring
    rw [h,eqn,Int.cast_pow]
  obtain ⟨w,e,hw⟩ := exists_associated_pow_of_mul_eq_pow' (factors_coprime xo hcop eqn) uv
  have z4 : ((e : GaussianInt)^4)=1 := unit_fourth e.isUnit
  have z9 : ((e : GaussianInt)^3)^3=e := by
    calc
      _ = ((e : GaussianInt)^4)^2*e := by ring
      _ = _ := by rw [z4]; ring
  let z : GaussianInt := w*(e : GaussianInt)^3
  have zz : z^3=u := by simpa only [z,mul_pow,z9] using hw
  have ycoord := congrArg Zsqrtd.re zz
  have kcoord := congrArg Zsqrtd.im zz
  simp only [u, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul,Zsqrtd.im_mul] at ycoord kcoord
  have yy : y=z.re*(z.re^2-3*z.im^2) := by linear_combination -ycoord
  have kk : k=z.im*(3*z.re^2-z.im^2) := by linear_combination -kcoord
  refine ⟨z.re,z.im,kk,yy,?_⟩
  apply (Odd.pow_injective (by decide : Odd 3))
  change x^3=(z.re^2+z.im^2)^3
  rw [←eqn,yy,kk]
  ring

theorem cubic_form {x y k : ℤ} (hk : Odd k) (hcop : IsCoprime y k)
    (eqn : y^2+k^2=x^3) : ∃ a b : ℤ, k=b*(3*a^2-b^2) ∧
    y=a*(a^2-3*b^2) ∧ x=a^2+b^2 :=
  cubic_form_odd_x (odd_cube_root hk eqn) hcop eqn

theorem inert_sums {p : ℕ} (hp : p.Prime) (hm : p%4=3) {a b : ℤ}
    (h : (p : ℤ) ∣ a^2+b^2) : (p : ℤ)∣a ∧ (p : ℤ)∣b := by
  let : Fact p.Prime := ⟨hp⟩
  have gp := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hm
  have he : (⟨a,b⟩ : GaussianInt)*⟨a,-b⟩=((a^2+b^2 : ℤ) : GaussianInt) := by
    ext <;> simp [sq]
    ring
  have dv : (p : GaussianInt) ∣ (⟨a,b⟩ : GaussianInt)*⟨a,-b⟩ := by
    rw [he]
    exact_mod_cast (Zsqrtd.intCast_dvd_intCast (d:=-1) (p : ℤ) (a^2+b^2)).2 h
  rcases gp.dvd_mul.mp dv with h|h
  · exact (Zsqrtd.intCast_dvd (p : ℤ) (⟨a,b⟩ : GaussianInt)).mp (by exact_mod_cast h)
  · simpa using (Zsqrtd.intCast_dvd (p : ℤ) (⟨a,-b⟩ : GaussianInt)).mp (by exact_mod_cast h)

theorem inert_descent {p : ℕ} (hp : p.Prime) (hm : p%4=3) {x y k : ℤ}
    (eqn : y^2+k^2=x^3) (dy : (p : ℤ)∣y) (dk : (p : ℤ)∣k) :
    ∃ a b c : ℤ, x=(p : ℤ)^2*a ∧ y=(p : ℤ)^3*b ∧ k=(p : ℤ)^3*c ∧ b^2+c^2=a^3 := by
  have prime := Nat.prime_iff_prime_int.mp hp
  have nz : (p : ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have px : (p : ℤ)∣x := by
    apply prime.dvd_of_dvd_pow
    rw [←eqn]
    exact dvd_add (dvd_pow dy (by decide)) (dvd_pow dk (by decide))
  obtain ⟨x1,rfl⟩ := px
  obtain ⟨y1,rfl⟩ := dy
  obtain ⟨k1,rfl⟩ := dk
  have e1 : y1^2+k1^2=(p : ℤ)*x1^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    linear_combination eqn
  obtain ⟨⟨y2,rfl⟩,⟨k2,rfl⟩⟩ := inert_sums hp hm (e1 ▸ dvd_mul_right (p : ℤ) (x1^3))
  have e2 : (p : ℤ)*(y2^2+k2^2)=x1^3 := by
    apply mul_left_cancel₀ nz
    linear_combination e1
  have px1 : (p : ℤ)∣x1 := prime.dvd_of_dvd_pow (e2 ▸ dvd_mul_right (p : ℤ) (y2^2+k2^2))
  obtain ⟨x2,rfl⟩ := px1
  have e3 : y2^2+k2^2=(p : ℤ)^2*x2^3 := by
    apply mul_left_cancel₀ nz
    linear_combination e2
  have dk2 : (p : ℤ)∣y2^2+k2^2 :=
    e3 ▸ dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by decide : 2≠0)) _
  obtain ⟨⟨y3,rfl⟩,⟨k3,rfl⟩⟩ := inert_sums hp hm dk2
  refine ⟨x2,y3,k3,by ring,by ring,by ring,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  linear_combination e3

theorem pell_step {x y : ℤ} (h : (fun x y : ℤ => (x%28,y%28) ∈ ([(1,0),(2,1),(7,4),(26,15),(13,0),(26,13),(7,24),(2,27)] : List (ℤ×ℤ))) x y) : (fun x y : ℤ => (x%28,y%28) ∈ ([(1,0),(2,1),(7,4),(26,15),(13,0),(26,13),(7,24),(2,27)] : List (ℤ×ℤ))) (2*x+3*y) (x+2*y) := by
  have xc : (2*x+3*y)%28=(2*(x%28)+3*(y%28))%28 := by omega
  have yc : (x+2*y)%28=(x%28+2*(y%28))%28 := by omega
  try dsimp only
  rw [xc,yc]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide

theorem pell_residues (x y : ℤ) (hx : 0 < x) (hy : 0 ≤ y)
    (h : x^2=3*y^2+1) : (fun x y : ℤ => (x%28,y%28) ∈ ([(1,0),(2,1),(7,4),(26,15),(13,0),(26,13),(7,24),(2,27)] : List (ℤ×ℤ))) x y := by
  by_cases z : y=0
  · subst y
    have : x=1 := by nlinarith [sq_nonneg (x-1)]
    subst x
    try dsimp only
    decide
  have ypos : 1≤y := by omega
  have lower : y<x := by
    by_contra! le
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0≤y+x by omega),sq_nonneg y]
  have one : 1≤y^2 := by nlinarith [mul_nonneg (show 0≤y-1 by omega) (show 0≤y+1 by omega)]
  have xtwo : x≤2*y := by
    by_contra! gt
    nlinarith [mul_pos (show 0<x-2*y by omega) (show 0<x+2*y by omega)]
  have gap : 3*y<2*x := by
    by_contra! le
    nlinarith [mul_nonneg (show 0≤3*y-2*x by omega) (show 0≤3*y+2*x by omega),sq_nonneg y]
  have prev := pell_residues (2*x-3*y) (2*y-x) (by omega) (by omega) (by nlinarith)
  have grow := pell_step prev
  convert grow using 1 <;> ring
termination_by y.toNat
decreasing_by omega

theorem pell_prime_seven {p : ℕ} (hp : p.Prime) (hmod : p%4=3) {b : ℤ}
    (h : (p : ℤ)^2=3*b^2+1) : p=7 := by
  have ha : (p : ℤ)^2=3*|b|^2+1 := by rwa [sq_abs]
  have rr := pell_residues p |b| (by exact_mod_cast hp.pos) (abs_nonneg _) ha
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at rr
  have pm : (p : ℤ)%4=3 := by exact_mod_cast hmod
  have seven : 7∣p := by omega
  exact (hp.eq_one_or_self_of_dvd 7 seven).resolve_left (by decide) |>.symm

theorem odd_of_inert {k : ℤ} (h : (fun k : ℤ => ∀ p : ℕ, p.Prime → (p:ℤ)∣k → p%4=3) k) : Odd k := by
  rcases Int.even_or_odd k with he|ho
  · have f := h 2 Nat.prime_two (even_iff_two_dvd.mp he)
    contradiction
  · exact ho

theorem inert_shape (k x y : ℤ) (hk : 0<k) (support : (fun k : ℤ => ∀ p : ℕ, p.Prime → (p:ℤ)∣k → p%4=3) k)
    (eqn : y^2+k^2=x^3) : ∃ d a b : ℤ, 0<d ∧
    k=d^3*(b*(3*a^2-b^2)) ∧ y=d^3*(a*(a^2-3*b^2)) ∧ x=d^2*(a^2+b^2) := by
  by_cases cop : IsCoprime y k
  · obtain ⟨a,b,kk,yy,xx⟩ := cubic_form (odd_of_inert support) cop eqn
    exact ⟨1,a,b,by decide,by simpa using kk,by simpa using yy,by simpa using xx⟩
  have nc : ¬ y.natAbs.Coprime k.natAbs := by
    simpa only [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Nat.coprime_iff_gcd_eq_one] using cop
  obtain ⟨p,hp,dy,dk⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
  have pk : (p : ℤ)∣k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr dk)
  have py : (p : ℤ)∣y := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr dy)
  obtain ⟨x2,y2,k2,xx,yy,kk,e⟩ := inert_descent hp (support p hp pk) eqn py pk
  have ppos : (1:ℤ)<p := by exact_mod_cast hp.one_lt
  have pp : (1:ℤ)<(p:ℤ)^3 := by exact one_lt_pow₀ ppos (by decide)
  have kp : 0<k2 := by
    by_contra! le
    have := mul_nonpos_of_nonneg_of_nonpos (show 0≤(p:ℤ)^3 by positivity) le
    omega
  have sup : (fun k : ℤ => ∀ p : ℕ, p.Prime → (p:ℤ)∣k → p%4=3) k2 := fun q hq qk => support q hq (kk ▸ dvd_mul_of_dvd_right qk _)
  obtain ⟨t,a,b,tpos,ke,ye,xe⟩ := inert_shape k2 x2 y2 kp sup e
  refine ⟨(p : ℤ)*t,a,b,by positivity,?_,?_,?_⟩
  · rw [kk,ke];ring
  · rw [yy,ye];ring
  · rw [xx,xe];ring
termination_by k.toNat
decreasing_by
  have hlt : k2<k := by nlinarith [mul_pos (sub_pos.mpr pp) kp]
  omega

theorem polynomial_bound {s a b : ℤ} (hs : 0<s) (h : s=b*(3*a^2-b^2)) :
    3*(a^2+b^2) ≤ 4*s^2+s := by
  have db : |b|∣s := (abs_dvd _ _).mpr (h ▸ dvd_mul_right b _)
  have dc : |3*a^2-b^2|∣s := (abs_dvd _ _).mpr (h ▸ dvd_mul_left _ _)
  have hb := Int.le_of_dvd hs db
  have hc := (le_abs_self (3*a^2-b^2)).trans (Int.le_of_dvd hs dc)
  have bs := mul_self_le_mul_self (abs_nonneg b) hb
  rw [←sq, sq_abs] at bs
  nlinarith

theorem all_inert_bound {k x y : ℤ} (hk : 0<k) (support : (fun k : ℤ => ∀ p : ℕ, p.Prime → (p:ℤ)∣k → p%4=3) k)
    (eqn : y^2+k^2=x^3) : 3*x≤4*k^2+k := by
  obtain ⟨d,a,b,hd,kk,_,xx⟩ := inert_shape k x y hk support eqn
  let s := b*(3*a^2-b^2)
  change k=d^3*s at kk
  have sp : 0<s := by
    by_contra! le
    have := mul_nonpos_of_nonneg_of_nonpos (show 0≤d^3 by positivity) le
    omega
  have bound := polynomial_bound sp (show s=b*(3*a^2-b^2) from rfl)
  have d1 : 1≤d := by omega
  have d2 : d≤d^2 := by nlinarith [mul_nonneg (show 0≤d by omega) (sub_nonneg.mpr d1)]
  have d3 : d^2≤d^3 := by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr d1)]
  have h1 : d*s ≤ k := kk ▸ mul_le_mul_of_nonneg_right (d2.trans d3) sp.le
  have h2 : d^2*s ≤ k := kk ▸ mul_le_mul_of_nonneg_right d3 sp.le
  have hsquare := mul_self_le_mul_self (mul_nonneg hd.le sp.le) h1
  nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr bound)]

theorem prime_coordinates {p : ℕ} (hp : p.Prime) (ho : Odd p) {x y : ℤ}
    (cop : IsCoprime y (p : ℤ)) (eqn : y^2+(p : ℤ)^2=x^3) :
    (∃ a : ℤ, (p : ℤ)=3*a^2-1 ∧ x=a^2+1) ∨
    (∃ a : ℤ, (p : ℤ)^2=3*a^2+1 ∧ x=a^2+(p : ℤ)^2) := by
  obtain ⟨a,b,kk,_,xx⟩ := cubic_form (by exact_mod_cast ho) cop eqn
  have d : b.natAbs∣p := Int.dvd_natCast.mp (kk ▸ dvd_mul_right b _)
  have cases := hp.eq_one_or_self_of_dvd b.natAbs d
  have sign := Int.natAbs_eq b
  have split : b=1 ∨ b= -1 ∨ b=(p:ℤ) ∨ b= -(p:ℤ) := by omega
  have pos : 1<(p:ℤ) := by exact_mod_cast hp.one_lt
  rcases split with b1|b1|b1|b1
  · subst b
    left
    exact ⟨a,by nlinarith,by nlinarith⟩
  · subst b
    exfalso
    nlinarith [sq_nonneg a]
  · subst b
    have m : (1 : ℤ)=3*a^2-(p:ℤ)^2 := by
      apply mul_left_cancel₀ (show (p:ℤ)≠0 by omega)
      simpa using kk
    have h : ∃ r : ℤ, (p : ℤ)=3*r ∨ (p : ℤ)=3*r+1 ∨ (p : ℤ)=3*r+2 := ⟨(p:ℤ)/3,by omega⟩
    obtain ⟨r,e|e|e⟩ := h <;> rw [e] at m <;> ring_nf at m <;> omega
  · subst b
    have m : (1 : ℤ)=(p:ℤ)^2-3*a^2 := by
      apply mul_left_cancel₀ (show (p:ℤ)≠0 by omega)
      linear_combination kk
    right
    exact ⟨a,by nlinarith,by nlinarith⟩

theorem inert_prime_coprime {p : ℕ} (hp : p.Prime) (hm : p%4=3) {x y : ℤ}
    (eqn : y^2+(p : ℤ)^2=x^3) : IsCoprime y (p:ℤ) := by
  apply IsCoprime.symm
  apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
  intro py
  obtain ⟨_,_,c,_,_,pk,_⟩ := inert_descent hp hm eqn py (dvd_refl _)
  have pos : 1<(p:ℤ) := by exact_mod_cast hp.one_lt
  have bad := Int.le_of_dvd (show 0<(p:ℤ) by omega) (show (p:ℤ)^3∣(p:ℤ) from ⟨c,pk⟩)
  have sqbig : 1<(p:ℤ)^2 := one_lt_pow₀ pos (by decide)
  nlinarith [mul_pos (show 0<(p:ℤ) by omega) (sub_pos.mpr sqbig)]

theorem inert_prime_x {p : ℕ} (hp : p.Prime) (hm : p%4=3) {x y : ℤ}
    (eqn : y^2+(p : ℤ)^2=x^3) :
    (p=7 ∧ x=65) ∨ (p≠7 ∧ 3*x=(p:ℤ)+4 ∧ ∃ a : ℤ, (p:ℤ)=3*a^2-1) := by
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  rcases prime_coordinates hp ho (inert_prime_coprime hp hm eqn) eqn with ⟨a,ke,xe⟩|⟨a,ke,xe⟩
  · right
    refine ⟨?_,by linarith, a,ke⟩
    rintro rfl
    norm_num at ke
    omega
  · have sev := pell_prime_seven hp hm ke
    subst p
    left
    norm_num at ke xe ⊢
    omega

theorem inert_prime_sparse {p : ℕ} (hp : p.Prime) (hm : p%4=3) : (solutions p).ncard≤1 := by
  have ss : (solutions p).Subsingleton := by
    rintro ⟨x,y⟩ ⟨ys,ey⟩ ⟨v,w⟩ ⟨ws,ew⟩
    change 0≤y at ys
    change 0≤w at ws
    change y^2=x^3-(p:ℤ)^2 at ey
    change w^2=v^3-(p:ℤ)^2 at ew
    have xx := inert_prime_x hp hm (show y^2+(p:ℤ)^2=x^3 by linarith)
    have vv := inert_prime_x hp hm (show w^2+(p:ℤ)^2=v^3 by linarith)
    have xv : x=v := by rcases xx with h|h <;> rcases vv with j|j <;> omega
    subst v
    exact Prod.ext rfl ((sq_eq_sq₀ ys ws).mp (by linarith))
  exact (Set.ncard_le_one_iff ss.finite).mpr (fun ha hb => ss ha hb)

theorem inert_prime_exists {p : ℕ} (hp : p.Prime) (hm : p%4=3) :
    (solutions p).Nonempty ↔ p=7 ∨ ∃ a : ℤ, (p:ℤ)=3*a^2-1 := by
  constructor
  · rintro ⟨⟨x,y⟩,_,e⟩
    change y^2=x^3-(p:ℤ)^2 at e
    rcases inert_prime_x hp hm (show y^2+(p:ℤ)^2=x^3 by linarith) with h|h
    · exact Or.inl h.1
    · exact Or.inr h.2.2
  · rintro (rfl|⟨a,ha⟩)
    · exact ⟨(65,524),by norm_num [solutions]⟩
    · refine ⟨(a^2+1,|a*(a^2-3)|),abs_nonneg _,?_⟩
      change |a*(a^2-3)|^2=(a^2+1)^3-(p:ℤ)^2
      rw [sq_abs,ha]
      ring

theorem ones {x y : ℤ} (h : y^2+1=x^3) : x=1 ∧ y=0 := by
  obtain ⟨a,b,he,hy,hx⟩ := cubic_form (k:=1) (by decide) (isCoprime_one_right) (by simpa using h)
  have db : |b|∣1 := (abs_dvd _ _).mpr (he ▸ dvd_mul_right b _)
  have := Int.le_of_dvd (show (0:ℤ)<1 by decide) db
  obtain ⟨blo,bhi⟩ := abs_le.mp this
  rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with hb|hb|hb <;> subst b
  · have az : a^2=0 := by nlinarith
    have azero : a=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp az
    subst a
    exact ⟨by norm_num at hx ⊢; assumption,by norm_num at hy ⊢; assumption⟩
  · norm_num at he
  · norm_num at he
    omega

theorem ramified_one {u t : ℤ} (eqn : t^2+1=2*u^3) : u=1 := by
  have oddt : Odd t := by
    rcases Int.even_or_odd t with ⟨j,hj⟩|h
    · rw [hj] at eqn
      ring_nf at eqn
      omega
    · exact h
  obtain ⟨j,hj⟩ := oddt
  have ej : (j+1)^2+j^2=u^3 := by rw [hj] at eqn; nlinarith
  have oldu : Odd u := by
    rcases Int.even_or_odd u with ⟨c,hc⟩|hu
    · rw [hc] at ej
      ring_nf at ej
      omega
    · exact hu
  have cop : IsCoprime (j+1) j := ⟨1,-1,by ring⟩
  obtain ⟨a,b,kf,yf,xf⟩ := cubic_form_odd_x oldu cop ej
  have factor : (a+b)*((a+b)^2-6*a*b)=1 := by linear_combination kf-yf
  have dv : |a+b|∣1 := (abs_dvd _ _).mpr (factor ▸ dvd_mul_right (a+b) _)
  have ab := abs_le.mp (Int.le_of_dvd (show (0:ℤ)<1 by decide) dv)
  have ab0 : a+b≠0 := by intro e; rw [e] at factor; norm_num at factor
  have cases : a+b= -1 ∨ a+b=1 := by omega
  rcases cases with hu|hu
  · rw [hu] at factor
    ring_nf at factor
    omega
  · rw [hu] at factor
    have sq1 : (a+b)^2=1 := by rw [hu];decide
    nlinarith

theorem twos {x y : ℤ} (hy : 0≤y) (h : y^2+4=x^3) :
    (x=2 ∧ y=2) ∨ (x=5 ∧ y=11) := by
  rcases Int.even_or_odd y with ⟨t,yt⟩|oy
  · have ex : Even x := by
      rcases Int.even_or_odd x with he|⟨c,hc⟩
      · exact he
      · rw [yt,hc] at h
        ring_nf at h
        omega
    obtain ⟨u,xu⟩ := ex
    have eqn : t^2+1=2*u^3 := by rw [yt,xu] at h; nlinarith
    have ue := ramified_one eqn
    left
    have xe : x=2 := by omega
    have sqr : y^2=(2:ℤ)^2 := by rw [xe] at h; nlinarith
    exact ⟨xe,(sq_eq_sq₀ hy (by decide)).mp sqr⟩
  · have xo : Odd x := odd_cube_root (y:=2) oy (by linarith)
    have cop : IsCoprime y (2:ℤ) := Int.isCoprime_two_right.mpr oy
    obtain ⟨a,b,kk,yy,xx⟩ := cubic_form_odd_x xo cop (show y^2+(2:ℤ)^2=x^3 by linarith)
    have dv : |b|∣2 := (abs_dvd _ _).mpr (kk ▸ dvd_mul_right b _)
    have ab := abs_le.mp (Int.le_of_dvd (show (0:ℤ)<2 by decide) dv)
    obtain ⟨lo,hi⟩ := ab
    have xe : x=5 ∨ x=2 := by
      interval_cases b <;> try norm_num at kk
      all_goals norm_num at xx
      all_goals omega
    rcases xe with xe|xe
    · right
      have sqr : y^2=(11:ℤ)^2 := by rw [xe] at h; nlinarith
      exact ⟨xe,(sq_eq_sq₀ hy (by decide)).mp sqr⟩
    · left
      have sqr : y^2=(2:ℤ)^2 := by rw [xe] at h; nlinarith
      exact ⟨xe,(sq_eq_sq₀ hy (by decide)).mp sqr⟩

theorem solutions_one : solutions 1={(1,0)} := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨_,e⟩
    change y^2=x^3-(1:ℤ)^2 at e
    obtain ⟨rfl,rfl⟩ := ones (show y^2+1=x^3 by nlinarith)
    rfl
  · intro h
    obtain ⟨rx,ry⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
    subst x;subst y
    norm_num [solutions]

theorem solutions_two : solutions 2={(2,2),(5,11)} := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨w,e⟩
    change y^2=x^3-(2:ℤ)^2 at e
    rcases twos w (show y^2+4=x^3 by nlinarith) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · rintro (h|h) <;> cases h <;> norm_num [solutions]

theorem least_two : IsLeast {m : ℕ | 0 < m ∧ (solutions m).ncard = 2} 2 := by
  constructor
  · exact ⟨by decide,solutions_two ▸ Set.ncard_pair (by decide)⟩
  · rintro k ⟨hk,cc⟩
    by_contra! lt
    have : k=1 := by omega
    subst k
    rw [solutions_one,Set.ncard_singleton] at cc
    contradiction

theorem even_ramification {x y s : ℤ} (ey : Even y) (hh : y^2+(4*s)^2=x^3) :
    ∃ u v w : ℤ, x=4*u ∧ y=8*v ∧ s=2*w ∧ v^2+w^2=u^3 := by
  obtain ⟨t,ty⟩ := ey
  have ex : Even x := by
    rcases Int.even_or_odd x with e|⟨a,xa⟩
    · exact e
    · rw [ty,xa] at hh;ring_nf at hh;omega
  obtain ⟨q,xq⟩ := ex
  have e1 : t^2+4*s^2=2*q^3 := by rw [ty,xq] at hh; nlinarith
  have et : Even t := by
    rcases Int.even_or_odd t with e|⟨u,tu⟩
    · exact e
    · rw [tu] at e1;ring_nf at e1;omega
  obtain ⟨r,tr⟩ := et
  have e2 : 2*(r^2+s^2)=q^3 := by rw [tr] at e1; nlinarith
  have eq : Even q := by
    rcases Int.even_or_odd q with e|⟨u,qu⟩
    · exact e
    · rw [qu] at e2;ring_nf at e2;omega
  obtain ⟨u,qu⟩ := eq
  have e3 : r^2+s^2=4*u^3 := by rw [qu] at e2; nlinarith
  rcases Int.even_or_odd r with ⟨v,rv⟩|⟨v,rv⟩ <;>
    rcases Int.even_or_odd s with ⟨w,sw⟩|⟨w,sw⟩ <;> rw [rv,sw] at e3 <;> ring_nf at e3
  · exact ⟨u,v,w,by omega,by omega,by omega,by linarith⟩
  all_goals omega

theorem pure_two_even {e : ℕ} (he : 2≤e) {x y : ℤ} (eqn : y^2+((2:ℤ)^e)^2=x^3) : Even y := by
  rcases Int.even_or_odd y with ey|oy
  · exact ey
  exfalso
  let k := (2:ℤ)^e
  have xo : Odd x := odd_cube_root (y:=k) oy (by linarith)
  have cop : IsCoprime y k := (Int.isCoprime_two_right.mpr oy).pow_right
  obtain ⟨a,b,ke,_,xe⟩ := cubic_form_odd_x xo cop eqn
  let f := 3*a^2-b^2
  change k=b*f at ke
  have ofact : Odd f := by
    obtain ⟨z,ez⟩ := xo
    exact ⟨z+a^2-b^2,by dsimp [f];linarith⟩
  have cf : IsCoprime f k := (Int.isCoprime_two_right.mpr ofact).pow_right
  have unit := cf.isUnit_of_dvd (ke ▸ dvd_mul_left f b)
  have choices : f=1 ∨ f= -1 := Int.isUnit_iff.mp unit
  have d4 : (4:ℤ)∣k := by
    have := pow_dvd_pow (2:ℤ) he
    simpa [k] using this
  obtain ⟨v,hv⟩ := d4
  have rr : ∀ a : ZMod 16, 3*a^2≠1 ∧ 3*a^2≠ -1 := by decide
  rcases choices with f1|f1
  · have b4 : b=4*v := by rw [f1,mul_one] at ke;omega
    have val : 3*a^2-b^2 = 1 := f1
    have mm := congrArg (Int.castRingHom (ZMod 16)) val
    have bv : ((b : ℤ) : ZMod 16)^2=0 := by
      rw [b4,Int.cast_mul,mul_pow]
      change (4:ZMod 16)^2*(v:ZMod 16)^2=0
      rw [show (4:ZMod 16)^2=0 by decide,zero_mul]
    simp [bv,(rr (a:ZMod 16)).1] at mm
  · have b4 : b= -(4*v) := by rw [f1,mul_neg_one] at ke;omega
    have val : 3*a^2-b^2 = -1 := f1
    have mm := congrArg (Int.castRingHom (ZMod 16)) val
    have bv : ((b : ℤ) : ZMod 16)^2=0 := by
      rw [b4,Int.cast_neg,neg_sq,Int.cast_mul,mul_pow]
      change (4:ZMod 16)^2*(v:ZMod 16)^2=0
      rw [show (4:ZMod 16)^2=0 by decide,zero_mul]
    simp [bv,(rr (a:ZMod 16)).2] at mm

theorem four_empty : solutions 4 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ ⟨_,eqn⟩
  change y^2=x^3-(4:ℤ)^2 at eqn
  have ey := pure_two_even (e:=2) (by decide) (x:=x) (y:=y) (by nlinarith)
  obtain ⟨_,_,w,_,_,f,_⟩ := even_ramification (s:=1) ey (by nlinarith)
  omega

theorem two_cube_scale (e : ℕ) : solutions (2^(e+3)) =
    (fun z : ℤ×ℤ => (4*z.1,8*z.2)) '' solutions (2^e) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨hy,eqn⟩
    change 0≤y at hy
    change y^2=x^3-((2^(e+3):ℕ):ℤ)^2 at eqn
    push_cast at eqn
    have ey := pure_two_even (e:=e+3) (by omega) (x:=x) (y:=y) (by linarith)
    have key : y^2+(4*(2*(2:ℤ)^e))^2=x^3 := by rw [pow_add] at eqn; nlinarith
    obtain ⟨u,v,w,xu,yv,sw,eq⟩ := even_ramification ey key
    have we : w=(2:ℤ)^e := by omega
    refine ⟨(u,v),⟨by change 0≤v;omega,?_⟩,Prod.ext xu.symm yv.symm⟩
    change v^2=u^3-((2^e:ℕ):ℤ)^2
    push_cast
    rw [we] at eq
    linarith
  · rintro ⟨⟨u,v⟩,⟨hv,eqn⟩,eq⟩
    obtain ⟨xu,yv⟩ := Prod.mk.inj eq
    change 4*u=x at xu
    change 8*v=y at yv
    change 0≤v at hv
    change v^2=u^3-((2^e:ℕ):ℤ)^2 at eqn
    subst x;subst y
    refine ⟨by change 0≤8*v;omega,?_⟩
    change (8*v)^2=(4*u)^3-((2^(e+3):ℕ):ℤ)^2
    push_cast at eqn ⊢
    rw [pow_add]
    nlinarith

theorem two_counts (e : ℕ) : (solutions (2^e)).ncard =
    if e%3=0 then 1 else if e%3=1 then 2 else 0 := by
  by_cases h : 3≤e
  · obtain ⟨r,rfl⟩ : ∃ r,e=r+3 := ⟨e-3,by omega⟩
    rw [two_cube_scale,Set.ncard_image_of_injective, two_counts r]
    · simp
    · rintro ⟨a,b⟩ ⟨c,d⟩ hz
      obtain ⟨ha,hb⟩ := Prod.mk.inj hz
      dsimp at ha hb
      exact Prod.ext (by omega) (by omega)
  · interval_cases e <;> norm_num [solutions_one,solutions_two,four_empty,Set.ncard_pair]
termination_by e

theorem finite_image {k : ℕ} (hk : 0<k) (sup : (fun k : ℤ => ∀ p : ℕ, p.Prime → (p:ℤ)∣k → p%4=3) (k:ℤ)) :
    solutions k = (fun x : ℤ => (x,Int.sqrt (x^3-(k:ℤ)^2))) '' (↑((fun k : ℕ => (Icc (0:ℤ) ((4*(k:ℤ)^2+k)/3)).filter (fun x => (Int.sqrt (x^3-(k:ℤ)^2))^2=x^3-(k:ℤ)^2)) k) : Set ℤ) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨hy,eqn⟩
    change 0≤y at hy
    change y^2=x^3-(k:ℤ)^2 at eqn
    have he : y^2+(k:ℤ)^2=x^3 := by linarith
    have cap := all_inert_bound (by exact_mod_cast hk) sup he
    have pos : 0≤x := by
      by_contra! neg
      have hneg : x^3<0 := by simpa using (Odd.pow_neg (by decide : Odd 3) neg)
      nlinarith [sq_nonneg y,sq_nonneg (k:ℤ)]
    have rt : Int.sqrt (x^3-(k:ℤ)^2)=y := by
      rw [←eqn,sq,Int.sqrt_eq,Int.natAbs_of_nonneg hy]
    refine ⟨x,?_,Prod.ext rfl rt⟩
    change x∈(Icc 0 ((4*(k:ℤ)^2+k)/3)).filter _
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,by omega⟩,by simpa only [rt] using eqn⟩
  · rintro ⟨z,hz,eq⟩
    obtain ⟨zx,zy⟩ := Prod.mk.inj eq
    change z=x at zx
    change Int.sqrt (z^3-(k:ℤ)^2)=y at zy
    subst x;subst y
    exact ⟨Int.sqrt_nonneg _,(mem_filter.mp hz).2⟩

theorem finite_count {k : ℕ} (hk : 0<k) (sup : (fun k : ℤ => ∀ p : ℕ, p.Prime → (p:ℤ)∣k → p%4=3) (k:ℤ)) :
    (solutions k).ncard=((fun k : ℕ => (Icc (0:ℤ) ((4*(k:ℤ)^2+k)/3)).filter (fun x => (Int.sqrt (x^3-(k:ℤ)^2))^2=x^3-(k:ℤ)^2)) k).card := by
  rw [finite_image hk sup,Set.ncard_image_of_injective,Set.ncard_coe_finset]
  exact fun _ _ h => congrArg Prod.fst h

theorem earlier (main : type_of% @OMA.S_oeis_a392548.main) {k n : ℕ}
    (hp : 0<k) (ho : Odd k) (hn : 1<n) (he : (solutions k).ncard=n) : (fun k n : ℕ => ∃ t<k, 0<t ∧ Even t ∧ (solutions t).ncard=n) k n := by
  classical
  let P := fun m : ℕ => 0 < m ∧ (solutions m).ncard = n
  have ex : ∃ m,P m := ⟨k,hp,he⟩
  let t := Nat.find ex
  have ht : P t := Nat.find_spec ex
  have least : IsLeast {m | P m} t := ⟨ht,fun a ha => Nat.find_min' ex ha⟩
  have et := main n hn t least
  have le : t≤k := least.2 ⟨hp,he⟩
  have ne : t≠k := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) et
  exact ⟨t,lt_of_le_of_ne le ne,ht.1,et,ht.2⟩

theorem no_split_inert {k : ℕ} (ho : Odd k)
    (no : ¬∃ p : ℕ, p.Prime ∧ p∣k ∧ p%4=1) : (fun k : ℤ => ∀ p : ℕ, p.Prime → (p:ℤ)∣k → p%4=3) (k:ℤ) := by
  intro p hp hk
  have dk : p∣k := by exact_mod_cast hk
  have two : ¬2∣p := by
    intro dp
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (dp.trans dk))
  by_contra! ne
  have on : p%4=1 := by omega
  exact no ⟨p,hp,dk,on⟩

theorem split_suffices
    (split : ∀ k : ℕ, 0<k → Odd k → (∃ p : ℕ, p.Prime ∧ p∣k ∧ p%4=1) →
      2<(solutions k).ncard → (fun k n : ℕ => ∃ t<k, 0<t ∧ Even t ∧ (solutions t).ncard=n) k (solutions k).ncard)
    (inert : ∀ k : ℕ, 0<k → Odd k → ¬k.Prime → (fun k : ℤ => ∀ p : ℕ, p.Prime → (p:ℤ)∣k → p%4=3) (k:ℤ) →
      2<((fun k : ℕ => (Icc (0:ℤ) ((4*(k:ℤ)^2+k)/3)).filter (fun x => (Int.sqrt (x^3-(k:ℤ)^2))^2=x^3-(k:ℤ)^2)) k).card → (fun k n : ℕ => ∃ t<k, 0<t ∧ Even t ∧ (solutions t).ncard=n) k ((fun k : ℕ => (Icc (0:ℤ) ((4*(k:ℤ)^2+k)/3)).filter (fun x => (Int.sqrt (x^3-(k:ℤ)^2))^2=x^3-(k:ℤ)^2)) k).card) :
    type_of% @OMA.S_oeis_a392548.main := by
  intro n hn k least
  obtain ⟨positive,count⟩ := least.1
  by_cases ntwo : n=2
  · rw [ntwo] at least
    have eq : k=2 := least.unique least_two
    rw [eq]
    decide
  have n3 : 2<n := by omega
  rcases Nat.even_or_odd k with e|odd
  · exact e
  exfalso
  have contra : (fun k n : ℕ => ∃ t<k, 0<t ∧ Even t ∧ (solutions t).ncard=n) k n → False := by
    rintro ⟨t,lt,pt,_,cc⟩
    exact (not_le.mpr lt) (least.2 ⟨pt,cc⟩)
  by_cases ss : ∃ p : ℕ, p.Prime ∧ p∣k ∧ p%4=1
  · apply contra
    rw [←count]
    exact split k positive odd ss (by omega)
  have sup := no_split_inert odd ss
  have comp : ¬ k.Prime := by
    intro h
    have mod4 := sup k h (dvd_refl _)
    have small := inert_prime_sparse h mod4
    omega
  have val := finite_count positive sup
  have res := inert k positive odd comp sup (by omega)
  exact contra (by simpa only [←val,count] using res)

end ParallelMordell

namespace OMA.R_oeis_a392548_R1

open OMA.S_oeis_a392548 ParallelMordell Finset

/-- Coefficients with a split prime factor and at least three points. -/
def H1 : Prop :=
  ∀ k : ℕ, 0<k → Odd k → (∃ p : ℕ, p.Prime ∧ p∣k ∧ p%4=1) →
  2<(solutions k).ncard → ∃ t<k, 0<t ∧ Even t ∧ (solutions t).ncard=(solutions k).ncard

/-- Composite coefficients supported on inert primes, with an explicit finite count. -/
def H2 : Prop :=
  ∀ k : ℕ, 0<k → Odd k → ¬k.Prime → (∀ p : ℕ, p.Prime → (p:ℤ)∣(k:ℤ) → p%4=3) →
  let C := ((Icc (0:ℤ) ((4*(k:ℤ)^2+k)/3)).filter (fun x => (Int.sqrt (x^3-(k:ℤ)^2))^2=x^3-(k:ℤ)^2)).card
  2<C → ∃ t<k, 0<t ∧ Even t ∧ (solutions t).ncard=C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392548.main :=
  split_suffices

theorem equivalence : (type_of% @OMA.S_oeis_a392548.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro k kp ko _ cnt
      exact earlier h kp ko (by omega) rfl
    · intro k kp ko _ sup C cnt
      have eq := finite_count kp sup
      exact earlier h kp ko (lt_trans (by decide : 1<2) cnt) eq
  · rintro ⟨h1,h2⟩
    exact main h1 h2

end OMA.R_oeis_a392548_R1
