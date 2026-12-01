import OMAStatements.S_oeis_a351376

/-!
# Mixed cubes and fifth powers: local universality and global gap bounds

Zhi-Wei Sun asks whether n+z^5+m^5=x^3+y^3 has nonnegative integral
solutions for every n. We prove that every positive modulus admits
solutions for every residue, and every arithmetic progression contains
arbitrarily large exactly represented integers. In the prime field there
are at least (p+14)/15 possible intermediate sums of two cubes that
also match a translated sum of two fifth powers. We use polynomial
fiber bounds, Cauchy–Davenport, an explicit nonsingular lift, and CRT.

There is an absolute constant K such that every n has a represented
integer n+g above it with (g+1)^225 ≤ K(n+1)^64. Choose a cube below,
then a cube above the remaining deficit, then greedily remove two
fifth powers from the overshoot. Four root-approximation losses give
exponent (2/3)^2(4/5)^2 = 64/225.

Every positive n has infinitely many rational solutions with one fifth root zero
and the other a positive integer. Symmetric cubes about 8u⁵ differ from the
single fifth power (4u³)⁵ by 48u⁵v². An explicit integral polynomial identity
at multiplier 6nk gives the rational solutions after division, and the
remaining integer descent can be restricted to primes dividing six times
its destination. This proves H1. Unspecialized integral universality remains open.

Source: Zhi-Wei Sun, OEIS A351376 (2022). Registered by @JeremyDevs.
First reduction PR #130097 was submitted independently by @josephabickel.
-/

namespace SunCubesFifths
open Finset
open scoped Pointwise

private theorem mem_powers {p d : ℕ} [Fact p.Prime] (a : ZMod p) :
    a∈(Finset.univ.image (fun x : ZMod p => x^d)) ↔ ∃ x : ZMod p, x^d=a := by
  classical
  simp

private theorem power_count (p d : ℕ) [Fact p.Prime] (hd : 0<d) :
    p-1 ≤ d*(((Finset.univ.image (fun x : ZMod p => x^d))).card-1) := by
  classical
  let U := (univ : Finset (ZMod p)).erase 0
  have bound : U.card ≤ d*(U.image (fun x => x^d)).card := by
    apply Finset.card_le_mul_card_image
    intro a _
    calc
      _ ≤ ((Polynomial.nthRoots d a).toFinset).card := by
        apply card_le_card
        intro y hy
        simp only [Multiset.mem_toFinset,Polynomial.mem_nthRoots hd]
        exact (mem_filter.mp hy).2
      _ ≤ (Polynomial.nthRoots d a).card := Multiset.toFinset_card_le _
      _ ≤ d := Polynomial.card_nthRoots _ _
  have image_eq : U.image (fun x => x^d) = ((Finset.univ.image (fun x : ZMod p => x^d))).erase 0 := by
    ext a
    simp only [mem_image,mem_erase,U,mem_univ,and_true,true_and]
    constructor
    · rintro ⟨x,nz,rfl⟩
      exact ⟨pow_ne_zero _ nz,x,rfl⟩
    · rintro ⟨nz,x,rfl⟩
      exact ⟨x,by intro E;subst x;simp [hd.ne'] at nz,rfl⟩
  have z : 0∈(Finset.univ.image (fun x : ZMod p => x^d)) := (mem_powers _).mpr ⟨0,zero_pow hd.ne'⟩
  rw [image_eq,card_erase_of_mem z] at bound
  simpa [U,ZMod.card] using bound

/-- Many distinct intermediate cube sums can be paired with a fifth-power sum. -/
theorem common_count (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    p+14 ≤ let C := (Finset.univ.image (fun x : ZMod p => x^3))
    let F := (Finset.univ.image (fun x : ZMod p => x^5))
    15*((C+C) ∩ ((F+F).image (fun x => a+x))).card := by
  classical
  let C := (Finset.univ.image (fun x : ZMod p => x^3))
  let F := (Finset.univ.image (fun x : ZMod p => x^5))
  have C0 : 0∈C := (mem_powers _).mpr ⟨0,by norm_num⟩
  have F0 : 0∈F := (mem_powers _).mpr ⟨0,by norm_num⟩
  have C1 := power_count p 3 (by decide)
  have F1 := power_count p 5 (by decide)
  change p-1 ≤ 3*(C.card-1) at C1
  change p-1 ≤ 5*(F.card-1) at F1
  have Cne : C.Nonempty := ⟨0,C0⟩
  have Fne : F.Nonempty := ⟨0,F0⟩
  have c0 := card_pos.mpr Cne
  have f0 := card_pos.mpr Fne
  have A := ZMod.cauchy_davenport (Fact.out : p.Prime) Cne Cne
  have B := ZMod.cauchy_davenport (Fact.out : p.Prime) Fne Fne
  let V := (F+F).image (fun x => a+x)
  have veq : V.card=(F+F).card := card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  have eq := card_union_add_card_inter (C+C) V
  have ub := card_le_univ ((C+C)∪V)
  rw [ZMod.card] at ub
  change p+14 ≤ 15*((C+C)∩V).card
  have hp := (Fact.out : p.Prime).two_le
  omega

theorem field_solution (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ∃ x y z m : ZMod p, x^3+y^3-(z^5+m^5)=a := by
  let C := (Finset.univ.image (fun x : ZMod p => x^3))
  let F := (Finset.univ.image (fun x : ZMod p => x^5))
  have c := common_count p a
  change p+14 ≤ 15*((C+C) ∩ ((F+F).image (fun x => a+x))).card at c
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (by omega : 0 < ((C+C) ∩ ((F+F).image (fun x => a+x))).card)
  obtain ⟨L,R⟩ := Finset.mem_inter.mp hs
  obtain ⟨X,hX,Y,hY,E⟩ := Finset.mem_add.mp L
  obtain ⟨u,hu,E'⟩ := Finset.mem_image.mp R
  obtain ⟨Z,hZ,M,hM,F⟩ := Finset.mem_add.mp hu
  obtain ⟨x,rfl⟩ := (mem_powers _).mp hX
  obtain ⟨y,rfl⟩ := (mem_powers _).mp hY
  obtain ⟨z,rfl⟩ := (mem_powers _).mp hZ
  obtain ⟨m,rfl⟩ := (mem_powers _).mp hM
  exact ⟨x,y,z,m,by linear_combination E - E' - F⟩

end SunCubesFifths

namespace SunCubesFifths

private theorem power_expansion (x M h : ℤ) (d : ℕ) :
    ∃ q : ℤ, (x+M*h)^d=x^d+M*((d:ℤ)*x^(d-1)*h)+M^2*q := by
  induction d with
  | zero => exact ⟨0,by simp⟩
  | succ d ih =>
    cases d with
    | zero => exact ⟨0,by simp⟩
    | succ j =>
      obtain ⟨q,E⟩ := ih
      simp only [Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one] at E ⊢
      refine ⟨x*q+(((j:ℤ)+1)*x^j*h+M*q)*h,?_⟩
      rw [pow_succ (x+M*h),E]
      simp only [pow_succ]; ring

/-- A prime-field root with nonzero derivative lifts to every higher precision. -/
theorem lift_power {p : ℕ} [Fact p.Prime] (d : ℕ) (x N : ℤ)
    (base : x^d ≡ N [ZMOD p]) (unit : (d:ZMod p)*(x:ZMod p)^(d-1) ≠ 0)
    (k : ℕ) : ∃ v : ℤ, (v:ZMod p)=(x:ZMod p) ∧ v^d ≡ N [ZMOD (p:ℤ)^(k+1)] := by
  induction k with
  | zero => exact ⟨x,rfl,by simpa using base⟩
  | succ k ih =>
    obtain ⟨v,res,near⟩ := ih
    let M := (p:ℤ)^(k+1)
    obtain ⟨e,he⟩ := Int.modEq_iff_add_fac.mp near
    let c : ZMod p := (d:ZMod p)*(v:ZMod p)^(d-1)
    have cn : c≠0 := by dsimp [c];rwa [res]
    let h : ℤ := ((e:ZMod p)/c).val
    have hv : (h:ZMod p)=(e:ZMod p)/c := by simp [h]
    have eq : (((d:ℤ)*v^(d-1)*h:ℤ):ZMod p)=(e:ZMod p) := by
      push_cast; rw [hv]; change c*(_/c)=_;field_simp
    obtain ⟨q,hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp eq
    have E : e=(d:ℤ)*v^(d-1)*h+(p:ℤ)*q := by omega
    obtain ⟨t,T⟩ := power_expansion v M h d
    refine ⟨v+M*h,?_,?_⟩
    · simp [M,res]
    · apply Int.modEq_iff_dvd.mpr
      use q-(p:ℤ)^k*t
      change N=v^d+M*e at he
      rw [he,T,E]
      dsimp [M];ring

end SunCubesFifths

namespace SunCubesFifths

theorem smooth_field (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ∃ x y z m : ZMod p, x^3+y^3-(z^5+m^5)=a ∧
    (3*x^2≠0 ∨ 3*y^2≠0 ∨ 5*z^4≠0 ∨ 5*m^4≠0) := by
  by_cases p3 : p=3
  · subst p
    refine ⟨a+1,0,1,0,?_,Or.inr (Or.inr (Or.inl (by decide +revert)))⟩
    have H := FiniteField.pow_card (a+1)
    rw [ZMod.card] at H; rw [H];ring
  by_cases p5 : p=5
  · subst p
    refine ⟨1,0,1-a,0,?_,Or.inl (by decide +revert)⟩
    have H := FiniteField.pow_card (1-a)
    rw [ZMod.card] at H; rw [H];ring
  have nz (q : ℕ) (hq : q.Prime) (different : p ≠ q) : (q:ZMod p)≠0 := by
    intro h
    exact different ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h))
  have c3 : (3:ZMod p)≠0 := nz 3 (by decide) p3
  have c5 : (5:ZMod p)≠0 := nz 5 (by decide) p5
  by_cases zero : a=0
  · subst a;exact ⟨1,0,1,0,by ring,Or.inl (by simpa using c3)⟩
  obtain ⟨x,y,z,m,E⟩ := field_solution p a
  refine ⟨x,y,z,m,E,?_⟩
  by_contra! bad
  obtain ⟨B,C,D,F⟩ := bad
  have hx : x=0 := by simpa [c3] using B
  have hy : y=0 := by simpa [c3] using C
  have hz : z=0 := by simpa [c5] using D
  have hm : m=0 := by simpa [c5] using F
  simp [hx,hy,hz,hm] at E
  exact zero E.symm

end SunCubesFifths

namespace SunCubesFifths

theorem prime_power_solution (p : ℕ) [Fact p.Prime] (N : ℤ) (k : ℕ) : (∃ x y z m : ℤ, x^3+y^3-(z^5+m^5) ≡ N [ZMOD (((p:ℤ)^(k+1)):ℤ)]) := by
  obtain ⟨x,y,z,m,S,nonsing⟩ := smooth_field p (N:ZMod p)
  let X : ℤ := x.val
  let Y : ℤ := y.val
  let Z : ℤ := z.val
  let M : ℤ := m.val
  have casts : (X:ZMod p)=x ∧ (Y:ZMod p)=y ∧ (Z:ZMod p)=z ∧ (M:ZMod p)=m := by simp [X,Y,Z,M]
  obtain ⟨ex,ey,ez,em⟩ := casts
  have lift (d : ℕ) (v t : ℤ) (E : (v:ZMod p)^d=(t:ZMod p)) (U : (d:ZMod p)*(v:ZMod p)^(d-1)≠0) :
      ∃ v' : ℤ, v'^d ≡ t [ZMOD (p:ℤ)^(k+1)] := by
    have g : v^d ≡ t [ZMOD p] := (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast;exact E)
    obtain ⟨v',_,H⟩ := lift_power d v t g U k
    exact ⟨v',H⟩
  rcases nonsing with hx|hy|hz|hm
  · obtain ⟨v,H⟩ := lift 3 X (N-Y^3+Z^5+M^5) (by push_cast;rw [ex,ey,ez,em];linear_combination S) (by simpa [ex] using hx)
    refine ⟨v,Y,Z,M,?_⟩
    rw [Int.modEq_iff_dvd] at H ⊢
    convert H using 1; ring
  · obtain ⟨v,H⟩ := lift 3 Y (N-X^3+Z^5+M^5) (by push_cast;rw [ex,ey,ez,em];linear_combination S) (by simpa [ey] using hy)
    refine ⟨X,v,Z,M,?_⟩
    rw [Int.modEq_iff_dvd] at H ⊢
    convert H using 1; ring
  · obtain ⟨v,H⟩ := lift 5 Z (X^3+Y^3-M^5-N) (by push_cast;rw [ex,ey,em,ez];linear_combination -S) (by simpa [ez] using hz)
    refine ⟨X,Y,v,M,?_⟩
    replace H := H.symm
    rw [Int.modEq_iff_dvd] at H ⊢
    convert H using 1; ring
  · obtain ⟨v,H⟩ := lift 5 M (X^3+Y^3-Z^5-N) (by push_cast;rw [ex,ey,em,ez];linear_combination -S) (by simpa [em] using hm)
    refine ⟨X,Y,Z,v,?_⟩
    replace H := H.symm
    rw [Int.modEq_iff_dvd] at H ⊢
    convert H using 1; ring

theorem coprime_glue (N : ℤ) {q r : ℕ} (cop : q.Coprime r)
    (A : (∃ x y z m : ℤ, x^3+y^3-(z^5+m^5) ≡ N [ZMOD (q:ℤ)])) (B : (∃ x y z m : ℤ, x^3+y^3-(z^5+m^5) ≡ N [ZMOD (r:ℤ)])) : (∃ x y z m : ℤ, x^3+y^3-(z^5+m^5) ≡ N [ZMOD ((q*r:ℕ):ℤ)]) := by
  obtain ⟨x,y,z,m,H⟩ := A
  obtain ⟨x',y',z',m',H'⟩ := B
  obtain ⟨s,hs⟩ := Int.mod_coprime cop
  let f (a b : ℤ) := a+(q:ℤ)*s*(b-a)
  have left (a b : ℤ) : f a b ≡ a [ZMOD q] := by
    dsimp [f];rw [mul_assoc];exact Int.modEq_add_fac_self
  have right (a b : ℤ) : f a b ≡ b [ZMOD r] := by
    simpa [f] using (hs.mul_right (b-a)).add_left a
  have poly {Q x y z m x' y' z' m' : ℤ}
      (a : x≡x' [ZMOD Q]) (b : y≡y' [ZMOD Q]) (c : z≡z' [ZMOD Q]) (d : m≡m' [ZMOD Q]) :
      x^3+y^3-(z^5+m^5) ≡ x'^3+y'^3-(z'^5+m'^5) [ZMOD Q] :=
    ((a.pow 3).add (b.pow 3)).sub ((c.pow 5).add (d.pow 5))
  refine ⟨f x x',f y y',f z z',f m m',?_⟩
  rw [Nat.cast_mul]
  apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using cop)).mp
  exact ⟨(poly (left _ _) (left _ _) (left _ _) (left _ _)).trans H,
         (poly (right _ _) (right _ _) (right _ _) (right _ _)).trans H'⟩

theorem every_modulus (N : ℤ) (q : ℕ) (hq : 0<q) : (∃ x y z m : ℤ, x^3+y^3-(z^5+m^5) ≡ N [ZMOD (q:ℤ)]) := by
  revert hq
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => intro _; exact ⟨0,0,0,0,by simp [Int.ModEq]⟩
  | prime_pow p k prime positive =>
    intro _
    let : Fact p.Prime := ⟨prime⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    simpa using prime_power_solution p N j
  | coprime a b ha hb cop ia ib => intro _; exact coprime_glue N cop (ia (by omega)) (ib (by omega))

end SunCubesFifths

namespace SunCubesFifths

private theorem root_plus (d n u : ℕ) (h : u^d≤n) : (u+1)^d ≤ 2^d*(n+1) := by
  by_cases z : u=0
  · subst u;rw [Nat.zero_add,one_pow]; exact Nat.mul_pos (by positivity) (by omega)
  · have H := Nat.pow_le_pow_left (show u+1≤2*u by omega) d
    rw [mul_pow] at H
    exact H.trans (Nat.mul_le_mul_left _ (by omega))

private theorem cube_error (n u r : ℕ) (h : u^3≤n) (b : r+u^3≤(u+1)^3) :
    (r+1)^3 ≤ 4096*(n+1)^2 := by
  have s : r+1 ≤ 4*(u+1)^2 := by nlinarith only [b,Nat.zero_le (u^2),Nat.zero_le u]
  calc
    _ ≤ (4*(u+1)^2)^3 := Nat.pow_le_pow_left s _
    _ = 4^3*((u+1)^3)^2 := by ring
    _ ≤ 4^3*(2^3*(n+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (root_plus _ _ _ h) _)
    _ = _ := by ring

private theorem fifth_error (n u r : ℕ) (h : u^5≤n) (b : r+u^5≤(u+1)^5) :
    (r+1)^5 ≤ (6^5*32^4)*(n+1)^4 := by
  have s : r+1 ≤ 6*(u+1)^4 := by nlinarith only [b,Nat.zero_le (u^4),Nat.zero_le (u^3),Nat.zero_le (u^2),Nat.zero_le u]
  calc
    _ ≤ (6*(u+1)^4)^5 := Nat.pow_le_pow_left s _
    _ = 6^5*((u+1)^5)^4 := by ring
    _ ≤ 6^5*(2^5*(n+1))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (root_plus _ _ _ h) _)
    _ = _ := by ring

private theorem compose_bounds {A B C k j r s x y : ℕ}
    (h : A^k ≤ x*B^j) (h' : B^r ≤ y*C^s) :
    A^(k*r) ≤ (x^r*y^j)*C^(s*j) := by
  calc
    _ = (A^k)^r := pow_mul _ _ _
    _ ≤ (x*B^j)^r := Nat.pow_le_pow_left h _
    _ = x^r*(B^r)^j := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm j r]
    _ ≤ x^r*(y*C^s)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' _)
    _ = _ := by rw [mul_pow,←pow_mul,mul_assoc]

private theorem root_bounds (d n : ℕ) (pos : d ≠ 0) : ∃ x : ℕ, x^d≤n ∧ n<(x+1)^d :=
  ⟨Nat.nthRoot d n,Nat.pow_nthRoot_le (Or.inl pos),Nat.lt_pow_nthRoot_add_one pos n⟩

private theorem four_bounds {A B a b c g n : ℕ}
    (s1 : (a+1)^3 ≤ A*(n+1)^2) (s2 : (b+1)^3 ≤ A*(a+1)^2)
    (s3 : (c+1)^5 ≤ B*(b+1)^4) (s4 : (g+1)^5 ≤ B*(c+1)^4) :
    (g+1)^225 ≤ (B^45*(B^9*(A^3*A^2)^4)^4)*(n+1)^64 := by
  have t1 := compose_bounds s2 s1
  have t2 := compose_bounds s3 t1
  have t3 := compose_bounds s4 t2
  norm_num only [Nat.reduceMul] at t3
  exact t3

private theorem choose_gap (n : ℕ) : ∃ g a b c : ℕ, (∃ m x y z : ℕ, z ≤ m ∧ (n+g)+z^5+m^5=x^3+y^3) ∧
    (a+1)^3 ≤ 4096*(n+1)^2 ∧ (b+1)^3 ≤ 4096*(a+1)^2 ∧
    (c+1)^5 ≤ (6^5*32^4)*(b+1)^4 ∧ (g+1)^5 ≤ (6^5*32^4)*(c+1)^4 := by
  obtain ⟨x,X,XX⟩ := root_bounds 3 n (by decide)
  obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le X
  obtain ⟨v,V,VV⟩ := root_bounds 3 a (by decide)
  obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le VV.le
  obtain ⟨z,Z,ZZ⟩ := root_bounds 5 b (by decide)
  obtain ⟨c,ec⟩ := Nat.exists_eq_add_of_le Z
  obtain ⟨m,M,MM⟩ := root_bounds 5 c (by decide)
  obtain ⟨g,eg⟩ := Nat.exists_eq_add_of_le M
  refine ⟨g,a,b,c,?_,cube_error _ _ _ X (by omega),cube_error _ _ _ V (by omega),
      fifth_error _ _ _ Z (by omega),fifth_error _ _ _ M (by omega)⟩
  rcases le_total z m with h|h
  · exact ⟨m,x,v+1,z,h,by omega⟩
  · exact ⟨z,x,v+1,m,h,by omega⟩

/-- Every integer n has a represented integer within O((n+1)^(64/225))
above it. The exponent is stated using integer powers. -/
theorem short_gaps : ∃ K : ℕ, 0<K ∧ ∀ n : ℕ, ∃ g : ℕ,
    (∃ m x y z : ℕ, z ≤ m ∧ (n+g)+z^5+m^5=x^3+y^3) ∧ (g+1)^225 ≤ K*(n+1)^64 := by
  generalize hb : (6^5*32^4 : ℕ) = B
  generalize ha : (4096 : ℕ) = A
  have Ap : 0<A := by rw [←ha];decide
  have Bp : 0<B := by rw [←hb];positivity
  refine ⟨B^45*(B^9*(A^3*A^2)^4)^4,by positivity,?_⟩
  intro n
  obtain ⟨g,a,b,c,H,s1,s2,s3,s4⟩ := choose_gap n
  rw [ha] at s1 s2
  rw [hb] at s3 s4
  exact ⟨g,H,four_bounds s1 s2 s3 s4⟩

end SunCubesFifths

namespace SunCubesFifths

theorem natural_modulus (n q : ℕ) (hq : 0<q) :
    ∃ m x y z : ℕ, z ≤ m ∧ m < q ∧ x < q ∧ y < q ∧
      n+z^5+m^5 ≡ x^3+y^3 [MOD q] := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨X,Y,Z,M,H⟩ := every_modulus n q hq
  let f (v : ℤ) := (v:ZMod q).val
  have eq := (ZMod.intCast_eq_intCast_iff _ _ q).mpr H
  push_cast at eq
  have actual : n+f Z^5+f M^5 ≡ f X^3+f Y^3 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast; simp only [f,ZMod.natCast_zmod_val]; linear_combination -eq
  rcases le_total (f Z) (f M) with L|L
  · exact ⟨f M,f X,f Y,f Z,L,ZMod.val_lt _,ZMod.val_lt _,ZMod.val_lt _,actual⟩
  · have swap : n+f M^5+f Z^5=n+f Z^5+f M^5 := by omega
    exact ⟨f Z,f X,f Y,f M,L,ZMod.val_lt _,ZMod.val_lt _,ZMod.val_lt _,swap ▸ actual⟩

/-- Each residue class contains arbitrarily large exactly represented integers. -/
theorem progression (n q B : ℕ) (hq : 0<q) :
    ∃ t : ℕ, B<t ∧ t ≡ n [MOD q] ∧ (∃ m x y z : ℕ, z ≤ m ∧ t+z^5+m^5=x^3+y^3) := by
  obtain ⟨m,x,y,z,hzm,_,_,_,H⟩ := natural_modulus n q hq
  let u := x+q*(B+z^5+m^5+1)
  have ue : u ≡ x [MOD q] := by simp [u,Nat.ModEq]
  have growth : B+z^5+m^5 < u := by
    have big := Nat.le_mul_of_pos_left (B+z^5+m^5+1) hq
    dsimp [u]; omega
  have cube : u ≤ u^3 := by
    calc
      u = u^1 := (pow_one _).symm
      _ ≤ u^3 := Nat.pow_le_pow_right (by omega) (by decide)
  let t := u^3+y^3-(z^5+m^5)
  have E : t+z^5+m^5=u^3+y^3 := by dsimp [t]; omega
  refine ⟨t,by omega,?_,m,u,y,z,hzm,E⟩
  have L := ((ue.pow 3).add_right (y^3)).trans H.symm
  rw [←E] at L
  exact (L.add_right_cancel' _).add_right_cancel' _

theorem scale_fifteenth (n k : ℕ) (H : (∃ m x y z : ℕ, z ≤ m ∧ n+z^5+m^5=x^3+y^3)) : (∃ m x y z : ℕ, z ≤ m ∧ (k^15*n)+z^5+m^5=x^3+y^3) := by
  obtain ⟨m,x,y,z,le,E⟩ := H
  refine ⟨k^3*m,k^5*x,k^5*y,k^3*z,Nat.mul_le_mul_left _ le,?_⟩
  calc
    _ = k^15*(n+z^5+m^5) := by ring
    _ = _ := by rw [E];ring

theorem primitive_suffices (all : ∀ n : ℕ, (∀ k : ℕ, 2≤k → ¬ k^15∣n) → (∃ m x y z : ℕ, z ≤ m ∧ n+z^5+m^5=x^3+y^3)) :
    ∀ n : ℕ, (∃ m x y z : ℕ, z ≤ m ∧ n+z^5+m^5=x^3+y^3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n=0
    · subst n; exact ⟨0,0,0,0,by decide,by decide⟩
    by_cases free : ∀ k : ℕ, 2≤k → ¬ k^15∣n
    · exact all n free
    · push Not at free
      obtain ⟨k,big,div⟩ := free
      have large : 1<k^15 := Nat.one_lt_pow (by decide) big
      have L := ih (n/k^15) (Nat.div_lt_self (by omega) large)
      exact Nat.mul_div_cancel' div ▸ scale_fifteenth _ _ L

end SunCubesFifths

namespace SunCubesFifths

private theorem clear_one (r : ℚ≥0) (t k : ℕ) (h : r.den∣t) (positive : 0<k) :
    ∃ a : ℕ, (a:ℚ≥0)=(t:ℚ≥0)^k*r := by
  obtain ⟨u,eu⟩ := h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  refine ⟨t^j*u*r.num,?_⟩
  push_cast
  rw [pow_succ,←NNRat.den_mul_eq_num r]
  have T : (t:ℚ≥0)=r.den*(u:ℚ≥0) := by exact_mod_cast eu
  conv_rhs => rw [show (t:ℚ≥0)^(j:ℕ)*(t:ℚ≥0)*r=(t:ℚ≥0)^j*((t:ℚ≥0)*r) by ring]
  rw [show (t:ℚ≥0)*r=r.den*(u:ℚ≥0)*r by rw [T]]
  ring

/-- Nonnegative rational solutions are exactly integral solutions after a
positive fifteenth-power scaling of the right-hand side. -/
theorem rational_iff_scaled (n : ℕ) : (∃ m x y z : ℚ≥0, z ≤ m ∧ (n:ℚ≥0)+z^5+m^5=x^3+y^3) ↔ ∃ t : ℕ, 0<t ∧ (∃ m x y z : ℕ, z ≤ m ∧ (t^15*n)+z^5+m^5=x^3+y^3) := by
  constructor
  · rintro ⟨m,x,y,z,le,E⟩
    let t:=x.den*y.den*z.den*m.den
    have dp (u : ℚ≥0) : 0<u.den := u.den_pos
    have tp : 0<t := by dsimp [t]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (dp _) (dp _)) (dp _)) (dp _)
    obtain ⟨X,Xeq⟩ := clear_one x t 5 ⟨y.den*z.den*m.den,by dsimp [t];ring⟩ (by decide)
    obtain ⟨Y,Yeq⟩ := clear_one y t 5 ⟨x.den*z.den*m.den,by dsimp [t];ring⟩ (by decide)
    obtain ⟨Z,Zeq⟩ := clear_one z t 3 ⟨x.den*y.den*m.den,by dsimp [t];ring⟩ (by decide)
    obtain ⟨M,Meq⟩ := clear_one m t 3 ⟨x.den*y.den*z.den,by dsimp [t];ring⟩ (by decide)
    have ord : (Z:ℚ≥0)≤M := by rw [Zeq,Meq]; gcongr
    refine ⟨t,tp,M,X,Y,Z,by exact_mod_cast ord,?_⟩
    have Q : ((t^15*n:ℕ):ℚ≥0)+(Z:ℚ≥0)^5+(M:ℚ≥0)^5=(X:ℚ≥0)^3+(Y:ℚ≥0)^3 := by
      push_cast;rw [Xeq,Yeq,Zeq,Meq]
      calc
        _ = (t:ℚ≥0)^15*((n:ℚ≥0)+z^5+m^5) := by ring
        _ = _ := by rw [E];ring
    exact_mod_cast Q
  · rintro ⟨t,tp,m,x,y,z,le,E⟩
    have nz : (t:ℚ≥0)≠0 := by positivity
    refine ⟨(m:ℚ≥0)/t^3,(x:ℚ≥0)/t^5,(y:ℚ≥0)/t^5,(z:ℚ≥0)/t^3,
      div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity),?_⟩
    have Q : (t:ℚ≥0)^15*n+(z:ℚ≥0)^5+(m:ℚ≥0)^5=(x:ℚ≥0)^3+(y:ℚ≥0)^3 := by exact_mod_cast E
    apply (mul_right_cancel₀ (pow_ne_zero 15 nz) : _* (t:ℚ≥0)^15 = _ * (t:ℚ≥0)^15 → _)
    calc
      _ = (t:ℚ≥0)^15*n+(z:ℚ≥0)^5+(m:ℚ≥0)^5 := by field_simp
      _ = _ := Q
      _ = _ := by field_simp

end SunCubesFifths

namespace SunCubesFifths

/-- Symmetric cubes about 8u⁵ leave a square error, since twice the
cube of their center is the fifth power of 4u³. -/
theorem symmetric_identity (u v : ℤ) :
    (8*u^5+v)^3+(8*u^5-v)^3=(4*u^3)^5+48*u^5*v^2 := by ring

/-- A polynomial certificate for clearing the rational denominators.
The single fifth base after division is the integer 4(3nk²)³. -/
theorem polynomial_scaled (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    let q := 6*n*k
    let M := 4*(3*n*k^2)^3
    ∃ x y : ℕ, q^15*n+(q^3*M)^5=x^3+y^3 := by
  let u := 18*n^2*k^3
  let v := 72*n^3
  have room : v ≤ 8*u^5 := by
    have E : 8*u^5=v*(209952*n^7*k^15) := by dsimp [u,v];ring
    rw [E];exact Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨8*u^5+v,8*u^5-v,?_⟩
  zify [room]
  dsimp [u,v]
  ring

/-- Rational cube coordinates for a specific integer fifth base. -/
theorem rational_family (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    ∃ x y : ℚ≥0, (n:ℚ≥0)+((4*(3*n*k^2)^3:ℕ):ℚ≥0)^5=x^3+y^3 := by
  let q := 6*n*k
  let R := 3*n*k^2
  let M := 4*R^3
  have hq : 0<q := by dsimp [q];positivity
  obtain ⟨X,Y,E⟩ := polynomial_scaled n k hn hk
  change q^15*n+(q^3*M)^5=X^3+Y^3 at E
  have Q : (q:ℚ≥0)^15*n+((q:ℚ≥0)^3*M)^5=(X:ℚ≥0)^3+(Y:ℚ≥0)^3 := by exact_mod_cast E
  have nz : (q:ℚ≥0)≠0 := by exact_mod_cast hq.ne'
  refine ⟨(X:ℚ≥0)/q^5,(Y:ℚ≥0)/q^5,?_⟩
  change (n:ℚ≥0)+(M:ℚ≥0)^5=_
  apply (mul_right_cancel₀ (pow_ne_zero 15 nz) : _*(q:ℚ≥0)^15=_*(q:ℚ≥0)^15 → _)
  calc
    _ = (q:ℚ≥0)^15*n+((q:ℚ≥0)^3*M)^5 := by ring
    _ = _ := Q
    _ = _ := by field_simp

/-- Every nonnegative rational target has two nonnegative rational cube
roots and a single integer fifth root larger than any prescribed bound. -/
theorem rational_with_integer_fifth (q : ℚ≥0) (B : ℕ) :
    ∃ M : ℕ, B<M ∧ ∃ x y : ℚ≥0, q+(M:ℚ≥0)^5=x^3+y^3 := by
  let k := B+1
  have hk : 0<k := by dsimp [k];omega
  have large (r : ℕ) (h : k≤r) : B<4*r^3 := calc
    B < k := by dsimp [k];omega
    _ ≤ r := h
    _ ≤ r^3 := Nat.le_self_pow (by decide) _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  have den : 0<q.den := q.den_pos
  have nz : (q.den:ℚ≥0)≠0 := by exact_mod_cast den.ne'
  by_cases zero : q.num=0
  · have Z := NNRat.den_mul_eq_num q
    rw [zero,Nat.cast_zero] at Z
    have qz := (mul_eq_zero.mp Z).resolve_left nz
    refine ⟨4*k^3,large k (le_refl _),8*(k:ℚ≥0)^5,8*(k:ℚ≥0)^5,?_⟩
    rw [qz];push_cast;ring
  have pos : 0<q.num := by omega
  let n := q.num*q.den^14
  let r := 3*q.num*q.den^13*k^2
  let M := 4*r^3
  have kr : k≤r := (Nat.le_self_pow (by decide : 2≠0) k).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0<3*q.num*q.den^13))
  have source : (q.den:ℚ≥0)^15*q=n := calc
    _ = (q.den:ℚ≥0)^14*((q.den:ℚ≥0)*q) := by ring
    _ = _ := by rw [NNRat.den_mul_eq_num];dsimp [n];push_cast;ring
  have shift : 4*(3*n*k^2)^3=q.den^3*M := by dsimp [n,M,r];ring
  obtain ⟨X,Y,E⟩ := rational_family n k (by dsimp [n];positivity) hk
  rw [shift] at E
  push_cast at E
  refine ⟨M,large r kr,X/q.den^5,Y/q.den^5,?_⟩
  apply (mul_right_cancel₀ (pow_ne_zero 15 nz) : _*(q.den:ℚ≥0)^15=_*(q.den:ℚ≥0)^15 → _)
  calc
    _ = (q.den:ℚ≥0)^15*q+((q.den:ℚ≥0)^3*M)^5 := by ring
    _ = X^3+Y^3 := by rw [source];exact E
    _ = _ := by field_simp

end SunCubesFifths

namespace OMA.R_oeis_a351376_R2
open SunCubesFifths

private theorem descent_one {p n : ℕ} (hp : p.Prime)
    (E : ∃ m x y z : ℕ, z ≤ m ∧ p^15*n+z^5+m^5=x^3+y^3 ∧
      p^5∣x ∧ p^5∣y ∧ p^3∣z ∧ p^3∣m) : (∃ m x y z : ℕ, z ≤ m ∧ n+z^5+m^5=x^3+y^3) := by
  obtain ⟨_,_,_,_,le,eq,⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩,⟨m,rfl⟩⟩ := E
  have ord : z ≤ m := Nat.le_of_mul_le_mul_left le (pow_pos hp.pos _)
  refine ⟨m,x,y,z,ord,?_⟩
  have F : p^15*(n+z^5+m^5)=p^15*(x^3+y^3) := by
    calc
      _ = p^15*n+(p^3*z)^5+(p^3*m)^5 := by ring
      _ = _ := eq
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) F

/-- Away from fifteenth-power multiples, does the equation have nonnegative rational solutions? -/
def H1 : Prop := ∀ n : ℕ, 0<n → (∀ k : ℕ, 2≤k → ¬k^15∣n) →
    ∃ m x y z : ℚ≥0, z ≤ m ∧ (n:ℚ≥0)+z^5+m^5=x^3+y^3

/-- When a prime fifteenth-power multiple is represented, can its representation
be chosen with fifth powers of that prime in the cube variables and cubes of it in the fifth-power variables? -/
def H2 : Prop := ∀ p n : ℕ, p.Prime → 0<n →
    (∃ m x y z : ℕ, z ≤ m ∧ p^15*n+z^5+m^5=x^3+y^3) →
    ∃ m x y z : ℕ, z ≤ m ∧ p^15*n+z^5+m^5=x^3+y^3 ∧
      p^5∣x ∧ p^5∣y ∧ p^3∣z ∧ p^3∣m

theorem necessary (A : type_of% @OMA.S_oeis_a351376.main) : H1 ∧ H2 := by
  constructor
  · intro n _ _
    apply (rational_iff_scaled _).mpr
    exact ⟨1,by decide,by simpa using A n⟩
  · intro p n _ _ _
    obtain ⟨m,x,y,z,le,E⟩ := A n
    refine ⟨p^3*m,p^5*x,p^5*y,p^3*z,Nat.mul_le_mul_left _ le,?_,dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩
    calc
      _ = p^15*(n+z^5+m^5) := by ring
      _ = _ := by rw [E];ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351376.main := by
  intro rat down
  apply primitive_suffices
  intro n free
  by_cases zero : n=0
  · subst n;exact ⟨0,0,0,0,by decide,by decide⟩
  have hn : 0<n := by omega
  obtain ⟨t,ht,H⟩ := (rational_iff_scaled n).mp (rat n hn free)
  suffices reduce : ∀ j : ℕ, 0<j → (∃ m x y z : ℕ, z ≤ m ∧ (j^15*n)+z^5+m^5=x^3+y^3) → (∃ m x y z : ℕ, z ≤ m ∧ n+z^5+m^5=x^3+y^3) from reduce t ht H
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro pos hj
    by_cases one : j=1
    · simpa [one] using hj
    let p:=j.minFac
    have prime : p.Prime := Nat.minFac_prime one
    have dv : p∣j := Nat.minFac_dvd j
    have E : p*(j/p)=j := Nat.mul_div_cancel' dv
    have R : (∃ m x y z : ℕ, z ≤ m ∧ (p^15*((j/p)^15*n))+z^5+m^5=x^3+y^3) := by
      rwa [show p^15*((j/p)^15*n)=(p*(j/p))^15*n by ring,E]
    have jp : 0<j/p := Nat.div_pos (Nat.le_of_dvd pos dv) prime.pos
    exact ih (j/p) (Nat.div_lt_self pos prime.one_lt) jp
      (descent_one prime (down p _ prime (Nat.mul_pos (pow_pos jp _) hn) R))

/-- The rational half of the reduction has an unconditional solution with
one of the fifth roots zero. -/
theorem rational_half_proved : H1 := by
  intro n _ _
  obtain ⟨M,_,x,y,E⟩ := SunCubesFifths.rational_with_integer_fifth n 0
  exact ⟨M,x,y,0,by positivity,by simpa using E⟩

/-- It suffices to descend only at primes dividing six times the destination.
An explicit starting multiplier is 6n. -/
theorem restricted_descent_iff :
    (∀ p n : ℕ, p.Prime → 0<n → p∣6*n →
      (∃ m x y z : ℕ, z ≤ m ∧ (p^15*n)+z^5+m^5=x^3+y^3) → (∃ m x y z : ℕ, z ≤ m ∧ n+z^5+m^5=x^3+y^3)) ↔ type_of% @OMA.S_oeis_a351376.main := by
  constructor
  · intro down n
    by_cases z : n=0
    · subst n;exact ⟨0,0,0,0,by decide,by decide⟩
    have hn : 0<n := by omega
    have reduce (j : ℕ) : j∣6*n → 0<j → (∃ m x y z : ℕ, z ≤ m ∧ (j^15*n)+z^5+m^5=x^3+y^3) → (∃ m x y z : ℕ, z ≤ m ∧ n+z^5+m^5=x^3+y^3) := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro factor pos H
        by_cases one : j=1
        · simpa [one] using H
        let p:=j.minFac
        have prime : p.Prime := Nat.minFac_prime one
        have dv : p∣j := Nat.minFac_dvd j
        have eq : p*(j/p)=j := Nat.mul_div_cancel' dv
        have jp : 0<j/p := Nat.div_pos (Nat.le_of_dvd pos dv) prime.pos
        have divides : p ∣ 6*((j/p)^15*n) := by
          rw [show 6*((j/p)^15*n)=(6*n)*(j/p)^15 by ring]
          exact dvd_mul_of_dvd_left (dv.trans factor) _
        have G : (∃ m x y z : ℕ, z ≤ m ∧ (p^15*((j/p)^15*n))+z^5+m^5=x^3+y^3) := by
          rwa [show p^15*((j/p)^15*n)=(p*(j/p))^15*n by ring,eq]
        apply ih (j/p) (Nat.div_lt_self pos prime.one_lt) (dvd_trans (Nat.div_dvd_of_dvd dv) factor) jp
        exact down p _ prime (Nat.mul_pos (pow_pos jp _) hn) divides G
    obtain ⟨X,Y,E⟩ := SunCubesFifths.polynomial_scaled n 1 hn (by decide)
    apply reduce (6*n) (dvd_refl _) (by positivity)
    refine ⟨(6*n)^3*(4*(3*n)^3),X,Y,0,by omega,?_⟩
    simpa using E
  · intro A p n _ _ _ _
    exact A n

end OMA.R_oeis_a351376_R2
