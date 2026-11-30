import OMAStatements.S_mo_269278

/-!
# Sums of rational unit-triangle areas and simultaneous square progressions

The original question asks whether positive areas of two rational right triangles of hypotenuse one can sum to that of a third. The catalogue's area is twice the usual area, which preserves its additive equation.

* A positive rational number t is twice the catalogue area precisely when 1−t and 1+t are rational squares. The inverse parametrization is explicit. Clearing six roots gives an equivalent integer problem with H² and H²±D, H²±E, H²±(D+E) all squares and D,E positive.
* At the smallest possible positive center H, every prime divisor is 1 modulo 4. Both offsets are multiples of 24 and 5 divides HD and HE. For each of 7,11,13,17,19,29,31, the prime divides HE·D(D+E). These simultaneous prime obstructions follow from exact finite-field checks and hold for every primitive solution.
* The first prime that distinguishes all seven square values when the center is normalized to one is exactly 37. Offsets 2 and 8 provide seven distinct square residues modulo 37. The proof lifts all seven to squares modulo every positive power of 37. The primes 41,43,53 still force a collision with a unit center. These are local statements. They do not supply rational triangles.
* An exact finite set of shifts at each H is constructed from just H+1 possible smaller roots. A solution exists exactly when some admissible H has two positive shifts D,E for which D+E is also present. The reconstruction hypothesis H1 is proved. The remaining search over all centers, H2, is open.

Credit: the original question is https://mathoverflow.net/questions/269278 . The desk work by @thehalvo (notes 589393–590963) already established the inert-prime descent, an obstruction at 5 and at least two distinct split prime factors in a common hypotenuse. @stepsii (note 634221) reported a large exact search. @perturbedmuffin and @sjortiz recorded related parametrizations. This reduction builds on that context with a reversible square-progression test, a simultaneous congruence sieve, and the least separating prime with lifting. It claims no extension of the reported numerical search bounds.
-/

namespace OMA.MO269278
open OMA.S_mo_269278

/-- The two squares in a three-term progression with rational middle term one. -/
private def sides (t : ℚ) : Prop := IsSquare (1-t) ∧ IsSquare (1+t)

theorem parameter_legs {x : ℚ} (hx : 1 < x) :
    ∃ u v : ℚ, 0 < u ∧ 0 < v ∧ u^2+v^2=1 ∧ area x=u*v := by
  have den : 0 < x^2+1 := by positivity
  refine ⟨2*x/(x^2+1),(x^2-1)/(x^2+1),div_pos (by linarith) den,
      div_pos (by nlinarith) den, ?_, ?_⟩
  · field_simp; ring
  · unfold area; field_simp

theorem reconstruct {u v : ℚ} (hu : 0<u) (hv : 0<v) (hc : u^2+v^2=1) :
    ∃ x : ℚ, 1<x ∧ area x=u*v := by
  have hu' : u<1 := by nlinarith [sq_pos_of_pos hv]
  have hv' : v<1 := by nlinarith [sq_pos_of_pos hu]
  let x := (1+v)/u
  have hx : 1<x := (lt_div_iff₀ hu).2 (by linarith)
  refine ⟨x,hx,?_⟩
  have h : x^2+1 = 2*(1+v)/u^2 := by dsimp [x]; field_simp; nlinarith
  have h' : x^2-1 = 2*v*(1+v)/u^2 := by dsimp [x]; field_simp; nlinarith
  unfold area
  rw [h,h']
  dsimp [x]
  field_simp

theorem area_criterion (t : ℚ) :
    (∃ x : ℚ, 1<x ∧ 2*area x=t) ↔ 0<t ∧ sides t := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,v,hu,hv,hc,e⟩ := parameter_legs hx
    rw [e]
    refine ⟨by positivity,⟨u-v,by nlinarith⟩,⟨u+v,by nlinarith⟩⟩
  · rintro ⟨ht,⟨b,hb⟩,⟨a,ha⟩⟩
    let U := (|a|+|b|)/2
    let V := (|a|-|b|)/2
    have hA : |a|^2=1+t := by rw [sq_abs];nlinarith
    have hB : |b|^2=1-t := by rw [sq_abs];nlinarith
    have cmp : |b| < |a| := by nlinarith [abs_nonneg a, abs_nonneg b]
    have Upos : 0<U := by dsimp [U];linarith [abs_nonneg b]
    have Vpos : 0<V := by dsimp [V];linarith
    have circ : U^2+V^2=1 := by dsimp [U,V];nlinarith
    obtain ⟨x,hx,e⟩ := reconstruct Upos Vpos circ
    exact ⟨x,hx,by rw [e];dsimp [U,V];nlinarith⟩

theorem square_progressions :
    (∃ x y z : ℚ, 1<x ∧ 1<y ∧ 1<z ∧ area x+area y=area z) ↔
      ∃ d e : ℚ, 0<d ∧ 0<e ∧ sides d ∧ sides e ∧ sides (d+e) := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,eq⟩
    have X := (area_criterion _).1 ⟨x,hx,rfl⟩
    have Y := (area_criterion _).1 ⟨y,hy,rfl⟩
    exact ⟨_,_,X.1,Y.1,X.2,Y.2, (area_criterion _).1 ⟨z,hz,by linarith⟩ |>.2⟩
  · rintro ⟨d,e,hd,he,D,E,F⟩
    obtain ⟨x,hx,X⟩ := (area_criterion _).2 ⟨hd,D⟩
    obtain ⟨y,hy,Y⟩ := (area_criterion _).2 ⟨he,E⟩
    obtain ⟨z,hz,Z⟩ := (area_criterion _).2 ⟨add_pos hd he,F⟩
    exact ⟨x,y,z,hx,hy,hz,by linarith⟩

end OMA.MO269278

namespace OMA.MO269278

private def intSides (H d : ℤ) : Prop := IsSquare (H^2-d) ∧ IsSquare (H^2+d)

theorem clear_list (L : List ℚ) : ∃ H : ℤ, 0<H ∧
    ∀ r ∈ L, ∃ n : ℤ, (n:ℚ)=(H:ℚ)*r := by
  induction L with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons a L ih =>
    obtain ⟨h,hh,all⟩ := ih
    have ha : (0:ℤ)<a.den := by exact_mod_cast a.den_pos
    refine ⟨h*a.den,mul_pos hh ha,?_⟩
    intro r mem
    rcases List.mem_cons.mp mem with rfl|m
    · refine ⟨h*r.num,?_⟩
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    · obtain ⟨n,eq⟩ := all _ m
      refine ⟨(a.den:ℤ)*n,?_⟩
      push_cast;rw [eq];ring

theorem integer_criterion :
    (∃ d e : ℚ, 0<d ∧ 0<e ∧ sides d ∧ sides e ∧ sides (d+e)) ↔
    ∃ H D E : ℤ, 0<H ∧ 0<D ∧ 0<E ∧ intSides H D ∧ intSides H E ∧ intSides H (D+E) := by
  constructor
  · rintro ⟨d,e,hd,he,⟨⟨a,A⟩,⟨b,B⟩⟩,⟨⟨c,C⟩,⟨f,F⟩⟩,⟨⟨g,G⟩,⟨j,J⟩⟩⟩
    let xs := [d,e,a,b,c,f,g,j]
    obtain ⟨H,hH,all⟩ := clear_list xs
    obtain ⟨D0,DD⟩ := all d (by simp [xs])
    obtain ⟨E0,EE⟩ := all e (by simp [xs])
    let D := H*D0
    let E := H*E0
    have hq : (0:ℚ)<H := by exact_mod_cast hH
    have dt : (D:ℚ)=(H:ℚ)^2*d := by dsimp [D];push_cast;rw [DD];ring
    have et : (E:ℚ)=(H:ℚ)^2*e := by dsimp [E];push_cast;rw [EE];ring
    have posD : (0:ℚ)<D := by rw [dt];positivity
    have posE : (0:ℚ)<E := by rw [et];positivity
    refine ⟨H,D,E,hH,by exact_mod_cast posD,by exact_mod_cast posE,?_⟩
    have lift (t : ℚ) (T : ℤ) (hT : (T:ℚ)=(H:ℚ)^2*t)
        (l r : ℚ) (hl : l∈xs) (hr : r∈xs) (L : 1-t=l*l) (R : 1+t=r*r) : intSides H T := by
      obtain ⟨u,U⟩ := all _ hl
      obtain ⟨v,V⟩ := all _ hr
      constructor
      · refine ⟨u,?_⟩
        have p : (H:ℚ)^2-T=(u:ℚ)*u := by rw [hT,U];linear_combination (H:ℚ)^2*L
        exact_mod_cast p
      · refine ⟨v,?_⟩
        have p : (H:ℚ)^2+T=(v:ℚ)*v := by rw [hT,V];linear_combination (H:ℚ)^2*R
        exact_mod_cast p
    exact ⟨lift d D dt a b (by simp [xs]) (by simp [xs]) A B,
      lift e E et c f (by simp [xs]) (by simp [xs]) C F,
      lift (d+e) (D+E) (by push_cast;rw [dt,et];ring) g j (by simp [xs]) (by simp [xs]) G J⟩
  · rintro ⟨H,D,E,hH,hD,hE,d,e,f⟩
    have hn : (H:ℚ)≠0 := by exact_mod_cast hH.ne'
    have lower (T : ℤ) (ht : intSides H T) : sides ((T:ℚ)/(H:ℚ)^2) := by
      rcases ht with ⟨⟨u,U⟩,⟨v,V⟩⟩
      constructor
      · refine ⟨(u:ℚ)/H,?_⟩
        field_simp
        rw [pow_two (u:ℚ)];exact_mod_cast U
      · refine ⟨(v:ℚ)/H,?_⟩
        field_simp
        rw [pow_two (v:ℚ)];exact_mod_cast V
    refine ⟨_,_,div_pos (Int.cast_pos.mpr hD) (sq_pos_of_ne_zero hn),
      div_pos (Int.cast_pos.mpr hE) (sq_pos_of_ne_zero hn),lower _ d,lower _ e,?_⟩
    rw [←add_div,←Int.cast_add];exact lower _ f

end OMA.MO269278

namespace OMA.MO269278

/-- Precomputed precisely by squaring all residues in the finite prime field. -/
private def squaresMod (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.image (fun x : ZMod p => x^2)

theorem square_mem {p : ℕ} [NeZero p] {a : ZMod p} (ha : IsSquare a) :
    a ∈ squaresMod p := by
  obtain ⟨u,rfl⟩ := ha
  exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,pow_two u⟩

private def offsetsMod (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun x : ZMod p => 1+x ∈ squaresMod p ∧ 1-x ∈ squaresMod p)

private def sumFreeMod (p : ℕ) [NeZero p] : Prop :=
  ∀ d ∈ offsetsMod p, ∀ e ∈ offsetsMod p, d+e ∈ offsetsMod p → d*e*(d+e)=0

private instance decideSumFree {p : ℕ} [NeZero p] : Decidable (sumFreeMod p) := by
  unfold sumFreeMod; infer_instance

theorem mod3 : sumFreeMod 3 := by decide
theorem mod5 : sumFreeMod 5 := by decide
theorem mod7 : sumFreeMod 7 := by decide
theorem mod11 : sumFreeMod 11 := by decide
theorem mod13 : sumFreeMod 13 := by decide
theorem mod17 : sumFreeMod 17 := by decide
theorem mod19 : sumFreeMod 19 := by decide
theorem mod29 : sumFreeMod 29 := by decide
theorem mod31 : sumFreeMod 31 := by decide

end OMA.MO269278

namespace OMA.MO269278

theorem normalize_offset {p : ℕ} [Fact p.Prime] (H d : ℤ) (hH : (H:ZMod p)≠0)
    (w : intSides H d) : (d:ZMod p)/(H:ZMod p)^2 ∈ offsetsMod p := by
  rcases w with ⟨⟨a,A⟩,⟨b,B⟩⟩
  have ha : (H:ZMod p)^2-(d:ZMod p)=(a:ZMod p)*a := by exact_mod_cast congrArg (fun x : ℤ => (x:ZMod p)) A
  have hb : (H:ZMod p)^2+(d:ZMod p)=(b:ZMod p)*b := by exact_mod_cast congrArg (fun x : ℤ => (x:ZMod p)) B
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,square_mem ⟨(b:ZMod p)/H,?_⟩,square_mem ⟨(a:ZMod p)/H,?_⟩⟩
  · field_simp
    linear_combination hb
  · field_simp
    linear_combination ha

theorem local_obstruction {p : ℕ} [Fact p.Prime] (hp : sumFreeMod p)
    {H D E : ℤ} (u : intSides H D) (v : intSides H E) (w : intSides H (D+E)) :
    (p:ℤ) ∣ H*D*E*(D+E) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  by_cases h : (H:ZMod p)=0
  · simp [h]
  · have U := normalize_offset H D h u
    have V := normalize_offset H E h v
    have W := normalize_offset H (D+E) h w
    rw [Int.cast_add,add_div] at W
    have eq := hp _ U _ V W
    rcases mul_eq_zero.mp eq with z|z
    · rcases mul_eq_zero.mp z with z|z
      · have : (D:ZMod p)=0 := (div_eq_zero_iff.mp z).resolve_right (pow_ne_zero _ h)
        simp [this]
      · have : (E:ZMod p)=0 := (div_eq_zero_iff.mp z).resolve_right (pow_ne_zero _ h)
        simp [this]
    · rw [←add_div] at z
      have : (D:ZMod p)+E=0 := (div_eq_zero_iff.mp z).resolve_right (pow_ne_zero _ h)
      simp [this]

end OMA.MO269278

namespace OMA.MO269278

/-- A factor of a common hypotenuse can be cancelled if it forces both endpoints
of every square progression to be divisible by that factor at the level of roots. -/
private def cancels (p : ℤ) : Prop := ∀ H a b : ℤ, p ∣ H → a^2+b^2=2*H^2 → p ∣ a ∧ p ∣ b

theorem two_cancels : cancels 2 := by
  intro H a b h eq
  have mod4 : ∀ u v : ZMod 4, u^2+v^2=0 → (u=0 ∨ u=2) ∧ (v=0 ∨ v=2) := by decide
  obtain ⟨k,rfl⟩ := h
  have q : (a:ZMod 4)^2+(b:ZMod 4)^2=0 := by
    have w := congrArg (fun z : ℤ => (z:ZMod 4)) eq
    push_cast at w
    rw [w]
    calc
      _ = (8:ZMod 4)*(k:ZMod 4)^2 := by ring
      _ = _ := by rw [show (8:ZMod 4)=0 by decide,zero_mul]
  obtain ⟨A,B⟩ := mod4 _ _ q
  have lower (z : ℤ) (hz : (z:ZMod 4)=0 ∨ (z:ZMod 4)=2) : 2 ∣ z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp
    let f := ZMod.castHom (by decide : 2∣4) (ZMod 2)
    rcases hz with h|h
    · have e := congrArg f h
      rwa [map_intCast,map_zero] at e
    · have e := congrArg f h
      rwa [map_intCast,show f (2:ZMod 4)=0 by decide] at e
  exact ⟨lower _ A,lower _ B⟩

theorem inert_cancels {p : ℕ} [Fact p.Prime] (hp : p%4=3) : cancels p := by
  intro H a b h eq
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd H p).mpr h
  have s : (a:ZMod p)^2+(b:ZMod p)^2=0 := by
    have w := congrArg (fun z : ℤ => (z:ZMod p)) eq
    push_cast at w;rw [hz] at w; simpa using w
  have left (u v : ZMod p) (t : u^2+v^2=0) : u=0 := by
    by_contra nonzero
    apply (ZMod.exists_sq_eq_neg_one_iff.mp ?_) hp
    refine ⟨v/u,?_⟩
    field_simp
    linear_combination -t
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (left _ _ s),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (left _ _ (by rwa [add_comm]))⟩

theorem cancel_offset {p H K T : ℤ} (pos : 0<p) (factor : H=p*K) (pc : cancels p)
    (s : intSides H T) : ∃ t : ℤ, T=p^2*t ∧ intSides K t := by
  rcases s with ⟨⟨a,A⟩,⟨b,B⟩⟩
  have rad := pc H a b ⟨K,factor⟩ (by nlinarith)
  obtain ⟨u,rfl⟩ := rad.1
  obtain ⟨v,rfl⟩ := rad.2
  refine ⟨K^2-u^2,by rw [factor] at A;linear_combination -A,⟨u,by ring⟩,⟨v,?_⟩⟩
  have E : p^2*(K^2+(K^2-u^2))=p^2*(v*v) := by rw [factor] at A B;linear_combination A+B
  exact mul_left_cancel₀ (pow_ne_zero 2 pos.ne') E

end OMA.MO269278

namespace OMA.MO269278

private def hit (h : ℕ) : Prop := 0<h ∧ ∃ d e : ℤ, 0<d ∧ 0<e ∧
    intSides h d ∧ intSides h e ∧ intSides h (d+e)

theorem hit_iff :
    (∃ H D E : ℤ, 0<H ∧ 0<D ∧ 0<E ∧ intSides H D ∧ intSides H E ∧ intSides H (D+E)) ↔
    ∃ H : ℕ, hit H := by
  constructor
  · rintro ⟨H,D,E,h,d,e,u,v,w⟩
    exact ⟨H.toNat,by omega,D,E,d,e,by simpa [Int.toNat_of_nonneg h.le] using u,
      by simpa [Int.toNat_of_nonneg h.le] using v,by simpa [Int.toNat_of_nonneg h.le] using w⟩
  · rintro ⟨H,h,D,E,d,e,u,v,w⟩
    exact ⟨H,D,E,by exact_mod_cast h,d,e,u,v,w⟩

theorem descend {p H : ℕ} (hp : 1<p) (pc : cancels (p:ℤ))
    (pd : p ∣ H) (w : hit H) : ∃ K : ℕ, K<H ∧ hit K := by
  obtain ⟨K,rfl⟩ := pd
  rcases w with ⟨hpK,D,E,hD,hE,U,V,W⟩
  have hk : 0<K := Nat.pos_of_mul_pos_left hpK
  have lt : K<p*K := by nlinarith
  have hpz : (0:ℤ)<p := by exact_mod_cast (by omega : 0<p)
  have fac : ((p*K:ℕ):ℤ)=(p:ℤ)*K := by push_cast;rfl
  obtain ⟨d,hd,Ds⟩ := cancel_offset hpz fac pc U
  obtain ⟨e,he,Es⟩ := cancel_offset hpz fac pc V
  obtain ⟨f,hf,Fs⟩ := cancel_offset hpz fac pc W
  have deq : ((p:ℤ)^2)*(d+e)=p^2*f := by rw [mul_add,←hd,←he,hf]
  have sum : d+e=f := mul_left_cancel₀ (pow_ne_zero 2 hpz.ne') deq
  rw [hd] at hD;rw [he] at hE
  have p2 := sq_pos_of_pos hpz
  exact ⟨K,lt,hk,d,e,(mul_pos_iff_of_pos_left p2).mp hD,
    (mul_pos_iff_of_pos_left p2).mp hE,Ds,Es,by rwa [sum]⟩

theorem primitive_center (exists_hit : ∃ h : ℕ, hit h) :
    ∃ h : ℕ, hit h ∧ ∀ p : ℕ, p.Prime → p ∣ h → p%4=1 := by
  classical
  let h := Nat.find exists_hit
  have hh : hit h := Nat.find_spec exists_hit
  refine ⟨h,hh,fun p pr divides => ?_⟩
  have forbidden (pc : cancels (p:ℤ)) : False := by
    obtain ⟨K,lt,hK⟩ := descend pr.one_lt pc divides hh
    exact (Nat.find_min exists_hit lt) hK
  by_cases two : p=2
  · subst p;exact (forbidden two_cancels).elim
  · have odd := pr.odd_of_ne_two two
    have m : p%2=1 := Nat.odd_iff.mp odd
    have : Fact p.Prime := ⟨pr⟩
    by_contra other
    exact forbidden (inert_cancels (by omega))

end OMA.MO269278

namespace OMA.MO269278

theorem offset3 {H D : ℤ} (h : intSides H D) : 3 ∣ D := by
  obtain ⟨⟨a,A⟩,⟨b,B⟩⟩ := h
  have test : ∀ x d u v : ZMod 3, x^2-d=u*u → x^2+d=v*v → d=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  apply test H D a b <;> first | exact_mod_cast congrArg (fun x : ℤ => (x:ZMod 3)) A
                               | exact_mod_cast congrArg (fun x : ℤ => (x:ZMod 3)) B

theorem offset8 {H D : ℤ} (odd : ¬ 2 ∣ H) (h : intSides H D) : 8 ∣ D := by
  obtain ⟨⟨a,A⟩,⟨b,B⟩⟩ := h
  have test : ∀ x d u v : ZMod 8, x^2=1 → x^2-d=u*u → x^2+d=v*v → d=0 := by decide
  have ox : (H:ZMod 8)^2=1 := by
    obtain ⟨k,hk⟩ : Odd H := by exact Int.odd_iff.mpr (by omega)
    rw [hk];push_cast
    exact (by decide : ∀ z : ZMod 8, (2*z+1)^2=1) _
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
  apply test H D a b ox <;> first | exact_mod_cast congrArg (fun x : ℤ => (x:ZMod 8)) A
                                  | exact_mod_cast congrArg (fun x : ℤ => (x:ZMod 8)) B

theorem offset5 {H D : ℤ} (h : intSides H D) : 5 ∣ H*D := by
  obtain ⟨⟨a,A⟩,⟨b,B⟩⟩ := h
  have test : ∀ x d u v : ZMod 5, x^2-d=u*u → x^2+d=v*v → x*d=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  push_cast
  apply test H D a b <;> first | exact_mod_cast congrArg (fun x : ℤ => (x:ZMod 5)) A
                               | exact_mod_cast congrArg (fun x : ℤ => (x:ZMod 5)) B

private def admissibleCenter (H : ℕ) : Prop := 0<H ∧ ∀ p : ℕ, p.Prime → p ∣ H → p%4=1

private def localTests (H : ℕ) (D E : ℤ) : Prop :=
  24∣D ∧ 24∣E ∧ 5∣(H:ℤ)*D ∧ 5∣(H:ℤ)*E ∧
    ∀ p ∈ ([7,11,13,17,19,29,31]:List ℕ), (p:ℤ) ∣ H*D*E*(D+E)

theorem necessary_tests {H : ℕ} {D E : ℤ} (center : admissibleCenter H)
    (u : intSides H D) (v : intSides H E) (w : intSides H (D+E)) : localTests H D E := by
  have odd : ¬ (2:ℤ)∣H := by
    intro bad
    have bd : 2 ∣ H := by exact_mod_cast bad
    have no := center.2 2 Nat.prime_two bd
    norm_num at no
  have h3 := offset3 u;have h8 := offset8 odd u
  have k3 := offset3 v;have k8 := offset8 odd v
  refine ⟨by omega,by omega,offset5 u,offset5 v,?_⟩
  intro p mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have : Fact p.Prime := ⟨by rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide⟩
  apply local_obstruction (p:=p) _ u v w
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact mod7 | exact mod11 | exact mod13 | exact mod17 | exact mod19
                  | exact mod29 | exact mod31

end OMA.MO269278

namespace OMA.MO269278

/-- Generate offsets by the smaller square root. This needs only H+1 candidates. -/
private def offsetsAt (h : ℕ) : Finset ℤ :=
  ((Finset.range (h+1)).image (fun u : ℕ => (h:ℤ)^2-(u:ℤ)^2)).filter
    (fun d => 0<d ∧ IsSquare ((h:ℤ)^2+d))

theorem offset_exact {h : ℕ} {d : ℤ} :
    d ∈ offsetsAt h ↔ 0<d ∧ intSides h d := by
  constructor
  · intro hd
    obtain ⟨u,H⟩ := Finset.mem_filter.mp hd
    obtain ⟨v,_,e⟩ := Finset.mem_image.mp u
    exact ⟨H.1,⟨v,by rw [←e];ring⟩,H.2⟩
  · rintro ⟨hd,⟨v,V⟩,R⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨v.natAbs,Finset.mem_range.mpr ?_,?_⟩,hd,R⟩
    · have H : v.natAbs ≤ (h:ℤ).natAbs := Int.natAbs_le_iff_sq_le.mpr (by nlinarith)
      simpa using Nat.lt_succ_of_le H
    · rw [Int.natCast_natAbs,sq_abs];nlinarith

theorem fixed_center {h : ℕ} (hpos : 0<h) :
    hit h ↔ ∃ d ∈ offsetsAt h, ∃ e ∈ offsetsAt h, d+e ∈ offsetsAt h := by
  simp only [offset_exact]
  constructor
  · rintro ⟨_,d,e,hd,he,u,v,w⟩
    exact ⟨d,⟨hd,u⟩,e,⟨he,v⟩,add_pos hd he,w⟩
  · rintro ⟨d,⟨hd,u⟩,e,⟨he,v⟩,_,w⟩
    exact ⟨hpos,d,e,hd,he,u,v,w⟩

end OMA.MO269278

namespace OMA.MO269278

private def marks {R : Type*} [Ring R] (d e : R) : List R :=
  [1,1-d,1+d,1-e,1+e,1-(d+e),1+(d+e)]

/-- A prime distinguishes the seven values when all are squares and have different residues. -/
private def separates (p : ℕ) [NeZero p] : Prop :=
  ∃ d ∈ offsetsMod p, ∃ e ∈ offsetsMod p, d+e ∈ offsetsMod p ∧ (marks d e).Nodup

private instance decideSeparates {p : ℕ} [NeZero p] : Decidable (separates p) := by unfold separates;infer_instance

theorem small_table : ¬separates 2 ∧ ¬separates 3 ∧ ¬separates 5 ∧ ¬separates 7 ∧ ¬separates 11 ∧ ¬separates 13 ∧ ¬separates 17 ∧ ¬separates 19 ∧ ¬separates 23 ∧ ¬separates 29 ∧ ¬separates 31 := by decide

theorem first_prime {p : ℕ} [NeZero p] (hp : p.Prime) (sep : separates p) : 37≤p := by
  by_contra small
  have lt : p≤36 := by omega
  have bounded : ∀ n : Fin 37, n.val.Prime → n.val=2 ∨ n.val=3 ∨ n.val=5 ∨ n.val=7 ∨ n.val=11 ∨ n.val=13 ∨ n.val=17 ∨ n.val=19 ∨ n.val=23 ∨ n.val=29 ∨ n.val=31 := by decide
  have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 := bounded ⟨p,by omega⟩ hp
  obtain ⟨q2,q3,q5,q7,q11,q13,q17,q19,q23,q29,q31⟩ := small_table
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

theorem seven_at_37 : separates 37 := by
  exact ⟨2,by decide,8,by decide,by decide,by decide⟩

theorem extra_collisions : ¬separates 41 ∧ ¬separates 43 ∧ ¬separates 53 := by decide

theorem lift_root (a r b t k : ℤ) (inv : 2*r*b=1+37*t) (start : r^2-a=37*k) (n : ℕ) :
    ∃ x s m : ℤ, x=r+37*s ∧ x^2-a=37^(n+1)*m := by
  induction n with
  | zero => exact ⟨r,0,k,by ring,by simpa using start⟩
  | succ n ih =>
    obtain ⟨x,s,m,X,M⟩ := ih
    let P := (37:ℤ)^(n+1)
    have step : P=37*(37:ℤ)^n := by dsimp [P];ring
    have om : 2*x*b=1+37*(t+2*s*b) := by rw [X];linear_combination inv
    refine ⟨x-P*m*b,s-37^n*m*b,-m*(t+2*s*b)+37^n*m^2*b^2,?_,?_⟩
    · rw [X,step];ring
    · change x^2-a=P*m at M
      rw [pow_succ (37:ℤ) (n+1)]
      change (x-P*m*b)^2-a=P*37*(-m*(t+2*s*b)+37^n*m^2*b^2)
      linear_combination M - P*m*om + P*m^2*b^2*step

theorem lift_seven (n : ℕ) : ∀ a ∈ marks (2:ℤ) 8, ∃ x : ℤ, 37^(n+1) ∣ x^2-a := by
  intro a mem
  have root (v r b t k : ℤ) (i : 2*r*b=1+37*t) (s : r^2-v=37*k) :
      ∃ x : ℤ, 37^(n+1)∣x^2-v := by
    obtain ⟨x,_,m,_,eq⟩ := lift_root v r b t k i s n
    exact ⟨x,m,eq⟩
  norm_num [marks] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,by simp⟩
  · exact root _ 6 34 11 1 (by decide) (by decide)
  · exact root _ 15 21 17 6 (by decide) (by decide)
  · exact root _ 17 12 11 8 (by decide) (by decide)
  · exact root _ 3 31 5 0 (by decide) (by decide)
  · exact root _ 18 36 35 9 (by decide) (by decide)
  · exact root _ 14 4 3 5 (by decide) (by decide)

end OMA.MO269278

namespace OMA.R_mo_269278_R1
open OMA.MO269278 OMA.S_mo_269278

/-- Rational triangles can be reconstructed from an integral center with three compatible offsets. -/
def H1 : Prop := ∀ h : ℕ, hit h →
  ∃ x y z : ℚ, 1<x ∧ 1<y ∧ 1<z ∧ area x+area y=area z

/-- The remaining existence problem is a finite search at each admissible center. -/
def H2 : Prop := ∃ h : ℕ, admissibleCenter h ∧
  ∃ d ∈ offsetsAt h, ∃ e ∈ offsetsAt h, d+e ∈ offsetsAt h ∧ localTests h d e

theorem reconstruction : H1 := fun h w =>
  square_progressions.mpr (integer_criterion.mpr (hit_iff.mpr ⟨h,w⟩))

theorem necessary (w : ∃ x y z : ℚ, 1<x ∧ 1<y ∧ 1<z ∧ area x+area y=area z) : H2 := by
  obtain ⟨h,hh,pr⟩ := primitive_center (hit_iff.mp (integer_criterion.mp (square_progressions.mp w)))
  obtain ⟨d,D,e,E,W⟩ := (fixed_center hh.1).mp hh
  have pos : admissibleCenter h := ⟨hh.1,pr⟩
  exact ⟨h,pos,d,D,e,E,W,necessary_tests pos (offset_exact.mp D).2
    (offset_exact.mp E).2 (offset_exact.mp W).2⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_269278.main := by
  intro h1 h2
  obtain ⟨h,hh,d,D,e,E,W,_⟩ := h2
  exact h1 h ((fixed_center hh.1).mpr ⟨d,D,e,E,W⟩)

end OMA.R_mo_269278_R1
