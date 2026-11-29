import OMAProofs.P_mo_302465_R1_H1

/-!
An exact criterion for choosing x = 3 when n = 9+4t and t is 1 modulo 3.
Legendre's three-square theorem is the project's verified proof in PR #67827.
-/
namespace SunThree

private theorem divisible_pair (a b c : ℕ) (h : (a^2+b^2+c^2)%3=1) :
    (3 ∣ b ∧ 3 ∣ c) ∨ (3 ∣ a ∧ 3 ∣ c) ∨ (3 ∣ a ∧ 3 ∣ b) := by
  have tab : ∀ i j k : Fin 3, (i.val^2+j.val^2+k.val^2)%3=1 →
      (j.val=0 ∧ k.val=0) ∨ (i.val=0 ∧ k.val=0) ∨ (i.val=0 ∧ j.val=0) := by decide
  have m (s : ℕ) : s ≡ s%3 [MOD 3] := by simp [Nat.ModEq]
  have eq := (((m a).pow 2).add ((m b).pow 2)).add ((m c).pow 2)
  have r := tab ⟨a%3,by omega⟩ ⟨b%3,by omega⟩ ⟨c%3,by omega⟩ (Eq.trans (Eq.symm eq) h)
  simpa only [Nat.dvd_iff_mod_eq_zero] using r

private theorem construct (t a b c : ℕ) (eq : a^2+b^2+c^2=t) (hb : 3 ∣ b) (hc : 3 ∣ c) :
    ∃ w y z : ℤ, 9+4*(t:ℤ)=w^2+3^2*(1+2*y^2+2*z^2) := by
  obtain ⟨u,rfl⟩ := hb
  obtain ⟨v,rfl⟩ := hc
  refine ⟨2*a,(u:ℤ)+v,(u:ℤ)-v,?_⟩
  rw [← eq]; push_cast; ring

theorem of_three_squares (t : ℕ) (cls : t%3=1) (squares : ∃ a b c : ℕ, a^2+b^2+c^2=t) :
    ∃ w y z : ℤ, 9+4*(t:ℤ)=w^2+3^2*(1+2*y^2+2*z^2) := by
  obtain ⟨a,b,c,eq⟩ := squares
  rcases divisible_pair a b c (by rwa [eq]) with h|h|h
  · exact construct t a b c eq h.1 h.2
  · exact construct t b a c (by linarith) h.1 h.2
  · exact construct t c a b (by linarith) h.1 h.2

/-- An x=3 representation of 9+4t always yields a three-square representation of t. -/
theorem to_three_squares (t : ℕ) (h : ∃ w y z : ℤ, 9+4*(t:ℤ)=w^2+3^2*(1+2*y^2+2*z^2)) :
    ∃ a b c : ℕ, a^2+b^2+c^2=t := by
  obtain ⟨w,y,z,eq⟩ := h
  have parity : ∀ i j k : Fin 4, (i.val^2+9*(1+2*j.val^2+2*k.val^2))%4=1 →
      i.val%2=0 ∧ j.val%2=k.val%2 := by decide
  let idx (s : ℤ) : Fin 4 := ⟨(s%4).toNat,by omega⟩
  have idxval (s : ℤ) : ((idx s).val:ℤ)=s%4 := by dsimp [idx]; omega
  have m (s : ℤ) : s ≡ s%4 [ZMOD 4] := by simp [Int.ModEq]
  have E : (w^2+3^2*(1+2*y^2+2*z^2))%4=1 := by rw [← eq]; omega
  have con := ((m w).pow 2).add ((((Int.ModEq.refl (1:ℤ)).add (((m y).pow 2).mul_left 2)).add (((m z).pow 2).mul_left 2)).mul_left (3^2))
  have small : (((idx w).val:ℤ)^2+9*(1+2*((idx y).val:ℤ)^2+2*((idx z).val:ℤ)^2))%4=1 := by
    simp only [idxval]; exact Eq.trans (Eq.symm con) E
  have sm : ((idx w).val^2+9*(1+2*(idx y).val^2+2*(idx z).val^2))%4=1 := by exact_mod_cast small
  obtain ⟨wp,yp⟩ := parity (idx w) (idx y) (idx z) sm
  dsimp [idx] at wp yp
  have W : 2*(w/2)=w := by omega
  have Y : 2*((y+z)/2)=y+z := by omega
  have Z : 2*((y-z)/2)=y-z := by omega
  let a := w/2
  let b := 3*((y+z)/2)
  let c := 3*((y-z)/2)
  have A : 2*a=w := W
  have B : 2*b=3*(y+z) := by dsimp [b]; linarith
  have C : 2*c=3*(y-z) := by dsimp [c]; linarith
  have I : a^2+b^2+c^2=(t:ℤ) := by
    have P : (2*a)^2+(2*b)^2+(2*c)^2=4*(t:ℤ) := by rw [A,B,C]; linarith only [eq]
    linarith only [P]
  refine ⟨a.natAbs,b.natAbs,c.natAbs,?_⟩
  exact_mod_cast (show ((a.natAbs:ℤ)^2+(b.natAbs:ℤ)^2+(c.natAbs:ℤ)^2)=(t:ℤ) by
    simpa only [Int.natCast_natAbs,sq_abs] using I)

theorem criterion (t : ℕ) (cls : t%3=1) :
    (∃ w y z : ℤ, 9+4*(t:ℤ)=w^2+3^2*(1+2*y^2+2*z^2)) ↔
      ∃ a b c : ℕ, a^2+b^2+c^2=t :=
  ⟨to_three_squares t,of_three_squares t cls⟩

/-- In each one of the parent's exponent classes, this progression resolves
exactly the residue b = 1 mod 3 in n = 4^a(8b+7)+1. -/
theorem progression (k : ℕ) :
    ∃ w y z : ℤ, 49+48*(k:ℤ)=w^2+3^2*(1+2*y^2+2*z^2) := by
  let t := 10+12*k
  have cls : t%3=1 := by dsimp [t]; omega
  have squares := OMAmo302465R1H1Legendre.legendre_three_squares t (by
    intro i j e
    cases i with
    | zero => simp at e; dsimp [t] at e; omega
    | succ i =>
      have dvd : 4 ∣ t := ⟨4^i*(8*j+7),by rw [e,pow_succ]; ring⟩
      dsimp [t] at dvd; omega)
  obtain ⟨w,y,z,e⟩ := of_three_squares t cls squares
  refine ⟨w,y,z,?_⟩; dsimp [t] at e; linarith
/-- Impossible three-square inputs, proved directly by descent modulo four. -/
private theorem excluded (i j : ℕ) : ∀ a b c : ℕ, a^2+b^2+c^2 ≠ 4^i*(8*j+7) := by
  induction i with
  | zero =>
    intro a b c e
    have m (x : ℕ) : x ≡ x%8 [MOD 8] := by simp [Nat.ModEq]
    have eq := (((m a).pow 2).add ((m b).pow 2)).add ((m c).pow 2)
    have no : ∀ p q r : Fin 8, (p.val^2+q.val^2+r.val^2)%8 ≠ 7 := by decide
    apply no ⟨a%8,by omega⟩ ⟨b%8,by omega⟩ ⟨c%8,by omega⟩
    apply Eq.trans (Eq.symm eq)
    simp at e; omega
  | succ i ih =>
    intro a b c e
    have m (x : ℕ) : x ≡ x%4 [MOD 4] := by simp [Nat.ModEq]
    have eq := (((m a).pow 2).add ((m b).pow 2)).add ((m c).pow 2)
    have T : ∀ p q r : Fin 4, (p.val^2+q.val^2+r.val^2)%4=0 →
        p.val%2=0 ∧ q.val%2=0 ∧ r.val%2=0 := by decide
    have I : a^2+b^2+c^2=4*(4^i*(8*j+7)) := by rw [e,pow_succ]; ring
    have E := T ⟨a%4,by omega⟩ ⟨b%4,by omega⟩ ⟨c%4,by omega⟩ (Eq.trans (Eq.symm eq) (by omega))
    dsimp at E
    have A : 2*(a/2)=a := by omega
    have B : 2*(b/2)=b := by omega
    have C : 2*(c/2)=c := by omega
    apply ih (a/2) (b/2) (c/2)
    have H : (2*(a/2))^2+(2*(b/2))^2+(2*(c/2))^2=4*(4^i*(8*j+7)) := by rwa [A,B,C]
    linarith only [H]

/-- The exact exception for choosing x=3 in the progression 9+4t with t≡1 modulo 3. -/
theorem arithmetic_criterion (t : ℕ) (cls : t%3=1) :
    (∃ w y z : ℤ, 9+4*(t:ℤ)=w^2+3^2*(1+2*y^2+2*z^2)) ↔
      ∀ i j : ℕ, t ≠ 4^i*(8*j+7) := by
  constructor
  · intro h i j e
    obtain ⟨a,b,c,squares⟩ := to_three_squares t h
    exact excluded i j a b c (squares.trans e)
  · intro h
    exact of_three_squares t cls (OMAmo302465R1H1Legendre.legendre_three_squares t h)

/-- For each exponent in Sun's residual family this resolves b=1 modulo three. -/
theorem residual_third (a b : ℕ) (ha : 2≤a) (hb : b%3=1) :
    ∃ w y z : ℤ, ((4^a*(8*b+7)+1:ℕ):ℤ)=w^2+3^2*(1+2*y^2+2*z^2) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  let h := 4^i*(8*(b/3)+5)
  have small : 0<h := Nat.mul_pos (by positivity) (by omega)
  have B : b=3*(b/3)+1 := by omega
  have E : 4^(2+i)*(8*b+7)+1=49+48*(h-1) := by
    have L : 4^(2+i)*(8*b+7)+1=48*h+1 := by
      dsimp [h]; rw [pow_add]; nth_rw 1 [B]; ring
    omega
  obtain ⟨w,y,z,e⟩ := progression (h-1)
  refine ⟨w,y,z,?_⟩
  exact (show ((4^(2+i)*(8*b+7)+1:ℕ):ℤ)=49+48*((h-1:ℕ):ℤ) by exact_mod_cast E).trans e

private theorem local_condition (t : ℕ) (h : ∃ w y z : ℤ, 9+4*(t:ℤ)=w^2+3^2*(1+2*y^2+2*z^2)) :
    t%3=1 ∨ 9 ∣ t := by
  obtain ⟨w,y,z,e⟩ := h
  have rem : w^2%3 = (t:ℤ)%3 := by
    have E : 9+4*(t:ℤ)=w^2+9*(1+2*y^2+2*z^2) := by linarith only [e]
    omega
  have m : w ≡ w%3 [ZMOD 3] := by simp [Int.ModEq]
  have q : w^2%3=(w%3)^2%3 := m.pow 2
  rcases (show w%3=0 ∨ w%3=1 ∨ w%3=2 by omega) with hw|hw|hw
  · right
    have W : w=3*(w/3) := by omega
    have E : 4*(t:ℤ)=9*((w/3)^2+2*y^2+2*z^2) := by nlinarith only [e,congrArg (fun v:ℤ => v^2) W]
    omega
  · left; rw [hw] at q; norm_num at q; omega
  · left; rw [hw] at q; norm_num at q; omega

/-- An exact arithmetic criterion on every input 9+4t, with no restriction modulo three. -/
theorem complete_criterion (t : ℕ) :
    (∃ w y z : ℤ, 9+4*(t:ℤ)=w^2+3^2*(1+2*y^2+2*z^2)) ↔
      (t%3=1 ∨ 9 ∣ t) ∧ ∀ i j : ℕ, t ≠ 4^i*(8*j+7) := by
  constructor
  · intro h
    refine ⟨local_condition t h,?_⟩
    obtain ⟨a,b,c,e⟩ := to_three_squares t h
    exact fun i j hbad => excluded i j a b c (e.trans hbad)
  · rintro ⟨first,valid⟩
    rcases first with cl|⟨u,rfl⟩
    · exact (arithmetic_criterion t cl).mpr valid
    · have ok (i j : ℕ) : u ≠ 4^i*(8*j+7) := by
        intro bad; apply valid i (9*j+7); rw [bad]; ring
      obtain ⟨a,b,c,e⟩ := OMAmo302465R1H1Legendre.legendre_three_squares u ok
      exact construct (9*u) (3*a) (3*b) (3*c) (by rw [← e]; ring) (dvd_mul_right ..) (dvd_mul_right ..)

/-- On all n = 17+16k, the only obstruction to using x=3 is n modulo 9. -/
theorem sixteen_class (k : ℕ) :
    (∃ w y z : ℤ, 17+16*(k:ℤ)=w^2+3^2*(1+2*y^2+2*z^2)) ↔
      (17+16*k)%3=1 ∨ 9 ∣ (17+16*k) := by
  let t := 2+4*k
  have E : 17+16*(k:ℤ)=9+4*(t:ℤ) := by dsimp [t]; ring
  rw [E,complete_criterion]
  have valid (i j : ℕ) : t ≠ 4^i*(8*j+7) := by
    intro eq
    cases i with
    | zero => simp at eq; dsimp [t] at eq; omega
    | succ i =>
      have dvd : 4 ∣ t := ⟨4^i*(8*j+7),by rw [eq,pow_succ]; ring⟩
      dsimp [t] at dvd; omega
  constructor
  · rintro ⟨h,_⟩; dsimp [t] at h; omega
  · intro h; exact ⟨by dsimp [t]; omega,valid⟩

/-- In every outstanding exponent class, x=3 succeeds exactly for the four
quadratic residues of n modulo nine. -/
theorem residual_exact (a b : ℕ) (ha : 2≤a) :
    (∃ w y z : ℤ, ((4^a*(8*b+7)+1:ℕ):ℤ)=w^2+3^2*(1+2*y^2+2*z^2)) ↔
    let n := 4^a*(8*b+7)+1
    n%9=0 ∨ n%9=1 ∨ n%9=4 ∨ n%9=7 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  let k := 4^i*(8*b+7)
  have pos : 0<k := Nat.mul_pos (by positivity) (by omega)
  have E : 4^(2+i)*(8*b+7)+1 = 17+16*(k-1) := by
    have eq : 4^(2+i)*(8*b+7)+1=16*k+1 := by dsimp [k]; rw [pow_add]; ring
    omega
  rw [E]; push_cast
  change (∃ w y z : ℤ, 17+16*((k-1:ℕ):ℤ)=_) ↔ _
  apply (sixteen_class (k-1)).trans
  omega

end SunThree
