import OMAProofs.P_mo_302465_R1_H1

/-!
Sun's four-square problem, MathOverflow 302465, and the older even-square
triangular-sum conjecture. The small-x arithmetic helpers below are from the
project's merged PR #60379 by @phase-shift-lab. Legendre's theorem comes
from merged PR #67827. Theorem 1.5(1) of Ben Kane's 2009 paper
https://hkumath.hku.hk/~bkane/papers/mixed/mixed.pdf supplies the
mathematical premise of cofinite_transfer. That analytic theorem is not
formalized in this file. The finite list is Conjecture 1.2(i) in Sun,
https://arxiv.org/abs/0803.3737.
-/
namespace SunMixed

/-- The representation asked for in the statement. -/
def Rep (n : ℕ) : Prop :=
  ∃ w x y z : ℤ, x ≠ 0 ∧ (n : ℤ) = w ^ 2 + x ^ 2 * (1 + 2 * y ^ 2 + 2 * z ^ 2)

/-- Two integers of the same parity: `b² + c² = 2y² + 2z²`. -/
private lemma two_sq (b c : ℤ) (h : b % 2 = c % 2) : ∃ y z : ℤ, b ^ 2 + c ^ 2 = 2 * y ^ 2 + 2 * z ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y : ℤ, b + c = 2 * y := ⟨(b + c) / 2, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, b - c = 2 * z := ⟨(b - c) / 2, by omega⟩
  have hb : b = y + z := by omega
  have hc : c = y - z := by omega
  subst hb hc
  exact ⟨y, z, by ring⟩

/-- Squares modulo 8. -/
private lemma sq_mod8 (t : ℤ) :
    (t ^ 2 % 8 = 0 ∧ t % 4 = 0) ∨ (t ^ 2 % 8 = 4 ∧ t % 4 = 2) ∨ (t ^ 2 % 8 = 1 ∧ t % 2 = 1) := by
  have h1 : t ^ 2 % 8 = (t % 8) * (t % 8) % 8 := by rw [sq, Int.mul_emod]
  have h4 : t % 4 = t % 8 % 4 := (Int.emod_emod_of_dvd t (by norm_num)).symm
  have h2 : t % 2 = t % 8 % 2 := (Int.emod_emod_of_dvd t (by norm_num)).symm
  have h0 : 0 ≤ t % 8 := Int.emod_nonneg t (by norm_num)
  have h8 : t % 8 < 8 := Int.emod_lt_of_pos t (by norm_num)
  rw [h1, h4, h2]
  generalize t % 8 = r at h0 h8 ⊢
  interval_cases r <;> omega

/-- `x = 1`: from `n = 1 + a² + b² + c²`. -/
private lemma rep_one (n : ℕ) (a b c : ℤ) (h : (n : ℤ) = 1 + a ^ 2 + b ^ 2 + c ^ 2) : Rep n := by
  by_cases hbc : b % 2 = c % 2
  · obtain ⟨y, z, hyz⟩ := two_sq b c hbc
    exact ⟨a, 1, y, z, one_ne_zero, by rw [h]; linear_combination hyz⟩
  · by_cases hac : a % 2 = c % 2
    · obtain ⟨y, z, hyz⟩ := two_sq a c hac
      exact ⟨b, 1, y, z, one_ne_zero, by rw [h]; linear_combination hyz⟩
    · have hab : a % 2 = b % 2 := by omega
      obtain ⟨y, z, hyz⟩ := two_sq a b hab
      exact ⟨c, 1, y, z, one_ne_zero, by rw [h]; linear_combination hyz⟩

/-- `x = 2`: from `n = 4 + p² + q² + r²` with `q, r` even and `q ≡ r (mod 4)`. -/
private lemma rep_two_core (n : ℕ) (p q r : ℤ) (hq : q % 2 = 0) (hqr : q % 4 = r % 4)
    (h : (n : ℤ) = 4 + p ^ 2 + q ^ 2 + r ^ 2) : Rep n := by
  obtain ⟨q', hq'⟩ : ∃ q' : ℤ, q = 2 * q' := ⟨q / 2, by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r' : ℤ, r = 2 * r' := ⟨r / 2, by omega⟩
  have hpar : q' % 2 = r' % 2 := by omega
  obtain ⟨y, z, hyz⟩ := two_sq q' r' hpar
  refine ⟨p, 2, y, z, two_ne_zero, ?_⟩
  rw [h, hq', hr']
  linear_combination 4 * hyz

/-- `x = 2`: from `n = 4 + a² + b² + c²` with `a² + b² + c² ≡ 1 (mod 8)`. -/
private lemma rep_two (n : ℕ) (a b c : ℤ) (h : (n : ℤ) = 4 + a ^ 2 + b ^ 2 + c ^ 2)
    (h8 : (a ^ 2 + b ^ 2 + c ^ 2) % 8 = 1) : Rep n := by
  have ha := sq_mod8 a
  have hb := sq_mod8 b
  have hc := sq_mod8 c
  have key : (b % 2 = 0 ∧ b % 4 = c % 4) ∨ (a % 2 = 0 ∧ a % 4 = c % 4) ∨ (a % 2 = 0 ∧ a % 4 = b % 4) := by
    generalize a ^ 2 = A at ha h8
    generalize b ^ 2 = B at hb h8
    generalize c ^ 2 = C at hc h8
    omega
  rcases key with ⟨h2, h4⟩ | ⟨h2, h4⟩ | ⟨h2, h4⟩
  · exact rep_two_core n a b c h2 h4 h
  · exact rep_two_core n b a c h2 h4 (by rw [h]; ring)
  · exact rep_two_core n c a b h2 h4 (by rw [h]; ring)

/-- Scaling by `2`. -/
private lemma rep_four (m : ℕ) (h : Rep m) : Rep (4 * m) := by
  obtain ⟨w, x, y, z, hx, hm⟩ := h
  refine ⟨2 * w, 2 * x, y, z, mul_ne_zero two_ne_zero hx, ?_⟩
  push_cast
  rw [hm]
  ring

/-- `32b + 25` is not of the form `4^a(8b'+7)`. -/
private lemma not_excluded (b : ℕ) : ¬ ∃ a b' : ℕ, 32 * b + 25 = 4 ^ a * (8 * b' + 7) := by
  rintro ⟨a, b', h⟩
  cases a with
  | zero => simp at h; omega
  | succ k =>
    have hd : 4 ∣ 4 ^ (k + 1) * (8 * b' + 7) := Dvd.dvd.mul_right (dvd_pow_self 4 (Nat.succ_ne_zero k)) _
    obtain ⟨e, he⟩ := hd
    rw [he] at h
    omega

/-- Sun's 2009 mixed sum of two even squares and one triangular number. -/
def Mixed (r : ℕ) : Prop := ∃ a b c : ℕ, r=a*(a+1)/2+4*b^2+4*c^2

def FixedFour (n : ℕ) : Prop :=
  ∃ w y z : ℤ, (n:ℤ)=w^2+4^2*(1+2*y^2+2*z^2)

private theorem twice_tri (a : ℕ) : 2*(a*(a+1)/2)=a*(a+1) := by
  have even := Nat.even_mul_succ_self a
  exact Nat.two_mul_div_two_of_even even

/-- The x=4 question is exactly a mixed-sum representation problem. -/
theorem fixed_four_iff (r : ℕ) : FixedFour (17+8*r) ↔ Mixed r := by
  constructor
  · rintro ⟨w,y,z,e⟩
    have C : (17:ℤ)+8*(r:ℤ)=w^2+16*(1+2*y^2+2*z^2) := by exact_mod_cast e
    have absq (s : ℤ) : (s.natAbs:ℤ)^2=s^2 := by simp
    have odd : w.natAbs%2=1 := by
      by_contra bad
      have E : w.natAbs=2*(w.natAbs/2) := by omega
      have sq : w^2=4*(((w.natAbs/2:ℕ):ℤ))^2 := by
        calc
          w^2 = (w.natAbs:ℤ)^2 := (absq w).symm
          _ = (2*(((w.natAbs/2:ℕ):ℤ)))^2 := by exact_mod_cast congrArg (fun n : ℕ => n^2) E
          _ = _ := by ring
      rw [sq] at C; omega
    let a := w.natAbs/2
    have A : w.natAbs=2*a+1 := by dsimp [a]; omega
    have W : w^2=(2*(a:ℤ)+1)^2 := by
      calc
        w^2=(w.natAbs:ℤ)^2 := (absq w).symm
        _ = _ := by exact_mod_cast congrArg (fun n : ℕ => n^2) A
    have T : 2*((a*(a+1)/2:ℕ):ℤ)=(a:ℤ)*(a+1) := by exact_mod_cast twice_tri a
    refine ⟨a,y.natAbs,z.natAbs,?_⟩
    exact_mod_cast (show (r:ℤ)=((a*(a+1)/2:ℕ):ℤ)+4*(y.natAbs:ℤ)^2+4*(z.natAbs:ℤ)^2 by
      rw [absq,absq]; rw [W] at C; linarith only [C,T])
  · rintro ⟨a,b,c,e⟩
    have E : (r:ℤ)=((a*(a+1)/2:ℕ):ℤ)+4*(b:ℤ)^2+4*(c:ℤ)^2 := by exact_mod_cast e
    have T : 2*((a*(a+1)/2:ℕ):ℤ)=(a:ℤ)*(a+1) := by exact_mod_cast twice_tri a
    refine ⟨2*(a:ℤ)+1,b,c,?_⟩
    push_cast; linarith only [E,T]

def listed : Finset ℕ := {2,12,13,24,27,34,54,84,112,133,162,234,237,279,342,399,652,834,864}

/-- Explicit witnesses for all nineteen candidate exceptions in Sun's 2009 conjecture. -/
theorem rescue (r : ℕ) (h : r ∈ listed) : Rep (17+8*r) := by
  simp [listed] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,1,0,4,by decide,by decide⟩
  · exact ⟨8,7,0,0,by decide,by decide⟩
  · exact ⟨2,1,3,7,by decide,by decide⟩
  · exact ⟨0,1,2,10,by decide,by decide⟩
  · exact ⟨0,1,4,10,by decide,by decide⟩
  · exact ⟨0,1,0,12,by decide,by decide⟩
  · exact ⟨18,5,1,1,by decide,by decide⟩
  · exact ⟨12,1,4,16,by decide,by decide⟩
  · exact ⟨8,1,10,18,by decide,by decide⟩
  · exact ⟨2,1,3,23,by decide,by decide⟩
  · exact ⟨0,1,16,20,by decide,by decide⟩
  · exact ⟨4,1,6,30,by decide,by decide⟩
  · exact ⟨2,1,15,27,by decide,by decide⟩
  · exact ⟨0,1,10,32,by decide,by decide⟩
  · exact ⟨24,1,8,32,by decide,by decide⟩
  · exact ⟨0,1,2,40,by decide,by decide⟩
  · exact ⟨2,3,1,17,by decide,by decide⟩
  · exact ⟨12,1,34,46,by decide,by decide⟩
  · exact ⟨0,1,10,58,by decide,by decide⟩

private theorem to_index {n a b : ℕ} (ha : 2≤a) (eq : n=4^a*(8*b+7)+1) :
    ∃ r : ℕ, n=17+8*r := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  let d := 4^i*(8*b+7)
  have pos : 0<d := Nat.mul_pos (by positivity) (by omega)
  have N : n=16*d+1 := by rw [eq,pow_add]; dsimp [d]; ring
  exact ⟨2*(d-1),by omega⟩

private theorem as_rep {n : ℕ} (h : FixedFour n) : Rep n := by
  obtain ⟨w,y,z,E⟩ := h; exact ⟨w,4,y,z,by decide,E⟩

/-- Sun's conjectured 19-element exception list implies the original 2018 problem. -/
theorem full_from_2009 (H : ∀ r : ℕ, r ∉ listed → Mixed r) :
    type_of% @OMA.S_mo_302465.main := by
  apply OMA.R_mo_302465_R1.main OMA.solution
  intro n hard
  obtain ⟨a,b,ha,E⟩ := hard
  obtain ⟨r,rfl⟩ := to_index ha E
  by_cases h : r ∈ listed
  · exact rescue r h
  · exact as_rep ((fixed_four_iff r).mpr (H r h))

private theorem off_exception (n : ℕ) (pos : 0<n)
    (good : ¬ ∃ a b : ℕ, n-1=4^a*(8*b+7)) : Rep n := by
  obtain ⟨x,y,z,H⟩ := OMA.solution (n-1) good
  apply rep_one n x y z
  have E : ((n-1:ℕ):ℤ)=(x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 := by exact_mod_cast H
  omega

/-- Every positive even number satisfies Sun's equation, independently of the outstanding odd cases. -/
theorem even_rep (n : ℕ) : 0<n → n%2=0 → Rep n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos even
    by_cases eight : n%8=0
    · have E : n=4*(n/4) := by omega
      rw [E]; exact rep_four _ (ih (n/4) (by omega) (by omega) (by omega))
    · apply off_exception n pos
      rintro ⟨a,b,e⟩
      cases a with
      | zero => simp at e; omega
      | succ i =>
        have dv : 4 ∣ n-1 := ⟨4^i*(8*b+7),by rw [e,pow_succ]; ring⟩
        omega

/-- An explicit threshold transfer. Kane (2009), Theorem 1.5(1), supplies
the premise for some B by taking m=n=2 in the published theorem. -/
theorem threshold_transfer (B : ℕ) (H : ∀ r : ℕ, B≤r → Mixed r) :
    ∀ n : ℕ, 17+8*B ≤ n → Rep n := by
  intro n bound
  have pos : 0<n := by omega
  by_cases even : n%2=0
  · exact even_rep n pos even
  by_cases hex : ∃ a b : ℕ, n-1=4^a*(8*b+7)
  · obtain ⟨a,b,e⟩ := hex
    match a,e with
    | 0,e => simp at e; omega
    | 1,e =>
      have hn : n-4=32*b+25 := by simp at e; omega
      obtain ⟨x,y,z,H⟩ := OMA.solution (n-4) (by rw [hn]; exact not_excluded b)
      have E : ((n-4:ℕ):ℤ)=(x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 := by exact_mod_cast H
      have M : ((n-4:ℕ):ℤ)=32*(b:ℤ)+25 := by exact_mod_cast hn
      exact rep_two n x y z (by omega) (by omega)
    | i+2,e =>
      have N : n=4^(i+2)*(8*b+7)+1 := by omega
      obtain ⟨r,E⟩ := to_index (a := i+2) (b := b) (by omega) N
      rw [E]; exact as_rep ((fixed_four_iff r).mpr (H r (by omega)))
  · exact off_exception n pos hex

theorem cofinite_transfer (H : ∃ B : ℕ, ∀ r : ℕ, B≤r → Mixed r) :
    {n : ℕ | 0<n ∧ ¬Rep n}.Finite := by
  obtain ⟨B,h⟩ := H
  apply (Set.finite_Iio (17+8*B)).subset
  intro n bad
  change n<17+8*B
  by_contra ge
  exact bad.2 (threshold_transfer B h n (by omega))

end SunMixed
