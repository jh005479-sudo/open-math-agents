import Mathlib

/-!
# Three-square least coordinates and eventual record degrees

For OEIS A375202 and A375204, due to Robert Israel, with the conjecture of
Chai Wah Wu. The signed definition was registered by Sudharsan Rajendiran.
The scaling and elementary geometric-bound lemmas below are adapted from
Air-crypto's Apache-2.0 reduction #155681 at commit
efd7110306deea2da24506285d4a8261ae165a46. The construction for odd factors,
sharp equality classification and prefix and tail theorems are in subsequent
sections. The strip assumption is deduced from the published equidistribution
theorem in the accompanying note. The record argument for the distinct
minimum-spread statistic A395008 by perturbedmuffin and alchemist2014 is a
precedent for the eventual periodicity approach.
-/

namespace OMA.SphereRecords

open Classical in
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ x : ℕ, ∃ y z : ℤ, (n : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 then (Nat.find h : ℤ) else -1

def Rep (n x : ℕ) : Prop := ∃ y z : ℤ, (n : ℤ) = (x : ℤ)^2 + y^2 + z^2

noncomputable def h (n : ℕ) : ℕ := (a n).toNat

theorem h_rep {n : ℕ} (ex : ∃ x, Rep n x) :
    Rep n (h n) ∧ ∀ x, Rep n x → h n ≤ x := by
  classical
  have ha : a n = (Nat.find ex : ℕ) := by
    unfold a
    simp [Rep] at ex ⊢
    split <;> rename_i hh
    · rfl
    · exact (hh ex).elim
  simp only [h, ha, Int.toNat_natCast]
  exact ⟨Nat.find_spec ex, fun _ hx => Nat.find_min' ex hx⟩

theorem h_zero {n : ℕ} (no : ¬ ∃ x, Rep n x) : h n = 0 := by
  classical
  have hno : ¬ ∃ x : ℕ, ∃ y z : ℤ, (n:ℤ) = (x:ℤ)^2+y^2+z^2 := no
  simp [h, a, hno]

private theorem even_coords {x y z : ℤ} (hm : (x^2 + y^2 + z^2)%4 = 0) :
    x%2 = 0 ∧ y%2 = 0 ∧ z%2 = 0 := by
  have sq (v : ℤ) : v^2 % 4 = v%2 := by
    have h : v%4 < 4 := Int.emod_lt_of_pos _ (by decide)
    have h' : 0 ≤ v%4 := Int.emod_nonneg _ (by decide)
    rw [pow_two, Int.mul_emod]
    have e : v%4%2 = v%2 := Int.emod_emod_of_dvd _ (by decide)
    rw [←e]
    interval_cases v%4 <;> decide
  rw [Int.add_emod, Int.add_emod (x^2), sq, sq, sq] at hm
  omega

private theorem rep_four {n x : ℕ} :
    Rep (4*n) x ↔ 2 ∣ x ∧ Rep n (x/2) := by
  constructor
  · rintro ⟨y,z,he⟩
    push_cast at he
    obtain ⟨hx, hy, hz⟩ := even_coords (x := (x:ℤ)) (y := y) (z := z) (by rw [← he]; omega)
    have hh : ((x/2:ℕ):ℤ)*2 = x := by omega
    have h1 : y/2*2 = y := by omega
    have h2 : z/2*2 = z := by omega
    refine ⟨by omega, y/2, z/2, ?_⟩
    rw [←hh, ←h1, ←h2] at he
    nlinarith
  · rintro ⟨hd,y,z,he⟩
    have hh : ((x/2:ℕ):ℤ)*2 = x := by omega
    refine ⟨2*y,2*z,?_⟩
    push_cast
    rw [←hh]
    nlinarith

theorem h_four (n : ℕ) : h (4*n) = 2*h n := by
  by_cases ex : ∃ x, Rep n x
  · obtain ⟨hr,hl⟩ := h_rep ex
    have lift : Rep (4*n) (2*h n) := rep_four.mpr ⟨by simp, by simpa using hr⟩
    obtain ⟨hr',hl'⟩ := h_rep ⟨_,lift⟩
    obtain ⟨he,hq⟩ := rep_four.mp hr'
    have lo := hl _ hq
    have hi := hl' _ lift
    omega
  · rw [h_zero ex, h_zero (n := 4*n) (by rintro ⟨x,hx⟩; exact ex ⟨_,(rep_four.mp hx).2⟩)]



theorem geom (n : ℕ) : 3*(h n)^2 ≤ n := by
  by_cases ex : ∃ x, Rep n x
  · obtain ⟨⟨y,z,ha⟩, hm⟩ := h_rep ex
    have h1 := hm y.natAbs ⟨h n,z,by push_cast; simpa [sq_abs,add_comm,add_left_comm,add_assoc] using ha⟩
    have h2 := hm z.natAbs ⟨h n,y,by push_cast; simpa [sq_abs,add_comm,add_left_comm,add_assoc] using ha⟩
    have : n = (h n)^2 + y.natAbs^2 + z.natAbs^2 := by
      zify
      simpa [sq_abs] using ha
    nlinarith [Nat.pow_le_pow_left h1 2, Nat.pow_le_pow_left h2 2]
  · simp [h_zero ex]


theorem h_three : h 3 = 1 := by
  have hr : Rep 3 1 := ⟨1,1,by decide⟩
  obtain ⟨hs,hl⟩ := h_rep ⟨_,hr⟩
  have hle := hl _ hr
  by_contra! hh
  have hz : h 3=0 := by omega
  obtain ⟨y,z,hy⟩ := hs
  rw [hz] at hy
  have h4 := congrArg (fun t : ℤ => t%4) hy
  have sy : y^2%4=0 ∨ y^2%4=1 := by
    rw [sq,Int.mul_emod]; have := Int.emod_nonneg y (by decide : (4:ℤ)≠0)
    have := Int.emod_lt_of_pos y (by decide : (0:ℤ)<4); interval_cases y%4 <;> decide
  have sz : z^2%4=0 ∨ z^2%4=1 := by
    rw [sq,Int.mul_emod]; have := Int.emod_nonneg z (by decide : (4:ℤ)≠0)
    have := Int.emod_lt_of_pos z (by decide : (0:ℤ)<4); interval_cases z%4 <;> decide
  simp only [Nat.cast_ofNat,Nat.cast_zero,zero_pow (by decide : 2≠0),zero_add] at h4
  change 3=(y^2+z^2)%4 at h4
  rw [Int.add_emod] at h4
  rcases sy with sy|sy <;> rcases sz with sz|sz <;> rw [sy,sz] at h4 <;> norm_num at h4

theorem dyadic_height (k : ℕ) : h (3*4^k) = 2^k := by
  induction k with
  | zero => simpa using h_three
  | succ k ih => rw [pow_succ,show 3*(4^k*4)=4*(3*4^k) by ring,h_four,ih,pow_succ]; ring

end OMA.SphereRecords

namespace OMA.SphereRecords

/-- Three integers of magnitude below P admit signs giving a sum of magnitude below P. -/
private theorem reduce_pair {P u v : ℤ} (hu : -P < u ∧ u < P) (hv : -P < v ∧ v < P) :
    ∃ e : ℤ, e^2=1 ∧ -P < u+e*v ∧ u+e*v < P := by
  by_cases h₁ : 0≤u <;> by_cases h₂ : 0≤v
  · exact ⟨-1,by decide,by simp; omega,by simp; omega⟩
  · exact ⟨1,by decide,by simp; omega,by simp; omega⟩
  · exact ⟨1,by decide,by simp; omega,by simp; omega⟩
  · exact ⟨-1,by decide,by simp; omega,by simp; omega⟩

private theorem split_four_squares {p : ℕ} (hp : p.Prime) :
    ∃ a b c d : ℕ, a^2+b^2+c^2+d^2=p ∧ 0<a^2+b^2 ∧ 0<c^2+d^2 := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  have hno (v : ℕ) : p≠v^2 := fun e => hp.prime.not_isSquare ⟨v,by simpa [pow_two] using e⟩
  by_cases h₁ : 0<a^2+b^2
  · by_cases h₂ : 0<c^2+d^2
    · exact ⟨a,b,c,d,h,h₁,h₂⟩
    · have hp' : a^2+b^2=p := by omega
      have ha := hno a
      have hb := hno b
      exact ⟨a,0,b,0,by simpa using hp',by simp; omega,by simp; omega⟩
  · have hp' : c^2+d^2=p := by omega
    have hc := hno c
    have hd := hno d
    exact ⟨c,0,d,0,by simpa using hp',by simp; omega,by simp; omega⟩

private theorem norm_rows (a b c d s t : ℤ) :
    ((a^2+b^2-c^2-d^2) + s*(2*(b*c-a*d)) + t*(2*(b*d+a*c)))^2 +
    (2*(b*c+a*d) + s*(a^2-b^2+c^2-d^2) + t*(2*(c*d-a*b)))^2 +
    (2*(b*d-a*c) + s*(2*(c*d+a*b)) + t*(a^2-b^2-c^2+d^2))^2 =
    (a^2+b^2+c^2+d^2)^2*(1+s^2+t^2) := by ring

private theorem row_norm (a b c d : ℤ) :
    (a^2+b^2-c^2-d^2)^2+(2*(b*c-a*d))^2+(2*(b*d+a*c))^2=(a^2+b^2+c^2+d^2)^2 := by ring

/-- For every odd prime p an integer representation of 3p² has a coordinate of
magnitude strictly below p. The proof selects signs in a quaternion rotation. -/
theorem short_prime_representation {p : ℕ} (hp : p.Prime) (hodd : p≠2) :
    ∃ x y z : ℤ, -((p : ℤ))<x ∧ x<(p : ℤ) ∧ x^2+y^2+z^2=3*(p : ℤ)^2 := by
  obtain ⟨a,b,c,d,h,h₁,h₂⟩ := split_four_squares hp
  let A : ℤ := a
  let B : ℤ := b
  let C : ℤ := c
  let D : ℤ := d
  let P : ℤ := p
  have he : A^2+B^2+C^2+D^2=P := by dsimp [A,B,C,D,P]; exact_mod_cast h
  have hl : 0<A^2+B^2 := by dsimp [A,B]; exact_mod_cast h₁
  have hr : 0<C^2+D^2 := by dsimp [C,D]; exact_mod_cast h₂
  let u := A^2+B^2-C^2-D^2
  let v := 2*(B*C-A*D)
  let w := 2*(B*D+A*C)
  have hu : -P<u ∧ u<P := by dsimp [u]; omega
  have hne : u≠0 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two hodd
    have hOdd : P=2*(k : ℤ)+1 := by dsimp [P]; exact_mod_cast hk
    dsimp [u]; omega
  have hnorm : u^2+v^2+w^2=P^2 := (row_norm A B C D).trans (by rw [he])
  have hpos : 0<P := by dsimp [P]; exact_mod_cast hp.pos
  have hv : -P<v ∧ v<P := by
    have hus : 0<u^2 := sq_pos_of_ne_zero hne
    constructor <;> nlinarith [sq_nonneg w, sq_nonneg v]
  have hw : -P<w ∧ w<P := by
    have hus : 0<u^2 := sq_pos_of_ne_zero hne
    constructor <;> nlinarith [sq_nonneg v, sq_nonneg w]
  obtain ⟨s,hs,hs₁,hs₂⟩ := reduce_pair hu hv
  obtain ⟨t,ht,ht₁,ht₂⟩ := reduce_pair ⟨hs₁,hs₂⟩ hw
  refine ⟨u+s*v+t*w,2*(B*C+A*D)+s*(A^2-B^2+C^2-D^2)+t*(2*(C*D-A*B)),
    2*(B*D-A*C)+s*(2*(C*D+A*B))+t*(A^2-B^2-C^2+D^2),ht₁,ht₂,?_⟩
  have hh := norm_rows A B C D s t
  rw [he,hs,ht] at hh
  change _ = 3*P^2
  dsimp only [u,v,w]
  linarith

end OMA.SphereRecords

namespace OMA.SphereRecords

/-- The minimum is strictly below the diagonal value when an odd prime divides s. -/
theorem short_coordinate_of_factor {s p : ℕ} (hs : 0<s) (hp : p.Prime) (hodd : p≠2)
    (hd : p ∣ s) : h (3*s^2) < s := by
  obtain ⟨c,rfl⟩ := hd
  have hc : 0<c := Nat.pos_of_mul_pos_left hs
  obtain ⟨x,y,z,hlo,hhi,he⟩ := short_prime_representation hp hodd
  have hx : x.natAbs < p := by
    have : |x|<(p : ℤ) := abs_lt.mpr ⟨hlo,hhi⟩
    exact_mod_cast (Int.natCast_natAbs x ▸ this : (x.natAbs : ℤ)<(p : ℤ))
  have hrep : Rep (3*(p*c)^2) (x.natAbs*c) := by
    refine ⟨y*c,z*c,?_⟩
    push_cast
    simp only [mul_pow, sq_abs]
    nlinarith only [congrArg (fun w : ℤ => w*(c : ℤ)^2) he]
  have hmin := (h_rep ⟨_,hrep⟩).2 _ hrep
  exact hmin.trans_lt (Nat.mul_lt_mul_of_pos_right hx hc)

/-- Complete answer to the linked question about f(3s²), for all positive s. -/
theorem diagonal_equality {s : ℕ} (hs : 0<s) :
    h (3*s^2) = s ↔ ∃ k : ℕ, s=2^k := by
  constructor
  · intro ha
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd s with he | ⟨p,hp,hd,ho⟩
    · exact he
    · have hne : p≠2 := by obtain ⟨k,hk⟩ := ho; omega
      have := short_coordinate_of_factor hs hp hne hd
      omega
  · rintro ⟨k,rfl⟩
    have he : (2^k : ℕ)^2=4^k := by rw [← pow_mul,Nat.mul_comm k 2,pow_mul]; rfl
    rw [he,dyadic_height]

theorem equality_in_geometric_bound {n : ℕ} (hn : 0<n) :
    3*(h n)^2=n ↔ ∃ k : ℕ, n=3*4^k := by
  constructor
  · intro he
    have hh : 0<h n := by by_contra! hz; simp [show h n=0 by omega] at he; omega
    have hd : h (3*(h n)^2) = h n := by rw [he]
    obtain ⟨k,hk⟩ := (diagonal_equality hh).mp hd
    use k
    rw [←he,hk,← pow_mul,Nat.mul_comm k 2,pow_mul]; rfl
  · rintro ⟨k,rfl⟩
    rw [dyadic_height,← pow_mul,Nat.mul_comm k 2,pow_mul]; rfl

end OMA.SphereRecords

namespace OMA.SphereRecords

/-- A degree is a strict record for the nonnegative least-coordinate height. -/
def peak (n : ℕ) : Prop := ∀ j<n, h j < h n

noncomputable def maximumThrough (n : ℕ) : ℕ := (Finset.range (n+1)).sup h

theorem le_maximum {j n : ℕ} (hj : j≤n) : h j ≤ maximumThrough n :=
  Finset.le_sup (f:=h) (Finset.mem_range.mpr (by omega))

theorem maximum_attained (n : ℕ) : ∃ j≤n, maximumThrough n = h j := by
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup (Finset.range (n+1)) ⟨0,by simp⟩ h
  exact ⟨j,by simpa using hj,he⟩

theorem maximum_mono {m n : ℕ} (hm : m≤n) : maximumThrough m ≤ maximumThrough n := by
  obtain ⟨j,hj,he⟩ := maximum_attained m
  rw [he]
  exact le_maximum (hj.trans hm)

theorem dyadic_band {n : ℕ} (hn : 3≤n) : ∃ k : ℕ, 3*4^k≤n ∧ n<12*4^k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hsmall : n<12
    · exact ⟨0,by simpa,by simpa⟩
    obtain ⟨k,hlo,hhi⟩ := ih (n/4) (by omega) (by omega)
    exact ⟨k+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩

theorem maximum_geometric_lower {n : ℕ} (hn : 3≤n) : n<12*(maximumThrough n)^2 := by
  obtain ⟨k,hlo,hhi⟩ := dyadic_band hn
  have hp := le_maximum hlo
  rw [dyadic_height] at hp
  have hs := Nat.pow_le_pow_left hp 2
  have he : (2^k : ℕ)^2=4^k := by rw [← pow_mul,Nat.mul_comm k 2,pow_mul]; rfl
  rw [he] at hs
  omega

/-- A fixed open strip on the sphere implies this via the equidistribution
theorem of Duke and Schulze-Pillot, as explained in the companion proof. -/
def stripBound (N : ℕ) : Prop := ∀ n, N≤n → ¬4∣n → 48*(h n)^2≤n

theorem maximum_scale {N n r : ℕ} (H : stripBound N) (hn : max N 3 ≤ n) (hr : r<4) :
    maximumThrough (4*n+r) = 2*maximumThrough n := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    have hle : j≤4*n+r := by simpa using hj
    by_cases hd : 4∣j
    · obtain ⟨t,rfl⟩ := hd
      rw [h_four]
      have hm := le_maximum (n:=n) (j:=t) (by omega)
      omega
    · by_cases hsmall : j≤n
      · have := le_maximum hsmall; omega
      · have hs := H j (by omega) hd
        have hlo := maximum_geometric_lower (n:=n) (by omega)
        by_contra! hbig
        have hcmp : maximumThrough n ≤ h j := by omega
        have := Nat.pow_le_pow_left hcmp 2
        omega
  · obtain ⟨j,hj,he⟩ := maximum_attained n
    have hlo := le_maximum (n:=4*n+r) (j:=4*j) (by omega)
    rw [h_four,←he] at hlo
    exact hlo

theorem peak_succ_iff (n : ℕ) : peak (n+1) ↔ maximumThrough n < maximumThrough (n+1) := by
  constructor
  · intro hp
    obtain ⟨j,hj,he⟩ := maximum_attained n
    have h1 := hp j (by omega)
    exact he.symm ▸ h1.trans_le (le_maximum (le_refl _))
  · intro hmax j hj
    obtain ⟨t,ht,he⟩ := maximum_attained (n+1)
    have ht' : t=n+1 := by
      by_contra h
      have := le_maximum (j:=t) (n:=n) (by omega)
      omega
    have := le_maximum (j:=j) (n:=n) (by omega)
    rw [ht'] at he
    omega

theorem peak_four_iff {N n : ℕ} (H : stripBound N) (hn : max N 3 < n) :
    peak (4*n) ↔ peak n := by
  obtain ⟨u,rfl⟩ : ∃ u, n=u+1 := ⟨n-1,by omega⟩
  have h₀ := maximum_scale (r:=0) H (n:=u+1) (by omega) (by decide)
  have h₃ := maximum_scale (r:=3) H (n:=u) (by omega) (by decide)
  simp only [Nat.add_zero] at h₀
  have he : 4*(u+1)=4*u+3+1 := by omega
  rw [he,peak_succ_iff,peak_succ_iff,h₃,←he,h₀]
  omega

theorem no_peak_off_four {N n r : ℕ} (H : stripBound N) (hn : max N 3 ≤ n)
    (hr : 0<r) (hr' : r<4) : ¬peak (4*n+r) := by
  have h₁ := maximum_scale H hn hr'
  have h₀ := maximum_scale H hn (r:=r-1) (by omega)
  have he : 4*n+r=4*n+(r-1)+1 := by omega
  rw [he,peak_succ_iff,←he,h₀,h₁]
  omega

theorem record_ray {N m : ℕ} (H : stripBound N) (hm : max N 3 < m) (k : ℕ) :
    peak (4^k*m) ↔ peak m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,show 4^k*4*m=4*(4^k*m) by ring,peak_four_iff H,ih]
    have : m≤4^k*m := Nat.le_mul_of_pos_left _ (by positivity)
    omega

/-- The complete tail of record degrees is a union of finitely many exact
geometric progressions indexed by the records in one multiplicative block. -/
theorem finite_record_template {N : ℕ} (H : stripBound N) :
    ∃ B : ℕ, 0<B ∧ ∀ n, B≤n → (peak n ↔
      ∃ s ∈ Finset.Ico B (4*B), peak s ∧ ∃ k : ℕ, n=4^k*s) := by
  let B := max N 3+1
  have hb : max N 3<B := by dsimp [B]; omega
  refine ⟨B,by omega,?_⟩
  intro n hn
  constructor
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hp
      by_cases hs : n<4*B
      · exact ⟨n,Finset.mem_Ico.mpr ⟨hn,hs⟩,hp,0,by simp⟩
      · have hq : B≤n/4 := by omega
        have hr := Nat.mod_lt n (by decide : 0<4)
        have hd : n=4*(n/4)+n%4 := (Nat.div_add_mod n 4).symm
        have hmod : n%4=0 := by
          by_contra e
          have hf := no_peak_off_four H (n:=n/4) (r:=n%4) (by omega) (by omega) hr
          exact hf (hd ▸ hp)
        have hfour : n=4*(n/4) := by omega
        have hpred := (peak_four_iff H (n:=n/4) (by omega)).mp (hfour ▸ hp)
        obtain ⟨s,hbs,hpeak,k,he⟩ := ih (n/4) (by omega) hq hpred
        refine ⟨s,hbs,hpeak,k+1,?_⟩
        calc n = 4*(n/4) := hfour
             _ = 4*(4^k*s) := by rw [he]
             _ = 4^(k+1)*s := by ring
  · rintro ⟨s,hbs,hp,k,rfl⟩
    exact (record_ray H (hb.trans_le (Finset.mem_Ico.mp hbs).1) k).mpr hp

end OMA.SphereRecords

namespace OMA.SphereRecords

/-- Record degrees in the exact signed convention used by the registration. -/
def originalPeak (n : ℕ) : Prop := ∀ j<n, a j<a n

theorem signed_record_iff {n : ℕ} (hn : 3<n) : originalPeak n ↔ peak n := by
  have h3 := h_three
  change (a 3).toNat=1 at h3
  constructor
  · intro hp j hj
    have hpos := hp 3 hn
    have hij := hp j hj
    change (a j).toNat<(a n).toNat
    omega
  · intro hp j hj
    have hpos := hp 3 hn
    have hij := hp j hj
    change (a 3).toNat < (a n).toNat at hpos
    change (a j).toNat < (a n).toNat at hij
    omega

theorem height_ray (k m : ℕ) : h (4^k*m)=2^k*h m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,show 4^k*4*m=4*(4^k*m) by ring,h_four,ih,pow_succ]; ring

theorem height_le_degree (n : ℕ) : h n≤n := by
  have hg := geom n
  have hs := Nat.le_mul_self (h n)
  rw [←pow_two] at hs
  omega

/-- In particular all positive record values have their prime factors in one
fixed finite set. This does not identify the conjectural three primes. -/
theorem bounded_record_primes {N : ℕ} (H : stripBound N) :
    ∃ P : ℕ, ∀ n, peak n → 0<h n → ∀ p, p.Prime → p ∣ h n → p≤P := by
  obtain ⟨B,hb,hB⟩ := finite_record_template H
  use max 2 (4*B)
  intro n hn hpos p hp hd
  by_cases hsmall : n<B
  · have hle := Nat.le_of_dvd hpos hd
    have := height_le_degree n
    omega
  · obtain ⟨s,hs,_,k,rfl⟩ := (hB n (by omega)).mp hn
    rw [height_ray] at hd hpos
    rcases hp.dvd_mul.mp hd with hpow|hseed
    · have := Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two hpow
      omega
    · have hspos : 0<h s := Nat.pos_of_mul_pos_left hpos
      have := Nat.le_of_dvd hspos hseed
      have := height_le_degree s
      have := (Finset.mem_Ico.mp hs).2
      omega

theorem bounded_odd_records {N : ℕ} (H : stripBound N) :
    ∃ C : ℕ, ∀ n, peak n → Odd (h n) → n<C := by
  obtain ⟨B,hb,hB⟩ := finite_record_template H
  use 4*B
  intro n hn hodd
  by_cases hsmall : n<B
  · omega
  · obtain ⟨s,hs,_,k,rfl⟩ := (hB n (by omega)).mp hn
    cases k with
    | zero => simpa using (Finset.mem_Ico.mp hs).2
    | succ k =>
      rw [height_ray,pow_succ] at hodd
      obtain ⟨t,ht⟩ := hodd
      have he : (2^k*2)*h s=2*(2^k*h s) := by ring
      omega

/-- The running maximum is constant on each sufficiently far scaled block,
and its value doubles once for every dilation by four. -/
theorem maximum_scaled_block {N n : ℕ} (H : stripBound N) (hn : max N 3≤n)
    (k r : ℕ) (hr : r<4^k) : maximumThrough (4^k*n+r)=2^k*maximumThrough n := by
  induction k generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this]
  | succ k ih =>
    have hm := Nat.mod_lt r (by decide : 0<4)
    have hq : r/4<4^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hr)
    have he : 4^(k+1)*n+r=4*(4^k*n+r/4)+r%4 := by
      have hd := Nat.div_add_mod r 4
      rw [pow_succ]; nlinarith
    have hleft : max N 3≤4^k*n+r/4 := by
      have := Nat.le_mul_of_pos_left n (by positivity : 0<4^k)
      omega
    rw [he,maximum_scale H hleft hm,ih _ hq,pow_succ]
    ring

theorem prefix_equality {n : ℕ} (hn : 0<n) :
    3*(maximumThrough n)^2=n ↔ ∃ k : ℕ, n=3*4^k := by
  constructor
  · intro he
    obtain ⟨j,hj,hm⟩ := maximum_attained n
    have hg := geom j
    rw [hm] at he
    have hje : j=n := by omega
    subst j
    exact (equality_in_geometric_bound hn).mp he
  · rintro ⟨k,rfl⟩
    have hh := le_maximum (n:=3*4^k) (j:=3*4^k) (le_refl _)
    obtain ⟨j,hj,he⟩ := maximum_attained (3*4^k)
    have hg := geom j
    rw [dyadic_height] at hh
    have hlow := Nat.pow_le_pow_left hh 2
    have hs : (2^k : ℕ)^2=4^k := by rw [←pow_mul,Nat.mul_comm k 2,pow_mul]; rfl
    rw [hs] at hlow
    rw [←he] at hg
    omega

end OMA.SphereRecords
