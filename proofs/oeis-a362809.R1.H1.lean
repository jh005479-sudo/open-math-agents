import OMAReductions.R_oeis_a362809_R1
import Mathlib

/-!
# The area of the first connected component in the symmetric divisor-sum diagram

This proves the complete geometric hypothesis H1 of the A362809 reduction against the
registered cell and edge definitions. The conjecture is consequently equivalent to
the arithmetic exclusion H2. The latter remains open. The diagram conjecture holds
unconditionally for every positive n below 84,647,164,875,818,298. A possible
counterexample needs a divisor with at least eleven distinct primes, all at least 13.

Air-crypto outlined the divisor-block decomposition and positive stripe argument in
Left to Solve desk note 829441, following Hartmut F. W. Hoft's width observation in
the OEIS entry. Here the integer-height, reflection, connectivity, area and divisor
identities are proved in Lean for clipped and unbroken components, including n=1.
Source: https://oeis.org/A362809
Earlier work: https://lefttosolve.com/api/desk/board?problem=oeis-a362809&since=829440
-/

namespace A362809Geometry
private def BlockDense (R u : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k < R*u → ∃ d, d ∣ u ∧ d ≤ k ∧ k < R*d
end A362809Geometry

namespace A362809Height
open OMA.S_oeis_a362809

/-- The project ceiling in terms of Euclidean division. This formula also applies
beyond the last positive leg, where the natural-number quotient would truncate. -/
theorem height_quotient (n k T : ℕ) (hk : 0 < k) (hT : 2*T=k*(k+1)) :
    A235791 n k = ((n:ℤ)-T)/(k:ℤ)+1 := by
  let m : ℤ := (n:ℤ)-T
  have hkz : 0 < (k:ℤ) := by exact_mod_cast hk
  have hkq : 0 < (k:ℚ) := by exact_mod_cast hk
  have low : m/(k:ℤ)*(k:ℤ) ≤ m := Int.ediv_mul_le m hkz.ne'
  have high : m < (m/(k:ℤ)+1)*(k:ℤ) := by
    have hr := Int.emod_lt_of_pos m hkz
    have he := Int.emod_add_ediv_mul m (k:ℤ)
    nlinarith
  have eqn : ((n:ℚ)+1)/k-((k:ℚ)+1)/2 = ((m:ℚ)+1)/k := by
    dsimp [m]
    push_cast
    have h : 2*(T:ℚ)=k*((k:ℚ)+1) := by exact_mod_cast hT
    field_simp
    linarith
  unfold A235791
  change ⌈((n:ℚ)+1)/k-((k:ℚ)+1)/2⌉ = m/(k:ℤ)+1
  rw [eqn,Int.ceil_eq_iff]
  push_cast
  constructor
  · rw [lt_div_iff₀ hkq]
    have h : ((m/(k:ℤ):ℤ):ℚ)*(k:ℚ) ≤ (m:ℚ) := by exact_mod_cast low
    linarith
  · rw [div_le_iff₀ hkq]
    have h : (m:ℚ)+1 ≤ (((m/(k:ℤ):ℤ):ℚ)+1)*(k:ℚ) := by
      exact_mod_cast (show m+1 ≤ (m/(k:ℤ)+1)*(k:ℤ) by omega)
    exact h

theorem differ_by_marker (m k : ℤ) (hk : 0 < k) :
    m/k - (m-1)/k = if k ∣ m then 1 else 0 := by
  have hr := Int.emod_nonneg m hk.ne'
  have hl := Int.emod_lt_of_pos m hk
  have he := Int.emod_add_ediv_mul m k
  by_cases h : k ∣ m
  · rw [if_pos h]
    have hz := Int.emod_eq_zero_of_dvd h
    have hq : (m-1)/k = m/k-1 :=
      (Int.ediv_eq_iff_of_pos hk).mpr ⟨by nlinarith,by nlinarith⟩
    omega
  · rw [if_neg h]
    have hn : m%k ≠ 0 := fun e => h (Int.dvd_of_emod_eq_zero e)
    have hq : (m-1)/k = m/k :=
      (Int.ediv_eq_iff_of_pos hk).mpr ⟨by omega,by omega⟩
    omega

theorem height_difference {n k T : ℕ} (hn : 0<n) (hk : 0<k) (hT : 2*T=k*(k+1)) :
    A235791 n k - A235791 (n-1) k = if (k:ℤ) ∣ (n:ℤ)-T then 1 else 0 := by
  rw [height_quotient _ _ _ hk hT, height_quotient _ _ _ hk hT,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have h := differ_by_marker ((n:ℤ)-T) k (by exact_mod_cast hk)
  rw [show (n:ℤ)-1-T = (n:ℤ)-T-1 by ring]
  omega

theorem marker_exact {n k : ℕ} (hn : 0<n) (hk : 0<k) (hb : k/2 ≤ n) :
    A235791 n k - A235791 (n-1) k = A237048 n k := by
  unfold A237048
  by_cases ho : k%2=1
  · rw [if_pos ho]
    let T := k*(k/2+1)
    have hpar : k=2*(k/2)+1 := by omega
    have ht : 2*T=k*(k+1) := by dsimp [T]; nlinarith [congrArg (k*·) hpar]
    rw [height_difference hn hk ht]
    have hd : (k:ℤ) ∣ (T:ℤ) := by exact_mod_cast (dvd_mul_right k (k/2+1))
    simp only [dvd_sub_left hd,Int.natCast_dvd_natCast]
  · rw [if_neg ho]
    let T := k*(k/2)+k/2
    have hpar : k=2*(k/2) := by omega
    have ht : 2*T=k*(k+1) := by dsimp [T]; nlinarith [congrArg (k*·) hpar]
    rw [height_difference hn hk ht]
    have he : (n:ℤ)-(T:ℤ) = ((n-k/2:ℕ):ℤ) - k*(k/2:ℕ) := by
      dsimp [T]; rw [Nat.cast_sub hb]; push_cast; ring
    simp only [he,dvd_sub_left (dvd_mul_right _ _),Int.natCast_dvd_natCast]

theorem first_height (n : ℕ) : A235791 n 1 = n := by
  rw [height_quotient n 1 1 (by decide) (by decide)]
  simp

theorem final_height (n : ℕ) : A235791 n (rowLen n + 1) = 0 := by
  let r := rowLen n
  have hL := A362809Width.index_iff.mp (le_refl (rowLen n))
  have hU : 2*n < (r+1)*(r+1+1) := by
    by_contra! h
    have := A362809Width.index_iff.mpr h
    dsimp [r] at *; omega
  change A235791 n (r+1)=0
  unfold A235791
  rw [Int.ceil_eq_iff]
  push_cast
  have hLq : (r:ℚ)*(r+1) ≤ 2*n := by exact_mod_cast hL
  have hUq : 2*((n:ℚ)+1) ≤ ((r:ℚ)+1)*(r+1+1) := by
    have he : Even ((r+1)*(r+1+1)) := by
      rcases Nat.even_or_odd (r+1) with h|h
      · exact h.mul_right _
      · exact (h.add_odd (by decide : Odd 1)).mul_left _
    obtain ⟨t,ht⟩ := he
    exact_mod_cast (show 2*(n+1) ≤ (r+1)*(r+1+1) by omega)
  constructor <;> field_simp <;> nlinarith

theorem heights_drop {n k : ℕ} (hk : 0<k) (hr : k ≤ rowLen n) :
    A235791 n (k+1) < A235791 n k := by
  have hl : (k:ℚ)*(k+1) ≤ 2*n := by exact_mod_cast A362809Width.index_iff.mp hr
  have hkq : 0 < (k:ℚ) := by exact_mod_cast hk
  have h : ((n:ℚ)+1)/(k+1)-(((k:ℚ)+1)+1)/2+1 ≤ ((n:ℚ)+1)/k-((k:ℚ)+1)/2 := by
    field_simp
    nlinarith
  have ha := Int.ceil_le_ceil h
  rw [Int.ceil_add_one] at ha
  unfold A235791
  push_cast
  omega

end A362809Height

namespace A362809Weighted
open OMA.S_oeis_a362809 A362809Height A362809Width A362809Cut
open Finset ArithmeticFunction

/-- The signed length counted by one divisor interval. The formula holds even
if the far endpoint lies beyond the physical first half of the diagram. -/
theorem endpoint_heights {s d e : ℕ} (hs : 0<s) (hd : Odd d) (he : Odd e) :
    2*A235791 (s*(d*e)) d-1=2*(s:ℤ)*e-d ∧
    2*A235791 (s*(d*e)) (2*s*d)-1=(e:ℤ)-2*s*d := by
  obtain ⟨x,rfl⟩ := hd
  obtain ⟨y,rfl⟩ := he
  let d := 2*x+1
  let e := 2*y+1
  change 2*A235791 (s*(d*e)) d-1=2*(s:ℤ)*e-d ∧
    2*A235791 (s*(d*e)) (2*s*d)-1=(e:ℤ)-2*s*d
  have hd' : 0<d := by dsimp [d]; omega
  have hR : 0<2*s*d := by positivity
  rw [height_quotient _ d (d*(x+1)) hd' (by dsimp [d];ring),
    height_quotient _ (2*s*d) (s*d*(2*s*d+1)) hR (by ring)]
  push_cast
  have hdZ : (d:ℤ) ≠ 0 := by exact_mod_cast hd'.ne'
  have hRZ : (2*(s:ℤ)*d) ≠ 0 := by positivity
  have low : (s:ℤ)*(d*e)-d*(x+1)=((s:ℤ)*e-(x+1))*d := by ring
  have high : (s:ℤ)*(d*e)-s*d*(2*s*d+1)=((y:ℤ)-s*d)*(2*s*d) := by dsimp [e];ring
  rw [low,high,Int.mul_ediv_cancel _ hdZ,Int.mul_ediv_cancel _ hRZ]
  dsimp [d,e]; constructor <;> ring

theorem ribbon_length {s d e : ℕ} (hs : 0<s) (hd : Odd d) (he : Odd e) :
    2*(A235791 (s*(d*e)) d - A235791 (s*(d*e)) (2*s*d)) =
      (2*(s:ℤ)-1)*((e:ℤ)+d) := by
  obtain ⟨h₁,h₂⟩ := endpoint_heights hs hd he
  linarith only [h₁,h₂]

theorem telescoping (f : ℕ → ℤ) {l h : ℕ} (hlh : l ≤ h) :
    ∑ k ∈ Ico l h, (f k - f (k+1)) = f l - f h := by
  induction h,hlh using Nat.le_induction with
  | base => simp
  | succ h hh ih => rw [sum_Ico_succ_top hh,ih];ring

theorem cut_weight (a u v : ℕ) (hu : 0<u) (hv : 0<v) (ho : Odd (u*v))
    (hg : ∀ p, p.Prime → p ∣ v → 2*2^a*u<p)
    (hl : 2*2^a*u-1 ≤ rowLen (2^a*(u*v))) :
    let n := 2^a*(u*v)
    let K := 2*2^a*u
    ∑ k ∈ Ico 1 K, (A235791 n k - A235791 n (k+1))*A249223 n k =
      ∑ d ∈ u.divisors, (A235791 n d - A235791 n (2*2^a*d)) := by
  classical
  let n := 2^a*(u*v)
  let R := 2*2^a
  let K := R*u
  let length := fun k => A235791 n k - A235791 n (k+1)
  change ∑ k ∈ Ico 1 K, length k * A249223 n k = _
  have ur : u ≠ 0 := hu.ne'
  have uv : u*v ≠ 0 := Nat.mul_ne_zero ur hv.ne'
  have hw {k : ℕ} (hk : k ∈ Ico 1 K) :
      A249223 n k = ∑ d ∈ u.divisors, (if d ≤ k ∧ k < R*d then (1:ℤ) else 0) := by
    obtain ⟨_,hK⟩ := mem_Ico.mp hk
    change k<R*u at hK
    have hleg : k ≤ rowLen n := by dsimp [R,n] at *; omega
    rw [width_interval_count ho hleg]
    have eqf : (u*v).divisors.filter (fun d => d ≤ k ∧ k < R*d)
          = u.divisors.filter (fun d => d ≤ k ∧ k < R*d) := by
      ext d
      simp only [mem_filter,Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hh,_⟩,hdk,hk'⟩
        have hp := Nat.pos_of_dvd_of_pos hh (Nat.mul_pos hu hv)
        exact ⟨⟨divisor_before_cutoff hp hh (hdk.trans hK.le) hg,ur⟩,hdk,hk'⟩
      · rintro ⟨⟨hh,_⟩,hs⟩
        exact ⟨⟨dvd_mul_of_dvd_left hh v,uv⟩,hs⟩
    change (((u*v).divisors.filter _).card : ℤ) = _
    rw [eqf,← Finset.sum_filter]
    simp
  calc ∑ k ∈ Ico 1 K, length k*A249223 n k =
      ∑ k ∈ Ico 1 K, ∑ d ∈ u.divisors, (if d≤k ∧ k<R*d then length k else 0) := by
          apply sum_congr rfl;intro k hk
          rw [hw hk,mul_sum];simp [mul_ite]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro d hm
      have hp := Nat.pos_of_mem_divisors hm
      have hle := Nat.le_of_dvd hu (Nat.mem_divisors.mp hm).1
      have he := Nat.mul_le_mul_left R hle
      have hR : 1 ≤ R := by
        have h : 0<2^a := by positivity
        dsimp [R];omega
      have hdR : d ≤ R*d := by simpa using Nat.mul_le_mul_right d hR
      rw [← sum_filter]
      have hf : (Ico 1 K).filter (fun k => d ≤ k ∧ k < R*d) = Ico d (R*d) := by
        ext k; simp only [mem_filter,mem_Ico];dsimp [K];omega
      rw [hf]
      exact telescoping (A235791 n) hdR

theorem sigma_two_power (a : ℕ) : (sigma 1 (2^a):ℤ) = 2*(2:ℤ)^a-1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  push_cast
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ,ih,pow_succ];ring

/-- The entire divisor contribution up to the first gap, in closed form.
Only the identification with the edge-connected diagram remains geometric. -/
theorem evaluate_ribbons (a u v : ℕ) (ho : Odd (u*v)) :
    2*(∑ d ∈ u.divisors,
       (A235791 (2^a*(u*v)) d - A235791 (2^a*(u*v)) (2*2^a*d))) =
     ((v:ℤ)+1)*(sigma 1 (2^a*u):ℤ) := by
  have hu := ho.of_dvd_nat (dvd_mul_right u v)
  let s := 2^a
  have hs : 0<s := by dsimp [s];positivity
  have hlen (d : ℕ) (hd : d ∈ u.divisors) :
      2*(A235791 (s*(u*v)) d - A235791 (s*(u*v)) (2*s*d)) =
        (2*(s:ℤ)-1)*((v:ℤ)*(u/d:ℕ)+d) := by
    have h := (Nat.mem_divisors.mp hd).1
    have hprod : d*((u/d)*v)=u*v := by rw [←mul_assoc,Nat.mul_div_cancel' h]
    have he := ho.of_dvd_nat (hprod ▸ dvd_mul_left ((u/d)*v) d)
    have hd' := hu.of_dvd_nat h
    have e := ribbon_length hs hd' he
    rw [hprod] at e
    simp only [Nat.cast_mul] at e
    simpa only [mul_comm (v:ℤ)] using e
  have hc := hu.coprime_two_left.pow_left a
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,Nat.cast_mul,sigma_two_power,
      sigma_one_apply,Nat.cast_sum]
  change 2*(∑ d ∈ u.divisors, (A235791 (s*(u*v)) d - A235791 (s*(u*v)) (2*s*d))) =
    _*((2*(s:ℤ)-1)*_)
  rw [mul_sum]
  calc _ = ∑ d ∈ u.divisors, (2*(s:ℤ)-1)*((v:ℤ)*(u/d:ℕ)+d) := sum_congr rfl hlen
       _ = _ := by rw [←mul_sum,sum_add_distrib,←mul_sum,Nat.sum_div_divisors u (fun k => (k:ℤ))];ring

theorem weighted_area (a u v : ℕ) (hu : 0<u) (hv : 1<v) (ho : Odd (u*v))
    (hg : ∀ p, p.Prime → p ∣ v → 2*2^a*u<p) (hd : A362809Geometry.BlockDense (2*2^a) u) :
    let n := 2^a*(u*v)
    2*(∑ k ∈ Ico 1 (2*2^a*u), (A237591 n k:ℤ)*A249223 n k) =
      ((v:ℤ)+1)*(sigma 1 (2^a*u):ℤ) := by
  let n := 2^a*(u*v)
  have hl := (first_zero ho rfl hu hv hg hd).1
  have hc := cut_weight a u v hu (by omega) ho hg (by omega)
  have ht := evaluate_ribbons a u v ho
  rw [←hc] at ht
  change 2*(∑ k ∈ Ico 1 _, (A237591 n k:ℤ)*A249223 n k) = _
  convert ht using 2
  apply sum_congr rfl
  intro k hk
  have h := mem_Ico.mp hk
  have drop := heights_drop (n:=n) (k:=k) (by omega) (by dsimp [n];omega)
  simp [A237591,Int.toNat_of_nonneg (by omega : 0 ≤ A235791 n k - A235791 n (k+1)),n]
end A362809Weighted

namespace A362809Path
open OMA.S_oeis_a362809 A362809Height Finset

/-- Downward travel on the staircase, measured from its initial height. -/
private def down (n p : ℕ) : ℕ := ∑ q ∈ (Icc 1 p).filter (fun q => q%2=0), seg n q

theorem px_succ (n p : ℕ) : px n (p+1) = px n p + if (p+1)%2=1 then seg n (p+1) else 0 := by
  unfold px
  simp only [sum_filter,sum_Icc_succ_top (by omega : 1≤p+1)]

theorem down_succ (n p : ℕ) : down n (p+1) = down n p + if (p+1)%2=0 then seg n (p+1) else 0 := by
  unfold down
  simp only [sum_filter,sum_Icc_succ_top (by omega : 1≤p+1)]

@[simp] theorem px_zero (n : ℕ) : px n 0=0 := by simp [px]
@[simp] theorem down_zero (n : ℕ) : down n 0=0 := by simp [down]

theorem px_monotone (n : ℕ) : Monotone (px n) := by
  apply monotone_nat_of_le_succ;intro p;rw [px_succ];omega

theorem down_monotone (n : ℕ) : Monotone (down n) := by
  apply monotone_nat_of_le_succ;intro p;rw [down_succ];omega

theorem diagonal (n j : ℕ) (hj : j ≤ rowLen n) :
    (px n j:ℤ)+(down n j:ℤ)+A235791 n (j+1)=n := by
  induction j with
  | zero => simp [first_height]
  | succ j ih =>
    have h := ih (by omega)
    have hd := heights_drop (n:=n) (k:=j+1) (by omega) hj
    have hseg : (seg n (j+1):ℤ) = A235791 n (j+1)-A235791 n (j+1+1) := by
      simp [seg,hj,A237591,Int.toNat_of_nonneg (by omega : 0 ≤ A235791 n (j+1)-A235791 n (j+1+1))]
    rw [px_succ,down_succ];split_ifs <;> push_cast <;> omega

theorem center (n : ℕ) : px n (rowLen n)+down n (rowLen n)=n := by
  have h := diagonal n (rowLen n) le_rfl
  rw [final_height] at h;omega

theorem reflected_prefix (n j : ℕ) (hj : j≤rowLen n) :
    let r := rowLen n
    px n (r+j) + down n (r-j) = n ∧ down n (r+j) + px n (r-j) = n := by
  let r := rowLen n
  change px n (r+j) + down n (r-j) = n ∧ down n (r+j) + px n (r-j) = n
  induction j with
  | zero => simp [r,center,add_comm (down n (rowLen n))]
  | succ j ih =>
    have hjr : j<r := by omega
    have ⟨h₁,h₂⟩ := ih (by omega)
    let l := r-(j+1)
    have hleft : r-j=l+1 := by dsimp [l];omega
    rw [hleft,down_succ] at h₁
    rw [hleft,px_succ] at h₂
    have hseg : seg n (r+j+1)=seg n (l+1) := by
      have hlo : l+1≤rowLen n := by change l+1≤r;omega
      have hhi : ¬r+j+1≤rowLen n := by change ¬r+j+1≤r;omega
      have hm : 2*rowLen n+1-(r+j+1)=l+1 := by change 2*r+1-(r+j+1)=l+1;omega
      simp [seg,hlo,hhi,hm]
    change px n (r+j+1)+down n l=n ∧ down n (r+j+1)+px n l=n
    rw [px_succ,down_succ,hseg]
    have hp : l+1+(r+j+1)=2*r+1 := by omega
    split_ifs at * <;> omega

theorem full_travel (n : ℕ) : px n (2*rowLen n)=n ∧ down n (2*rowLen n)=n := by
  simpa [two_mul] using reflected_prefix n (rowLen n) le_rfl

theorem down_le {n p : ℕ} (hp : p ≤ 2*rowLen n) : down n p ≤ n := by
  exact (down_monotone n hp).trans (full_travel n).2.le

theorem py_eq (n p : ℕ) : py n p=n-down n p := rfl

theorem py_antitone (n : ℕ) : Antitone (py n) := by
  intro a b hab;dsimp [py_eq]
  exact Nat.sub_le_sub_left (down_monotone n hab) _

theorem positive_segment {n p : ℕ} (hp : 1≤p) (hb : p≤2*rowLen n) : 0<seg n p := by
  have pos (j : ℕ) (h₁ : 1≤j) (h₂ : j≤rowLen n) : 0<A237591 n j := by
    have h := heights_drop (n:=n) h₁ h₂
    unfold A237591;omega
  unfold seg;split_ifs with h
  · exact pos p hp h
  · exact pos _ (by omega) (by omega)

end A362809Path

namespace A362809Corners
open OMA.S_oeis_a362809 A362809Height A362809Path Finset

/-- A staircase cell is present exactly when some path vertex dominates its
northeast corner. This formulation includes vertices on both sides of the diagonal. -/
theorem under_iff {n i j : ℕ} : (i,j) ∈ under n ↔
    1 ≤ i ∧ 1 ≤ j ∧ ∃ p ≤ 2*rowLen n, i ≤ px n p ∧ j ≤ py n p := by
  classical
  constructor
  · rintro ⟨hj,p,hp,_,hlo,hx,hy⟩
    exact ⟨by omega,hj,p,(mem_Icc.mp hp).2,hx,hy⟩
  · rintro ⟨hi,hj,p,hp,hx,hy⟩
    let good := fun q => i ≤ px n q
    have hex : ∃ q,good q := ⟨p,hx⟩
    let t := Nat.find hex
    have hxt : i ≤ px n t := Nat.find_spec hex
    have htp : t ≤ p := Nat.find_min' hex hx
    have ht : 0<t := by
      by_contra! h
      have : t=0 := by omega
      simp [this] at hxt;omega
    have hprev : px n (t-1) < i := by
      have hh := Nat.find_min hex (show t-1<t by omega)
      exact lt_of_not_ge hh
    have hy' := (py_antitone n htp)
    have odd : t%2=1 := by
      have hh := px_succ n (t-1)
      rw [Nat.sub_add_cancel ht] at hh
      split_ifs at hh with h
      · exact h
      · omega
    exact ⟨hj,t,mem_Icc.mpr ⟨ht,htp.trans hp⟩,odd,hprev,hxt,hy.trans hy'⟩

theorem diag_at {n p : ℕ} (hp : p ≤ rowLen n) :
    (py n p:ℤ) - (px n p:ℤ) = A235791 n (p+1) := by
  have h := diagonal n p hp
  rw [py_eq,Nat.cast_sub (down_le (by omega : p ≤ 2*rowLen n))]
  omega

theorem vertices_reflect {n p : ℕ} (hp : p ≤ 2*rowLen n) :
    let q := 2*rowLen n-p
    px n q=py n p ∧ py n q=px n p := by
  let r := rowLen n
  have pbound : p ≤ 2*r := hp
  let q := 2*r-p
  change px n q=py n p ∧ py n q=px n p
  have addends : px n q+down n p=n ∧ down n q+px n p=n := by
    by_cases le : p ≤ r
    · have h := reflected_prefix n (r-p) (show r-p ≤ r by omega)
      change px n (r+(r-p))+down n (r-(r-p))=n ∧ down n (r+(r-p))+px n (r-(r-p))=n at h
      rwa [show r+(r-p)=q by dsimp [q];omega,show r-(r-p)=p by omega] at h
    · have h := reflected_prefix n (p-r) (show p-r ≤ r by omega)
      change px n (r+(p-r))+down n (r-(p-r))=n ∧ down n (r+(p-r))+px n (r-(p-r))=n at h
      rw [show r+(p-r)=p by omega,show r-(p-r)=q by dsimp [q];omega] at h
      omega
  simp only [py_eq];omega

theorem under_symmetric {n i j : ℕ} : (i,j) ∈ under n ↔ (j,i) ∈ under n := by
  suffices h : ∀ i j, (i,j) ∈ under n → (j,i) ∈ under n from ⟨h i j,h j i⟩
  intro i j h; obtain ⟨hi,hj,p,hp,hx,hy⟩ := under_iff.mp h
  have hh := vertices_reflect hp
  exact under_iff.mpr ⟨hj,hi,_,Nat.sub_le _ _,hh.1 ▸ hy,hh.2 ▸ hx⟩

theorem band_crossing {n k t : ℕ} (hk : 1 ≤ k) (hr : k ≤ rowLen n)
    (hlo : A235791 n (k+1) ≤ (t:ℤ)) (hhi : (t:ℤ)<A235791 n k) :
    ∀ i, (i,i+t) ∈ under n ↔ 1 ≤ i ∧
      i ≤ (if k%2=1 then py n (k-1)-t else px n (k-1)) := by
  have hm : k-1+1=k := by omega
  have hbefore := diag_at (n:=n) (p:=k-1) (by omega)
  rw [hm] at hbefore
  have hafter := diag_at hr
  have hpx := px_succ n (k-1)
  have hdy := down_succ n (k-1)
  rw [hm] at hpx hdy
  intro i
  rw [under_iff]
  by_cases hodd : k%2=1
  · have heven : k%2≠0 := by omega
    simp only [hodd,if_true] at hpx ⊢
    simp only [heven,if_false,Nat.add_zero] at hdy
    have hpy : py n k=py n (k-1) := by simp [py_eq,hdy]
    constructor
    · rintro ⟨hi,hj,p,hp,hx,hy⟩
      refine ⟨hi,?_⟩
      by_cases hpk : p ≤ k-1
      · have h := px_monotone n hpk;omega
      · have h := py_antitone n (show k-1 ≤ p by omega);omega
    · rintro ⟨hi,hx⟩
      exact ⟨hi,by omega,k,by omega,by omega,by omega⟩
  · simp only [hodd,if_false,Nat.add_zero] at hpx ⊢
    constructor
    · rintro ⟨hi,hj,p,hp,hx,hy⟩
      refine ⟨hi,?_⟩
      by_cases hpk : p ≤ k-1
      · exact hx.trans (px_monotone n hpk)
      · have h := py_antitone n (show k ≤ p by omega);omega
    · rintro ⟨hi,hx⟩
      exact ⟨hi,by omega,k-1,by omega,hx,by omega⟩

end A362809Corners

namespace A362809Stripes
open OMA.S_oeis_a362809 A362809Height A362809Path A362809Corners

theorem height_nonincreasing {n i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    A235791 n j ≤ A235791 n i := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hji ih =>
    apply le_trans _ ih
    unfold A235791
    apply Int.ceil_le_ceil
    push_cast
    have hj : 0<(j:ℚ) := by exact_mod_cast hi.trans_le hji
    field_simp
    nlinarith [sq_nonneg (j:ℚ)]

private def clipped (n t k : ℕ) : ℤ := max 0 (A235791 n k - (t:ℤ))

private def crossing (n t : ℕ) : ℕ → ℤ
  | 0 => 0
  | p+1 => crossing n t p + if (p+1)%2=1 then clipped n t (p+1)-clipped n t (p+1+1) else 0

theorem crossing_succ (n t p : ℕ) : crossing n t (p+1) = crossing n t p +
    (if (p+1)%2=1 then clipped n t (p+1)-clipped n t (p+1+1) else 0) := rfl

theorem before {n t p : ℕ} (hp : p ≤ rowLen n) (above : (t:ℤ) ≤ A235791 n (p+1)) :
    crossing n t p = (px n p:ℤ) := by
  induction p with
  | zero => simp [crossing]
  | succ p ih =>
    have h₁ := heights_drop (n:=n) (k:=p+1) (by omega) hp
    have step : (seg n (p+1):ℤ) = A235791 n (p+1)-A235791 n (p+1+1) := by
      simp [seg,hp,A237591,Int.toNat_of_nonneg (by omega : 0 ≤ A235791 n (p+1)-A235791 n (p+1+1))]
    have h₀ : (t:ℤ) ≤ A235791 n (p+1) := by omega
    rw [crossing,ih (by omega) h₀,px_succ]
    simp only [clipped,max_eq_right (sub_nonneg.mpr h₀),max_eq_right (sub_nonneg.mpr above)]
    by_cases par : (p+1)%2=1 <;> simp [par,step] <;> omega

theorem clipped_zero {n t j : ℕ} (h : A235791 n j ≤ (t:ℤ)) : clipped n t j=0 := by
  unfold clipped;omega

theorem after {n t k p : ℕ} (hk : k ≤ p) (below : A235791 n (k+1) ≤ (t:ℤ)) :
    crossing n t p = crossing n t k := by
  induction p,hk using Nat.le_induction with
  | base => rfl
  | succ p hp ih =>
    have h₁ := (height_nonincreasing (n:=n) (i:=k+1) (j:=p+1) (by omega) (by omega)).trans below
    have h₂ := (height_nonincreasing (n:=n) (i:=k+1) (j:=p+1+1) (by omega) (by omega)).trans below
    simp [crossing,clipped_zero h₁,clipped_zero h₂,ih]

theorem exists_band (n t : ℕ) (ht : t<n) :
    ∃ k, 1 ≤ k ∧ k ≤ rowLen n ∧ A235791 n (k+1) ≤ (t:ℤ) ∧ (t:ℤ)<A235791 n k := by
  have aux : ∀ r, A235791 n (r+1) ≤ (t:ℤ) →
      ∃ k, 1 ≤ k ∧ k ≤ r ∧ A235791 n (k+1) ≤ (t:ℤ) ∧ (t:ℤ)<A235791 n k := by
    intro r
    induction r with
    | zero => intro h;rw [first_height] at h;omega
    | succ r ih =>
      intro h; by_cases h' : (t:ℤ)<A235791 n (r+1)
      · exact ⟨r+1,by omega,le_rfl,h,h'⟩
      · obtain ⟨k,h₁,h₂,h₃,h₄⟩ := ih (by omega)
        exact ⟨k,h₁,by omega,h₃,h₄⟩
  apply aux
  rw [final_height];exact_mod_cast Nat.zero_le t

theorem under_crossing {n t i : ℕ} : (i,i+t) ∈ under n ↔
    1 ≤ i ∧ (i:ℤ) ≤ crossing n t (rowLen n) := by
  by_cases ht : t<n
  · obtain ⟨k,hk,hr,hl,hh⟩ := exists_band n t ht
    rw [band_crossing hk hr hl hh,after hr hl]
    have pred : k-1+1=k := by omega
    have hi := before (n:=n) (t:=t) (p:=k-1) (by omega) (by rw [pred];exact hh.le)
    have hp := diag_at (n:=n) (p:=k-1) (by omega)
    rw [pred] at hp
    have calcstep := crossing_succ n t (k-1)
    rw [pred,hi,clipped_zero hl] at calcstep
    unfold clipped at calcstep
    rw [max_eq_right (sub_nonneg.mpr hh.le)] at calcstep
    split_ifs at * <;> omega
  · have hd : A235791 n (0+1) ≤ (t:ℤ) := by rw [first_height];omega
    rw [after (Nat.zero_le _) hd]
    simp only [crossing]
    rw [under_iff]
    have hy : ∀ p,py n p ≤ n := fun p => Nat.sub_le _ _
    constructor
    · rintro ⟨hi,_,p,_,_,hp⟩;have := hy p;omega
    · omega

end A362809Stripes

namespace A362809SliceWidth
open OMA.S_oeis_a362809 A362809Width A362809Height A362809Stripes Finset

theorem height_mono_n {m n k : ℕ} (hm : m ≤ n) : A235791 m k ≤ A235791 n k := by
  unfold A235791
  apply Int.ceil_le_ceil
  gcongr

theorem row_mono {m n : ℕ} (hm : m ≤ n) : rowLen m ≤ rowLen n := by
  apply index_iff.mpr
  exact (index_iff.mp (le_refl (rowLen m))).trans (Nat.mul_le_mul_left _ hm)

private def marker (n t j : ℕ) : ℤ := clipped n t j - clipped (n-1) t j

theorem sum_crossing_delta (n t p : ℕ) :
    crossing n t p - crossing (n-1) t p =
    ∑ j ∈ Icc 1 p, ((-1:ℤ)^(j+1)*marker n t j) -
    (if p%2=1 then marker n t (p+1) else 0) := by
  induction p with
  | zero => simp [crossing]
  | succ p ih =>
    rw [crossing,crossing,sum_Icc_succ_top (by omega : 1≤p+1)]
    by_cases h : (p+1)%2=1
    · have h₀ : p%2≠1 := by omega
      have hpow : Even (p+1+1) := Nat.even_iff.mpr (by omega)
      simp only [h,h₀,if_true,if_false,hpow.neg_one_pow,one_mul,sub_zero] at ih ⊢
      unfold marker at *;omega
    · have h₀ : p%2=1 := by omega
      have hpow : Odd (p+1+1) := Nat.odd_iff.mpr (by omega)
      simp only [h,h₀,if_true,if_false,hpow.neg_one_pow,neg_one_mul,add_zero,sub_zero] at ih ⊢
      omega

theorem strip_as_width {n k t : ℕ} (hn : 0<n) (hk : 1≤k) (hr : k≤rowLen n)
    (hl : A235791 n (k+1) ≤ (t:ℤ)) (hh : (t:ℤ)<A235791 n k) :
    crossing n t (rowLen n) - crossing (n-1) t (rowLen (n-1)) = A249223 n k := by
  have rm := row_mono (Nat.sub_le n 1)
  have z := after (n:=n-1) (t:=t) rm (show A235791 (n-1) (rowLen (n-1)+1) ≤ (t:ℤ) by
    rw [final_height];positivity)
  rw [←z,after hr hl,after hr ((height_mono_n (Nat.sub_le n 1)).trans hl),sum_crossing_delta]
  have hzero : marker n t (k+1)=0 := by
    simp [marker,clipped_zero hl,clipped_zero ((height_mono_n (Nat.sub_le n 1)).trans hl)]
  simp only [hzero,ite_self,sub_zero,A249223]
  apply sum_congr rfl;intro j hj
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have hhigh := hh.trans_le (height_nonincreasing hj₁ hj₂)
  have hbound : j/2 ≤ n := by
    have h := index_iff.mp (hj₂.trans hr)
    nlinarith [Nat.div_mul_le_self j 2, Nat.mul_le_mul_left j hj₁]
  have hmarker := marker_exact hn hj₁ hbound
  have hsmall : A237048 n j ≤ 1 := by unfold A237048; split_ifs <;> decide
  congr 1
  unfold marker clipped
  omega

theorem srs_stripe {n k t i : ℕ} (hn : 0<n) (hk : 1≤k) (hr : k≤rowLen n)
    (hl : A235791 n (k+1) ≤ (t:ℤ)) (hh : (t:ℤ)<A235791 n k) :
    (i,i+t) ∈ srs n ↔ 1 ≤ i ∧ crossing (n-1) t (rowLen (n-1)) < (i:ℤ) ∧
      (i:ℤ) ≤ crossing (n-1) t (rowLen (n-1)) + A249223 n k := by
  change ((i,i+t) ∈ under n ∧ (i,i+t) ∉ under (n-1)) ↔ _
  simp only [under_crossing]
  have := strip_as_width hn hk hr hl hh
  omega

end A362809SliceWidth

namespace A362809Neighbors
open OMA.S_oeis_a362809 A362809Height A362809Path A362809Corners A362809Stripes
open A362809SliceWidth Finset

theorem crossing_nonneg (n t p : ℕ) : 0 ≤ crossing n t p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hh := height_nonincreasing (n:=n) (i:=p+1) (j:=p+1+1) (by omega) (by omega)
    rw [crossing_succ];unfold clipped;split_ifs <;> omega

private def right (n t : ℕ) : ℕ := (crossing n t (rowLen n)).toNat

theorem right_cast (n t : ℕ) : (right n t:ℤ)=crossing n t (rowLen n) :=
  Int.toNat_of_nonneg (crossing_nonneg n t _)

theorem under_right {n i t : ℕ} : (i,i+t) ∈ under n ↔ 1 ≤ i ∧ i ≤ right n t := by
  rw [under_crossing];have := right_cast n t;omega

theorem srs_right {n i t : ℕ} : (i,i+t) ∈ srs n ↔ right (n-1) t < i ∧ i ≤ right n t := by
  change ((i,i+t) ∈ under n ∧ (i,i+t) ∉ under (n-1)) ↔ _
  simp only [under_right];omega

theorem downward {n i j i' j' : ℕ} (h : (i,j) ∈ under n)
    (hi : 1 ≤ i') (hj : 1 ≤ j') (hx : i' ≤ i) (hy : j' ≤ j) : (i',j') ∈ under n := by
  obtain ⟨_,_,p,hp,h₁,h₂⟩ := under_iff.mp h
  exact under_iff.mpr ⟨hi,hj,p,hp,hx.trans h₁,hy.trans h₂⟩

theorem right_step (n t : ℕ) :
    right n (t+1) ≤ right n t ∧ right n t ≤ right n (t+1)+1 := by
  constructor
  · by_contra! hh
    let i := right n (t+1)
    have hi : 1 ≤ i := by dsimp [i];omega
    have h := (under_right (n:=n) (i:=i) (t:=t+1)).mpr ⟨hi,le_rfl⟩
    have h' : (i,i+t) ∈ under n := downward h hi (by omega) le_rfl (by omega)
    exact (not_lt_of_ge (under_right.mp h').2) hh
  · by_contra! hh
    let i := right n t
    have hi : 1 ≤ i-1 := by dsimp [i];omega
    have h := (under_right (n:=n) (i:=i) (t:=t)).mpr ⟨by omega,le_rfl⟩
    have h' : (i-1,(i-1)+(t+1)) ∈ under n := downward h hi (by omega) (by omega) (by omega)
    have := (under_right.mp h').2
    dsimp [i] at *;omega

theorem bounds {n : ℕ} {c : ℕ × ℕ} (hc : c ∈ srs n) :
    1 ≤ c.1 ∧ c.1 ≤ n ∧ 1 ≤ c.2 ∧ c.2 ≤ n := by
  obtain ⟨h₁,h₂,p,hp,hx,hy⟩ := under_iff.mp hc.1
  have hm := (px_monotone n hp).trans (full_travel n).1.le
  have hg : py n p ≤ n := Nat.sub_le _ _
  exact ⟨h₁,hx.trans hm,h₂,hy.trans hg⟩

theorem origin {n : ℕ} (hn : 0<n) : (1,n) ∈ srs n := by
  have hr : 1 ≤ rowLen n := A362809Width.index_iff.mpr (by omega)
  have hs := positive_segment (p:=1) (by decide) (show 1 ≤ 2*rowLen n by omega)
  have hx : px n 1=seg n 1 := by simpa using px_succ n 0
  have hd : down n 1=0 := by simpa using down_succ n 0
  have hy : py n 1=n := by simp [py_eq,hd]
  refine ⟨under_iff.mpr ⟨by decide,hn,1,by omega,by omega,hy.ge⟩,?_⟩
  intro h;obtain ⟨_,_,p,_,_,hp⟩ := under_iff.mp h
  have hh : py (n-1) p ≤ n-1 := Nat.sub_le _ _;omega

theorem add_adj {n : ℕ} {a b : ℕ × ℕ} (ha : a ∈ firstPart n) (hb : b ∈ srs n)
    (he : grid.Adj a b) : b ∈ firstPart n := by
  obtain ⟨ha,h₁,walk⟩ := ha
  exact ⟨hb,h₁,walk.trans (SimpleGraph.Adj.reachable (show (srsGraph n).Adj ⟨a,ha⟩ ⟨b,hb⟩ from he))⟩

theorem step_lower {n t : ℕ} (positive : right (n-1) (t+1)<right n (t+1))
    (upper : ∀ i, (i,i+(t+1)) ∈ srs n → (i,i+(t+1)) ∈ firstPart n) :
    ∀ i, (i,i+t) ∈ srs n → (i,i+t) ∈ firstPart n := by
  intro i hc
  obtain ⟨hle,hri⟩ := srs_right.mp hc
  have inner := right_step (n-1) t
  have outer := right_step n t
  by_cases hi : i ≤ right n (t+1)
  · have hup := upper i (srs_right.mpr ⟨by omega,hi⟩)
    apply add_adj hup hc
    constructor
    · intro eqn
      have eqy : i+(t+1)=i+t := congrArg Prod.snd eqn
      omega
    · exact Or.inr (Or.inl ⟨rfl,by simp [Nat.add_assoc]⟩)
  · have hup := upper (i-1) (srs_right.mpr ⟨by omega,by omega⟩)
    apply add_adj hup hc
    constructor
    · intro eqn
      have eqx : i-1=i := congrArg Prod.fst eqn
      omega
    · exact Or.inl (Or.inr ⟨show i-1+(t+1)=i+t by omega,show i-1+1=i by omega⟩)

theorem connected_upper {n cut : ℕ} (hn : 0<n)
    (hpos : ∀ t, cut ≤ t → t<n → right (n-1) t<right n t) :
    ∀ t i, cut ≤ t → (i,i+t) ∈ srs n → (i,i+t) ∈ firstPart n := by
  have aux : ∀ m t, n ≤ t+1+m → cut ≤ t →
      ∀ i, (i,i+t) ∈ srs n → (i,i+t) ∈ firstPart n := by
    intro m
    induction m with
    | zero =>
      intro t hh _ i hc
      have hb := bounds hc
      change 1 ≤ i ∧ i ≤ n ∧ 1 ≤ i+t ∧ i+t ≤ n at hb
      have he : (i,i+t)=(1,n) := Prod.ext (by omega) (by omega)
      rw [he]
      exact ⟨origin hn,origin hn,SimpleGraph.Reachable.refl _⟩
    | succ m ih =>
      intro t hh hcut i hc
      by_cases high : t+1<n
      · exact step_lower (hpos _ (by omega) high) (ih (t+1) (by omega) (by omega)) i hc
      · exact ih t (by omega) hcut i hc
  intro t i hcut hc
  exact aux n t (by omega) hcut i hc

end A362809Neighbors

namespace A362809Component
open OMA.S_oeis_a362809 A362809Width A362809Height A362809Path A362809Corners A362809Stripes
open A362809SliceWidth A362809Neighbors Finset

private def hgt (n k : ℕ) := (A235791 n k).toNat

theorem hgt_cast {n k : ℕ} (hk : 1 ≤ k) (hr : k ≤ rowLen n+1) :
    (hgt n k:ℤ)=A235791 n k := by
  apply Int.toNat_of_nonneg
  have h := height_nonincreasing (n:=n) hk hr
  rwa [final_height] at h

theorem positive_band {n k : ℕ} (hk : 1 ≤ k) (hr : k ≤ rowLen n) : 0<A235791 n k := by
  have h := heights_drop hk hr
  have h' := hgt_cast (n:=n) (k:=k+1) (by omega) (by omega)
  omega

theorem boundary_invariant {n cut : ℕ} (start : 1+cut ≤ n)
    (empty : ∀ i, (i,i+(cut-1)) ∉ srs n) (hcut : 1 ≤ cut) :
    ∀ c ∈ firstPart n, c.1+cut ≤ c.2 := by
  intro c hc
  obtain ⟨_,_,reach⟩ := hc
  let P := fun v : srs n => v.val.1+cut ≤ v.val.2
  have step {v w : srs n} (h : (srsGraph n).Adj v w) (hp : P v) : P w := by
    change grid.Adj v.val w.val at h
    simp only [grid,SimpleGraph.fromRel_adj] at h
    change v.val.1+cut ≤ v.val.2 at hp
    change w.val.1+cut ≤ w.val.2
    by_contra! low
    have he : w.val.2=w.val.1+(cut-1) := by rcases h.2 with (h|h)|(h|h) <;> omega
    have he' : (w.val.1,w.val.1+(cut-1))=w.val := Prod.ext rfl he.symm
    exact empty _ (he' ▸ w.property)
  have invariant {v w : srs n} (h : (srsGraph n).Reachable v w) (h₀ : P v) : P w := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact h₀
    | tail _ adj ih => exact step adj ih
  exact invariant reach start

/-- The first zero band is an actual edge separator. Every cell on its upper
side reaches the top-left cell, and no edge path can cross the empty diagonal. -/
theorem component_cut {n K : ℕ} (hn : 0<n) (hK : 2 ≤ K) (hr : K ≤ rowLen n)
    (hz : A249223 n K=0) (hw : ∀ k, 1 ≤ k → k<K → 0<A249223 n k) :
    ∀ c, c ∈ firstPart n ↔ c ∈ srs n ∧ c.1+hgt n K ≤ c.2 := by
  let cut := hgt n K
  have hc := hgt_cast (n:=n) (k:=K) (by omega) (by omega)
  change (cut:ℤ)=_ at hc
  have ip := positive_band (n:=n) (k:=K) (by omega) hr
  have ic : 1 ≤ cut := by omega
  have ls := heights_drop (n:=n) (k:=1) (by decide) (by omega)
  rw [first_height] at ls
  change A235791 n 2 < (n:ℤ) at ls
  have up := height_nonincreasing (n:=n) (i:=2) (j:=K) (by decide) hK
  have start : 1+cut ≤ n := by omega
  have below := heights_drop (n:=n) (k:=K) (by omega) hr
  have zero := strip_as_width (t:=cut-1) hn (by omega : 1≤K) hr (by omega) (by omega)
  have emp : ∀ i, (i,i+(cut-1)) ∉ srs n := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := srs_right.mp hi
    have h := right_cast n (cut-1)
    have h' := right_cast (n-1) (cut-1)
    omega
  have pos (t : ℕ) (ht : cut ≤ t) (hb : t<n) : right (n-1) t<right n t := by
    obtain ⟨k,hk,hkn,hlo,hhi⟩ := exists_band n t hb
    have small : k<K := by
      by_contra! h
      have h' := height_nonincreasing (n:=n) (i:=K) (j:=k) (by omega) h
      omega
    have h' := strip_as_width hn hk hkn hlo hhi
    have h₁ := right_cast n t
    have h₂ := right_cast (n-1) t
    have h₃ := hw k hk small
    omega
  rintro ⟨i,j⟩
  constructor
  · intro h; exact ⟨h.choose,boundary_invariant start emp ic _ h⟩
  · rintro ⟨h,l⟩
    change i+cut ≤ j at l
    have hh : i+(j-i)=j := by omega
    apply hh ▸ connected_upper hn pos (j-i) i (by omega)
    simpa only [hh] using h

private def cells (n t : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc (right (n-1) t) (right n t)).image (fun i => (i,i+t))

private def upperCells (n l : ℕ) := (Ico l n).biUnion (cells n)

theorem upperCells_iff {n l i j : ℕ} :
    (i,j) ∈ upperCells n l ↔ (i,j) ∈ srs n ∧ i+l ≤ j := by
  simp only [upperCells,cells,mem_biUnion,mem_Ico,mem_image,mem_Ioc,Prod.mk.injEq]
  constructor
  · rintro ⟨t,⟨hl,_⟩,u,hu,rfl,rfl⟩
    exact ⟨srs_right.mpr hu,by omega⟩
  · rintro ⟨hc,hl⟩
    have b := bounds hc
    change 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n at b
    have he : i+(j-i)=j := by omega
    have h := (srs_right (i:=i) (t:=j-i)).mp (he ▸ hc)
    exact ⟨j-i,⟨by omega,by omega⟩,i,h,rfl,he⟩

theorem cells_disjoint {n a b : ℕ} (h : a≠b) : Disjoint (cells n a) (cells n b) := by
  apply disjoint_left.mpr
  rintro ⟨i,j⟩ h₁ h₂
  obtain ⟨u,_,hu⟩ := mem_image.mp h₁
  obtain ⟨v,_,hv⟩ := mem_image.mp h₂
  change (u,u+a)=(i,j) at hu
  change (v,v+b)=(i,j) at hv
  simp only [Prod.mk.injEq] at hu hv
  omega

theorem upper_card (n l : ℕ) : (upperCells n l).card =
    ∑ t ∈ Ico l n, (right n t-right (n-1) t) := by
  unfold upperCells
  rw [card_biUnion (fun _ _ _ _ h => cells_disjoint h)]
  apply sum_congr rfl;intro t _
  rw [cells,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),Nat.card_Ioc]

end A362809Component

namespace A362809Area
open OMA.S_oeis_a362809 A362809Width A362809Height A362809Path A362809Stripes A362809Corners
open A362809SliceWidth A362809Neighbors A362809Component A362809Cut A362809Weighted Finset ArithmeticFunction

theorem width_nonneg {n k : ℕ} (hn : 0<n) (hk : k ≤ rowLen n) : 0 ≤ A249223 n k := by
  obtain ⟨a,q,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  rw [width_interval_count ho hk]
  positivity

theorem band_card {n k t : ℕ} (hn : 0<n) (hk : 1 ≤ k) (hr : k ≤ rowLen n)
    (hlo : hgt n (k+1) ≤ t) (hhi : t<hgt n k) :
    ((right n t-right (n-1) t:ℕ):ℤ)=A249223 n k := by
  have h₁ := hgt_cast (n:=n) (k:=k+1) (by omega) (by omega)
  have h₂ := hgt_cast (n:=n) (k:=k) hk (by omega)
  have h := strip_as_width (t:=t) hn hk hr (by omega) (by omega)
  have hp := width_nonneg hn hr
  have h₃ := right_cast n t
  have h₄ := right_cast (n-1) t
  omega

theorem upper_by_legs {n : ℕ} (hn : 0<n) (p : ℕ) (hp : p ≤ rowLen n) :
    ((upperCells n (hgt n (p+1))).card:ℤ) =
      ∑ k ∈ Icc 1 p, (A237591 n k:ℤ)*A249223 n k := by
  rw [upper_card,Nat.cast_sum]
  induction p with
  | zero => simp [hgt,first_height]
  | succ p ih =>
    let k := p+1
    have h₁ := hgt_cast (n:=n) (k:=k) (by omega : 1 ≤ p+1) (by omega : p+1 ≤ rowLen n+1)
    have h₂ := hgt_cast (n:=n) (k:=k+1) (by omega : 1 ≤ p+1+1) (by omega : p+1+1 ≤ rowLen n+1)
    have drop := heights_drop (n:=n) (k:=k) (by dsimp [k];omega) hp
    have top := height_nonincreasing (n:=n) (i:=1) (j:=k) (by decide) (by dsimp [k];omega)
    rw [first_height] at top
    have lo : hgt n (k+1) ≤ hgt n k := by omega
    have hi : hgt n k ≤ n := by omega
    have len : (A237591 n k:ℤ) = (hgt n k:ℤ) - (hgt n (k+1):ℤ) := by
      unfold A237591;omega
    rw [sum_Icc_succ_top (by omega : 1 ≤ p+1)]
    rw [← sum_Ico_consecutive _ lo hi,ih (by omega)]
    have same : ∑ t ∈ Ico (hgt n (k+1)) (hgt n k), ((right n t-right (n-1) t:ℕ):ℤ) =
        (A237591 n k:ℤ)*A249223 n k := by
      calc _ = ∑ _t ∈ Ico (hgt n (k+1)) (hgt n k), A249223 n k := by
                apply sum_congr rfl;intro t ht
                obtain ⟨hl,hh⟩ := mem_Ico.mp ht
                exact band_card hn (by dsimp [k];omega) hp hl hh
           _ = _ := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub lo,len]
    rw [same,add_comm]

theorem proper_area (a u v : ℕ) (hu : 0<u) (hv : 1<v) (ho : Odd (u*v))
    (hg : ∀ p, p.Prime → p ∣ v → 2*2^a*u<p) (hd : A362809Geometry.BlockDense (2*2^a) u) :
    2*(firstPart (2^a*(u*v))).ncard=(v+1)*sigma 1 (2^a*u) := by
  let n := 2^a*(u*v)
  let K := 2*2^a*u
  have hn : 0<n := by dsimp [n];positivity
  have hK : 2 ≤ K := by
    have hs : 1 ≤ 2^a := by
      have : 0<2^a := by positivity
      omega
    dsimp [K];nlinarith [Nat.mul_le_mul hs hu]
  obtain ⟨hr,hz,hpos⟩ := first_zero ho rfl hu hv hg hd
  have th := component_cut (n:=n) (K:=K) hn hK hr hz (fun k hk h => hpos k (mem_Icc.mpr ⟨hk,by change k ≤ K-1;omega⟩))
  have eqset : firstPart n = (upperCells n (hgt n K):Set (ℕ × ℕ)) := by
    ext ⟨i,j⟩; rw [th];exact upperCells_iff.symm
  have hs := upper_by_legs hn (K-1) (by change K ≤ rowLen n at hr;omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at hs
  have hi : Icc 1 (K-1)=Ico 1 K := by ext i;simp only [mem_Icc,mem_Ico];omega
  rw [hi] at hs
  have he := weighted_area a u v hu hv ho hg hd
  change 2*(firstPart n).ncard=_
  rw [eqset,Set.ncard_coe_finset]
  exact_mod_cast (show 2*((upperCells n (hgt n K)).card:ℤ)=((v:ℤ)+1)*(sigma 1 (2^a*u):ℤ) by rw [hs];exact he)

end A362809Area

namespace A362809Whole
open OMA.S_oeis_a362809 A362809Height A362809Path A362809Corners A362809Stripes
open A362809SliceWidth A362809Neighbors A362809Component A362809Area Finset

theorem srs_symmetric {n i j : ℕ} : (i,j) ∈ srs n ↔ (j,i) ∈ srs n := by
  change ((i,j) ∈ under n ∧ (i,j) ∉ under (n-1)) ↔ ((j,i) ∈ under n ∧ (j,i) ∉ under (n-1))
  exact and_congr under_symmetric (not_congr under_symmetric)

private def reflect (n : ℕ) : srs n → srs n :=
  fun v => ⟨v.val.swap,srs_symmetric.mp v.property⟩

theorem reflect_reach {n : ℕ} {a b : srs n} (h : (srsGraph n).Reachable a b) :
    (srsGraph n).Reachable (reflect n a) (reflect n b) := by
  let f : srsGraph n →g srsGraph n := ⟨reflect n,by
    intro x y e
    change grid.Adj x.val y.val at e
    change grid.Adj x.val.swap y.val.swap
    simp only [grid,SimpleGraph.fromRel_adj] at *
    refine ⟨fun eq => e.1 (Prod.swap_injective eq),?_⟩
    rcases e.2 with (h|h)|(h|h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  exact h.map f

theorem all_connected {n : ℕ} (hn : 0<n) (pos : ∀ t, t<n → right (n-1) t<right n t) :
    firstPart n=srs n := by
  have upper {i j : ℕ} (hij : i≤j) (h : (i,j) ∈ srs n) : (i,j) ∈ firstPart n := by
    have he : i+(j-i)=j := by omega
    rw [←he] at h ⊢
    exact connected_upper (cut:=0) hn (fun t _ => pos t) _ _ (Nat.zero_le _) h
  let b := right n 0
  have hb : (b,b) ∈ srs n := by simpa [b] using
    (srs_right (i:=b) (t:=0)).mpr ⟨pos 0 hn,le_rfl⟩
  obtain ⟨_,_,p⟩ := upper (le_refl b) hb
  ext ⟨i,j⟩
  constructor
  · exact fun h => h.choose
  · intro hc;by_cases h : i≤j
    · exact upper h hc
    · obtain ⟨_,_,q⟩ := upper (by omega : j ≤ i) (srs_symmetric.mp hc)
      have hqq := reflect_reach (p.symm.trans q)
      exact ⟨hc,origin hn,p.trans hqq⟩

private def allCells (n : ℕ) := upperCells n 0 ∪ (upperCells n 1).image Prod.swap

theorem coe_allCells (n : ℕ) : (allCells n : Set (ℕ × ℕ))=srs n := by
  ext ⟨i,j⟩
  change (i,j) ∈ allCells n ↔ _
  simp only [allCells,mem_union,upperCells_iff,Nat.add_zero,mem_image]
  constructor
  · rintro (h|⟨⟨a,b⟩,hh,he⟩)
    · exact h.1
    · have h := (upperCells_iff.mp hh).1
      change (b,a)=(i,j) at he
      simpa only [←he] using srs_symmetric.mp h
  · intro h
    by_cases le : i≤j
    · exact Or.inl ⟨h,le⟩
    · exact Or.inr ⟨(j,i),upperCells_iff.mpr ⟨srs_symmetric.mp h,by omega⟩,rfl⟩

theorem total_excess (n : ℕ) (hn : 0<n) :
    (srs n).ncard+(right n 0-right (n-1) 0)=2*(upperCells n 0).card := by
  have dis : Disjoint (upperCells n 0) ((upperCells n 1).image Prod.swap) := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ h hyp
    obtain ⟨⟨a,b⟩,hh,he⟩ := mem_image.mp hyp
    have hb := (upperCells_iff.mp h).2
    have hc := (upperCells_iff.mp hh).2
    change (b,a)=(i,j) at he
    simp only [Prod.mk.injEq] at he
    omega
  rw [←coe_allCells,Set.ncard_coe_finset,allCells,card_union_of_disjoint dis,
      card_image_of_injective _ Prod.swap_injective]
  simp only [upper_card]
  rw [sum_eq_sum_Ico_succ_bot hn]
  simp only [Nat.zero_add];omega
end A362809Whole

namespace A362809Total
open OMA.S_oeis_a362809 A362809Width A362809Height A362809Stripes A362809Corners A362809Neighbors
open A362809SliceWidth A362809Component A362809Area A362809Whole A362809Weighted
open Finset ArithmeticFunction

/-- Count both halves of a diagonal string, sharing its middle cell once. -/
private def twiceHeight (n j : ℕ) := max 0 (2*A235791 n j-1)

theorem cutoff {n j : ℕ} (h : rowLen n<j) : twiceHeight n j=0 := by
  have h' := height_nonincreasing (n:=n) (i:=rowLen n+1) (j:=j) (by omega) h
  rw [final_height] at h'
  unfold twiceHeight;omega

theorem weighted_total {n : ℕ} (hn : 0<n) :
    ((srs n).ncard:ℤ) = ∑ k ∈ Icc 1 (rowLen n), (twiceHeight n k-twiceHeight n (k+1))*A249223 n k := by
  let r := rowLen n
  have hr : 1 ≤ r := index_iff.mpr (by omega)
  have hmid := band_card (n:=n) (k:=r) (t:=0) hn hr le_rfl
      (show hgt n (r+1) ≤ 0 by dsimp [hgt,r];rw [final_height];rfl)
      (show 0<hgt n r by
        have hh := positive_band (n:=n) hr le_rfl
        have hc := hgt_cast (n:=n) (k:=r) hr (by dsimp [r];omega)
        omega)
  have hall := total_excess n hn
  have hall' := congrArg (fun x : ℕ => (x:ℤ)) hall
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hall'
  rw [hmid] at hall'
  have hup := upper_by_legs hn r le_rfl
  rw [show hgt n (r+1)=0 by simp [r,hgt,final_height]] at hup
  rw [hup,mul_sum] at hall'
  have eqw (k : ℕ) (hk : k ∈ Icc 1 r) :
      (twiceHeight n k-twiceHeight n (k+1))*A249223 n k =
      2*((A237591 n k:ℤ)*A249223 n k) - (if k=r then A249223 n r else 0) := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hk
    have hdrop := heights_drop ha hb
    have hpos := positive_band (n:=n) ha hb
    have hseg : (A237591 n k:ℤ)=A235791 n k-A235791 n (k+1) := by
      unfold A237591;omega
    rw [hseg];unfold twiceHeight
    rw [max_eq_right (by omega : 0 ≤ 2*A235791 n k-1)]
    by_cases hh : k=r
    · subst k;simp [r,final_height];ring
    · have hp := positive_band (n:=n) (k:=k+1) (by omega) (by change k+1 ≤ r;omega)
      rw [if_neg hh,max_eq_right (by omega : 0 ≤ 2*A235791 n (k+1)-1)]
      ring
  change _=∑ k ∈ Icc 1 r, _
  rw [sum_congr rfl eqw,sum_sub_distrib]
  simp only [sum_ite_eq',mem_Icc,hr,le_rfl,and_self,if_true]
  omega

theorem profile_sum (q R : ℕ) (hq : 0<q) (hR : 1 ≤ R) (f : ℕ → ℤ) :
    (∑ k ∈ Ico 1 (R*q), (f k-f (k+1))*
       ∑ d ∈ q.divisors, (if d≤k ∧ k<R*d then (1:ℤ) else 0)) =
    ∑ d ∈ q.divisors, (f d-f (R*d)) := by
  classical
  calc _ = ∑ k ∈ Ico 1 (R*q), ∑ d ∈ q.divisors,
      (if d≤k ∧ k<R*d then f k-f (k+1) else 0) := by
        apply sum_congr rfl;intro k _;rw [mul_sum];simp [mul_ite]
    _ = _ := by
      rw [sum_comm];apply sum_congr rfl;intro d hd;rw [←sum_filter]
      have hp := Nat.pos_of_mem_divisors hd
      have he := Nat.mul_le_mul_left R (Nat.le_of_dvd hq (Nat.mem_divisors.mp hd).1)
      have sub : (Ico 1 (R*q)).filter (fun k => d≤k ∧ k<R*d)=Ico d (R*d) := by
        ext k;simp only [mem_filter,mem_Ico];omega
      rw [sub];apply telescoping
      simpa using Nat.mul_le_mul_right d hR

theorem total_by_divisors (a q : ℕ) (ho : Odd q) :
    let n := 2^a*q
    ((srs n).ncard:ℤ) = ∑ d ∈ q.divisors, (twiceHeight n d - twiceHeight n (2*2^a*d)) := by
  let n := 2^a*q
  let R := 2*2^a
  let r := rowLen n
  have hq : 0<q := by obtain ⟨y,h⟩ := ho;omega
  have hn : 0<n := by dsimp [n];positivity
  have hR : 1 ≤ R := by
    dsimp [R];have : 0<2^a := by positivity
    omega
  have hr : r<R*q := by
    change rowLen n<2*2^a*q
    have h := index_iff.mp (le_refl (rowLen n))
    have g := Nat.mul_le_mul_left (rowLen n) (show 1 ≤ rowLen n+1 by omega)
    dsimp [n] at *;simp only [mul_one] at g
    by_cases z : rowLen (2^a*q)=0
    · rw [z];positivity
    · have g' := Nat.mul_le_mul_left (rowLen (2^a*q)) (show 2 ≤ rowLen (2^a*q)+1 by omega)
      rw [Nat.mul_assoc 2];nlinarith
  let F := fun k => (twiceHeight n k-twiceHeight n (k+1))*
       ∑ d ∈ q.divisors, (if d≤k ∧ k<R*d then (1:ℤ) else 0)
  have he : Icc 1 r ⊆ Ico 1 (R*q) := by intro k hk;have hh := mem_Icc.mp hk;exact mem_Ico.mpr ⟨hh.1,hh.2.trans_lt hr⟩
  change ((srs n).ncard:ℤ)=∑ d ∈ q.divisors, (twiceHeight n d-twiceHeight n (R*d))
  rw [weighted_total hn]
  calc _ = ∑ k ∈ Icc 1 r, F k := by
            apply sum_congr rfl;intro k hk
            have hh := (mem_Icc.mp hk).2
            unfold F
            rw [width_interval_count ho hh,←sum_filter]
            simp [R]
       _ = ∑ k ∈ Ico 1 (R*q), F k := by
            apply sum_subset he
            intro k hk hk'
            have hbr : r<k := by simp only [mem_Icc,not_and] at hk';exact Nat.lt_of_not_ge (hk' (mem_Ico.mp hk).1)
            simp [F,cutoff (n:=n) hbr,cutoff (n:=n) (j:=k+1) (by change r<k+1;omega)]
       _ = _ := profile_sum q R hq hR _
end A362809Total

namespace A362809Geometry
open OMA.S_oeis_a362809 A362809Width A362809Height A362809Block A362809Cut A362809Weighted
open A362809Stripes A362809SliceWidth A362809Neighbors A362809Component A362809Whole A362809Area
open A362809Total Finset ArithmeticFunction

/-- The diagram between the two registered paths has exactly sigma(n) cells.
Clipping at the center is removed by pairing the odd divisors d and q/d. -/
theorem total_area (a q : ℕ) (ho : Odd q) : (srs (2^a*q)).ncard=sigma 1 (2^a*q) := by
  let s := 2^a
  let n := s*q
  have hq : 0<q := by obtain ⟨y,h⟩ := ho;omega
  have hs : 0<s := by dsimp [s];positivity
  let z := fun d : ℕ => 2*(s:ℤ)*((q/d:ℕ):ℤ)-d
  have terms (d : ℕ) (hd : d ∈ q.divisors) :
      twiceHeight n d=max 0 (z d) ∧ twiceHeight n (2*s*d)=max 0 (-z (q/d)) := by
    have h := (Nat.mem_divisors.mp hd).1
    have hp := Nat.pos_of_mem_divisors hd
    have hpq := Nat.le_of_dvd hq h
    have prod := Nat.mul_div_cancel' h
    have he := ho.of_dvd_nat (prod ▸ dvd_mul_left (q/d) d)
    have ⟨lo,hi⟩ := endpoint_heights hs (ho.of_dvd_nat h) he
    rw [prod] at lo hi
    have inv : q/(q/d)=d := Nat.div_eq_of_eq_mul_left (Nat.div_pos hpq hp) prod.symm
    dsimp only [n,twiceHeight,z]
    rw [lo,hi,inv];constructor
    · rfl
    · congr 1;ring
  have hneg : (∑ d ∈ q.divisors, max 0 (-z (q/d)))=∑ d ∈ q.divisors, max 0 (-z d) :=
    Nat.sum_div_divisors q (fun i => max 0 (-z i))
  have hsum : (∑ d ∈ q.divisors, (twiceHeight n d-twiceHeight n (2*s*d))) =
      ∑ d ∈ q.divisors, z d := by
    calc _ = ∑ d ∈ q.divisors, (max 0 (z d)-max 0 (-z (q/d))) := by
             apply sum_congr rfl;intro d hd;rw [(terms d hd).1,(terms d hd).2]
         _ = _ := by
             rw [sum_sub_distrib,hneg,←sum_sub_distrib]
             apply sum_congr rfl;intro d _;omega
  have ha := total_by_divisors a q ho
  change ((srs n).ncard:ℤ)=_ at ha
  rw [hsum] at ha
  apply Int.ofNat_inj.mp
  rw [isMultiplicative_sigma.map_mul_of_coprime (ho.coprime_two_left.pow_left a),Nat.cast_mul,
      sigma_two_power,sigma_one_apply,Nat.cast_sum]
  change ((srs n).ncard:ℤ)=(2*(s:ℤ)-1)*_
  rw [ha]
  unfold z
  rw [sum_sub_distrib,←mul_sum,Nat.sum_div_divisors q (fun i => (i:ℤ))]
  ring

theorem unbroken (a q : ℕ) (ho : Odd q) (dense : A362809Geometry.BlockDense (2*2^a) q) :
    firstPart (2^a*q)=srs (2^a*q) := by
  let n := 2^a*q
  have hq : 0<q := by obtain ⟨y,h⟩ := ho;omega
  have hn : 0<n := by dsimp [n];positivity
  apply all_connected hn
  intro t ht
  obtain ⟨k,hk,hr,hl,hh⟩ := exists_band n t ht
  have h₁ := strip_as_width hn hk hr hl hh
  have h₂ := unbroken_if_single_block ho dense (j:=k) (mem_Icc.mpr ⟨hk,hr⟩)
  have h₃ := right_cast n t
  have h₄ := right_cast (n-1) t
  change 0<A249223 n k at h₂
  omega

theorem component_area : OMA.R_oeis_a362809_R1.H1 := by
  intro a u v hu hv ho dense gap
  by_cases unit : v=1
  · subst v
    simp only [mul_one] at ho ⊢
    rw [unbroken a u ho dense,total_area a u ho]
  · exact proper_area a u v hu (by omega) ho gap dense

theorem arithmetic_equivalence :
    (type_of% @OMA.S_oeis_a362809.main) ↔ OMA.R_oeis_a362809_R1.H2 :=
  OMA.R_oeis_a362809_R1.exact_obstruction component_area

end A362809Geometry

namespace A362809Bound
open OMA.S_oeis_a362809 A362809Width A362809Block A362809Geometry Finset ArithmeticFunction

private def primes11 : Finset ℕ := {13,17,19,23,29,31,37,41,43,47,53}

/-- Rank-ordering the possible primes gives an explicit lower bound on the
integer obstruction without evaluating a single large divisor diagram. -/
theorem obstruction_minimum (v : ℕ) (hv : 0<v) (hc : v.Coprime 2310)
    (eqn : 2*sigma 1 v=3*(v+1)) : 14107860812636383 ≤ v := by
  classical
  let s := v.primeFactors
  have hs : 11 ≤ s.card := A362809Obstruction.large_support v hv hc eqn
  have hc11 : primes11.card=11 := by decide +kernel
  have hp11 : ∏ p ∈ primes11,p = 14107860812636383 := by decide +kernel
  have localSmall (p : ℕ) (hp : p ∈ primes11) : p ≤ 53 := by
    simp only [primes11,mem_insert,mem_singleton] at hp
    omega
  have localLarge (p : ℕ) (hp : p ∈ s \ primes11) : 53 ≤ p := by
    obtain ⟨hf,hm⟩ := mem_sdiff.mp hp
    by_contra! h
    have check : ∀ i : Fin 53, i.val.Prime → i.val.Coprime 2310 → i.val ∈ primes11 := by decide +kernel
    exact hm (check ⟨p,h⟩ (Nat.prime_of_mem_primeFactors hf) (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hf)))
  have c : (primes11 \ s).card ≤ (s \ primes11).card := by
    have e := card_sdiff_add_card_inter primes11 s
    have e' := card_sdiff_add_card_inter s primes11
    rw [inter_comm] at e';omega
  have bound : (∏ p ∈ primes11 \ s,p) ≤ ∏ p ∈ s \ primes11,p := by
    calc _ ≤ ∏ _p ∈ primes11 \ s,53 := by
              apply Finset.prod_le_prod' ; intro p hp;exact localSmall p (mem_sdiff.mp hp).1
         _ = 53^(primes11 \ s).card := prod_const _
         _ ≤ 53^(s \ primes11).card := Nat.pow_le_pow_right (by decide) c
         _ = ∏ _p ∈ s \ primes11,53 := (prod_const _).symm
         _ ≤ _ := by apply Finset.prod_le_prod';exact localLarge
  have total : (∏ p ∈ primes11,p) ≤ ∏ p ∈ s,p := by
    rw [←prod_inter_mul_prod_sdiff primes11 s (fun k : ℕ => k),←prod_inter_mul_prod_sdiff s primes11 (fun k : ℕ => k),inter_comm]
    exact Nat.mul_le_mul_left _ bound
  rw [hp11] at total
  exact total.trans (Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v))

theorem bounded_conjecture (n : ℕ) (hn : 1 ≤ n) (hlim : n < 84647164875818298)
    (harea : 3*(firstPart n).ncard=sigma 1 n) :
    ∀ k ∈ Icc 1 (rowLen n), (∀ j ∈ Icc 1 k, A249223 n j ≠ 0) → A249223 n k ≤ 1 := by
  obtain ⟨a,q,hq,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n≠0)
  have hqpos : 0 < q := by obtain ⟨l,hl⟩ := hq; omega
  obtain ⟨u,v,huv,hu,hv,hd,hg⟩ := initial_block (2*2^a) q hqpos
  apply (width_iff a q hq).mpr
  intro p hp hpq
  by_contra! hsmall
  have hlu : p ∣ u := by
    rw [← huv] at hpq
    rcases hp.dvd_mul.mp hpq with h|h
    · exact h
    · have hg' := hg p hp h
      have h := Nat.mul_le_mul_left (2*2^a) hu
      simp only [Nat.mul_one] at h
      omega
  have hodd := Nat.odd_iff.mp (hq.of_dvd_nat hpq)
  have hleast := hp.two_le
  have hp3 : 3 ≤ p := by omega
  have hRp : p < 2*2^a := by omega
  have pu : p ≤ u := Nat.le_of_dvd hu hlu
  have hsu : 6 ≤ 2^a*u := Nat.mul_le_mul (by omega : 2 ≤ 2^a) (hp3.trans pu)
  have hRu : 11 ≤ 2*2^a*u := by rw [mul_assoc];omega
  have hc := coprime_2310_of_gap hRu hg
  have H := component_area a u v hu hv (huv ▸ hq) hd hg
  rw [← huv] at harea hlim
  rw [OMA.R_oeis_a362809_R1.sigma_gap hu (huv ▸ hq) hg] at harea
  have hσ := sigma_pos 1 (2^a*u) (by positivity)
  have eqn : 2*sigma 1 v=3*(v+1) := by
    apply Nat.eq_of_mul_eq_mul_left hσ
    nlinarith [H,harea]
  have lower := obstruction_minimum v hv hc eqn
  have Hmin := Nat.mul_le_mul hsu lower
  rw [←mul_assoc] at hlim
  omega

end A362809Bound

theorem OMA.solution : OMA.R_oeis_a362809_R1.H1 := A362809Geometry.component_area
