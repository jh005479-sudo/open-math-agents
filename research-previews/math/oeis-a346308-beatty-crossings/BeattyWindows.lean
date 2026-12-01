import Mathlib

namespace BeattyWindow

/-- On a unit phase interval, the real floor has exactly one possible cut. -/
theorem floor_cut (x a : ℝ) (lo : 0 ≤ x) (hi : x < 1) :
    ⌊x+a⌋ = (if x < Int.fract (-a) then -1 else 0) - ⌊-a⌋ := by
  have h0 := Int.fract_nonneg (-a)
  have h1 := Int.fract_lt_one (-a)
  have identity : x+a=(x-Int.fract (-a))-(⌊-a⌋:ℝ) := by unfold Int.fract; ring
  rw [identity,Int.floor_sub_intCast]
  congr 1
  split_ifs with h
  · exact Int.floor_eq_iff.mpr (by constructor <;> push_cast <;> linarith)
  · exact Int.floor_eq_iff.mpr (by constructor <;> push_cast <;> linarith)

/-- Every finite family of mechanical-word samples at arbitrary phase agrees
with the samples at one of the left endpoints, including boundary phases. -/
theorem phase_representative (I : Finset ℤ) (zero : 0∈I) (u x : ℝ) (lo : 0 ≤ x) (hi : x < 1) :
    ∃ e∈I, ∀ j∈I, ⌊x+j*u⌋ = ⌊Int.fract (-(e:ℝ)*u)+j*u⌋ := by
  classical
  let c (i : ℤ) := Int.fract (-(i:ℝ)*u)
  let S := I.filter (fun i => c i ≤ x)
  have nonempty : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨zero,by simpa [c] using lo⟩⟩
  obtain ⟨e,he,maximal⟩ := Finset.exists_max_image S c nonempty
  obtain ⟨ei,ex⟩ := Finset.mem_filter.mp he
  refine ⟨e,ei,?_⟩
  intro j hj
  change ⌊x+(j:ℝ)*u⌋ = ⌊c e+(j:ℝ)*u⌋
  rw [floor_cut x _ lo hi,floor_cut (c e) _ (Int.fract_nonneg _) (Int.fract_lt_one _)]
  have same : x < c j ↔ c e < c j := by
    constructor
    · exact fun h => ex.trans_lt h
    · intro h
      by_contra! small
      exact (not_le_of_gt h) (maximal j (Finset.mem_filter.mpr ⟨hj,small⟩))
  simpa only [c,neg_mul] using congrArg (fun z : ℤ => z-⌊-((j:ℝ)*u)⌋)
    (if_congr same rfl rfl : (if x<c j then (-1:ℤ) else 0)=(if c e<c j then -1 else 0))

/-- Replaying an endpoint phase needs only floors of integer multiples. -/
theorem endpoint_floor (u : ℝ) (j e : ℤ) :
    ⌊Int.fract (-(e:ℝ)*u)+(j:ℝ)*u⌋ =
      ⌊((j-e:ℤ):ℝ)*u⌋ - ⌊-(e:ℝ)*u⌋ := by
  unfold Int.fract
  rw [←Int.floor_sub_intCast]
  congr 1
  push_cast
  ring

end BeattyWindow

namespace BeattyWindow

theorem root_div_bracket (d n : ℕ) (pos : 0 < d) :
    let q := Nat.sqrt (n^2/d)
    (q:ℝ) ≤ (n:ℝ) / Real.sqrt d ∧ (n:ℝ) / Real.sqrt d < q+1 := by
  let q := Nat.sqrt (n^2/d)
  change (q:ℝ) ≤ _ ∧ _ < (q:ℝ)+1
  have bot : q^2*d ≤ n^2 := (Nat.le_div_iff_mul_le pos).mp (Nat.sqrt_le' _)
  have top : n^2 < (q+1)^2*d := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_sqrt' _)
  have bot' : (q:ℝ)^2*d ≤ (n:ℝ)^2 := by exact_mod_cast bot
  have top' : (n:ℝ)^2 < ((q:ℝ)+1)^2*d := by exact_mod_cast top
  have dr : 0<(d:ℝ) := by exact_mod_cast pos
  have sd := Real.sqrt_pos.mpr dr
  have z := Real.sq_sqrt dr.le
  constructor
  · apply (le_div_iff₀ sd).mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,z]
    exact bot'
  · apply (div_lt_iff₀ sd).mpr
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,z]
    exact top'

theorem positive_floor (d n : ℕ) (pos : 0 < d) :
    ⌊(n:ℝ)/Real.sqrt d⌋ = (Nat.sqrt (n^2/d):ℤ) := by
  simpa only [Int.floor_eq_iff,Int.cast_natCast] using root_div_bracket d n pos

/-- The strict lower bracket holds if the denominator's irrationality
prevents a positive multiple from landing on an integer. -/
theorem negative_floor (d n : ℕ) (pos : 0<d) (hn : 0<n)
    (irr : Irrational (Real.sqrt d)) :
    ⌊-(n:ℝ)/Real.sqrt d⌋ = -(Nat.sqrt (n^2/d):ℤ)-1 := by
  let q := Nat.sqrt (n^2/d)
  have b := root_div_bracket d n pos
  change (q:ℝ) ≤ (n:ℝ)/Real.sqrt d ∧ (n:ℝ)/Real.sqrt d < q+1 at b
  have dr : 0<(d:ℝ) := by exact_mod_cast pos
  have nonzero := (Real.sqrt_pos.mpr dr).ne'
  have lt : (q:ℝ) < (n:ℝ)/Real.sqrt d := by
    apply lt_of_le_of_ne b.1
    intro eq
    have h := (eq_div_iff nonzero).mp eq
    have qpos : (q:ℝ)≠0 := by intro z; rw [z,zero_mul] at h; exact (by exact_mod_cast hn.ne' : (n:ℝ)≠0) h.symm
    have val : Real.sqrt d=(n:ℝ)/q := (eq_div_iff qpos).mpr (by simpa [mul_comm] using h)
    exact irr ⟨(n:ℚ)/q,by push_cast; exact val.symm⟩
  apply Int.floor_eq_iff.mpr
  change ((-(q:ℤ)-1:ℤ):ℝ) ≤ _ ∧ _ < ((-(q:ℤ)-1:ℤ):ℝ)+1
  push_cast
  rw [neg_div]
  constructor <;> linarith [b.2]

end BeattyWindow

namespace BeattyWindow

/-- Exact membership test for the registered positive-index Beatty sequence.
The right endpoint needs to avoid integers; strictness at the left endpoint
uses its own nonintegrality. -/
theorem membership_floor (r : ℝ) (m : ℕ) (rp : 0<r)
    (left : ∀ a : ℤ, (m:ℝ)/r ≠ (a:ℝ)) (right : ∀ a : ℤ, ((m:ℝ)+1)/r ≠ (a:ℝ)) :
    (∃ k : ℕ, 0<k ∧ m=⌊(k:ℝ)*r⌋₊) ↔ ⌊(m:ℝ)/r⌋ < ⌊((m:ℝ)+1)/r⌋ := by
  constructor
  · rintro ⟨k,hk,eq⟩
    have pair := (Nat.floor_eq_iff (show 0 ≤ (k:ℝ)*r by positivity)).mp eq.symm
    have a : (m:ℝ)/r < k :=
      lt_of_le_of_ne ((div_le_iff₀ rp).mpr pair.1) (by simpa using left (k:ℤ))
    have b : (k:ℝ) ≤ ((m:ℝ)+1)/r := ((lt_div_iff₀ rp).mpr pair.2).le
    have lower : ⌊(m:ℝ)/r⌋ < (k:ℤ) := Int.floor_lt.mpr (by exact_mod_cast a)
    exact lower.trans_le (Int.le_floor.mpr (by exact_mod_cast b))
  · intro h
    let z := ⌊((m:ℝ)+1)/r⌋
    have lo : (m:ℝ)/r < z := Int.floor_lt.mp h
    have hi : (z:ℝ) < ((m:ℝ)+1)/r :=
      lt_of_le_of_ne (Int.floor_le _) (Ne.symm (right z))
    have zp : 0 < z := by exact_mod_cast (lt_of_le_of_lt (show 0 ≤ (m:ℝ)/r by positivity) lo)
    let k := z.toNat
    have ze : (k:ℝ)=(z:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg zp.le : (z.toNat:ℤ)=z)
    refine ⟨k,by change 0<z.toNat; omega,?_⟩
    apply Eq.symm
    apply (Nat.floor_eq_iff (by positivity)).mpr
    rw [ze]
    exact ⟨((div_lt_iff₀ rp).mp lo).le,(lt_div_iff₀ rp).mp hi⟩

theorem quotient_noninteger (r : ℝ) (irr : Irrational r) (hr : r≠0) (m : ℕ) (hm : 0 < m) (z : ℤ) :
    (m:ℝ)/r ≠ (z:ℝ) := by
  intro eq
  have cross := (div_eq_iff hr).mp eq
  have nz : (z:ℝ)≠0 := by
    intro h
    rw [h,zero_mul] at cross
    exact (by exact_mod_cast hm.ne' : (m:ℝ)≠0) cross
  have val : r = (m:ℝ)/z := (eq_div_iff nz).mpr (by simpa [mul_comm] using cross.symm)
  exact irr ⟨(m:ℚ)/z,by push_cast; exact val.symm⟩

end BeattyWindow

namespace BeattyWindow

/-- A transition from above a level to below can be located arbitrarily late. -/
theorem descent_late (d : ℕ → ℤ) (k : ℤ)
    (above : ∀ M, ∃ n ≥ M, k < d n) (below : ∀ M, ∃ n ≥ M, d n < k)
    (M : ℕ) : ∃ n ≥ M, k ≤ d n ∧ d (n+1) < k := by
  obtain ⟨a,ma,ka⟩ := above M
  obtain ⟨b,ab,lb⟩ := below a
  have ex : ∃ t, d (a+t) < k := ⟨b-a,by simpa [Nat.add_sub_of_le ab] using lb⟩
  let j := Nat.find ex
  have low : d (a+j)<k := Nat.find_spec ex
  have pos : 0 < j := by
    by_contra! h
    have z : j=0 := by omega
    rw [z,Nat.add_zero] at low
    exact (lt_asymm ka low)
  refine ⟨a+(j-1),by omega,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min ex (show j-1<j by omega))
  · simpa [show a+(j-1)+1=a+j by omega] using low

/-- The local crossing certificate turns two-sided oscillation around any
level into infinitely many visits to that exact level. -/
theorem recurrent_level (d : ℕ → ℤ) (k : ℤ) (R N₀ : ℕ)
    (step : ∀ n ≥ N₀, d n-2 ≤ d (n+1))
    (skip : ∀ n ≥ N₀, d n=k+1 → d (n+1)=k-1 → ∃ j, n ≤ j+R ∧ d j=k)
    (above : ∀ M, ∃ n ≥ M, k < d n) (below : ∀ M, ∃ n ≥ M, d n < k) :
    {n : ℕ | 0<n ∧ d n=k}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨n,lb,hi,lo⟩ := descent_late d k above below (M+R+N₀+1)
  by_cases eq : d n=k
  · exact ⟨n,⟨by omega,eq⟩,by omega⟩
  · have gap := step n (by omega)
    obtain ⟨j,near,lev⟩ := skip n (by omega) (by omega) (by omega)
    exact ⟨j,⟨by omega,lev⟩,by omega⟩

end BeattyWindow

namespace BeattyWindow

theorem arbitrarily_late_above (d : ℕ → ℤ)
    (large : ∀ B : ℤ, ∃ n : ℕ, 0<n ∧ B < d n) (k : ℤ) (M : ℕ) :
    ∃ n ≥ M, k < d n := by
  obtain ⟨t,_,big⟩ := Finset.exists_max_image (Finset.range (M+1)) d
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨n,_,above⟩ := large (max k (d t))
  have kn := (le_max_left k (d t)).trans_lt above
  refine ⟨n,?_,kn⟩
  by_contra! early
  have bad := big n (Finset.mem_range.mpr (by omega))
  exact (not_lt_of_ge bad) ((le_max_right k (d t)).trans_lt above)

theorem arbitrarily_late_below (d : ℕ → ℤ)
    (small : ∀ B : ℤ, ∃ n : ℕ, 0<n ∧ d n < B) (k : ℤ) (M : ℕ) :
    ∃ n ≥ M, d n < k := by
  obtain ⟨n,hn,lt⟩ := arbitrarily_late_above (fun n => -d n) (fun b => by
    obtain ⟨i,hi,h⟩ := small (-b)
    exact ⟨i,hi,by omega⟩) (-k) M
  exact ⟨n,hn,by omega⟩

theorem comparison_step (n : ℕ) :
    ⌊((n+1:ℕ):ℝ)*Real.sqrt 6⌋ ≤ ⌊(n:ℝ)*Real.sqrt 6⌋+3 := by
  have small : Real.sqrt 6 < 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  calc
    _ ≤ ⌊(n:ℝ)*Real.sqrt 6+(3:ℤ)⌋ := Int.floor_le_floor (by push_cast; linarith)
    _ = _ := Int.floor_add_intCast _ _

theorem intersection_infinite_if_unbounded (P : ℕ → Prop)
    (large : ∀ M, ∃ n ≥ M, (0:ℤ) < (Nat.nth P (n-1):ℤ)-⌊(n:ℝ)*Real.sqrt 6⌋) :
    (Set.ofPred P).Infinite := by
  intro fin
  obtain ⟨n,late,pos⟩ := large (fin.toFinset.card+1)
  have absent := Nat.nth_of_card_le fin (show fin.toFinset.card ≤ n-1 by omega)
  rw [absent,Nat.cast_zero,zero_sub] at pos
  have base := Int.floor_nonneg.mpr (show (0:ℝ) ≤ n*Real.sqrt 6 by positivity)
  omega

theorem gap_bound {P : ℕ → Prop} (inf : (Set.ofPred P).Infinite) {n : ℕ} (hn : 0<n) :
    ((Nat.nth P (n-1):ℤ)-⌊(n:ℝ)*Real.sqrt 6⌋)-2 ≤
      (Nat.nth P ((n+1)-1):ℤ)-⌊((n+1:ℕ):ℝ)*Real.sqrt 6⌋ := by
  have rise := Nat.nth_strictMono inf (show n-1 < (n+1)-1 by omega)
  have fall := comparison_step n
  omega

end BeattyWindow

namespace BeattyWindow

/-- Aligned cumulative ranks turn a local joint hit into an exact equality
of entries of the two increasing enumerations. -/
theorem equal_rank_hit (A C : ℕ → Prop) [DecidablePred A] [DecidablePred C]
    (m t : ℕ) (aligned : Nat.count A (m+1)=Nat.count C (m+1))
    (hitA : A t) (hitC : C t)
    (rank : (Nat.count A (t+1):ℤ)-Nat.count A (m+1)=
            (Nat.count C (t+1):ℤ)-Nat.count C (m+1)) :
    ∃ j, Nat.nth A j=t ∧ Nat.nth C j=t := by
  rw [aligned] at rank
  have after : Nat.count A (t+1) = Nat.count C (t+1) := by omega
  rw [Nat.count_succ,Nat.count_succ,if_pos hitA,if_pos hitC] at after
  have before : Nat.count A t=Nat.count C t := by omega
  exact ⟨Nat.count A t,Nat.nth_count hitA,before ▸ Nat.nth_count hitC⟩

end BeattyWindow
