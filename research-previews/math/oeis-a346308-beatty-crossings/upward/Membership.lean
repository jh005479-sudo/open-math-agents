import BeattyUpCore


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

namespace BeattySharpUpward
open BeattyWindow

theorem hit_iff_beatty_term (p v : ℕ) (hp : 0<p) (hv : 0<v)
    (irr : Irrational (Real.sqrt (p:ℝ))) :
    hit p v = true ↔ ∃ k : ℕ, 0<k ∧ v=⌊(k:ℝ)*Real.sqrt (p:ℝ)⌋₊ := by
  have sr : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have ne := quotient_noninteger (Real.sqrt (p:ℝ)) irr sr.ne'
  have edge := membership_floor (Real.sqrt (p:ℝ)) v sr (ne v hv)
    (fun z => by simpa only [Nat.cast_add_one] using ne (v+1) (by omega) z)
  have a := positive_floor p v hp
  have b := positive_floor p (v+1) hp
  push_cast at b
  rw [a,b] at edge
  have hn : Nat.sqrt (v^2/p)≤Nat.sqrt ((v+1)^2/p) := by
    apply Nat.sqrt_le_sqrt
    apply Nat.div_le_div_right
    nlinarith
  rw [edge]
  simp only [hit,singles,bne_iff_ne]
  omega

theorem intersection_word (v : ℕ) (hv : 0<v) :
    commonHit v=true ↔
      (∃ k : ℕ, 0<k ∧ v=⌊(k:ℝ)*Real.sqrt 2⌋₊) ∧
      (∃ k : ℕ, 0<k ∧ v=⌊(k:ℝ)*Real.sqrt 3⌋₊) := by
  have irr (d : ℕ) (h : ¬IsSquare d) : Irrational (Real.sqrt (d:ℝ)) := irrational_sqrt_natCast_iff.mpr h
  simp only [commonHit,Bool.and_eq_true_iff]
  exact and_congr (hit_iff_beatty_term 2 v (by decide) hv (irr 2 (by decide +kernel)))
    (hit_iff_beatty_term 3 v (by decide) hv (irr 3 (by decide +kernel)))
end BeattySharpUpward
#print axioms BeattySharpUpward.hit_iff_beatty_term
#print axioms BeattySharpUpward.intersection_word
