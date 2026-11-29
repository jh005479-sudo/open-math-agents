import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card
import research.A113917Growth
import research.A113918Catalog

/-! For radix 2^e, write e = 2^u v with v odd. The exponent orbit has
u nonperiodic states followed by a cycle of length the order of 2 modulo v. -/
namespace ZeroSplit.PowerCounts

noncomputable def period {v : Nat} (hv : Odd v) : Nat := orderOf (ZMod.unitOfCoprime 2 hv.coprime_two_left)

private theorem period_pos {v : Nat} (hv : Odd v) : 0 < period hv := by
  have : NeZero v := ⟨by obtain ⟨w,h⟩ := hv; omega⟩
  exact orderOf_pos _

private theorem odd_part {v i j : Nat} (hv : Odd v) :
    2^i ≡ 2^j [MOD v] ↔ i ≡ j [MOD period hv] := by
  let a := ZMod.unitOfCoprime 2 hv.coprime_two_left
  have eq (k : Nat) : ((a^k : (ZMod v)ˣ) : ZMod v) = ((2^k : Nat) : ZMod v) := by
    simp [a,ZMod.coe_unitOfCoprime]
  rw [← ZMod.natCast_eq_natCast_iff,← eq,← eq]
  change ((a^i : (ZMod v)ˣ) : ZMod v) = (a^j : (ZMod v)ˣ) ↔ i ≡ j [MOD orderOf a]
  exact (show ((a^i : (ZMod v)ˣ) : ZMod v) = (a^j : (ZMod v)ˣ) ↔ a^i = a^j from
    ⟨Units.ext,fun h => congrArg Units.val h⟩).trans pow_eq_pow_iff_modEq

private theorem two_part {u i j : Nat} (ij : i < j) :
    2^i ≡ 2^j [MOD 2^u] ↔ u ≤ i := by
  constructor
  · intro h
    by_contra hi
    have iu : i < u := by omega
    change 2^i % 2^u = 2^j % 2^u at h
    rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) iu)] at h
    by_cases ju : j < u
    · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt (by decide) ju)] at h
      exact (Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide) ij)) h
    · rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))] at h
      exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))) h
  · intro ui
    change 2^i % 2^u = 2^j % 2^u
    rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 ui),
        Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))]

def term (e k : Nat) : Nat := 2^((2^k)%e)

theorem collision {u v i j : Nat} (hv : Odd v) (ij : i < j) :
    term (2^u*v) i = term (2^u*v) j ↔ u ≤ i ∧ i ≡ j [MOD period hv] := by
  have cp : (2^u).Coprime v := hv.coprime_two_left.pow_left u
  unfold term
  rw [Nat.pow_right_inj (by decide : 1 < 2)]
  change 2^i ≡ 2^j [MOD 2^u*v] ↔ _
  rw [← Nat.modEq_and_modEq_iff_modEq_mul cp,two_part ij,odd_part hv]

private theorem no_repeat {u v : Nat} (hv : Odd v) {i j : Nat}
    (ij : i < j) (short : j < u + period hv) :
    term (2^u*v) i ≠ term (2^u*v) j := by
  intro equal
  obtain ⟨start,cong⟩ := (collision hv ij).mp equal
  have divisor := cong.dvd'
  have le := Nat.le_of_dvd (show 0 < j-i by omega) divisor
  omega

/-- Normalize an exponent into the first u+period positions. -/
private theorem representative {u v : Nat} (hv : Odd v) (k : Nat) :
    ∃ j, j < u + period hv ∧ term (2^u*v) k = term (2^u*v) j := by
  let d := period hv
  have hd : 0 < d := period_pos hv
  by_cases small : k < u + d
  · exact ⟨k,small,rfl⟩
  · let j := u + (k-u)%d
    have rem := Nat.mod_lt (k-u) hd
    have bound : j < u+d := by dsimp [j]; omega
    have earlier : j < k := by omega
    refine ⟨j,bound,((collision hv earlier).mpr ⟨by dsimp [j]; omega,?_⟩).symm⟩
    change (u + (k-u)%d)%d = k%d
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    omega

/-- The actual set in A113918 is finite and its cardinality is exactly the
preperiod plus the multiplicative order of two modulo the odd part of e. -/
theorem cardinality {u v : Nat} (hv : Odd v) (he : 2 ≤ 2^u*v) :
    (OMA.S_oeis_a113918.Reach (2^(2^u*v))).Finite ∧
      (OMA.S_oeis_a113918.Reach (2^(2^u*v))).ncard = u + period hv := by
  let e := 2^u*v
  let d := period hv
  let rs := Finset.range (u+d)
  have base : 2 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ e by omega)
  have eq : OMA.S_oeis_a113918.Reach (2^e) = ((rs.image (term e) : Finset Nat) : Set Nat) := by
    ext x
    change OMA.S_oeis_a113918.Reach (2^e) x ↔ x ∈ rs.image (term e)
    rw [catalog_reach base, Growth.exact_power_orbit he]
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨j,bound,equal⟩ := representative (u := u) hv k
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr bound,equal.symm⟩
    · intro m
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
      exact ⟨j,rfl⟩
  have inj : Set.InjOn (term e) (rs : Set Nat) := by
    intro i hi j hj same
    have ib : i < u+d := Finset.mem_range.mp hi
    have jb : j < u+d := Finset.mem_range.mp hj
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · exact False.elim (no_repeat hv lt jb same)
    · exact eq
    · exact False.elim (no_repeat hv gt ib same.symm)
  rw [eq,Set.ncard_coe_finset,Finset.card_image_of_injOn inj,Finset.card_range]
  exact ⟨Finset.finite_toSet _,rfl⟩

/-- Every positive exponent admits the factorization used in the formula. -/
theorem factor_exponent (e : Nat) (pos : 0 < e) : ∃ u v : Nat, Odd v ∧ e = 2^u*v := by
  by_cases even : e % 2 = 0
  · obtain ⟨u,v,hv,eq⟩ := factor_exponent (e/2) (by omega)
    refine ⟨u+1,v,hv,?_⟩
    calc
      e = (e/2)*2 := by omega
      _ = (2^u*v)*2 := by rw [eq]
      _ = 2^(u+1)*v := by rw [Nat.pow_succ]; ac_rfl
  · exact ⟨0,e,⟨e/2,by omega⟩,by simp⟩
termination_by e
decreasing_by omega

/-- Radix two is exceptional because the initial value is the radix itself.
Its only reachable values are the initial 2 and the subsequent fixed point 1. -/
theorem binary_count : (OMA.S_oeis_a113918.Reach 2).Finite ∧
    (OMA.S_oeis_a113918.Reach 2).ncard = 2 := by
  have a : next 2 2 = [1] := Growth.next_in_power_base (e := 1) (by decide) 1
  have b : next 2 1 = [1] := Growth.next_in_power_base (e := 1) (by decide) 0
  have eq : OMA.S_oeis_a113918.Reach 2 = (({1,2} : Finset Nat) : Set Nat) := by
    ext x
    change OMA.S_oeis_a113918.Reach 2 x ↔ x ∈ ({1,2} : Finset Nat)
    rw [catalog_reach (by decide : 2 ≤ 2)]
    constructor
    · intro h
      induction h with
      | start => decide
      | @step u v _ edge ih =>
        have cases : u = 1 ∨ u = 2 := by simpa using ih
        rcases cases with rfl|rfl
        · rw [b] at edge; have : v = 1 := by simpa using edge
          subst v; decide
        · rw [a] at edge; have : v = 1 := by simpa using edge
          subst v; decide
    · intro h
      have cases : x = 1 ∨ x = 2 := by simpa using h
      rcases cases with rfl|rfl
      · exact .step .start (by rw [a]; simp)
      · exact .start
  rw [eq,Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _,by decide⟩

end ZeroSplit.PowerCounts
