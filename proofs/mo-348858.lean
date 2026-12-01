import OMAStatements.S_mo_348858

/-!
# Primality of the radical of an infinite-variable truncation ideal

Pierre asked about formal series over a positive-characteristic field, with a
power of each variable set to zero. We prove the stronger assertion that the
ideal is primary for arbitrary positive coordinate cutoffs. A Frobenius power
makes it possible to isolate one nonzero product coefficient below the cutoffs.

The original question includes Pierre's proposed proof. The catalogue statement
credits Aryan-Poonacha.
Source: https://mathoverflow.net/questions/348858
-/

namespace OMA.TruncatedSeries

open MvPowerSeries
abbrev Mon := ℕ →₀ ℕ
abbrev Allowed (cap : ℕ → ℕ) (d : Mon) := ∀ i, d i < cap i

variable {K : Type*} [Field K]

def box (cap : ℕ → ℕ) : Ideal (MvPowerSeries ℕ K) where
  carrier := {f | ∀ d, Allowed cap d → coeff d f = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg d hd
    simp [hf d hd, hg d hd]
  smul_mem' := by
    intro f g hg d hd
    change coeff d (f * g) = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨e,b⟩ heb
    have hs : e+b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp heb
    have hb : Allowed cap b := fun i => by
      have := congrArg (fun m : Mon => m i) hs
      simp only [Finsupp.add_apply] at this
      exact lt_of_le_of_lt (by omega) (hd i)
    simp [hg b hb]

theorem span_box (cap : ℕ → ℕ) :
    Ideal.span {f : MvPowerSeries ℕ K | ∀ d, Allowed cap d → f d = 0} = box cap := by
  apply le_antisymm
  · exact Ideal.span_le.mpr fun _ h => h
  · exact fun _ h => Ideal.subset_span h

theorem frobenius_support (p : ℕ) [ExpChar K p] (hp : p ≠ 0)
    (f : MvPowerSeries ℕ K) (n : ℕ) (d : Mon)
    (h : coeff d (f ^ p ^ n) ≠ 0) (i : ℕ) : p ^ n ∣ d i := by
  by_contra hd
  apply h
  rw [← map_iterateFrobenius_expand p hp f n, coeff_map,
    coeff_expand_of_not_dvd (p ^ n) (pow_ne_zero _ hp) f hd, map_zero]

theorem multiple_le {q a b d : ℕ} (ha : a < q) (hb : q ∣ b)
    (hd : q ∣ d) (hle : d ≤ a+b) : d ≤ b := by
  obtain ⟨r,rfl⟩ := hb
  obtain ⟨s,rfl⟩ := hd
  by_contra! h
  have hrs : r < s := by
    by_contra! hsr
    exact h.not_ge (Nat.mul_le_mul_left _ hsr)
  have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hrs)
  rw [Nat.mul_succ] at this
  omega

end OMA.TruncatedSeries

namespace OMA.TruncatedSeries
open MvPowerSeries
variable {K : Type*} [Field K]

theorem witness {cap : ℕ → ℕ} {f : MvPowerSeries ℕ K} (h : f ∉ box cap) :
    ∃ d, Allowed cap d ∧ coeff d f ≠ 0 := by
  classical
  by_contra! hn
  exact h hn

theorem isolated_coefficient {cap : ℕ → ℕ} {f h : MvPowerSeries ℕ K} {a b : Mon}
    {q : ℕ} (haq : ∀ i, a i < q)
    (hs : ∀ d, coeff d h ≠ 0 → ∀ i, q ∣ d i)
    (hb : Minimal (fun d => Allowed cap d ∧ coeff d h ≠ 0) b) :
    coeff (a+b) (f*h) = coeff a f * coeff b h := by
  classical
  rw [coeff_mul]
  apply Finset.sum_eq_single (a,b)
  · rintro ⟨e,d⟩ hed hne
    by_cases hx : coeff d h = 0
    · simp [hx]
    have heq : e+d = a+b := Finset.HasAntidiagonal.mem_antidiagonal.mp hed
    have hle : d ≤ b := fun i => by
      have hsum := congrArg (fun m : Mon => m i) heq
      simp only [Finsupp.add_apply] at hsum
      exact multiple_le (haq i) (hs b hb.1.2 i) (hs d hx i) (by omega)
    have hdb : d = b := le_antisymm hle (hb.2 ⟨fun i => lt_of_le_of_lt (hle i) (hb.1.1 i), hx⟩ hle)
    subst d
    exact (hne (Prod.ext (add_right_cancel heq) rfl)).elim
  · simp

theorem box_primary (p : ℕ) [ExpChar K p] (hp : 1 < p)
    (cap : ℕ → ℕ) (hcap : ∀ i, 0 < cap i) : (box (K := K) cap).IsPrimary := by
  classical
  apply Ideal.isPrimary_iff.mpr
  constructor
  · intro ht
    have hone : (1 : MvPowerSeries ℕ K) ∈ box cap := ht.symm ▸ Submodule.mem_top
    have hzero := hone 0 (by simpa [Allowed] using hcap)
    simp at hzero
  · intro f g hfg
    by_cases hf : f ∈ box cap
    · exact Or.inl hf
    right
    obtain ⟨a, ha, hfa⟩ := witness hf
    have hgrowth (n : ℕ) : n < p^n := by
      induction n with
      | zero => simp
      | succ m ih =>
        have hmul := Nat.mul_le_mul_left (p^m) (show 2 ≤ p from hp)
        rw [pow_succ]
        omega
    let k := a.support.sup cap
    have hk := hgrowth k
    let q := p^k
    have hp0 : p ≠ 0 := by omega
    have hq : 0 < q := pow_pos (Nat.pos_of_ne_zero hp0) _
    have hbound (i) (hi : i ∈ a.support) : cap i < q :=
      lt_of_le_of_lt (Finset.le_sup hi) hk
    have haq (i) : a i < q := by
      by_cases hi : i ∈ a.support
      · exact (ha i).trans (hbound i hi)
      · simpa [Finsupp.notMem_support_iff.mp hi] using hq
    apply Ideal.mem_radical_iff.mpr
    refine ⟨q, ?_⟩
    by_contra hpow
    let h := g^q
    obtain ⟨b, hb⟩ := exists_minimal_of_wellFoundedLT
      (fun d => Allowed cap d ∧ coeff d h ≠ 0) (witness hpow)
    have hs : ∀ d, coeff d h ≠ 0 → ∀ i, q ∣ d i := fun d => frobenius_support p hp0 g k d
    have hab : Allowed cap (a+b) := by
      intro i
      by_cases hi : i ∈ a.support
      · have hz : b i = 0 := by
          by_contra! hn
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (hs b hb.1.2 i)
          exact (not_lt_of_ge this) ((hb.1.1 i).trans (hbound i hi))
        simpa [Finsupp.add_apply, hz] using ha i
      · simpa [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hi] using hb.1.1 i
    have hfh : f*h ∈ box cap := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      have hfac : f*h = (f*g)*g^n := by simp [h, hn, pow_succ', mul_assoc]
      rw [hfac]
      exact Ideal.mul_mem_right _ _ hfg
    have hzero := hfh (a+b) hab
    rw [isolated_coefficient haq hs hb] at hzero
    exact (mul_ne_zero hfa hb.1.2) hzero

end OMA.TruncatedSeries

theorem OMA.solution : type_of% @OMA.S_mo_348858.main := by
  intro K _ p _ hp
  have hprime := (CharP.char_is_prime_or_zero K p).resolve_right (by omega)
  let _ : ExpChar K p := .prime hprime
  change (Ideal.span {f : MvPowerSeries ℕ K | ∀ d, OMA.TruncatedSeries.Allowed (fun i => p^(i+1)) d → f d = 0}).radical.IsPrime
  rw [OMA.TruncatedSeries.span_box]
  exact Ideal.isPrime_radical (OMA.TruncatedSeries.box_primary p (by omega) _ (fun _ => pow_pos (by omega) _))
