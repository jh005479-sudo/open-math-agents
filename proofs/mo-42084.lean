import OMAStatements.S_mo_42084
import Mathlib

/-!
Jeff Norden, MathOverflow 42084 (2010); registered by @lightsmite.
Michael Holloway and Mark Shattuck proved the commuting-pair divisibility
in Theorem 3.9 of Commuting pairs of functions on a finite set.
This proof uses two independent translations of the outputs within each
cyclic relabeling stabilizer stratum. The centralizer classification
follows by separating a single cycle length and comparing factorial valuations.
-/

namespace Norden
variable {A : Type*} [AddCommGroup A]

private abbrev Pair (A : Type*) :=
  {w : (A → A) × (A → A) // w.1 ∘ w.2 = w.2 ∘ w.1}

private def Period (f : A → A) (s : A) : Prop := ∀ x, f (s + x) = s + f x

private lemma period_zero (f : A → A) : Period f 0 := by
  intro x; simp
private lemma period_add {f : A → A} {s t : A} (hs : Period f s) (ht : Period f t) :
    Period f (s+t) := by
  intro x
  rw [add_assoc, hs, ht, add_assoc]
private lemma period_neg {f : A → A} {s : A} (hs : Period f s) : Period f (-s) := by
  intro x
  have h := hs (-s + x)
  rw [add_neg_cancel_left] at h
  rw [h, neg_add_cancel_left]

/-- Translations of the cyclic labels that commute with both functions. -/
private def periods (w : Pair A) : AddSubgroup A where
  carrier := {s | Period w.val.1 s ∧ Period w.val.2 s}
  zero_mem' := ⟨period_zero _,period_zero _⟩
  add_mem' h k := ⟨period_add h.1 k.1, period_add h.2 k.2⟩
  neg_mem' h := ⟨period_neg h.1, period_neg h.2⟩

private def shift (a u : A) (f : A → A) (x : A) : A := u + (a + f (x-a))

private lemma shift_shift (a b u v : A) (f : A → A) :
    shift (a+b) (u+v) f = shift a u (shift b v f) := by
  funext x
  simp only [shift, sub_add_eq_sub_sub_swap]
  abel

private lemma period_shift {s a u : A} {f : A → A} :
    Period (shift a u f) s ↔ Period f s := by
  constructor
  · intro h x
    have h' := h (x+a)
    have h'' : s + (x+a) - a = s+x := by abel
    simp only [shift, h'', add_sub_cancel_right] at h'
    have h''' : u + (a + f (s + x)) = u + (a + (s + f x)) := h'.trans (by abel)
    exact add_left_cancel (add_left_cancel h''')
  · intro h x
    change u + (a + f (s+x-a)) = s + (u + (a + f (x-a)))
    rw [show s+x-a = s+(x-a) by abel, h (x-a)]
    abel

private abbrev Stratum (H : AddSubgroup A) := {w : Pair A // periods w = H}
private abbrev Translations (H : AddSubgroup A) := A × H × H

private lemma mem_periods {H : AddSubgroup A} (w : Stratum H) (u : H) :
    Period w.val.val.1 (u : A) ∧ Period w.val.val.2 (u : A) := by
  change (u : A) ∈ periods w.val
  rw [w.property]
  exact u.property

/-- Relabel by a translation and then independently translate the two outputs. -/
private def act {H : AddSubgroup A} (t : Translations H) (w : Stratum H) : Stratum H := by
  let f := w.val.val.1
  let g := w.val.val.2
  let f' := shift t.1 (t.2.1 : A) f
  let g' := shift t.1 (t.2.2 : A) g
  have comm : f' ∘ g' = g' ∘ f' := by
    funext x
    have hf : Period f (t.2.2 : A) := (mem_periods w t.2.2).1
    have hg : Period g (t.2.1 : A) := (mem_periods w t.2.1).2
    have c : f (g (x-t.1)) = g (f (x-t.1)) := congrFun w.val.property _
    simp only [Function.comp_apply, f', g', shift]
    rw [show (t.2.2 : A) + (t.1 + g (x - t.1)) - t.1 = (t.2.2 : A) + g (x - t.1) by abel,
      show (t.2.1 : A) + (t.1 + f (x - t.1)) - t.1 = (t.2.1 : A) + f (x - t.1) by abel,
      hf, hg, c]
    abel
  refine ⟨⟨(f',g'),comm⟩, ?_⟩
  rw [← w.property]
  ext s
  change (Period f' s ∧ Period g' s) ↔ Period f s ∧ Period g s
  simp only [f',g',period_shift]

private instance {H : AddSubgroup A} : AddAction (Translations H) (Stratum H) where
  vadd := act
  zero_vadd w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext x
      change (0 : A) + (0 + w.val.val.1 (x-0)) = w.val.val.1 x
      simp
    · funext x
      change (0 : A) + (0 + w.val.val.2 (x-0)) = w.val.val.2 x
      simp
  add_vadd a b w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> exact shift_shift .. 

end Norden

namespace Norden
variable {A : Type*} [AddCommGroup A] {H : AddSubgroup A}

private abbrev Stab (w : Stratum H) := AddAction.stabilizer (Translations H) w

private def project (w : Stratum H) : Stab w →+ A :=
  (AddMonoidHom.fst A (H × H)).comp (Stab w).subtype

private lemma project_inj (w : Stratum H) : Function.Injective (project w) := by
  intro s t hp
  have ha : s.val.1 = t.val.1 := hp
  have h : act s.val w = act t.val w := s.property.trans t.property.symm
  have h₁ := congrArg (fun u : Stratum H => u.val.val.1 0) h
  have h₂ := congrArg (fun u : Stratum H => u.val.val.2 0) h
  apply Subtype.ext
  apply Prod.ext ha
  apply Prod.ext
  · apply Subtype.ext
    change (s.val.2.1 : A) + _ = (t.val.2.1 : A) + _ at h₁
    simp only [ha] at h₁
    exact add_right_cancel h₁
  · apply Subtype.ext
    change (s.val.2.2 : A) + _ = (t.val.2.2 : A) + _ at h₂
    simp only [ha] at h₂
    exact add_right_cancel h₂

private lemma diagonal_mem (w : Stratum H) (a : A)
    (h : (a, (0 : H), (0 : H)) ∈ Stab w) : a ∈ H := by
  rw [← w.property]
  change act (a,0,0) w = w at h
  constructor
  · intro x
    have hx := congrArg (fun u : Stratum H => u.val.val.1 (a+x)) h
    change 0 + (a + w.val.val.1 (a + x - a)) = w.val.val.1 (a+x) at hx
    simpa [add_sub_cancel_left] using hx.symm
  · intro x
    have hx := congrArg (fun u : Stratum H => u.val.val.2 (a+x)) h
    change 0 + (a + w.val.val.2 (a + x - a)) = w.val.val.2 (a+x) at hx
    simpa [add_sub_cancel_left] using hx.symm

/-- Projection makes the stabilizer cyclic. Multiplying its relabeling component
by the subgroup order puts it in that subgroup, so its square annihilates the stabilizer. -/
private lemma stab_card_dvd [Finite A] [IsAddCyclic A] (w : Stratum H) :
    Nat.card (Stab w) ∣ Nat.card H * Nat.card H := by
  let _ : IsAddCyclic (Stab w) := isAddCyclic_of_injective (project w) (project_inj w)
  rw [← IsAddCyclic.exponent_eq_card]
  apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
  intro t
  apply project_inj w
  rw [map_zero, map_nsmul, mul_nsmul]
  let d := Nat.card H
  have ht := (Stab w).nsmul_mem t.property d
  have he : d • t.val = (d • (project w t), (0 : H), (0 : H)) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> exact card_nsmul_eq_zero'
  rw [he] at ht
  let y : H := ⟨d • project w t, diagonal_mem w _ ht⟩
  exact congrArg Subtype.val (card_nsmul_eq_zero' (x := y))

private lemma orbit_card_dvd [Finite A] [IsAddCyclic A] (w : Stratum H) :
    Nat.card A ∣ Nat.card (AddAction.orbit (Translations H) w) := by
  classical
  have hc := Nat.card_congr (AddAction.orbitProdStabilizerEquivAddGroup (Translations H) w)
  simp only [Nat.card_prod] at hc
  obtain ⟨j,hj⟩ := stab_card_dvd w
  refine ⟨j, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Stab w))
  rw [hc, mul_assoc, Nat.mul_comm j, ← hj]

private lemma stratum_card_dvd [Finite A] [IsAddCyclic A] (H : AddSubgroup A) :
    Nat.card A ∣ Nat.card (Stratum H) := by
  classical
  let Q := AddAction.orbitRel.Quotient (Translations H) (Stratum H)
  let _ := Fintype.ofFinite Q
  have h := Nat.card_congr (AddAction.selfEquivSigmaOrbits (Translations H) (Stratum H))
  rw [h, Nat.card_sigma]
  exact Finset.dvd_sum fun q _ => orbit_card_dvd q.out

private lemma pairs_card_dvd (A : Type*) [AddCommGroup A] [Finite A] [IsAddCyclic A] :
    Nat.card A ∣ Nat.card (Pair A) := by
  classical
  let _ := Fintype.ofFinite (AddSubgroup A)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (periods (A:=A))), Nat.card_sigma]
  exact Finset.dvd_sum fun H _ => stratum_card_dvd H

theorem commuting_pairs_dvd (n : ℕ) (hn : 0 < n) : n ∣ OMA.S_mo_42084.cp n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := pairs_card_dvd (ZMod (k+1))
  rw [Nat.card_zmod, Nat.card_eq_fintype_card] at h
  exact h

end Norden

namespace Norden
open Nat

private def block (k a : ℕ) := k^a * a.factorial

private lemma fac_unroll {x : ℕ} (hx : 0 < x) :
    x.factorial = x * (x-1).factorial := by
  cases x with
  | zero => omega
  | succ j => exact Nat.factorial_succ j

private lemma vprod {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  simp [Nat.factorization_mul ha hb]

private lemma vmono {x y : ℕ} (h : x ≤ y) (p : ℕ) :
    x.factorial.factorization p ≤ y.factorial.factorization p :=
  ((Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
    (Nat.factorial_dvd_factorial h)) p

private lemma vblock {k a : ℕ} (hk : k ≠ 0) (p : ℕ) :
    (block k a).factorization p = a * k.factorization p + a.factorial.factorization p := by
  rw [block, vprod (pow_ne_zero _ hk) (Nat.factorial_ne_zero _), Nat.factorization_pow]
  simp

private lemma block_dvd {k : ℕ} (hk : 0 < k) (a : ℕ) : block k a ∣ (k*a).factorial := by
  induction a with
  | zero => simp [block]
  | succ a ih =>
    have h := ih.trans (Nat.factorial_dvd_factorial (show k*a ≤ k*(a+1)-1 by
      rw [Nat.mul_add]; omega))
    have he : block k (a+1) = (k*(a+1)) * block k a := by
      simp [block, Nat.factorial_succ, pow_succ]
      ring
    rw [he, fac_unroll (Nat.mul_pos hk (Nat.succ_pos a))]
    exact Nat.mul_dvd_mul_left _ h

private lemma exp_plus_two_le {v : ℕ} (h : 2 ≤ v) : v+2 ≤ 2^v := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction x with
  | zero => decide
  | succ x ih =>
    change 2+x+1+2 ≤ 2^((2+x)+1)
    rw [pow_succ]
    omega

/-- Only a prime cycle length or a four-cycle can produce a valuation excess over (ka−1)!. -/
private lemma block_exception {p k a : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (ha : 0 < a)
    (bad : (k*a-1).factorial.factorization p < (block k a).factorization p) :
    k = p ∨ (p = 2 ∧ k = 4) := by
  rw [vblock (by omega)] at bad
  have hkpos : 0 < k := by omega
  by_cases hd : p ∣ k
  · obtain ⟨r,hr⟩ := hd
    have hrpos : 0 < r := by by_contra! h; simp_all
    by_cases h1 : r = 1
    · exact Or.inl (by simpa [h1] using hr)
    by_cases h2 : p = 2 ∧ r = 2
    · exact Or.inr ⟨h2.1,by simpa [h2.1,h2.2] using hr⟩
    have bound : r.factorization p + 2 ≤ r := by
      by_cases h : 2 ≤ r.factorization p
      · calc
          _ ≤ 2^(r.factorization p) := exp_plus_two_le h
          _ ≤ p^(r.factorization p) := Nat.pow_le_pow_left hp.two_le _
          _ ≤ r := Nat.le_of_dvd hrpos (Nat.ordProj_dvd r p)
      by_cases h3 : 3 ≤ r
      · omega
      have hr2 : r = 2 := by omega
      have hp2 : p ≠ 2 := fun h => h2 ⟨h,hr2⟩
      rw [hr2, Nat.factorization_eq_zero_of_not_dvd (fun h => hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))]
    have hv : k.factorization p + 1 ≤ r := by
      rw [hr, vprod hp.ne_zero hrpos.ne', hp.factorization_self]
      omega
    have hr2 : 2 ≤ r := by omega
    have hra : 0 < r*a := Nat.mul_pos hrpos ha
    have hmul : a * k.factorization p ≤ r*a-1 := by
      have e := Nat.mul_le_mul_right a hv
      rw [Nat.add_mul, one_mul, Nat.mul_comm (k.factorization p)] at e
      omega
    have hA : a ≤ r*a-1 := by
      have e := Nat.mul_le_mul_right a hr2
      omega
    have hle : p*(r*a-1) ≤ k*a-1 := by
      obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hra.ne'
      rw [hr, Nat.mul_assoc, hs]
      simp only [Nat.succ_sub_one, Nat.mul_succ]
      have := hp.pos
      omega
    have hv' := vmono hle p
    rw [Nat.factorization_factorial_mul hp] at hv'
    have := vmono hA p
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.mul_zero, Nat.zero_add] at bad
    have hx : a ≤ k*a-1 := by
      have e := Nat.mul_le_mul_right a hk
      omega
    exact False.elim ((not_lt_of_ge (vmono hx p)) bad)

private lemma four_gain {a : ℕ} (ha : 0 < a) :
    (block 4 a).factorization 2 < (4*a).factorial.factorization 2 := by
  rw [vblock (by decide)]
  have h : (4 : ℕ).factorization 2 = 2 := by
    simpa using (Nat.factorization_pow_self (n := 2) Nat.prime_two)
  rw [h, show 4*a = 2*(2*a) by ring,
    Nat.factorization_factorial_mul Nat.prime_two,
    Nat.factorization_factorial_mul Nat.prime_two]
  omega

end Norden

namespace Norden
open Nat

private lemma zform {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OMA.S_mo_42084.centralizerCard σ =
      (n - σ.cycleType.sum).factorial *
        ∏ j ∈ σ.cycleType.toFinset, block j (σ.cycleType.count j) := by
  classical
  have h : OMA.S_mo_42084.centralizerCard σ = Nat.card (Subgroup.centralizer {σ}) := by
    unfold OMA.S_mo_42084.centralizerCard
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun τ => Subgroup.mem_centralizer_singleton_iff.symm)
  rw [h, Equiv.Perm.nat_card_centralizer, Fintype.card_fin, Finset.prod_multiset_count]
  simp [block, Finset.prod_mul_distrib, Nat.mul_assoc]

/-- Separate all cycles of a chosen length. The centralizer contribution of everything
else divides the factorial of the number of remaining points. -/
private lemma split_cycle {n k : ℕ} (σ : Equiv.Perm (Fin n)) (hk : k ∈ σ.cycleType) :
    ∃ R s : ℕ, R ≠ 0 ∧ R ∣ s.factorial ∧
      OMA.S_mo_42084.centralizerCard σ = block k (σ.cycleType.count k) * R ∧
      n = k*σ.cycleType.count k + s := by
  classical
  let m := σ.cycleType
  let t := m.toFinset.erase k
  let f := n - m.sum
  let rest := ∑ j ∈ t, j * m.count j
  let restZ := ∏ j ∈ t, block j (m.count j)
  have kj : k ∈ m.toFinset := Multiset.mem_toFinset.mpr hk
  have hj {j : ℕ} (h : j ∈ t) : 0 < j := by
    have := Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.mp (Finset.mem_erase.mp h).2)
    omega
  have hr : restZ ∣ rest.factorial := by
    apply dvd_trans _ (Nat.prod_factorial_dvd_factorial_sum t (fun j => j * m.count j))
    exact Finset.prod_dvd_prod_of_dvd _ _ fun j h => block_dvd (hj h) _
  have hr0 : restZ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj'
    exact Nat.mul_ne_zero (pow_ne_zero _ (hj hj').ne') (Nat.factorial_ne_zero _)
  refine ⟨f.factorial * restZ, f + rest, Nat.mul_ne_zero (Nat.factorial_ne_zero _) hr0,
    (Nat.mul_dvd_mul_left _ hr).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _), ?_, ?_⟩
  · rw [zform]
    change f.factorial * (∏ j ∈ m.toFinset, block j (m.count j)) = _
    rw [← Finset.mul_prod_erase _ _ kj]
    change f.factorial * (block k (m.count k) * restZ) = block k (m.count k) * (f.factorial * restZ)
    ac_rfl
  · have hs : m.sum ≤ n := by simpa [m] using σ.sum_cycleType_le
    have hs' : m.sum = ∑ j ∈ m.toFinset, j * m.count j := by
      simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using Finset.sum_multiset_count m
    rw [← Finset.add_sum_erase _ _ kj] at hs'
    change n = k * m.count k + (n - m.sum + ∑ j ∈ (m.toFinset.erase k), j * m.count j)
    omega

private lemma zdiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OMA.S_mo_42084.centralizerCard σ ∣ n.factorial := by
  classical
  have h := σ.card_isConj_mul_eq
  simp only [Fintype.card_fin] at h
  refine ⟨Nat.card {τ : Equiv.Perm (Fin n) | IsConj σ τ}, ?_⟩
  rw [zform, Nat.mul_comm]
  simp only [block, Finset.prod_mul_distrib]
  rw [Finset.prod_multiset_count] at h
  simpa only [Nat.mul_assoc] using h.symm

theorem centralizer_cycles (n : ℕ) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (bad : ¬ OMA.S_mo_42084.centralizerCard σ ∣ (n-1).factorial) :
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
    (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4) := by
  let z := OMA.S_mo_42084.centralizerCard σ
  have zd : z ∣ n.factorial := zdiv σ
  have z0 : z ≠ 0 := fun h => Nat.factorial_ne_zero n (by simpa [h] using zd)
  change ¬ z ∣ _ at bad
  rw [← Nat.factorization_prime_le_iff_dvd z0 (Nat.factorial_ne_zero _)] at bad
  push Not at bad
  obtain ⟨p,hp,hbad⟩ := bad
  have htotal := (Nat.factorization_le_iff_dvd z0 (Nat.factorial_ne_zero _)).mpr zd p
  rw [fac_unroll hn, vprod hn.ne' (Nat.factorial_ne_zero _)] at htotal
  have pn : p ∣ n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  have localBad (k : ℕ) (hk : k ∈ σ.cycleType) :
      (k * σ.cycleType.count k-1).factorial.factorization p <
      (block k (σ.cycleType.count k)).factorization p ∧
      ((k * σ.cycleType.count k).factorial.factorization p -
       (block k (σ.cycleType.count k)).factorization p ≤ n.factorization p-1) := by
    obtain ⟨R,s,R0,Rd,ze,ne⟩ := split_cycle σ hk
    change z = _ at ze
    have k2 := Equiv.Perm.two_le_of_mem_cycleType hk
    have a0 := Multiset.count_pos.mpr hk
    have B0 : block k (σ.cycleType.count k) ≠ 0 :=
      Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero _)
    have rle := (Nat.factorization_le_iff_dvd R0 (Nat.factorial_ne_zero _)).mpr Rd p
    have tpos : 0 < k * σ.cycleType.count k := Nat.mul_pos (by omega) a0
    have p1 : k*σ.cycleType.count k-1+s = n-1 := by omega
    have factadd (u v : ℕ) :
        u.factorial.factorization p + v.factorial.factorization p ≤
        (u+v).factorial.factorization p := by
      have h := (Nat.factorization_le_iff_dvd
        (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _)).mpr (Nat.factorial_mul_factorial_dvd_factorial_add u v) p
      rwa [vprod (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at h
    have hlt := hbad
    rw [ze, vprod B0 R0] at hlt
    have h1 := factadd (k*σ.cycleType.count k-1) s
    rw [p1] at h1
    have h2 := factadd (k*σ.cycleType.count k) s
    rw [← ne, fac_unroll hn, vprod hn.ne' (Nat.factorial_ne_zero _)] at h2
    omega
  have only (k : ℕ) (hk : k ∈ σ.cycleType) : k = p ∨ (p = 2 ∧ k = 4) :=
    block_exception hp (Equiv.Perm.two_le_of_mem_cycleType hk) (Multiset.count_pos.mpr hk)
      (localBad k hk).1
  by_cases hall : ∀ k ∈ σ.cycleType, k = p
  · exact Or.inl ⟨p,hp,pn,hall⟩
  · push Not at hall
    obtain ⟨k,hk,hnp⟩ := hall
    obtain ⟨rfl,rfl⟩ := (only k hk).resolve_left hnp
    have gain := four_gain (Multiset.count_pos.mpr hk)
    have lim := (localBad 4 hk).2
    refine Or.inr ⟨?_, fun j hj => (only j hj).imp_right And.right⟩
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne' (k := 2)).mpr (by omega)

end Norden

theorem OMA.solution : type_of% @OMA.S_mo_42084.main :=
  ⟨Norden.commuting_pairs_dvd, Norden.centralizer_cycles⟩
