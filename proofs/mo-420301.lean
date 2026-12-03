import OMAStatements.S_mo_420301
import Mathlib

/-!
# Counting long cycles by permitting loops at a chosen set of vertices

Question by RegularGraph, https://mathoverflow.net/questions/420301/maximum-number-of-cycles-on-regular-graphs.
Formal statement by davidNbreslauer, lefttosolve2/open-math-agents#168960.
The permanent bound is the classical theorem of Brégman.

A family of permutations is partitioned by the chosen column of a row.
The finite entropy inequality bounds the loss from this partition by the log
of the row size. Induction bounds each smaller family. Summing over all choices
of the row to delete recovers the logarithm of the factorial of each row size.

To count k-cycles, select L vertices at which loops are allowed. Those loops
can accommodate the fixed points of an oriented cycle permutation. Summing
over all such subsets counts each permutation with a known binomial weight.
-/

namespace CycleBound
open Finset
noncomputable def g (r : ℕ) : ℝ := Real.log (r.factorial : ℝ) / r

theorem g_step {r : ℕ} (hr : 0 < r) :
    (r : ℝ) * g r = Real.log (r:ℝ) + ((r-1 : ℕ):ℝ) * g (r-1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [Nat.succ_sub_one, g, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [Real.log_mul (by positivity) (by positivity)]
  by_cases r0 : r = 0
  · subst r; simp
  · field_simp

/-- Entropy of a finite partition times its total population. Empty fibers
are allowed. This form follows from log t ≤ t − 1. -/
theorem split_bound {α : Type*} (T : Finset α) (c : α → ℕ) (N : ℕ)
    (hN : 0 < N) (total : ∑ j ∈ T, c j = N) :
    (N:ℝ) * Real.log N ≤ N * Real.log T.card + ∑ j ∈ T, (c j:ℝ)*Real.log (c j) := by
  classical
  have non : 0 < T.card := by
    by_contra! hn
    have h := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    simp [h] at total
    omega
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hTr : (0:ℝ) < T.card := by exact_mod_cast non
  have tot : (∑ j ∈ T, (c j:ℝ)) = N := by exact_mod_cast total
  have one (j : α) : (c j:ℝ) * Real.log N ≤
      c j * Real.log T.card + c j * Real.log (c j) + (N:ℝ)/T.card - c j := by
    by_cases hj : c j = 0
    · simp [hj]; positivity
    have hp : (0:ℝ) < c j := by exact_mod_cast Nat.pos_of_ne_zero hj
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show (0:ℝ) < N / ((T.card:ℝ) * c j) by positivity)) hp.le
    rw [Real.log_div hNr.ne' (by positivity),Real.log_mul hTr.ne' hp.ne'] at h
    have e : (c j:ℝ)*((N:ℝ)/((T.card:ℝ)*c j)-1) = (N:ℝ)/T.card - c j := by field_simp
    rw [e] at h
    linarith only [h]
  have h := Finset.sum_le_sum (s := T) (fun j _ => one j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,tot,
    Finset.sum_const,nsmul_eq_mul] at h
  have e : (T.card:ℝ)*((N:ℝ)/T.card) = N := by field_simp
  linarith only [h,e]

end CycleBound

namespace CycleBound
open Finset
variable {n : ℕ}
noncomputable def cost (A : Fin n → Finset (Fin n)) (π : Equiv.Perm (Fin n)) (i h : Fin n) : ℝ :=
  if i = h then Real.log ((A h).card:ℝ) else g ((A h).erase (π i)).card

theorem row_sum (S : Finset (Fin n)) (A : Fin n → Finset (Fin n)) (π : Equiv.Perm (Fin n))
    {h : Fin n} (hh : h ∈ S) (own : π h ∈ A h)
    (covered : ∀ y ∈ A h, π.symm y ∈ S) :
    ∑ i ∈ S, cost A π i h = (S.card:ℝ) * g (A h).card := by
  classical
  let D := S.erase h
  let T := D.filter (fun i => π i ∈ A h)
  let U := D.filter (fun i => π i ∉ A h)
  have im : T.image π = (A h).erase (π h) := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_erase.mp hi).1 (π.injective e),hm⟩
    · intro hy
      obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hy
      apply Finset.mem_image.mpr
      refine ⟨π.symm y,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,covered y hy⟩,?_⟩,π.apply_symm_apply _⟩
      · intro e;exact ne ((π.apply_symm_apply y).symm.trans (congrArg π e))
      · simpa using hy
  have cardT : T.card = (A h).card - 1 := by
    rw [← Finset.card_image_of_injective T π.injective, im, Finset.card_erase_of_mem own]
  have part : T.card + U.card = D.card := Finset.card_filter_add_card_filter_not _
  have dcard : D.card = S.card-1 := Finset.card_erase_of_mem hh
  have spos := Finset.card_pos.mpr ⟨h,hh⟩
  have rpos := Finset.card_pos.mpr ⟨π h,own⟩
  have ureal : (U.card:ℝ) = S.card - (A h).card := by
    have : U.card + (A h).card = S.card := by omega
    exact eq_sub_of_add_eq (by exact_mod_cast this)
  have split : (∑ i ∈ T, cost A π i h) + (∑ i ∈ U, cost A π i h) = ∑ i ∈ D, cost A π i h :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have vt : ∑ i ∈ T, cost A π i h = (T.card:ℝ) * g ((A h).card-1) := by
    calc
      _ = ∑ _i ∈ T, g ((A h).card-1) := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨notH,hin⟩ := Finset.mem_filter.mp hi
        simp [cost,(Finset.mem_erase.mp notH).1,Finset.card_erase_of_mem hin]
      _ = _ := by simp [nsmul_eq_mul]
  have vu : ∑ i ∈ U, cost A π i h = (U.card:ℝ) * g (A h).card := by
    calc
      _ = ∑ _i ∈ U, g (A h).card := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨notH,hout⟩ := Finset.mem_filter.mp hi
        simp [cost,(Finset.mem_erase.mp notH).1,Finset.erase_eq_of_notMem hout]
      _ = _ := by simp [nsmul_eq_mul]
  rw [← Finset.add_sum_erase S (fun i => cost A π i h) hh]
  change cost A π h h + ∑ i ∈ D, cost A π i h = _
  rw [← split,vt,vu,ureal,cardT]
  simp only [cost, ite_true, eq_self]
  linarith only [g_step rpos]

end CycleBound

namespace CycleBound
open Finset
variable {n : ℕ}

/-- Brégman's bound in logarithmic form, conditional on all rows outside S.
Deleting a uniformly chosen row makes the factorial terms telescope. -/
theorem bregman (S : Finset (Fin n)) (F : Finset (Equiv.Perm (Fin n)))
    (A : Fin n → Finset (Fin n))
    (matchRow : ∀ π ∈ F, ∀ i ∈ S, π i ∈ A i)
    (cover : ∀ π ∈ F, ∀ i ∈ S, ∀ y ∈ A i, π.symm y ∈ S)
    (agree : ∀ π ∈ F, ∀ ρ ∈ F, ∀ i ∉ S, π i = ρ i) :
    (F.card:ℝ)*Real.log F.card ≤ F.card * ∑ h ∈ S, g (A h).card := by
  classical
  induction S using Finset.strongInductionOn generalizing F A with
  | _ S ih =>
    rcases F.eq_empty_or_nonempty with rfl|hF
    · simp
    rcases S.eq_empty_or_nonempty with rfl|hS
    · have one : F.card ≤ 1 := Finset.card_le_one.mpr (fun p hp q hq =>
        Equiv.ext (fun i => agree p hp q hq i (by simp)))
      have nz := Finset.card_pos.mpr hF
      have e : F.card = 1 := by omega
      simp [e]
    have step (i : Fin n) (hi : i ∈ S) :
        (F.card:ℝ)*Real.log F.card ≤ ∑ π ∈ F, ∑ h ∈ S, cost A π i h := by
      let B (y : Fin n) := F.filter (fun π => π i = y)
      have maps : ∀ π ∈ F, π i ∈ A i := fun π hp => matchRow π hp i hi
      have counts : ∑ y ∈ A i, (B y).card = F.card := by
        simpa [B] using Finset.sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))
      have ent := split_bound (A i) (fun y => (B y).card) F.card (Finset.card_pos.mpr hF) counts
      have child (y : Fin n) :
          ((B y).card:ℝ)*Real.log (B y).card ≤
          (B y).card * ∑ h ∈ S.erase i, g ((A h).erase y).card := by
        apply ih (S.erase i) (Finset.erase_ssubset hi) (B y) (fun h => (A h).erase y)
        · intro π hp h hh
          obtain ⟨hp,eq⟩ := Finset.mem_filter.mp hp
          obtain ⟨ne,hh⟩ := Finset.mem_erase.mp hh
          exact Finset.mem_erase.mpr ⟨fun e => ne (π.injective (e.trans eq.symm)),matchRow π hp h hh⟩
        · intro π hp h hh z hz
          obtain ⟨hp,eq⟩ := Finset.mem_filter.mp hp
          obtain ⟨ne,hz⟩ := Finset.mem_erase.mp hz
          refine Finset.mem_erase.mpr ⟨?_,cover π hp h (Finset.mem_erase.mp hh).2 z hz⟩
          intro e
          exact ne ((π.apply_symm_apply z).symm.trans ((congrArg π e).trans eq))
        · intro π hp ρ hρ j hj
          obtain ⟨hp,ep⟩ := Finset.mem_filter.mp hp
          obtain ⟨hρ,er⟩ := Finset.mem_filter.mp hρ
          by_cases eq : j=i
          · subst j; exact ep.trans er.symm
          · exact agree π hp ρ hρ j (fun hm => hj (Finset.mem_erase.mpr ⟨eq,hm⟩))
      calc
        _ ≤ F.card * Real.log (A i).card +
            ∑ y ∈ A i, (B y).card * ∑ h ∈ S.erase i, g ((A h).erase y).card :=
          ent.trans (add_le_add_right (Finset.sum_le_sum (fun y _ => child y)) _)
        _ = ∑ π ∈ F, (Real.log (A i).card + ∑ h ∈ S.erase i, g ((A h).erase (π i)).card) := by
          rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
          congr 1
          simpa only [B,Finset.sum_const,nsmul_eq_mul] using
            Finset.sum_fiberwise_of_maps_to' maps (fun y => ∑ h ∈ S.erase i, g ((A h).erase y).card)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro π _
          rw [← Finset.add_sum_erase S (fun h => cost A π i h) hi]
          simp only [cost,ite_true,eq_self]
          congr 1
          apply Finset.sum_congr rfl
          intro h hh
          simp [(Finset.mem_erase.mp hh).1.symm]
    have h := Finset.sum_le_sum step
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    have exchange : (∑ i ∈ S, ∑ π ∈ F, ∑ h ∈ S, cost A π i h) =
        (S.card:ℝ)*(F.card * ∑ h ∈ S, g (A h).card) := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ _π ∈ F, (S.card:ℝ)*∑ h ∈ S, g (A h).card := by
          apply Finset.sum_congr rfl
          intro π hp
          rw [Finset.sum_comm,Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j hj =>
            row_sum S A π hj (matchRow π hp j hj) (cover π hp j hj))
        _ = _ := by simp [nsmul_eq_mul];ring
    rw [exchange] at h
    exact le_of_mul_le_mul_left h (by exact_mod_cast Finset.card_pos.mpr hS)

end CycleBound

namespace CycleBound
open Finset OMA.S_mo_420301

private theorem factor_pos (r : ℕ) : 0 < rowFactor r := Real.rpow_pos_of_pos (by positivity) _
private theorem log_factor (r : ℕ) : Real.log (rowFactor r) = g r := by
  rw [rowFactor,Real.log_rpow (by positivity)]
  unfold g
  ring

noncomputable def permitted {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (T : Finset (Fin n)) :=
  (cycles G k).filter (fun π => π.supportᶜ ⊆ T)

theorem for_mask {n d k : ℕ} (G : SimpleGraph (Fin n)) (reg : regular G d)
    (T : Finset (Fin n)) :
    ((permitted G k T).card:ℝ) ≤ rowFactor d ^ (n-T.card) * rowFactor (d+1) ^ T.card := by
  classical
  let F := permitted G k T
  let N (i : Fin n) := Finset.univ.filter (G.Adj i)
  let A (i : Fin n) := if i ∈ T then insert i (N i) else N i
  have eligible (π : Equiv.Perm (Fin n)) (hp : π ∈ F) : ∀ i ∈ (univ : Finset (Fin n)), π i ∈ A i := by
    obtain ⟨hc,mask⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,_,edges⟩ := (Finset.mem_filter.mp hc).2
    intro i _
    by_cases hm : i ∈ π.support
    · have edge : π i ∈ N i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,edges i hm⟩
      by_cases ht : i ∈ T <;> simp [A,ht,edge]
    · have ht := mask (Finset.mem_compl.mpr hm)
      simp [A,ht,Equiv.Perm.notMem_support.mp hm]
  have h := bregman univ F A eligible (fun _ _ _ _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ hi => (hi (Finset.mem_univ _)).elim)
  have size (i : Fin n) : (A i).card = if i ∈ T then d+1 else d := by
    by_cases hi : i ∈ T
    · have noLoop : i ∉ N i := by simp [N]
      simp [A,hi,Finset.card_insert_of_notMem noLoop,show (N i).card = d from reg i]
    · simp [A,hi,show (N i).card = d from reg i]
  have sumG : (∑ i, g (A i).card) = ((n-T.card:ℕ):ℝ)*g d + (T.card:ℝ)*g (d+1) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ T) (fun i => g (A i).card)]
    have first : (univ.filter (fun i => i ∈ T)) = T := by ext; simp
    have last : (univ.filter (fun i => i ∉ T)) = Tᶜ := by ext; simp
    rw [first,last]
    have e₁ : ∑ i ∈ T, g (A i).card = ∑ _i ∈ T, g (d+1) := Finset.sum_congr rfl (fun i hi => by rw [size,if_pos hi])
    have e₂ : ∑ i ∈ Tᶜ, g (A i).card = ∑ _i ∈ Tᶜ, g d := Finset.sum_congr rfl (fun i hi => by rw [size,if_neg (Finset.mem_compl.mp hi)])
    rw [e₁,e₂]
    simp [nsmul_eq_mul,Finset.card_compl,add_comm]
  change (F.card:ℝ) ≤ _
  rcases F.eq_empty_or_nonempty with h0|non
  · rw [h0];simp only [Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (factor_pos _).le _) (pow_nonneg (factor_pos _).le _)
  have posF : (0:ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr non
  have posR : 0 < rowFactor d ^ (n-T.card) * rowFactor (d+1) ^ T.card :=
    mul_pos (pow_pos (factor_pos _) _) (pow_pos (factor_pos _) _)
  apply (Real.log_le_log_iff posF posR).mp
  rw [Real.log_mul (pow_pos (factor_pos _) _).ne' (pow_pos (factor_pos _) _).ne', Real.log_pow,Real.log_pow,log_factor,log_factor]
  rw [sumG] at h
  exact le_of_mul_le_mul_left h posF

theorem all_masks {n d k L : ℕ} (G : SimpleGraph (Fin n)) (reg : regular G d)
    (hk : k ≤ n) (fits : n-k ≤ L) :
    ((cycles G k).card:ℝ)*(k.choose (L-(n-k)):ℝ) ≤
       (n.choose L:ℝ)*rowFactor d^(n-L)*rowFactor (d+1)^L := by
  classical
  let C := cycles G k
  let sets := (univ : Finset (Fin n)).powersetCard L
  have orientations (π : Equiv.Perm (Fin n)) (hp : π ∈ C) :
      (sets.filter (π.supportᶜ ⊆ ·)).card = k.choose (L-(n-k)) := by
    have sk : π.support.card = k := (Finset.mem_filter.mp hp).2.2.1
    have missing : π.supportᶜ.card = n-k := by simp [Finset.card_compl,sk]
    rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (missing ▸ fits)]
    simp [missing,Nat.sub_sub_self hk]
  have doubleCount : ∑ T ∈ sets, (permitted G k T).card = C.card * k.choose (L-(n-k)) := by
    calc
      _ = ∑ π ∈ C, (sets.filter (π.supportᶜ ⊆ ·)).card := by
        simp only [permitted,← show cycles G k = C from rfl,Finset.card_eq_sum_ones,Finset.sum_filter]
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_congr rfl (fun π hp => orientations π hp)];simp
  have doubleReal : (∑ T ∈ sets, ((permitted G k T).card:ℝ)) = (C.card:ℝ)*(k.choose (L-(n-k)):ℝ) := by exact_mod_cast doubleCount
  rw [← doubleReal]
  calc
    _ ≤ ∑ _T ∈ sets, rowFactor d^(n-L)*rowFactor (d+1)^L := by
      apply Finset.sum_le_sum
      intro T hT
      simpa only [(Finset.mem_powersetCard.mp hT).2] using for_mask G reg (k:=k) T
    _ = _ := by simp [sets,nsmul_eq_mul,mul_assoc]

end CycleBound

theorem OMA.solution : type_of% @OMA.S_mo_420301.main :=
  by
  intro n d k L G reg _ hk fits _
  exact CycleBound.all_masks G reg hk fits
