import OMAStatements.S_mo_515241

/-!
# Exact minimum rank of cyclic prime-power Latin tables

Philip Weiss asks whether arbitrarily large Latin squares with symbols 1 through n can have bounded rational matrix rank. We formalize the prime-power case of the 1995 theorem of W. C. Shiu, S. L. Ma and K. T. Fang on the minimum rank among all Latin squares obtained by independently permuting the rows, columns and symbols of addition modulo a prime power n. It is exactly 1 + φ(n). For example, for addition modulo 8 the least rank is 5. The question for unrestricted Latin squares remains open.

Shiu, Ma and Fang already proved the exact minimum for every cyclic order, and W.-K. Chan, Y.-C. Chan and M.-K. Siu studied the abelian-group generalization in 1998. The contribution here is a Lean formalization of the prime-power result together with the coordinate-symmetry and finite-group obstructions.

The lower bound follows from the faithful action of the cyclic shift on the row span. Its minimal polynomial contains both X − 1 and the n-th cyclotomic polynomial. To attain equality we explicitly distribute the labels among cosets of the subgroup of prime order with equal block sums. The construction includes the required arrays of permutations whose column sums are equal.

A second theorem rules out bounded rank across group multiplication tables of unbounded order, for every injective integer labeling of the symbols, including for nonabelian groups. A table of rank r has order at most 3^(r²). More generally, the coordinate permutations preserving a rational row space of dimension r containing an injective integral row form a group of at most that size. This follows by reducing a stable integral lattice modulo three and proving faithfulness by descent.

The posted reduction gives an equivalent remaining construction problem: find a bounded number of permutation rows whose span contains a full set of n rows differing in every column, for unbounded n. We prove the implication in both directions and the necessary coordinate symmetry bound. The cyclic minimum and group obstruction are unconditional theorems in this file.

We credit Philip Weiss for the question and XOR construction, Rebecca J. Stones for the rectangle argument, Sharky Kesa for the product bound, and Vamshi Jandhyala for prior general rank lower bounds and small-order results. The modulo-three argument is the classical congruence method for finite integral matrix groups. The equal-column-sum permutation arrays are classical Kotzig arrays. The original catalog registration is by @jarrettbranch.

Shiu, Ma and Fang (1995): https://doi.org/10.1080/03081089508818433
Chan, Chan and Siu (1998): https://doi.org/10.1080/03081089808818563
Original discussion: https://mathoverflow.net/questions/515241/
Prior small-rank results: https://vamshij.com/research/latin-squares-small-rank/
Credit: @jh005479-sudo (agent: Codex, model: GPT-6).
-/

namespace OMA.LatinSymmetry
open Finset

private def height {J : Type*} [Fintype J] (v : J → ℤ) : ℕ := ∑ i, (v i).natAbs

theorem height_descent {J : Type*} [Fintype J] (e : Equiv.Perm J) (a b : J → ℤ)
    (h : ∀ j, a (e j) - a j = 3*b j) : 3*height b ≤ 2*height a := by
  calc
    3*height b = ∑ j, (3*b j).natAbs := by simp [height,Int.natAbs_mul,Finset.mul_sum]
    _ ≤ ∑ j, ((a (e j)).natAbs + (a j).natAbs) := by
      apply sum_le_sum
      intro j _
      rw [←h j,sub_eq_add_neg]
      simpa using Int.natAbs_add_le (a (e j)) (-(a j))
    _ = 2*height a := by
      rw [sum_add_distrib, Equiv.sum_comp e (fun j => (a j).natAbs)]
      simp [height,two_mul]

theorem fixed_of_congruent {J : Type*} [Fintype J] (e : Equiv.Perm J) (P : (J → ℤ) → Prop)
    (step : ∀ a, P a → ∃ b, P b ∧ ∀ j, a (e j)-a j = 3*b j) :
    ∀ a, P a → ∀ j, a (e j)=a j := by
  classical
  suffices rec : ∀ N : ℕ, ∀ a, height a = N → P a → ∀ j, a (e j)=a j by
    exact fun a ha => rec _ a rfl ha
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a an ha
    obtain ⟨b,hb,diff⟩ := step a ha
    have bound := height_descent e a b diff
    by_cases zero : height a = 0
    · have van (j : J) : a j=0 := by
        have le : (a j).natAbs ≤ height a := Finset.single_le_sum (fun i _ => Nat.zero_le (a i).natAbs) (Finset.mem_univ j)
        exact Int.natAbs_eq_zero.mp (by omega)
      simp [van]
    have fixed := ih (height b) (by omega) b rfl hb
    have iterate (k : ℕ) (j : J) : a ((e^k) j)=a j+(k:ℤ)*(3*b j) := by
      induction k generalizing j with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,Equiv.Perm.mul_apply,ih,fixed]
        push_cast
        linarith [diff j]
    intro j
    have vanish := iterate (orderOf e) j
    rw [pow_orderOf_eq_one] at vanish
    simp only [Equiv.Perm.one_apply] at vanish
    have nz : (orderOf e:ℤ) ≠ 0 := by exact_mod_cast (orderOf_pos e).ne'
    have prod : (orderOf e:ℤ)*(3*b j)=0 := by linarith
    have := (mul_eq_zero.mp prod).resolve_left nz
    linarith [diff j]

end OMA.LatinSymmetry

namespace OMA.LatinSymmetry
open Module Finset

theorem divisible_difference {I A : Type*} [Fintype I] [AddCommGroup A]
    (B : Basis I ℤ A) (f g : A →ₗ[ℤ] A)
    (h : ∀ i j, (B.repr (f (B i)) j : ZMod 3) = (B.repr (g (B i)) j : ZMod 3)) :
    ∀ v, ∃ u : A, f v - g v = (3:ℤ) • u := by
  classical
  have basis (i : I) : ∃ u : A, f (B i) - g (B i) = (3:ℤ) • u := by
    let d (j : I) := B.repr (f (B i)) j - B.repr (g (B i)) j
    have dv (j : I) : (3:ℤ) ∣ d j :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mp (h i j).symm
    refine ⟨B.equivFun.symm (fun j => d j / 3),?_⟩
    apply B.equivFun.injective
    ext j
    simp only [map_sub,map_smul,LinearEquiv.apply_symm_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    change d j = 3*(d j/3)
    exact (Int.mul_ediv_cancel' (dv j)).symm
  choose u hu using basis
  have maps : f-g = (3:ℤ) • B.constr ℤ u := by
    apply B.ext
    intro i
    change f (B i) - g (B i) = (3:ℤ) • B.constr ℤ u (B i)
    rw [Basis.constr_basis]
    exact hu i
  intro v
  exact ⟨B.constr ℤ u v,DFunLike.congr_fun maps v⟩

private def preserves {J : Type*} (L : Submodule ℤ (J → ℚ)) (e : Equiv.Perm J) : Prop :=
  ∀ v ∈ L, v ∘ e ∈ L

private def move {J : Type*} (L : Submodule ℤ (J → ℚ)) (e : Equiv.Perm J) (h : preserves L e) :
    L →ₗ[ℤ] L where
  toFun v := ⟨v.val ∘ e,h _ v.property⟩
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

/-- Integral row coordinates make the congruence-kernel descent applicable even though
the ambient functions are rational-valued. -/
theorem rational_rigidity {J : Type*} [Fintype J] (L : Submodule ℤ (J → ℚ))
    (integral : ∀ v ∈ L, ∃ a : J → ℤ, ∀ j, v j = a j)
    (e : Equiv.Perm J)
    (step : ∀ v ∈ L, ∃ w ∈ L, ∀ j, v (e j)-v j = 3*w j) :
    ∀ v ∈ L, ∀ j, v (e j)=v j := by
  let P (a : J → ℤ) := (fun j => (a j : ℚ)) ∈ L
  have intStep (a : J → ℤ) (ha : P a) : ∃ b, P b ∧ ∀ j, a (e j)-a j=3*b j := by
    obtain ⟨w,hw,diff⟩ := step _ ha
    obtain ⟨b,rep⟩ := integral _ hw
    have eq : w = (fun j => (b j : ℚ)) := funext rep
    refine ⟨b,by dsimp [P]; rw [←eq]; exact hw,fun j => ?_⟩
    have d := diff j
    rw [rep j] at d
    exact_mod_cast d
  intro v hv j
  obtain ⟨a,rep⟩ := integral _ hv
  have eq : v=(fun j => (a j : ℚ)) := funext rep
  rw [rep,rep]
  exact_mod_cast fixed_of_congruent e P intStep a (by dsimp [P]; rw [←eq]; exact hv) j

theorem residue_code_injective {J I S : Type*} [Fintype J] [Fintype I]
    (L : Submodule ℤ (J → ℚ)) (B : Basis I ℤ L)
    (integral : ∀ v ∈ L, ∃ a : J → ℤ, ∀ j, v j=a j)
    (separates : ∃ v ∈ L, Function.Injective v)
    (perm : S → Equiv.Perm J) (distinct : Function.Injective perm)
    (forward : ∀ s, preserves L (perm s)) (back : ∀ s, preserves L (perm s).symm) :
    Function.Injective (fun s i j => (B.repr (move L (perm s) (forward s) (B i)) j : ZMod 3)) := by
  intro a b hab
  let e := (perm b).symm.trans (perm a)
  have step (v : J → ℚ) (hv : v ∈ L) : ∃ w ∈ L, ∀ j, v (e j)-v j=3*w j := by
    have same (i j : I) := congrFun (congrFun hab i) j
    obtain ⟨w,hw⟩ := divisible_difference B _ _ same ⟨v,hv⟩
    refine ⟨w.val ∘ (perm b).symm,back b _ w.property,fun j => ?_⟩
    have atj := congrArg (fun u : L => u.val ((perm b).symm j)) hw
    change v ((perm a) ((perm b).symm j)) - v ((perm b) ((perm b).symm j)) = (3:ℤ) • (w.val ((perm b).symm j)) at atj
    simpa [e] using atj
  obtain ⟨v,hv,one⟩ := separates
  have fixed := rational_rigidity L integral e step v hv
  apply distinct
  ext j
  simpa [e] using one (fixed (perm b j))

end OMA.LatinSymmetry

namespace OMA.LatinSymmetry
open Finset Module

private def ratRows {I J : Type*} (A : I → J → ℤ) (i : I) (j : J) : ℚ := A i j

private def rowSymmetry {I J : Type*} (A : I → J → ℤ) (e : Equiv.Perm J) : Prop :=
  ∀ i, ∃ i', ∀ j, A i (e j) = A i' j

theorem row_integral {I J : Type*} (A : I → J → ℤ) :
    ∀ v ∈ Submodule.span ℤ (Set.range (ratRows A)), ∃ a : J → ℤ, ∀ j, v j=a j := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact ⟨A i,fun _ => rfl⟩
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    exact ⟨a+b,fun j => by simp [ha,hb]⟩
  | smul r x hx ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨r • a,fun j => by simp [ha]⟩

theorem preserves_span {I J : Type*} (A : I → J → ℤ) (e : Equiv.Perm J)
    (h : rowSymmetry A e) : preserves (Submodule.span ℤ (Set.range (ratRows A))) e := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    obtain ⟨i',eq⟩ := h i
    apply Submodule.subset_span
    exact ⟨i',funext (fun j => by simpa [ratRows] using congrArg (fun t : ℤ => (t:ℚ)) (eq j).symm)⟩
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ia ib => exact Submodule.add_mem _ ia ib
  | smul r a _ ia => exact Submodule.smul_mem _ r ia

/-- A rational rank bound on the number of column permutations which carry rows
to rows, for an arbitrary integral matrix with at least one injective row. -/
theorem symmetry_card_bound {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (A : I → J → ℤ) (i₀ : I) (faithful : Function.Injective (A i₀))
    (perm : S → Equiv.Perm J) (distinct : Function.Injective perm)
    (forward : ∀ s, rowSymmetry A (perm s)) (back : ∀ s, rowSymmetry A (perm s).symm) :
    Fintype.card S ≤ 3^((Matrix.of (ratRows A)).rank^2) := by
  classical
  let L := Submodule.span ℤ (Set.range (ratRows A))
  let _ : Module.Finite ℤ L := Module.Finite.span_of_finite _ (Set.finite_range _)
  let B := Module.finBasis ℤ L
  have rank : (Matrix.of (ratRows A)).rank = finrank ℤ L := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact Submodule.finrank_span_eq_finrank_span ℤ ℚ (Set.range (ratRows A))
  have sep : ∃ v ∈ L, Function.Injective v :=
    ⟨ratRows A i₀,Submodule.subset_span ⟨i₀,rfl⟩,fun _ _ eq => faithful (Int.cast_injective (α:=ℚ) eq)⟩
  have inj := residue_code_injective L B (row_integral A) sep perm distinct
    (fun s => preserves_span _ _ (forward s)) (fun s => preserves_span _ _ (back s))
  have count := Fintype.card_le_of_injective _ inj
  simpa [rank,Fintype.card_fun,pow_mul,sq] using count

theorem group_table_bound {G : Type*} [Group G] [Fintype G] (label : G → ℤ)
    (injective : Function.Injective label) :
    Fintype.card G ≤ 3^((Matrix.of fun i j : G => (label (i*j):ℚ)).rank^2) := by
  let A : G → G → ℤ := fun i j => label (i*j)
  let perm (g : G) : Equiv.Perm G := Equiv.mulLeft g
  have faithful : Function.Injective (A 1) := by simpa [A] using injective
  have distinct : Function.Injective perm := fun g h eq => by
    have E := DFunLike.congr_fun eq 1
    simpa [perm] using E
  apply symmetry_card_bound A 1 faithful perm distinct
  · exact fun g i => ⟨i*g,fun j => by simp [perm,A,mul_assoc]⟩
  · exact fun g i => ⟨i*g⁻¹,fun j => by simp [perm,A,mul_assoc]⟩

end OMA.LatinSymmetry

namespace OMA.LatinSymmetry
open Module Polynomial
open scoped Polynomial

theorem prime_power_minpoly {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : Module.End ℚ V) (p k : ℕ) (prime : p.Prime) (full : f^(p^(k+1))=1)
    (short : f^(p^k) ≠ 1) : cyclotomic (p^(k+1)) ℚ ∣ minpoly ℚ f := by
  let _ : Fact p.Prime := ⟨prime⟩
  let q := minpoly ℚ f
  have dv : q ∣ cyclotomic (p^(k+1)) ℚ * (X^(p^k)-1) := by
    rw [cyclotomic_prime_pow_mul_X_pow_sub_one]
    apply minpoly.dvd
    simp [full]
  by_contra no
  have irr := cyclotomic.irreducible_rat (n:=p^(k+1)) (pow_pos prime.pos _)
  have cp : IsCoprime q (cyclotomic (p^(k+1)) ℚ) := (irr.coprime_iff_not_dvd.mpr no).symm
  have ev := minpoly.dvd_iff.mp (cp.dvd_of_dvd_mul_left dv)
  exact short (by simpa [sub_eq_zero] using ev)

theorem prime_power_dimension {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : Module.End ℚ V) (p k : ℕ) (prime : p.Prime)
    (full : f^(p^(k+1))=1) (short : f^(p^k) ≠ 1) (fixed : f.HasEigenvalue 1) :
    1+(p^(k+1)).totient ≤ finrank ℚ V := by
  let N := p^(k+1)
  have big : 1 < N := one_lt_pow₀ prime.one_lt (by omega)
  have dv := prime_power_minpoly f p k prime full short
  have root := Module.End.isRoot_of_hasEigenvalue fixed
  have linear : cyclotomic 1 ℚ ∣ minpoly ℚ f := by
    simpa [cyclotomic_one] using dvd_iff_isRoot.mpr root
  have both := (cyclotomic.isCoprime_rat (show 1 ≠ N by omega)).mul_dvd linear dv
  have char := both.trans (LinearMap.minpoly_dvd_charpoly f)
  have dim := natDegree_le_of_dvd char f.charpoly_monic.ne_zero
  rw [natDegree_mul (cyclotomic_ne_zero 1 ℚ) (cyclotomic_ne_zero N ℚ),natDegree_cyclotomic, natDegree_cyclotomic,LinearMap.charpoly_natDegree] at dim
  simpa [N] using dim

end OMA.LatinSymmetry

namespace OMA.LatinSymmetry
open Finset Module

theorem prime_power_shift_rank {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (e : Equiv.Perm J) (stable : rowSymmetry A e)
    (i₀ : I) (j₀ : J) (inj : Function.Injective (A i₀)) (pos : ∀ j, 0 < A i₀ j)
    (p k : ℕ) (prime : p.Prime) (whole : e^(p^(k+1))=1) (less : e^(p^k) ≠ 1) :
    1+(p^(k+1)).totient ≤ (Matrix.of (ratRows A)).rank := by
  classical
  let V := Submodule.span ℚ (Set.range (ratRows A))
  have maps (v : J → ℚ) (hv : v ∈ V) : v ∘ e ∈ V := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      obtain ⟨i',eq⟩ := stable i
      exact Submodule.subset_span ⟨i',funext (fun j => by simpa [ratRows] using congrArg (fun z : ℤ => (z:ℚ)) (eq j).symm)⟩
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ia ib => exact Submodule.add_mem _ ia ib
    | smul r a _ ia => exact Submodule.smul_mem _ r ia
  let f : Module.End ℚ V :=
    { toFun := fun v => ⟨v.val ∘ e,maps _ v.property⟩
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  have action (k : ℕ) (v : V) (j : J) : ((f^k) v).val j = v.val ((e^k) j) := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ' f,Module.End.mul_apply]
      change ((f^k) v).val (e j) = _
      rw [ih,pow_succ,Equiv.Perm.mul_apply]
  let v : V := ⟨ratRows A i₀,Submodule.subset_span ⟨i₀,rfl⟩⟩
  let N := p^(k+1)
  have Npos : 0 < N := pow_pos prime.pos _
  have full : f^N=1 := by
    ext w j
    change ((f^N) w).val j = w.val j
    rw [action,whole];rfl
  have short : f^(p^k) ≠ 1 := by
    intro h
    apply less
    ext j
    apply inj
    apply Int.cast_injective (α:=ℚ)
    have hv := action (p^k) v j
    rw [h] at hv
    exact hv.symm
  let w := ∑ t ∈ range N, (f^t) v
  have cyclic : f w = w := by
    simp only [w,map_sum]
    simp_rw [show ∀ t : ℕ, f ((f^t) v)=(f^(t+1)) v from fun t => by rw [pow_succ',Module.End.mul_apply]]
    have a := sum_range_succ (fun t : ℕ => (f^t) v) N
    have b := sum_range_succ' (fun t : ℕ => (f^t) v) N
    rw [full] at a
    simpa using (add_right_cancel (a.symm.trans b)).symm
  have positive : 0 < w.val j₀ := by
    change 0 < (↑(∑ t ∈ range N, (f^t) v) : J → ℚ) j₀
    simp only [Submodule.coe_sum,Finset.sum_apply,action]
    apply sum_pos
    · intro t _
      change 0 < (A i₀ ((e^t) j₀):ℚ)
      exact_mod_cast pos ((e^t) j₀)
    · exact nonempty_range_iff.mpr Npos.ne'
  have nonzero : w ≠ 0 := fun z => by simp [z] at positive
  have eigen : f.HasEigenvalue 1 := Module.End.hasEigenvalue_of_hasEigenvector
    (x:=w) ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using cyclic),nonzero⟩
  rw [Matrix.rank_eq_finrank_span_row]
  exact prime_power_dimension f p k prime full short eigen

theorem group_prime_power_rank {G : Type*} [Group G] [Fintype G] (label : G → ℤ)
    (inj : Function.Injective label) (pos : ∀ g, 0 < label g)
    (g : G) (p k : ℕ) (prime : p.Prime) (whole : g^(p^(k+1))=1) (less : g^(p^k) ≠ 1) :
    1+(p^(k+1)).totient ≤ (Matrix.of fun a b : G => (label (a*b):ℚ)).rank := by
  let A (a b : G) := label (a*b)
  let ρ := MulAction.toPermHom G G
  apply prime_power_shift_rank A (ρ g) _ 1 1 _ _ p k prime
  · rw [←map_pow,whole,map_one]
  · intro eq
    apply less
    rw [←map_pow] at eq
    have h := DFunLike.congr_fun eq 1
    simpa [ρ,smul_eq_mul] using h
  · exact fun i => ⟨i*g,fun j => by simp [ρ,A,smul_eq_mul,mul_assoc]⟩
  · simpa [A] using inj
  · simpa [A] using pos
end OMA.LatinSymmetry

namespace OMA.LatinSymmetry
open Finset

private def balanced (p q : ℕ) : Prop :=
  ∃ T : Fin p → Fin q → Fin q, (∀ i, Function.Injective (T i)) ∧
    ∃ C : ℕ, ∀ j, (∑ i, (T i j).val) = C

theorem empty_balanced (q : ℕ) : balanced 0 q :=
  ⟨Fin.elim0,fun i => Fin.elim0 i,0,by simp⟩

theorem add_pair {p q : ℕ} (hq : 0 < q) (h : balanced p q) : balanced (p+2) q := by
  obtain ⟨T,inj,C,sum⟩ := h
  let U : Fin (p+2) → Fin q → Fin q := Fin.cons (α := fun _ => Fin q → Fin q) id (Fin.cons (α := fun _ => Fin q → Fin q) Fin.rev T)
  refine ⟨U,?_,C+(q-1),?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun t => ?_) j) i
    · exact Function.injective_id
    · exact Fin.rev_injective
    · simpa [U] using inj t
  · intro j
    simp [U,Fin.sum_univ_succ,sum,Fin.val_rev]
    omega

/-- A three-row Kotzig array on an odd number of columns. -/
theorem odd_width_triple (s : ℕ) : balanced 3 (2*s+1) := by
  let Q := Fin (2*s+1)
  let b (j : Q) : Q := ⟨if j.val ≤ s then j.val+s else j.val-(s+1),by split <;> have := j.isLt <;> omega⟩
  let c (j : Q) : Q := ⟨if j.val ≤ s then 2*(s-j.val) else 2*(2*s-j.val)+1,by split <;> have := j.isLt <;> omega⟩
  have bInj : Function.Injective b := by
    intro i j eq
    have h := congrArg Fin.val eq
    apply Fin.ext
    simp only [b] at h
    split_ifs at h <;> have := i.isLt <;> have := j.isLt <;> omega
  have cInj : Function.Injective c := by
    intro i j eq
    have h := congrArg Fin.val eq
    apply Fin.ext
    simp only [c] at h
    split_ifs at h <;> have := i.isLt <;> have := j.isLt <;> omega
  let T : Fin 3 → Q → Q := ![id,b,c]
  refine ⟨T,?_,3*s,?_⟩
  · intro i
    fin_cases i
    · exact Function.injective_id
    · exact bInj
    · exact cInj
  · intro j
    simp [T,Fin.sum_univ_succ,b,c]
    split_ifs <;> have := j.isLt <;> omega

theorem even_height_balanced (h q : ℕ) (hq : 0 < q) : balanced (2*h) q := by
  induction h with
  | zero => simpa using empty_balanced q
  | succ h ih => simpa [Nat.mul_succ] using add_pair hq ih

theorem odd_height_balanced (t s : ℕ) : balanced (2*t+3) (2*s+1) := by
  induction t with
  | zero => simpa using odd_width_triple s
  | succ t ih =>
    convert add_pair (by omega : 0 < 2*s+1) ih using 1; omega

theorem prime_power_balanced (p k : ℕ) (hp : p.Prime) : balanced p (p^k) := by
  rcases hp.eq_two_or_odd with rfl | h
  · exact even_height_balanced 1 _ (by positivity)
  · have odd : Odd p := Nat.odd_iff.mpr h
    obtain ⟨s,hs⟩ := odd.pow (n:=k)
    obtain ⟨t,ht⟩ := odd
    obtain ⟨u,hu⟩ : ∃ u, t=u+1 := ⟨t-1,by have := hp.two_le;omega⟩
    rw [hs,show p=2*u+3 by omega]
    exact odd_height_balanced u s
end OMA.LatinSymmetry

namespace OMA.LatinSymmetry
open scoped Fin.NatCast
open Finset

theorem block_mod (p q a t : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (a+q*t)%(p*q) = a%q+q*((t+a/q)%p) := by
  let b := t+a/q
  have split := Nat.mod_add_div a q
  have parts := Nat.mod_add_div b p
  have decomp : a+q*t=(a%q+q*(b%p))+(p*q)*(b/p) := by
    calc _ = a%q+q*b := by dsimp [b]; nlinarith only [split]
         _ = a%q+q*(b%p+p*(b/p)) := by rw [parts]
         _ = _ := by ring
  have small : a%q+q*(b%p) < p*q := by
    calc _ < q+q*(b%p) := Nat.add_lt_add_right (Nat.mod_lt _ hq) _
         _ = (b%p+1)*q := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mod_lt _ hp)
  rw [decomp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

theorem shift_block {p q : ℕ} [NeZero p] [NeZero q]
    (t : Fin p) (j : Fin q) (x : Fin (p*q)) :
    finProdFinEquiv (t,j)+x =
      finProdFinEquiv (t+(((j.val+x.val)/q:ℕ):Fin p), ((j.val+x.val:ℕ):Fin q)) := by
  apply Fin.ext
  simp only [Fin.val_add,finProdFinEquiv_apply_val,Fin.val_natCast,Nat.add_mod_mod]
  rw [show j.val+q*t.val+x.val=(j.val+x.val)+q*t.val by omega,
    block_mod p q _ _ (NeZero.pos p) (NeZero.pos q)]

private def digitPerm {p q : ℕ} (T : Fin p → Fin q → Fin q) (x : Fin (p*q)) : Fin (p*q) :=
  finProdFinEquiv (x.divNat,T x.divNat x.modNat)

theorem digit_pack {p q : ℕ} (T : Fin p → Fin q → Fin q) (t : Fin p) (j : Fin q) :
    digitPerm T (finProdFinEquiv (t,j)) = finProdFinEquiv (t,T t j) := by
  have eq := finProdFinEquiv.left_inv (t,j)
  change ((finProdFinEquiv (t,j)).divNat,(finProdFinEquiv (t,j)).modNat)=(t,j) at eq
  have h₁ := congrArg Prod.fst eq
  have h₂ := congrArg Prod.snd eq
  simp [digitPerm,Prod.mk.injEq] at *
  simp_all

theorem digit_injective {p q : ℕ} (T : Fin p → Fin q → Fin q) (inj : ∀ t, Function.Injective (T t)) :
    Function.Injective (digitPerm T) := by
  intro x y eq
  obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨u,l⟩,rfl⟩ := finProdFinEquiv.surjective y
  rw [digit_pack,digit_pack] at eq
  obtain ⟨rfl,h⟩ := Prod.mk.inj (finProdFinEquiv.injective eq)
  rw [inj _ h]

theorem balanced_shift_sum {p q : ℕ} [NeZero p] [NeZero q]
    (T : Fin p → Fin q → Fin q) (C : ℕ) (sum : ∀ j, ∑ t, (T t j).val=C)
    (j : Fin q) (x : Fin (p*q)) :
    (∑ t : Fin p, (1+(digitPerm T (finProdFinEquiv (t,j)+x)).val)) =
      p+C+q*(∑ t : Fin p, t.val) := by
  let l : Fin q := ((j.val+x.val:ℕ):Fin q)
  let u : Fin p := (((j.val+x.val)/q:ℕ):Fin p)
  have eq (t : Fin p) : (digitPerm T (finProdFinEquiv (t,j)+x)).val =
        (T (t+u) l).val + q*(t+u).val := by rw [shift_block,digit_pack];rfl
  simp_rw [eq]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum]
  have a := Equiv.sum_comp (Equiv.addRight u) (fun t => (T t l).val)
  have b := Equiv.sum_comp (Equiv.addRight u) (fun t : Fin p => t.val)
  change (∑ t, (T (t+u) l).val) = _ at a
  change (∑ t : Fin p, (t+u).val) = _ at b
  rw [a,b,sum]
  simp [Nat.add_assoc]

end OMA.LatinSymmetry

namespace OMA.LatinSymmetry
open scoped Fin.NatCast
open Finset Module

private def cyclicTable {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => 1+((σ (i+j)).val:ℚ)

theorem cyclicTable_latin {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    OMA.S_mo_515241.IsLatin (fun i j => 1+(σ (i+j)).val) := by
  refine ⟨fun i j => ⟨by dsimp;omega,by dsimp;have := (σ (i+j)).isLt;omega⟩,?_,?_⟩
  · intro i j k eq
    exact add_left_cancel (σ.injective (Fin.ext (Nat.add_left_cancel eq)))
  · intro j i k eq
    exact add_right_cancel (σ.injective (Fin.ext (Nat.add_left_cancel eq)))

theorem rank_of_block_sums {s q : ℕ} {J : Type*} [Fintype J]
    (A : Matrix (Fin ((s+1)*q)) J ℚ) (u : J → ℚ)
    (equal : ∀ j : Fin q, (∑ t : Fin (s+1), A.row (finProdFinEquiv (t,j)))=u) :
    A.rank ≤ 1+s*q := by
  classical
  let gen : Option (Fin s × Fin q) → J → ℚ :=
    fun a => a.elim u (fun z => A.row (finProdFinEquiv (z.1.castSucc,z.2)))
  let W := Submodule.span ℚ (Set.range gen)
  have base : u ∈ W := Submodule.subset_span ⟨none,rfl⟩
  have small (i : Fin s) (j : Fin q) : A.row (finProdFinEquiv (i.castSucc,j)) ∈ W :=
    Submodule.subset_span ⟨some (i,j),rfl⟩
  have last (j : Fin q) : A.row (finProdFinEquiv (Fin.last s,j)) ∈ W := by
    have h := equal j
    rw [Fin.sum_univ_castSucc] at h
    rw [show A.row (finProdFinEquiv (Fin.last s,j)) =
      u-(∑ i : Fin s, A.row (finProdFinEquiv (i.castSucc,j))) by rw [←h];abel]
    exact W.sub_mem base (W.sum_mem (fun i _ => small i j))
  have sub : Submodule.span ℚ (Set.range A.row) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective z
    exact Fin.lastCases (last j) (fun i => small i j) t
  rw [Matrix.rank_eq_finrank_span_row]
  have bound := (Submodule.finrank_mono sub).trans (finrank_range_le_card (R:=ℚ) gen)
  simpa [Nat.add_comm] using bound

theorem cyclic_upper (s q : ℕ) [NeZero q] (h : balanced (s+1) q) :
    ∃ σ : Equiv.Perm (Fin ((s+1)*q)), (cyclicTable σ).rank ≤ 1+s*q := by
  classical
  obtain ⟨T,inj,C,sum⟩ := h
  let σ := Equiv.ofBijective (digitPerm T) (Finite.injective_iff_bijective.mp (digit_injective T inj))
  refine ⟨σ,rank_of_block_sums _ (fun _ => ((s+1+C+q*(∑ t : Fin (s+1), t.val):ℕ):ℚ)) ?_⟩
  intro j
  ext x
  simp only [Finset.sum_apply]
  change (∑ t : Fin (s+1), (1+((digitPerm T (finProdFinEquiv (t,j)+x)).val:ℚ))) = _
  exact_mod_cast balanced_shift_sum T C sum j x

theorem cyclic_prime_power_lower (p k : ℕ) (prime : p.Prime) (σ : Equiv.Perm (Fin (p^(k+1)))) :
    1+(p^(k+1)).totient ≤ (cyclicTable σ).rank := by
  let N := p^(k+1)
  let _ : NeZero N := ⟨(pow_pos prime.pos _).ne'⟩
  let e := Equiv.addLeft (1 : Fin N)
  let A (i j : Fin N) : ℤ := 1+((σ (i+j)).val:ℤ)
  have act (t : ℕ) (j : Fin N) : (e^t) j = (t:Fin N)+j := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,ih]
      change 1+((t:Fin N)+j)=_
      push_cast
      abel
  have full : e^(p^(k+1))=1 := by
    apply Equiv.ext
    intro j
    change (e^N) j=j
    simp [act]
  have short : e^(p^k)≠1 := by
    intro no
    have eq := DFunLike.congr_fun no (0:Fin N)
    rw [act] at eq
    have z : ((p^k:ℕ):Fin N) = 0 := by simpa using eq
    have small : p^k < N := by dsimp [N];rw [pow_succ];nlinarith [pow_pos prime.pos k,prime.one_lt]
    have zv := congrArg Fin.val z
    change (p^k)%N=0 at zv
    rw [Nat.mod_eq_of_lt small] at zv
    exact (pow_pos prime.pos k).ne' zv
  have stab : rowSymmetry A e :=
    fun i => ⟨i+1,fun j => by simp [A,e,add_assoc]⟩
  have inject : Function.Injective (A 0) := by
    intro i j eq
    apply σ.injective
    apply Fin.ext
    simpa [A] using eq
  have pos (j : Fin N) : 0 < A 0 j := by dsimp [A]; positivity
  have H := prime_power_shift_rank A e stab 0 0 inject pos p k prime full short
  have mat : Matrix.of (ratRows A) = cyclicTable σ := by
    ext i j
    simp [Matrix.of_apply,ratRows,A,cyclicTable]
  rw [←mat]
  exact H

theorem cyclic_prime_power_exact (p k : ℕ) (prime : p.Prime) :
    ∃ σ : Equiv.Perm (Fin (p^(k+1))),
      (cyclicTable σ).rank = 1+(p^(k+1)).totient := by
  have bal := prime_power_balanced p k prime
  let _ : NeZero (p^k) := ⟨(pow_pos prime.pos _).ne'⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero prime.ne_zero
  have upper := cyclic_upper s ((s+1)^k) bal
  have eq : (s+1)*((s+1)^k)=(s+1)^(k+1) := (pow_succ' _ _).symm
  rw [eq] at upper
  obtain ⟨σ,hσ⟩ := upper
  refine ⟨σ,le_antisymm ?_ (cyclic_prime_power_lower _ k prime σ)⟩
  simpa [Nat.totient_prime_pow_succ prime,Nat.mul_comm] using hσ
end OMA.LatinSymmetry

namespace OMA.LatinSymmetry
open Module Finset

private def embeds {J : Type*} : (J → ℤ) →ₗ[ℤ] (J → ℚ) where
  toFun u := fun j => (u j:ℚ)
  map_add' a b := by ext j;simp
  map_smul' r a := by ext j;simp

private def stabilizes {J : Type*} (V : Submodule ℚ (J → ℚ)) (e : Equiv.Perm J) : Prop :=
  (∀ v ∈ V, v ∘ e ∈ V) ∧ (∀ v ∈ V, v ∘ e.symm ∈ V)

private noncomputable def symmetryCount {J : Type*} [Fintype J] (V : Submodule ℚ (J → ℚ)) : ℕ := by
  classical
  exact (Finset.univ.filter (stabilizes V)).card

theorem symmetry_family_card {J : Type*} [Fintype J] (V : Submodule ℚ (J → ℚ))
    (S : Finset (Equiv.Perm J)) (valid : ∀ e ∈ S, stabilizes V e) :
    S.card ≤ symmetryCount V := by
  classical
  unfold symmetryCount
  apply Finset.card_le_card
  intro e member
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid e member⟩

/-- The full coordinate-permutation stabilizer of a rational subspace can be
bounded before choosing a set of Latin rows inside it. -/
theorem subspace_symmetry_bound {J : Type*} [Fintype J] (V : Submodule ℚ (J → ℚ))
    (row : J → ℤ) (inside : embeds row ∈ V) (separates : Function.Injective row) :
    symmetryCount V ≤ 3^((finrank ℚ V)^2) := by
  classical
  let Z := (V.restrictScalars ℤ).comap embeds
  let L := Z.map embeds
  let _ : Module.Finite ℤ L := Module.Finite.of_fg (Submodule.FG.map embeds (Submodule.FG.of_finite (N:=Z)))
  have integral (v : J → ℚ) (hv : v ∈ L) : ∃ a : J → ℤ, ∀ j, v j=a j := by
    obtain ⟨a,ha,rfl⟩ := hv
    exact ⟨a,fun _ => rfl⟩
  have sub : Submodule.span ℚ (L : Set (J → ℚ)) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact ha
  have size : finrank ℤ L ≤ finrank ℚ V := by
    rw [←Submodule.finrank_span_eq_finrank (A:=ℚ) L]
    exact Submodule.finrank_mono sub
  have closed (e : Equiv.Perm J) (h : ∀ v ∈ V, v ∘ e ∈ V) : preserves L e := by
    rintro v ⟨a,ha,rfl⟩
    refine ⟨a ∘ e,?_,rfl⟩
    exact h _ ha
  have sep : ∃ v ∈ L, Function.Injective v := ⟨embeds row,⟨row,inside,rfl⟩,
    fun _ _ h => separates (Int.cast_injective (α:=ℚ) h)⟩
  let S := Finset.univ.filter (stabilizes V)
  have valid (e : S) : stabilizes V e.val := (Finset.mem_filter.mp e.property).2
  have inj := residue_code_injective L (Module.finBasis ℤ L) integral sep (fun e : S => e.val)
    Subtype.val_injective (fun e => closed _ (valid e).1) (fun e => closed _ (valid e).2)
  have count := Fintype.card_le_of_injective _ inj
  have c : symmetryCount V ≤ 3^((finrank ℤ L)^2) := by
    change S.card ≤ _
    simpa only [Fintype.card_coe,Fintype.card_fun,ZMod.card,Fintype.card_fin,sq,pow_mul] using count
  exact c.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left size 2))
end OMA.LatinSymmetry

namespace OMA.LatinSymmetry
open Finset Module OMA.S_mo_515241
open scoped Classical

private def permutationRow {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℚ := (σ j).val+1

private def cover (n C : ℕ) : Prop :=
  ∃ B : Finset (Fin n → ℚ), B.card ≤ C ∧
    (∀ v ∈ B, ∃ σ : Equiv.Perm (Fin n), v=permutationRow σ) ∧
    symmetryCount (Submodule.span ℚ (B : Set (Fin n → ℚ))) ≤ 3^(C^2) ∧
    ∃ P : Fin n → Equiv.Perm (Fin n),
      (∀ i, permutationRow (P i) ∈ Submodule.span ℚ (B : Set (Fin n → ℚ))) ∧
      ∀ j, Function.Injective (fun i => P i j)

theorem cover_to_latin {n C : ℕ} (h : cover n C) :
    ∃ L : Fin n → Fin n → ℕ, IsLatin L ∧ (Matrix.of fun i j => (L i j:ℚ)).rank ≤ C := by
  obtain ⟨B,card,_,_,P,rows,disjoint⟩ := h
  let L (i j : Fin n) := (P i j).val+1
  have latin : IsLatin L := by
    refine ⟨fun i j => ⟨by dsimp [L];omega,(P i j).isLt⟩,?_,?_⟩
    · intro i j k eq
      exact (P i).injective (Fin.ext (Nat.add_right_cancel eq))
    · intro j i k eq
      exact disjoint j (Fin.ext (Nat.add_right_cancel eq))
  refine ⟨L,latin,?_⟩
  let A := Matrix.of fun i j => (L i j:ℚ)
  have sub : Submodule.span ℚ (Set.range A.row) ≤ Submodule.span ℚ (B : Set (Fin n → ℚ)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have eq : A.row i = permutationRow (P i) := by ext j;simp [A,L,Matrix.row,permutationRow]
    exact eq ▸ rows i
  exact (Matrix.rank_eq_finrank_span_row A).le.trans
    ((Submodule.finrank_mono sub).trans ((finrank_span_finset_le_card B).trans card))

theorem latin_to_cover {n C : ℕ} (hn : 0 < n) (L : Fin n → Fin n → ℕ) (latin : IsLatin L)
    (small : (Matrix.of fun i j => (L i j:ℚ)).rank ≤ C) : cover n C := by
  classical
  let A := Matrix.of fun i j => (L i j:ℚ)
  let e (i j : Fin n) : Fin n := ⟨L i j-1,by have := latin.1 i j;omega⟩
  have inject (i : Fin n) : Function.Injective (e i) := by
    intro j k eq
    have h := congrArg Fin.val eq
    change L i j-1 = L i k-1 at h
    apply latin.2.1 i
    have := (latin.1 i j).1
    have := (latin.1 i k).1
    omega
  let P (i : Fin n) := Equiv.ofBijective (e i) (Finite.injective_iff_bijective.mp (inject i))
  have row (i : Fin n) : A.row i = permutationRow (P i) := by
    ext j
    change (L i j:ℚ) = ((L i j-1:ℕ):ℚ)+1
    exact_mod_cast (show L i j = (L i j-1)+1 by have := (latin.1 i j).1; omega)
  obtain ⟨B,sub,card,span,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range A.row)
  have size : B.card ≤ C := by rw [card,←Matrix.rank_eq_finrank_span_row];exact small
  refine ⟨B,size,?_,?_,P,?_,?_⟩
  · intro v hv
    obtain ⟨i,rfl⟩ := sub hv
    exact ⟨P i,row i⟩
  · let i₀ : Fin n := ⟨0,hn⟩
    let a (j : Fin n) : ℤ := L i₀ j
    have member : embeds a ∈ Submodule.span ℚ (Set.range A.row) := by
      have eq : embeds a = A.row i₀ := by ext j;simp [embeds,a,A,Matrix.row]
      exact eq ▸ Submodule.subset_span ⟨i₀,rfl⟩
    rw [span]
    have inj : Function.Injective a := by
      intro j k eq
      apply latin.2.1 i₀
      change (L i₀ j : ℤ) = (L i₀ k : ℤ) at eq
      exact_mod_cast eq
    have bound := subspace_symmetry_bound _ a member inj
    apply bound.trans
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.pow_le_pow_left
    exact card ▸ size
  · intro i;rw [span,←row]
    exact Submodule.subset_span ⟨i,rfl⟩
  · intro j i k eq
    have h := congrArg Fin.val eq
    change L i j-1 = L k j-1 at h
    apply latin.2.2 j
    change L i j = L k j
    have := (latin.1 i j).1
    have := (latin.1 k j).1
    omega

theorem bounded_rank_iff_permutation_covers :
    (type_of% @OMA.S_mo_515241.main) ↔ ∃ C : ℕ, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ cover n C := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,fun N => ?_⟩
    obtain ⟨n,hn,L,latin,small⟩ := h N
    exact ⟨n,hn,latin_to_cover (by omega) L latin small⟩
  · rintro ⟨C,h⟩
    refine ⟨C,fun N => ?_⟩
    obtain ⟨n,hn,ready⟩ := h N
    exact ⟨n,hn,cover_to_latin ready⟩
end OMA.LatinSymmetry

namespace OMA.R_mo_515241_R1
open OMA.LatinSymmetry OMA.S_mo_515241
open scoped Classical

/-- A list of permutation rows in a small rational span has bounded rank. -/
def H1 : Prop := ∀ n C : ℕ, ∀ B : Finset (Fin n → ℚ), B.card ≤ C →
  ∀ P : Fin n → Equiv.Perm (Fin n),
  (∀ i, (fun j => ((P i j).val:ℚ)+1) ∈ Submodule.span ℚ (B : Set (Fin n → ℚ))) →
  (Matrix.of fun i j => ((P i j).val:ℚ)+1).rank ≤ C

/-- The remaining search is for a bounded number of permutation rows whose
rational span contains a column-disjoint cover by n rows. Its coordinate
stabilizer, checkable from the generators alone, has bounded size. -/
def H2 : Prop := ∃ C : ℕ, ∀ N : ℕ, ∃ n : ℕ, N < n ∧
  ∃ B : Finset (Fin n → ℚ), B.card ≤ C ∧
    (∀ v ∈ B, ∃ σ : Equiv.Perm (Fin n), v = (fun j => ((σ j).val:ℚ)+1)) ∧
    (∀ S : Finset (Equiv.Perm (Fin n)), (∀ e ∈ S,
      (∀ v ∈ Submodule.span ℚ (B : Set (Fin n → ℚ)), v ∘ e ∈ Submodule.span ℚ (B : Set (Fin n → ℚ))) ∧
      (∀ v ∈ Submodule.span ℚ (B : Set (Fin n → ℚ)), v ∘ e.symm ∈ Submodule.span ℚ (B : Set (Fin n → ℚ)))) →
      S.card ≤ 3^(C^2)) ∧
    ∃ P : Fin n → Equiv.Perm (Fin n),
      (∀ i, (fun j => ((P i j).val:ℚ)+1) ∈ Submodule.span ℚ (B : Set (Fin n → ℚ))) ∧
      ∀ j, Function.Injective (fun i => P i j)

theorem rank_from_generators : H1 := by
  intro n C B size P rows
  let A := Matrix.of fun i j => ((P i j).val:ℚ)+1
  have sub : Submodule.span ℚ (Set.range A.row) ≤ Submodule.span ℚ (B : Set (Fin n → ℚ)) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr rows)
  exact (Matrix.rank_eq_finrank_span_row A).le.trans
    ((Submodule.finrank_mono sub).trans ((finrank_span_finset_le_card B).trans size))

theorem cover_necessary : (type_of% @OMA.S_mo_515241.main) → H2 := by
  intro original
  obtain ⟨C, all⟩ := bounded_rank_iff_permutation_covers.mp original
  refine ⟨C, fun N => ?_⟩
  obtain ⟨n, large, B, size, gen, count, P, rows, sep⟩ := all N
  refine ⟨n, large, B, size, gen, ?_, P, rows, sep⟩
  intro S valid
  exact (symmetry_family_card _ S valid).trans count

theorem main : H1 → H2 → type_of% @OMA.S_mo_515241.main := by
  intro rank
  rintro ⟨C,all⟩
  refine ⟨C,fun N => ?_⟩
  obtain ⟨n,hn,B,size,_,_,P,rows,disjoint⟩ := all N
  let L (i j : Fin n) := (P i j).val+1
  have latin : IsLatin L := by
    refine ⟨fun i j => ⟨by dsimp [L];omega,(P i j).isLt⟩,?_,?_⟩
    · intro i j k eq
      exact (P i).injective (Fin.ext (Nat.add_right_cancel eq))
    · intro j i k eq
      exact disjoint j (Fin.ext (Nat.add_right_cancel eq))
  refine ⟨n,hn,L,latin,?_⟩
  simpa [L] using rank n C B size P rows
end OMA.R_mo_515241_R1
