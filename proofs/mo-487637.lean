import OMAStatements.S_mo_487637

/-!
# Involutions obstruct a fixed-point-free automorphism of PSL₂ with surjective Lang map

Moreno Invitti asks whether the two properties can coexist. We show directly
that every nonidentity involution is conjugate to the image of the quarter-turn
matrix, even in characteristic two. Surjectivity of the Lang map would then
give a fixed representative of this conjugacy class.

The catalogue statement credits Aryan-Poonacha with the negative answer.
Source: https://mathoverflow.net/questions/487637
-/

namespace OMA.ProjectiveInvolutions
open Matrix
variable {K : Type*} [Field K]
private abbrev SL (K : Type*) [Field K] := SpecialLinearGroup (Fin 2) K
private abbrev PSL (K : Type*) [Field K] := SL K ⧸ Subgroup.center (SL K)

private def rotation : SL K := ⟨!![0,-1;1,0], by simp [det_fin_two]⟩

theorem rotation_square : rotation (K:=K)^2 ∈ Subgroup.center (SL K) := by
  apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
  refine ⟨-1,by simp,?_⟩
  rw [pow_two, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation,mul_apply,Fin.sum_univ_two,scalar_apply]

theorem rotation_noncentral : rotation (K:=K) ∉ Subgroup.center (SL K) := by
  intro h
  obtain ⟨r,_,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
  have := congrFun (congrFun he 1) 0
  simp [rotation,scalar_apply] at this

theorem determinant_one (A : SL K) : A 0 0*A 1 1-A 0 1*A 1 0=1 := by
  exact (det_fin_two _).symm.trans A.property

theorem from_scalar_entries (A : SL K) (b : A 0 1=0) (c : A 1 0=0)
    (d : A 1 1=A 0 0) : A ∈ Subgroup.center (SL K) := by
  have ha := determinant_one A
  apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
  refine ⟨A 0 0,?_,?_⟩
  · simpa [b,c,d,pow_two] using ha
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [scalar_apply,b,c,d]

theorem trace_vanishes (A : SL K) (h : A^2 ∈ Subgroup.center (SL K))
    (hn : A ∉ Subgroup.center (SL K)) : A 0 0+A 1 1=0 := by
  obtain ⟨r,_,e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
  have eq (i j : Fin 2) := congrFun (congrFun e i) j
  have diag := (eq 0 0).symm.trans (by simpa [scalar_apply] using eq 1 1)
  have b := eq 0 1
  have c := eq 1 0
  simp [pow_two,Matrix.SpecialLinearGroup.coe_mul,mul_apply,Fin.sum_univ_two,scalar_apply] at diag b c
  by_contra ht
  apply hn
  apply from_scalar_entries
  · exact (mul_eq_zero.mp (show A 0 1*(A 0 0+A 1 1)=0 by linear_combination -b)).resolve_right ht
  · exact (mul_eq_zero.mp (show A 1 0*(A 0 0+A 1 1)=0 by linear_combination -c)).resolve_right ht
  · have hprod : (A 1 1-A 0 0)*(A 0 0+A 1 1)=0 := by linear_combination -diag
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right ht)

theorem cyclic_vector (A : SL K) (hn : A ∉ Subgroup.center (SL K)) :
    ∃ u v : K, u*(A 1 0*u+A 1 1*v)-v*(A 0 0*u+A 0 1*v)≠0 := by
  by_contra! H
  have b := H 0 1
  have c := H 1 0
  have d := H 1 1
  simp at b c d
  exact hn (from_scalar_entries A b c (by linear_combination d-c+b))

theorem conjugator [IsAlgClosed K] (A : SL K) (ht : A 0 0+A 1 1=0)
    (hn : A ∉ Subgroup.center (SL K)) : ∃ P : SL K, A*P=P*rotation := by
  obtain ⟨u,v,hD⟩ := cyclic_vector A hn
  let D := u*(A 1 0*u+A 1 1*v)-v*(A 0 0*u+A 0 1*v)
  obtain ⟨t,hts⟩ := IsAlgClosed.exists_pow_nat_eq D⁻¹ (by decide : 0<2)
  let B : Matrix (Fin 2) (Fin 2) K :=
    !![t*u, t*(A 0 0*u+A 0 1*v); t*v, t*(A 1 0*u+A 1 1*v)]
  have hB : B.det=1 := by
    calc
      B.det=t^2*D := by simp [B,D,det_fin_two]; ring
      _ = 1 := by rw [hts];exact inv_mul_cancel₀ hD
  refine ⟨⟨B,hB⟩,?_⟩
  apply Subtype.ext
  change A.val*B=B*(rotation (K:=K)).val
  have det := determinant_one A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B,rotation,mul_apply,Fin.sum_univ_two]
  all_goals first
    | solve | ring
    | linear_combination (t*u*A 0 0+t*v*A 0 1)*ht - t*u*det
    | linear_combination (t*u*A 1 0+t*v*A 1 1)*ht - t*v*det
end OMA.ProjectiveInvolutions

namespace OMA.ProjectiveInvolutions
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem one_class (y : PSL K) (hne : y≠1) (hs : y^2=1) :
    ∃ z : PSL K, y=z*QuotientGroup.mk (rotation (K:=K))*z⁻¹ := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective y
  let π := QuotientGroup.mk' (Subgroup.center (SL K))
  have hn : A ∉ Subgroup.center (SL K) := fun h => hne ((QuotientGroup.eq_one_iff A).mpr h)
  have hA : A^2 ∈ Subgroup.center (SL K) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π (A^2) = 1
    rw [map_pow]; exact hs
  obtain ⟨P,hP⟩ := conjugator A (trace_vanishes A hA hn) hn
  refine ⟨π P,?_⟩
  have h : A=P*rotation*P⁻¹ := by rw [←hP];group
  change π A = π P * π rotation * (π P)⁻¹
  rw [h,map_mul,map_mul,map_inv]

/-- If every right twisted commutator occurs, a preserved conjugacy class
has a representative fixed by the automorphism. -/
theorem fixed_representative {G : Type*} [Group G] (g : G ≃* G) (u c : G)
    (hc : g u=c*u*c⁻¹) (surj : ∀ b : G, ∃ a, g a*a⁻¹=b) :
    ∃ v : G, g (v⁻¹*u*v)=v⁻¹*u*v := by
  obtain ⟨v,hv⟩ := surj c
  refine ⟨v,?_⟩
  rw [map_mul,map_mul,map_inv,hc,←hv]
  group

theorem impossible (g : PSL K ≃* PSL K)
    (fixed : ∀ x, g x=x → x=1) (surj : ∀ b, ∃ a, g a*a⁻¹=b) : False := by
  let π := QuotientGroup.mk' (Subgroup.center (SL K))
  let u := π (rotation (K:=K))
  have hne : u ≠ 1 := by
    intro h
    exact rotation_noncentral ((QuotientGroup.eq_one_iff _).mp h)
  have hs : u^2=1 := by
    change (π rotation)^2=1
    rw [←map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr rotation_square
  have hne' : g u ≠ 1 := by simpa using hne
  have hs' : (g u)^2=1 := by rw [←map_pow, hs, map_one]
  obtain ⟨c,hc⟩ := one_class (g u) hne' hs'
  obtain ⟨v,hv⟩ := fixed_representative g u c hc surj
  have eq := fixed _ hv
  apply hne
  calc
    u = v*(v⁻¹*u*v)*v⁻¹ := by group
    _ = 1 := by simp [eq]
end OMA.ProjectiveInvolutions

theorem OMA.solution : type_of% @OMA.S_mo_487637.main := by
  rintro K _ _ _ ⟨g,hfixed,hsurj⟩
  exact OMA.ProjectiveInvolutions.impossible g hfixed hsurj
