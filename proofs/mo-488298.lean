import OMAStatements.S_mo_488298

/-!
# An unpointed deformation that cannot fix a cofibrant point

Attach one vertical interval to the rational horizontal axis at zero. The
target contains the axis and the tip. The entire whisker can be contracted
to its base. If the tip must stay fixed, connectedness forces terminal
height one along the whisker, while density forces height zero at its base.
An explicit cylinder retraction verifies the cofibration hypothesis.

The catalogue statement credits Aryan-Poonacha with the rational-axis example.
Source: https://mathoverflow.net/questions/488298
-/

namespace OMA.RationalWhisker
open Set
universe u

abbrev Space := {x : ULift.{u} ℚ × unitInterval // x.1.down = 0 ∨ x.2 = 0}

def foot (r : ℚ) : Space.{u} := ⟨(⟨r⟩,0), Or.inr rfl⟩
def shaft (s : unitInterval) : Space.{u} := ⟨(⟨0⟩,s), Or.inl rfl⟩
def target : Set Space.{u} := {x | x.1.2 = 0 ∨ x = shaft 1}

noncomputable section

private def reach (z : Space.{u} × unitInterval) : ℝ :=
  (z.1.1.2:ℝ)*(1+(z.2:ℝ))

theorem reach_nonneg (z : Space.{u} × unitInterval) : 0 ≤ reach z := by
  exact mul_nonneg z.1.1.2.2.1 (by linarith [z.2.2.1])

private def raised (z : Space.{u} × unitInterval) : unitInterval :=
  ⟨min 1 (reach z), le_min zero_le_one (reach_nonneg z), min_le_left _ _⟩

private def remaining (z : Space.{u} × unitInterval) : unitInterval :=
  ⟨max 0 (reach z-1), le_max_left _ _, max_le zero_le_one (by
    unfold reach
    nlinarith [mul_nonneg (sub_nonneg.mpr z.1.1.2.2.2) (by linarith [z.2.2.1] : 0 ≤ 1+(z.2:ℝ)),z.2.2.2])⟩

private def raisedPoint (z : Space.{u} × unitInterval) : Space.{u} :=
  ⟨(z.1.1.1,raised z), z.1.2.imp_right (fun hs => by apply Subtype.ext; simp [raised,reach,hs])⟩

def cylinderRetraction : C(Space.{u} × unitInterval, Space.{u} × unitInterval) where
  toFun z := (raisedPoint z,remaining z)
  continuous_toFun := by
    unfold raisedPoint raised remaining reach
    fun_prop

theorem retract_bottom (x : Space.{u}) : cylinderRetraction (x,0) = (x,0) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change min 1 ((x.1.2:ℝ)*(1+0)) = _
      simp [min_eq_right x.1.2.2.2]
  · apply Subtype.ext
    change max 0 ((x.1.2:ℝ)*(1+0)-1) = 0
    simp [max_eq_left (sub_nonpos.mpr x.1.2.2.2)]

theorem retract_tip (t : unitInterval) : cylinderRetraction (shaft 1,t) = (shaft 1,t) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change min 1 (1*(1+(t:ℝ))) = 1
      rw [one_mul,min_eq_left (by linarith [t.2.1])]
  · apply Subtype.ext
    change max 0 (1*(1+(t:ℝ))-1) = _
    simp [max_eq_right t.2.1]

theorem retract_image (z : Space.{u} × unitInterval) :
    (cylinderRetraction z).2=0 ∨ (cylinderRetraction z).1=shaft 1 := by
  by_cases hz : reach z ≤ 1
  · left; apply Subtype.ext
    exact max_eq_left (sub_nonpos.mpr hz)
  · right; apply Subtype.ext
    apply Prod.ext
    · apply ULift.ext
      rcases z.1.2 with h|h
      · exact h
      · simp [reach,h] at hz
    · apply Subtype.ext
      exact min_eq_left (le_of_not_ge hz)

def collapse : C(Space.{u} × unitInterval, Space.{u}) where
  toFun z := ⟨(z.1.1.1, z.1.1.2 * unitInterval.symm z.2),
    z.1.2.imp_right (fun hs => by simp [hs])⟩
  continuous_toFun := by fun_prop

theorem collapse_start (x : Space.{u}) : collapse (x,0) = x := by
  apply Subtype.ext; apply Prod.ext
  · rfl
  · change x.1.2 * unitInterval.symm 0 = x.1.2
    simp

theorem collapse_end (x : Space.{u}) : collapse (x,1) ∈ target := by
  left
  change x.1.2 * unitInterval.symm 1 = 0
  simp

end
end OMA.RationalWhisker

namespace OMA.RationalWhisker
open Set
universe u
noncomputable section

theorem rational_track (K : C(Space.{u} × unitInterval,Space.{u})) (x : Space.{u}) :
    (K (x,0)).1.1.down = (K (x,1)).1.1.down := by
  let f : unitInterval → ℚ := fun t => (K (x,t)).1.1.down
  have hf : Continuous f := by dsimp [f]; fun_prop
  exact (isPreconnected_range hf).subsingleton ⟨0,rfl⟩ ⟨1,rfl⟩

theorem origin_height (K : C(Space.{u} × unitInterval,Space.{u}))
    (hstart : ∀ x, K (x,0)=x) : (K (foot 0,1)).1.2 = 0 := by
  let f : ℚ → unitInterval := fun r => (K (foot r,1)).1.2
  have hf : Continuous f := by dsimp [f,foot]; fun_prop
  have hz : Set.EqOn f (fun _ => 0) ({0}:Set ℚ)ᶜ := by
    intro r hr
    have hr' : r ≠ 0 := hr
    rcases (K (foot r,1)).2 with h|h
    · have hh := rational_track K (foot r)
      rw [hstart] at hh
      exact (hr' (hh.trans h)).elim
    · exact h
  exact hz.closure hf continuous_const ((dense_compl_singleton (0:ℚ)) 0)

theorem tip_obstruction (K : C(Space.{u} × unitInterval,Space.{u}))
    (hstart : ∀ x, K (x,0)=x) (hend : ∀ x, K (x,1) ∈ target)
    (hfix : ∀ t, K (shaft 1,t)=shaft 1) : False := by
  let y : unitInterval → ℝ := fun s => ((K (shaft s,1)).1.2:ℝ)
  have hy : Continuous y := by dsimp [y,shaft]; fun_prop
  have him : Set.MapsTo y Set.univ ({0,1}:Set ℝ) := by
    intro s _
    rcases hend (shaft s) with hs|hs
    · left
      change ((K (shaft s,1)).1.2:ℝ)=0
      rw [hs]; rfl
    · right
      change ((K (shaft s,1)).1.2:ℝ)=1
      rw [hs]; rfl
  have eq : y 0 = y 1 := isPreconnected_univ.constant_of_mapsTo
    (Set.toFinite ({0,1}:Set ℝ)).isDiscrete hy.continuousOn him trivial trivial
  have h0 : y 0 = 0 := by
    change ((K (foot 0,1)).1.2:ℝ) = 0
    rw [origin_height K hstart]; rfl
  have h1 : y 1 = 1 := by dsimp [y]; rw [hfix]; rfl
  linarith

end
end OMA.RationalWhisker

theorem OMA.solution : type_of% @OMA.S_mo_488298.main := by
  intro h
  open OMA.RationalWhisker in
    obtain ⟨K,hstart,hend,hfix⟩ := h Space target (shaft 1) (Or.inr rfl) isClosed_singleton
      ⟨cylinderRetraction,retract_bottom,retract_tip,retract_image⟩ ⟨collapse,collapse_start,collapse_end⟩
    exact tip_obstruction K hstart hend hfix
