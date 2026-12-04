import OMAStatements.S_mo_238684

/-!
The finite stage inclusion sends each regular basis vector to the normalized
difference of the two vectors indexed by its image and by its image followed
by the new bit flip. The stage inclusions intertwine the group actions.
Every sufficiently late bit flip negates each earlier vector. On completing
the inductive limit, these unitaries converge strongly to minus the identity,
while their tensor squares converge strongly to the identity. Hence any
bounded intertwiner to the tensor square vanishes.

To prove local regularity, fix a stage and propagate its regular basis
through the larger stages. On each distinguished pair of indices the
difference carries the old space and the normalized sum supplies its
orthogonal complement. All other indices retain their regular basis vectors.
The resulting Hilbert basis is indexed by the limit group, with the chosen
finite stage acting by left multiplication. Its countably infinitely many
orbits are regular copies.
-/

namespace OMA.S_mo_238684

section
open Equiv

open scoped InnerProductSpace

variable {X : Type*}

def bitToggle : Equiv.Perm Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

def flip (X : Type*) : Equiv.Perm (X × Bool) := (Equiv.refl X).prodCongr bitToggle

theorem flip_sq : flip X * flip X = 1 := by
  apply Equiv.ext
  rintro ⟨x,b⟩
  cases b <;> rfl

theorem commute_flip (g : Equiv.Perm X) :
    embed X g * flip X = flip X * embed X g := by ext x <;> rfl

theorem embed_injective : Function.Injective (embed X) := by
  intro g h e
  ext x
  exact congrArg Prod.fst (DFunLike.congr_fun e (x,false))

theorem disjoint [Nonempty X] (g h : Equiv.Perm X) : embed X g ≠ flip X * embed X h := by
  intro e
  have h' := congrArg Prod.snd (DFunLike.congr_fun e (Classical.arbitrary X,false))
  exact Bool.noConfusion h'

variable [Fintype X] [DecidableEq X] [Nonempty X]

abbrev Reg (X : Type*) [Fintype X] [DecidableEq X] := EuclideanSpace ℂ (Equiv.Perm X)

noncomputable def left {Y : Type*} [Fintype Y] [DecidableEq Y]
    (g : Equiv.Perm Y) : Reg Y ≃ₗᵢ[ℂ] Reg Y :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft g)

noncomputable def delta {Y : Type*} [Fintype Y] [DecidableEq Y] (g : Equiv.Perm Y) : Reg Y :=
  EuclideanSpace.single g 1

theorem left_delta {Y : Type*} [Fintype Y] [DecidableEq Y] (g h : Equiv.Perm Y) :
    left g (delta h) = delta (g*h) := by
  unfold left delta
  rw [EuclideanSpace.piLpCongrLeft_single]
  rfl

noncomputable def signed (g : Equiv.Perm X) : Reg (X × Bool) :=
  delta (embed X g) - delta (flip X * embed X g)

theorem left_signed (h g : Equiv.Perm X) :
    left (embed X h) (signed g) = signed (h*g) := by
  rw [signed,map_sub,left_delta,left_delta,signed,map_mul]
  congr 2

theorem flip_signed (g : Equiv.Perm X) : left (flip X) (signed g) = -signed g := by
  rw [signed,map_sub,left_delta,left_delta,neg_sub]
  congr 2
  apply Equiv.ext
  rintro ⟨x,b⟩
  cases b <;> rfl

theorem inner_delta {Y : Type*} [Fintype Y] [DecidableEq Y] (g h : Equiv.Perm Y) :
    inner ℂ (delta g) (delta h) = if g=h then 1 else 0 := by
  classical
  simp [delta,EuclideanSpace.inner_single_left,PiLp.single_apply]

theorem inner_signed (g h : Equiv.Perm X) :
    inner ℂ (signed g) (signed h) = if g=h then 2 else 0 := by
  classical
  simp only [signed,inner_sub_left,inner_sub_right,inner_delta]
  rw [if_neg (disjoint g h),if_neg (Ne.symm (disjoint h g))]
  by_cases he : g=h
  · subst h;norm_num
  · have hn := (Function.Injective.ne embed_injective he)
    simp [he,hn]
end

section
open scoped InnerProductSpace

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

noncomputable def unitSigned (g : Equiv.Perm X) : Reg (X × Bool) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • signed g

theorem unitSigned_orthonormal : Orthonormal ℂ (unitSigned (X := X)) := by
  rw [orthonormal_iff_ite]
  intro g h
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  by_cases e : g = h
  · subst h
    simp only [unitSigned, inner_smul_left, inner_smul_right, inner_signed, if_pos,
      map_inv₀, Complex.conj_ofReal]
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'
    field_simp
    linear_combination -hsq
  · simp [unitSigned, inner_smul_left, inner_smul_right, inner_signed, e]
end

section
open scoped InnerProductSpace

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

noncomputable def regularBasis (X : Type*) [Fintype X] [DecidableEq X] :=
  (EuclideanSpace.basisFun (Equiv.Perm X) ℂ).toBasis

theorem regularBasis_apply (g : Equiv.Perm X) : regularBasis X g = delta g := by
  simp [regularBasis, EuclideanSpace.basisFun_apply, delta]

noncomputable def inclusionLinear : Reg X →ₗ[ℂ] Reg (X × Bool) :=
  (regularBasis X).constr ℂ unitSigned

theorem inclusion_delta (g : Equiv.Perm X) : inclusionLinear (delta g) = unitSigned g := by
  rw [← regularBasis_apply, inclusionLinear, Module.Basis.constr_basis]

noncomputable def inclusion : Reg X →ₗᵢ[ℂ] Reg (X × Bool) :=
  inclusionLinear.isometryOfOrthonormal
    (v := regularBasis X) (EuclideanSpace.basisFun (Equiv.Perm X) ℂ).orthonormal
    (by simpa only [Function.comp_def,regularBasis_apply,inclusion_delta] using unitSigned_orthonormal (X := X))

theorem inclusion_apply (v : Reg X) : inclusion v = inclusionLinear v := rfl

theorem inclusion_equivariant (g : Equiv.Perm X) (v : Reg X) :
    left (embed X g) (inclusion v) = inclusion (left g v) := by
  let A := (left (embed X g)).toLinearEquiv.toLinearMap.comp inclusionLinear
  let B := inclusionLinear.comp (left g).toLinearEquiv.toLinearMap
  have eqAB : A = B := by
    apply (regularBasis X).ext
    intro i
    change left (embed X g) (inclusionLinear (regularBasis X i)) =
      inclusionLinear (left g (regularBasis X i))
    rw [regularBasis_apply, inclusion_delta, left_delta, inclusion_delta]
    simp [unitSigned, left_signed]
  exact DFunLike.congr_fun eqAB v

theorem flip_on_inclusion (v : Reg X) :
    left (flip X) (inclusion v) = -inclusion v := by
  let A := (left (flip X)).toLinearEquiv.toLinearMap.comp inclusionLinear
  have eqAB : A = -(inclusionLinear (X := X)) := by
    apply (regularBasis X).ext
    intro i
    change left (flip X) (inclusionLinear (regularBasis X i)) = -inclusionLinear (regularBasis X i)
    rw [regularBasis_apply,inclusion_delta]
    simp [unitSigned,flip_signed]
  exact DFunLike.congr_fun eqAB v
end

section
noncomputable section

abbrev V (n : ℕ) := Reg (Bits n)

noncomputable def spaceStep (n : ℕ) : V n →ₗᵢ[ℂ] V (n+1) := inclusion (X := Bits n)

noncomputable def spaceMap (i j : ℕ) (h : i ≤ j) : V i →ₗᵢ[ℂ] V j :=
  Nat.leRecOn (C := fun k => V i →ₗᵢ[ℂ] V k) h (fun {k} f => (spaceStep k).comp f) (LinearIsometry.id)

@[simp] theorem groupMap_self (i : ℕ) : groupMap i i le_rfl = MonoidHom.id _ := Nat.leRecOn_self _

@[simp] theorem spaceMap_self (i : ℕ) : spaceMap i i le_rfl = LinearIsometry.id := Nat.leRecOn_self _

theorem groupMap_succ {i j} (h : i ≤ j) :
    groupMap i (j+1) (Nat.le_succ_of_le h) = (groupStep j).comp (groupMap i j h) := Nat.leRecOn_succ h _

theorem spaceMap_succ {i j} (h : i ≤ j) :
    spaceMap i (j+1) (Nat.le_succ_of_le h) = (spaceStep j).comp (spaceMap i j h) := Nat.leRecOn_succ h _

instance : DirectedSystem V (fun i j h => (spaceMap i j h : V i → V j)) where
  map_self := by intros; simp
  map_map := by
    intro k j i h hk x
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ t ht ih => rw [spaceMap_succ ht, spaceMap_succ (h.trans ht)]; exact congrArg (fun z : V t => spaceStep t z) ih

abbrev SpaceLimit := DirectLimit V spaceMap

end
end

section
noncomputable section

open scoped ComplexConjugate InnerProductSpace

open UniformSpace

def stage (i : ℕ) (x : V i) : SpaceLimit := ⟦⟨i,x⟩⟧

def stageInner : SpaceLimit → SpaceLimit → ℂ :=
  DirectLimit.lift₂ spaceMap spaceMap (fun i (x y : V i) => inner ℂ x y)
    (fun i j h x y => ((spaceMap i j h).inner_map_map x y).symm)

theorem inner_stages (i : ℕ) (x y : V i) : stageInner (stage i x) (stage i y) = inner ℂ x y :=
  DirectLimit.lift₂_def ..

theorem stage_add (i : ℕ) (x y : V i) : stage i x + stage i y = stage i (x+y) :=
  DirectLimit.add_def ..

theorem stage_smul (i : ℕ) (x : V i) (r : ℂ) : r • stage i x = stage i (r • x) :=
  DirectLimit.smul_def ..

theorem stage_zero (i : ℕ) : (0:SpaceLimit) = stage i 0 := DirectLimit.zero_def ..

def limitCore : InnerProductSpace.Core ℂ SpaceLimit where
  inner := stageInner
  conj_inner_symm := by
    refine DirectLimit.induction₂ spaceMap (fun i x y => ?_)
    change conj (stageInner (stage i y) (stage i x)) = stageInner (stage i x) (stage i y)
    simp only [inner_stages, inner_conj_symm]
  re_inner_nonneg := by
    refine DirectLimit.induction spaceMap (fun i x => ?_)
    change 0 ≤ (stageInner (stage i x) (stage i x)).re
    rw [inner_stages]
    exact inner_self_nonneg (𝕜 := ℂ) (x := x)
  add_left := by
    refine DirectLimit.induction₃ spaceMap (fun i x y z => ?_)
    change stageInner (stage i x + stage i y) (stage i z) =
      stageInner (stage i x) (stage i z) + stageInner (stage i y) (stage i z)
    simp only [stage_add, inner_stages, inner_add_left]
  smul_left := by
    refine DirectLimit.induction₂ spaceMap (fun i x y r => ?_)
    change stageInner (r • stage i x) (stage i y) = conj r * stageInner (stage i x) (stage i y)
    simp only [stage_smul, inner_stages, inner_smul_left]
  definite := by
    refine DirectLimit.induction spaceMap (fun i x hx => ?_)
    change stageInner (stage i x) (stage i x) = 0 at hx
    change stage i x = 0
    rw [inner_stages,inner_self_eq_zero] at hx
    rw [hx, ← stage_zero]

instance : NormedAddCommGroup SpaceLimit := limitCore.toNormedAddCommGroup

instance : InnerProductSpace ℂ SpaceLimit := .ofCore limitCore.toCore

def stageLin (i : ℕ) : V i →ₗ[ℂ] SpaceLimit where
  toFun := stage i
  map_add' x y := (stage_add i x y).symm
  map_smul' r x := (stage_smul i x r).symm

def stageIso (i : ℕ) : V i →ₗᵢ[ℂ] SpaceLimit :=
  (stageLin i).isometryOfInner (inner_stages i)

abbrev Hilbert := Completion SpaceLimit

end
end

section
open UniformSpace

noncomputable section

theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Bits n × Bool) = _
    rw [Fintype.card_prod,ih,Fintype.card_bool,pow_succ]

local instance limitTopology : TopologicalSpace SpaceLimit :=
  (inferInstance : NormedAddCommGroup SpaceLimit).toMetricSpace.toUniformSpace.toTopologicalSpace

instance limit_separable : TopologicalSpace.SeparableSpace SpaceLimit := by
  let f : (Σ n, V n) → SpaceLimit := fun v => stage v.1 v.2
  have h : Function.Surjective f := by
    intro v
    obtain ⟨n,w,rfl⟩ := DirectLimit.exists_eq_mk spaceMap v
    exact ⟨⟨n,w⟩,rfl⟩
  exact h.denseRange.separableSpace (continuous_sigma fun n => (stageIso n).continuous)

example : TopologicalSpace.SeparableSpace Hilbert := inferInstance

def hilbertStage (n : ℕ) : V n →ₗᵢ[ℂ] Hilbert :=
  UniformSpace.Completion.toComplₗᵢ.comp (stageIso n)

theorem hilbert_infinite : ¬ FiniteDimensional ℂ Hilbert := by
  intro hf
  let n := Module.finrank ℂ Hilbert
  have hle := LinearMap.finrank_le_finrank_of_injective (f := (hilbertStage n).toLinearMap) (hilbertStage n).injective
  change Module.finrank ℂ (EuclideanSpace ℂ (G n)) ≤ n at hle
  rw [finrank_euclideanSpace, Fintype.card_perm, bits_card] at hle
  have hn : n < 2^n := Nat.lt_two_pow_self
  have hb := Nat.self_le_factorial (2^n)
  omega

end
end

section
noncomputable section

theorem raiseG {i j} (h : i ≤ j) (g : G i) :
    groupStage i g = groupStage j (groupMap i j h g) := DirectLimit.eq_of_le ⟨i,g⟩ j h

theorem raiseV {i j} (h : i ≤ j) (v : V i) :
    stage i v = stage j (spaceMap i j h v) := DirectLimit.eq_of_le ⟨i,v⟩ j h

theorem aboveG (i : ℕ) (g : GroupLimit) :
    ∃ j, ∃ _ : i ≤ j, ∃ h : G j, g = groupStage j h := by
  obtain ⟨k,h,rfl⟩ := DirectLimit.exists_eq_mk groupMap g
  exact ⟨max i k, le_max_left .., _,raiseG (le_max_right i k) h⟩

theorem aboveV (i : ℕ) (x : SpaceLimit) :
    ∃ j, ∃ _ : i ≤ j, ∃ v : V j, x = stage j v := by
  obtain ⟨k,v,rfl⟩ := DirectLimit.exists_eq_mk spaceMap x
  exact ⟨max i k, le_max_left .., _,raiseV (le_max_right i k) v⟩

theorem finite_equivariant {i j : ℕ} (h : i ≤ j) (g : G i) (v : V i) :
    spaceMap i j h (left g v) = left (groupMap i j h g) (spaceMap i j h v) := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [spaceMap_succ ht,groupMap_succ ht]
    change inclusion (spaceMap i t ht (left g v)) =
      left (embed (Bits t) (groupMap i t ht g)) (inclusion (spaceMap i t ht v))
    rw [ih,inclusion_equivariant]

def act : GroupLimit → SpaceLimit → SpaceLimit :=
  DirectLimit.map₂ groupMap spaceMap spaceMap (fun i (g : G i) (v : V i) => left g v)
    (fun _ _ h g v => finite_equivariant h g v)

theorem act_stage (i : ℕ) (g : G i) (v : V i) :
    act (groupStage i g) (stage i v) = stage i (left g v) := DirectLimit.map₂_def ..

theorem act_add (g : GroupLimit) (x y : SpaceLimit) : act g (x+y) = act g x + act g y := by
  obtain ⟨i,x,y,hx,hy⟩ := DirectLimit.exists_eq_mk₂ spaceMap x y
  obtain ⟨j,h,g,rfl⟩ := aboveG i g
  change _ = stage i x at hx
  change _ = stage i y at hy
  rw [hx,hy,raiseV h x,raiseV h y,stage_add,act_stage,act_stage,act_stage,stage_add,map_add]

theorem act_smul (g : GroupLimit) (r : ℂ) (x : SpaceLimit) : act g (r • x) = r • act g x := by
  obtain ⟨i,g,rfl⟩ := DirectLimit.exists_eq_mk groupMap g
  obtain ⟨j,h,x,rfl⟩ := aboveV i x
  change act (groupStage i g) _ = r • act (groupStage i g) _
  rw [raiseG h g,stage_smul,act_stage,act_stage,stage_smul,map_smul]

theorem act_inner (g : GroupLimit) (x y : SpaceLimit) :
    inner ℂ (act g x) (act g y) = inner ℂ x y := by
  obtain ⟨i,x,y,hx,hy⟩ := DirectLimit.exists_eq_mk₂ spaceMap x y
  obtain ⟨j,h,g,rfl⟩ := aboveG i g
  change _ = stage i x at hx
  change _ = stage i y at hy
  change stageInner _ _ = stageInner _ _
  rw [hx,hy,raiseV h x,raiseV h y,act_stage,act_stage,inner_stages,inner_stages]
  exact (left _).inner_map_map _ _

def actionIso (g : GroupLimit) : SpaceLimit →ₗᵢ[ℂ] SpaceLimit :=
  let L : SpaceLimit →ₗ[ℂ] SpaceLimit :=
    { toFun := act g, map_add' := act_add g, map_smul' := act_smul g }
  L.isometryOfInner (act_inner g)

end
end

section
noncomputable section

theorem left_unit {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (x : Reg X) :
    left (1 : Equiv.Perm X) x = x := by
  let A := (left (1 : Equiv.Perm X)).toLinearEquiv.toLinearMap
  have e : A = LinearMap.id := by
    apply (regularBasis X).ext
    intro g
    change left 1 (regularBasis X g) = regularBasis X g
    simp only [regularBasis_apply,left_delta]
    exact congrArg delta (_root_.one_mul g)
  exact DFunLike.congr_fun e x

theorem left_product {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (g h : Equiv.Perm X) (x : Reg X) : left (g*h) x = left g (left h x) := by
  let A := (left (g*h)).toLinearEquiv.toLinearMap
  let B := (left g).toLinearEquiv.toLinearMap.comp (left h).toLinearEquiv.toLinearMap
  have e : A = B := by
    apply (regularBasis X).ext
    intro i
    change left (g*h) (regularBasis X i) = left g (left h (regularBasis X i))
    simp only [regularBasis_apply,left_delta]
    exact congrArg delta (_root_.mul_assoc g h i)
  exact DFunLike.congr_fun e x

theorem act_one (x : SpaceLimit) : act 1 x = x := by
  obtain ⟨i,v,rfl⟩ := DirectLimit.exists_eq_mk spaceMap x
  change act 1 (stage i v) = stage i v
  have h : (1:GroupLimit) = groupStage i 1 := DirectLimit.one_def ..
  rw [h,act_stage,left_unit]

theorem act_mul (a b : GroupLimit) (x : SpaceLimit) : act (a*b) x = act a (act b x) := by
  obtain ⟨i,g,h,ha,hb⟩ := DirectLimit.exists_eq_mk₂ groupMap a b
  change a = groupStage i g at ha
  change b = groupStage i h at hb
  obtain ⟨j,hij,v,rfl⟩ := aboveV i x
  have hm (s t : G j) : groupStage j s * groupStage j t = groupStage j (s*t) := DirectLimit.mul_def ..
  rw [ha,hb,raiseG hij g,raiseG hij h,hm,act_stage,act_stage,act_stage,left_product]

def flipAt (n : ℕ) : G (n+1) := flip (Bits n)

def flipElement (n : ℕ) : GroupLimit := groupStage (n+1) (flipAt n)

theorem late_flip {i n : ℕ} (h : i ≤ n) (v : V i) :
    act (flipElement n) (stage i v) = - stage i v := by
  rw [raiseV h v, raiseV (Nat.le_succ n) (spaceMap i n h v)]
  change act (groupStage (n+1) _) _ = _
  rw [act_stage (n+1) (flipAt n),spaceMap_succ (le_refl n),spaceMap_self]
  change stage (n+1) (left (flip (Bits n)) (inclusion (spaceMap i n h v))) =
    -stage (n+1) (inclusion (spaceMap i n h v))
  rw [flip_on_inclusion]
  exact map_neg (stageLin (n+1)) _

end
end

section
open UniformSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable section

def extendIso (L : E →ₗᵢ[ℂ] E) : Completion E →ₗᵢ[ℂ] Completion E where
  toFun := Completion.map L
  map_add' x y := by
    have hc : Continuous (Completion.map (L : E → E)) := Completion.continuous_map
    refine Completion.induction_on₂ x y (isClosed_eq ?_ ?_) (fun a b => ?_)
    · exact Completion.continuous_map.comp (continuous_fst.add continuous_snd)
    · exact (hc.comp continuous_fst).add (hc.comp continuous_snd)
    · simp only [← Completion.coe_add, Completion.map_coe L.isometry.uniformContinuous, map_add]
  map_smul' r x := by
    refine Completion.induction_on x (isClosed_eq ?_ ?_) (fun a => ?_)
    · exact (Completion.continuous_map (f := (L : E → E))).comp (continuous_const_smul r)
    · exact (Completion.continuous_map (f := (L : E → E))).const_smul r
    · simp only [← Completion.coe_smul, Completion.map_coe L.isometry.uniformContinuous, map_smul,
        RingHom.id_apply]
  norm_map' x := by
    refine Completion.induction_on x (isClosed_eq (continuous_norm.comp Completion.continuous_map)
      continuous_norm) (fun a => ?_)
    change ‖Completion.map (L : E → E) (a : Completion E)‖ = ‖(a : Completion E)‖
    rw [Completion.map_coe L.isometry.uniformContinuous,Completion.norm_coe,Completion.norm_coe,L.norm_map]

@[simp] theorem extendIso_coe (L : E →ₗᵢ[ℂ] E) (v : E) :
    extendIso L (v : Completion E) = (L v : Completion E) := Completion.map_coe L.isometry.uniformContinuous v

end
end

section
open Filter UniformSpace

open scoped Topology TensorProduct

theorem dense_isometric_limit {D E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (j : D → E) (hj : DenseRange j) (u : ℕ → E → F) (v : E → F)
    (hu : ∀ n, Isometry (u n)) (hv : Isometry v)
    (hd : ∀ y, Tendsto (fun n => u n (j y)) atTop (𝓝 (v (j y)))) (x : E) :
    Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y,hy⟩ := Metric.denseRange_iff.mp hj x (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hd y) (ε/3) (by positivity)] with n hn
  have h₁ := dist_triangle (u n x) (u n (j y)) (v x)
  have h₂ := dist_triangle (u n (j y)) (v (j y)) (v x)
  rw [(hu n).dist_eq] at h₁
  rw [hv.dist_eq, dist_comm (j y) x] at h₂
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem square_limit (u : ℕ → H →ₗᵢ[ℂ] H)
    (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (-x))) (z : H ⊗[ℂ] H) :
    Tendsto (fun n => squareAction (u n) z) atTop (𝓝 z) := by
  induction z using TensorProduct.induction_on with
  | zero => simpa using (tendsto_const_nhds (x := (0 : H ⊗[ℂ] H)) (f := atTop (α := ℕ)))
  | tmul x y =>
    have h := (TensorProduct.continuous_tmul (𝕜 := ℂ) (E := H) (F := H)).continuousAt.tendsto.comp
      ((hu x).prodMk_nhds (hu y))
    simpa [Function.comp_def, squareAction, TensorProduct.neg_tmul, TensorProduct.tmul_neg] using h
  | add x y hx hy => simpa using hx.add hy

theorem completedSquare_limit (u : ℕ → H →ₗᵢ[ℂ] H)
    (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (-x))) (z : Completion (H ⊗[ℂ] H)) :
    Tendsto (fun n => completedSquare (u n) z) atTop (𝓝 z) := by
  refine dense_isometric_limit ((↑) : H ⊗[ℂ] H → Completion _) Completion.denseRange_coe
    (fun n => completedSquare (u n)) id (fun n => (squareAction (u n)).isometry.completion_map)
    isometry_id (fun y => ?_) z
  simpa [Function.comp_def, completedSquare, Completion.map_coe, (squareAction _).isometry.uniformContinuous] using
    ((Completion.continuous_coe (α := H ⊗[ℂ] H)).continuousAt.tendsto.comp (square_limit u hu y))

theorem intertwiner_zero (u : ℕ → H →ₗᵢ[ℂ] H)
    (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (-x)))
    (T : H →L[ℂ] Completion (H ⊗[ℂ] H))
    (hT : ∀ n x, T (u n x) = completedSquare (u n) (T x)) : T = 0 := by
  ext x
  have ha := T.continuous.continuousAt.tendsto.comp (hu x)
  have hb := completedSquare_limit u hu (T x)
  have hc : Tendsto (fun n => T (u n x)) atTop (𝓝 (T x)) := by simpa only [hT] using hb
  have he : -T x = T x := by simpa using tendsto_nhds_unique ha hc
  change T x = 0
  have hz : (2:ℂ) • T x = 0 := by
    rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
end

section
noncomputable section

open UniformSpace Filter

open scoped Topology TensorProduct

def hilbertAct (g : GroupLimit) : Hilbert →ₗᵢ[ℂ] Hilbert := extendIso (actionIso g)

@[simp] theorem hilbertAct_stage (g : GroupLimit) (v : SpaceLimit) :
    hilbertAct g (v : Hilbert) = ((act g v : SpaceLimit) : Hilbert) :=
  extendIso_coe _ v

theorem hilbertAct_one (x : Hilbert) : hilbertAct 1 x = x := by
  refine Completion.induction_on x (isClosed_eq (hilbertAct 1).continuous continuous_id) (fun v => ?_)
  rw [hilbertAct_stage, act_one]

theorem hilbertAct_mul (g h : GroupLimit) (x : Hilbert) :
    hilbertAct (g*h) x = hilbertAct g (hilbertAct h x) := by
  refine Completion.induction_on x (isClosed_eq (hilbertAct _).continuous
    ((hilbertAct _).continuous.comp (hilbertAct _).continuous)) (fun v => ?_)
  simp only [hilbertAct_stage,act_mul]

def unitary (g : GroupLimit) : Hilbert ≃ₗᵢ[ℂ] Hilbert :=
  LinearIsometryEquiv.ofSurjective (hilbertAct g) fun v =>
    ⟨hilbertAct g⁻¹ v, by rw [← hilbertAct_mul, mul_inv_cancel,hilbertAct_one]⟩

def representation : GroupLimit →* (Hilbert ≃ₗᵢ[ℂ] Hilbert) where
  toFun := unitary
  map_one' := by ext x; exact hilbertAct_one x
  map_mul' g h := by ext x; exact hilbertAct_mul g h x

theorem flips_strong (v : Hilbert) :
    Tendsto (fun n => hilbertAct (flipElement n) v) atTop (𝓝 (-v)) := by
  refine dense_isometric_limit ((↑) : SpaceLimit → Hilbert) Completion.denseRange_coe
    (fun n => hilbertAct (flipElement n)) Neg.neg
    (fun n => (hilbertAct _).isometry) isometry_neg (fun x => ?_) v
  obtain ⟨i,y,rfl⟩ := DirectLimit.exists_eq_mk spaceMap x
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop i] with n hn
  change -(stage i y : Hilbert) = hilbertAct (flipElement n) (stage i y : Hilbert)
  rw [hilbertAct_stage,late_flip hn,Completion.coe_neg]

theorem no_intertwiner (T : Hilbert →L[ℂ] Completion (Hilbert ⊗[ℂ] Hilbert))
    (hT : ∀ g x, T (representation g x) =
      completedSquare (representation g).toLinearIsometry (T x)) : T = 0 :=
  intertwiner_zero (fun n => hilbertAct (flipElement n)) flips_strong T
    (fun n x => hT (flipElement n) x)

end
end

section
noncomputable section

open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

def pairIndex (g : Equiv.Perm X) : Bool → Equiv.Perm (X × Bool)
  | false => embed X g
  | true => flip X * embed X g

theorem pair_inj {g h : Equiv.Perm X} {b c : Bool} (he : pairIndex g b = pairIndex h c) :
    g = h ∧ b = c := by
  cases b <;> cases c
  · exact ⟨embed_injective he,rfl⟩
  · exact (disjoint g h he).elim
  · exact (disjoint h g he.symm).elim
  · exact ⟨embed_injective (mul_left_cancel he),rfl⟩

theorem left_pair (a g : Equiv.Perm X) (b : Bool) :
    embed X a * pairIndex g b = pairIndex (a*g) b := by
  cases b
  · exact (map_mul (embed X) a g).symm
  · change embed X a * (flip X * embed X g) = flip X * embed X (a*g)
    rw [← _root_.mul_assoc,commute_flip,_root_.mul_assoc,map_mul]

def rawPair (g : Equiv.Perm X) : Bool → Reg (X × Bool)
  | false => delta (pairIndex g false) - delta (pairIndex g true)
  | true => delta (pairIndex g false) + delta (pairIndex g true)

theorem pair_delta (g h : Equiv.Perm X) (b c : Bool) :
    inner ℂ (delta (pairIndex g b)) (delta (pairIndex h c)) = if g=h ∧ b=c then 1 else 0 := by
  rw [inner_delta]
  have hh : pairIndex g b = pairIndex h c ↔ g=h ∧ b=c :=
    ⟨pair_inj,by rintro ⟨rfl,rfl⟩;rfl⟩
  simp only [hh]

theorem raw_pair_gram (g h : Equiv.Perm X) (b c : Bool) :
    inner ℂ (rawPair g b) (rawPair h c) = if g=h ∧ b=c then 2 else 0 := by
  cases b <;> cases c <;> by_cases e : g=h <;>
    simp only [rawPair,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,pair_delta] <;> norm_num [e]

def paired (g : Equiv.Perm X) (b : Bool) : Reg (X × Bool) := ((Real.sqrt 2 : ℂ)⁻¹) • rawPair g b

theorem paired_gram (g h : Equiv.Perm X) (b c : Bool) :
    inner ℂ (paired g b) (paired h c) = if g=h ∧ b=c then 1 else 0 := by
  simp only [paired,inner_smul_left,inner_smul_right,raw_pair_gram,map_inv₀,Complex.conj_ofReal]
  split_ifs with e
  · have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'
    have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast
      exact Real.mul_self_sqrt (by norm_num)
    field_simp
    linear_combination -hsq
  · simp

theorem left_paired (a g : Equiv.Perm X) (b : Bool) :
    left (embed X a) (paired g b) = paired (a*g) b := by
  cases b <;> simp [paired, rawPair, left_delta, left_pair]

theorem paired_first (g : Equiv.Perm X) : paired g false = inclusion (delta g) := by
  rw [inclusion_apply, inclusion_delta]
  rfl

end
end

section
noncomputable section

open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

abbrev Label (X : Type*) := Equiv.Perm X × Bool

def label (l : Label X) : Equiv.Perm (X × Bool) := pairIndex l.1 l.2

theorem label_injective : Function.Injective (label (X := X)) := by
  rintro ⟨g,b⟩ ⟨h,c⟩ e
  obtain ⟨rfl,rfl⟩ := pair_inj e
  rfl

noncomputable def rotated (p : Equiv.Perm (X × Bool)) : Reg (X × Bool) := by
  classical
  exact if h : p ∈ Set.range (label (X := X)) then paired h.choose.1 h.choose.2 else delta p

theorem rotated_pair (g : Equiv.Perm X) (b : Bool) : rotated (pairIndex g b) = paired g b := by
  classical
  have h : pairIndex g b ∈ Set.range (label (X := X)) := ⟨(g,b),rfl⟩
  rw [rotated,dif_pos h]
  have he : h.choose = (g,b) := label_injective h.choose_spec
  rw [he]

theorem rotated_out {p : Equiv.Perm (X × Bool)} (h : p ∉ Set.range (label (X := X))) :
    rotated p = delta p := by classical simp [rotated,h]

theorem paired_out {p : Equiv.Perm (X × Bool)} (h : p ∉ Set.range (label (X := X)))
    (g : Equiv.Perm X) (b : Bool) : inner ℂ (paired g b) (delta p) = 0 := by
  have hn (c : Bool) : pairIndex g c ≠ p := fun e => h ⟨(g,c),e⟩
  cases b <;> simp only [paired, rawPair, inner_smul_left, inner_add_left, inner_sub_left,
    inner_delta, if_neg (hn false), if_neg (hn true)] <;> simp

theorem rotated_orthonormal : Orthonormal ℂ (rotated (X := X)) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  by_cases hp : p ∈ Set.range (label (X := X))
  · obtain ⟨⟨g,b⟩,rfl⟩ := hp
    change inner ℂ (rotated (pairIndex g b)) (rotated q) = _
    rw [rotated_pair]
    by_cases hq : q ∈ Set.range (label (X := X))
    · obtain ⟨⟨h,c⟩,rfl⟩ := hq
      change inner ℂ (paired g b) (rotated (pairIndex h c)) = if label (g,b) = label (h,c) then 1 else 0
      simp only [rotated_pair,paired_gram,label_injective.eq_iff,Prod.mk.injEq]
    · have hn : label (g,b) ≠ q := fun e => hq ⟨_,e⟩
      rw [rotated_out hq,paired_out hq, if_neg hn]
  · rw [rotated_out hp]
    by_cases hq : q ∈ Set.range (label (X := X))
    · obtain ⟨⟨h,c⟩,rfl⟩ := hq
      have hn : p ≠ label (h,c) := fun e => hp ⟨_,e.symm⟩
      change inner ℂ (delta p) (rotated (pairIndex h c)) = _
      rw [rotated_pair, ← inner_conj_symm,paired_out hp,map_zero,if_neg hn]
    · rw [rotated_out hq,inner_delta]

theorem left_rotated (a : Equiv.Perm X) (p : Equiv.Perm (X × Bool)) :
    left (embed X a) (rotated p) = rotated (embed X a * p) := by
  classical
  by_cases hp : p ∈ Set.range (label (X := X))
  · obtain ⟨⟨g,b⟩,rfl⟩ := hp
    change left (embed X a) (rotated (pairIndex g b)) = rotated (embed X a * pairIndex g b)
    rw [rotated_pair, left_pair, rotated_pair,left_paired]
  · have hn : embed X a * p ∉ Set.range (label (X := X)) := by
      rintro ⟨⟨g,b⟩,e⟩
      apply hp
      refine ⟨(a⁻¹*g,b), ?_⟩
      apply mul_left_cancel (a := embed X a)
      change embed X a * pairIndex (a⁻¹*g) b = _
      rw [left_pair, mul_inv_cancel_left]
      exact e
    rw [rotated_out hp,rotated_out hn,left_delta]

end
end

section
noncomputable section

open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

noncomputable def adapt (B : Equiv.Perm X → Reg X) (p : Equiv.Perm (X × Bool)) : Reg (X × Bool) := by
  classical
  exact if h : p ∈ Set.range (embed X) then inclusion (B h.choose) else rotated p

theorem adapt_in (B : Equiv.Perm X → Reg X) (g : Equiv.Perm X) :
    adapt B (embed X g) = inclusion (B g) := by
  classical
  have h : embed X g ∈ Set.range (embed X) := ⟨g,rfl⟩
  rw [adapt, dif_pos h, embed_injective h.choose_spec]

theorem adapt_out (B : Equiv.Perm X → Reg X) {p : Equiv.Perm (X × Bool)} (hp : p ∉ Set.range (embed X)) :
    adapt B p = rotated p := by classical simp [adapt,hp]

theorem orthogonal_to_image {p : Equiv.Perm (X × Bool)} (hp : p ∉ Set.range (embed X)) (v : Reg X) :
    inner ℂ (rotated p) (inclusion v) = 0 := by
  classical
  let L := (innerₛₗ ℂ (rotated p)).comp inclusionLinear
  have he : L = 0 := by
    apply (regularBasis X).ext
    intro g
    change inner ℂ (rotated p) (inclusion (regularBasis X g)) = 0
    rw [regularBasis_apply, ← paired_first, ← rotated_pair]
    have hn : p ≠ pairIndex g false := fun e => hp ⟨g,e.symm⟩
    exact ((orthonormal_iff_ite.mp rotated_orthonormal) p (pairIndex g false)).trans (if_neg hn)
  exact DFunLike.congr_fun he v

theorem adapt_orthonormal {B : Equiv.Perm X → Reg X} (hB : Orthonormal ℂ B) :
    Orthonormal ℂ (adapt B) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  by_cases hp : p ∈ Set.range (embed X)
  · obtain ⟨g,rfl⟩ := hp
    rw [adapt_in]
    by_cases hq : q ∈ Set.range (embed X)
    · obtain ⟨h,rfl⟩ := hq
      simp only [adapt_in,LinearIsometry.inner_map_map,orthonormal_iff_ite.mp hB, embed_injective.eq_iff]
    · have hn : embed X g ≠ q := fun e => hq ⟨g,e⟩
      rw [adapt_out B hq, ← inner_conj_symm,orthogonal_to_image hq,map_zero,if_neg hn]
  · rw [adapt_out B hp]
    by_cases hq : q ∈ Set.range (embed X)
    · obtain ⟨h,rfl⟩ := hq
      have hn : p ≠ embed X h := fun e => hp ⟨h,e.symm⟩
      rw [adapt_in,orthogonal_to_image hp,if_neg hn]
    · rw [adapt_out B hq]; exact (orthonormal_iff_ite.mp rotated_orthonormal) p q

theorem left_adapt {B : Equiv.Perm X → Reg X} (a : Equiv.Perm X)
    (hB : ∀ g, left a (B g) = B (a*g)) (p : Equiv.Perm (X × Bool)) :
    left (embed X a) (adapt B p) = adapt B (embed X a * p) := by
  classical
  by_cases hp : p ∈ Set.range (embed X)
  · obtain ⟨g,rfl⟩ := hp
    rw [← map_mul,adapt_in,adapt_in,inclusion_equivariant,hB]
  · have hn : embed X a * p ∉ Set.range (embed X) := by
      rintro ⟨g,e⟩
      apply hp
      refine ⟨a⁻¹*g, ?_⟩
      apply mul_left_cancel (a := embed X a)
      rw [← map_mul,_root_.mul_inv_cancel_left]
      exact e
    rw [adapt_out B hp,adapt_out B hn,left_rotated]

end
end

section
noncomputable section

open scoped InnerProductSpace

def family (n k : ℕ) (hk : n ≤ k) : G k → V k :=
  Nat.leRecOn (C := fun r => G r → V r) hk (fun {t} B => adapt (X := Bits t) B)
    (delta (Y := Bits n))

@[simp] theorem family_self (n : ℕ) : family n n le_rfl = delta := Nat.leRecOn_self _

theorem family_succ {n k : ℕ} (h : n ≤ k) :
    family n (k+1) (Nat.le_succ_of_le h) = adapt (X := Bits k) (family n k h) := Nat.leRecOn_succ h _

theorem family_orth {n k : ℕ} (h : n ≤ k) : Orthonormal ℂ (family n k h) := by
  induction k,h using Nat.le_induction with
  | base => rw [family_self,orthonormal_iff_ite]; exact inner_delta
  | succ t ht ih => rw [family_succ ht]; exact adapt_orthonormal ih

theorem stage_step (k : ℕ) (x : V k) : stage (k+1) (spaceStep k x) = stage k x := by
  have h := (raiseV (Nat.le_succ k) x).symm
  rw [spaceMap_succ (le_refl k),spaceMap_self] at h
  exact h

theorem family_consistent {n k j : ℕ} (hk : n ≤ k) (hj : k ≤ j) (g : G k) :
    stage j (family n j (hk.trans hj) (groupMap k j hj g)) = stage k (family n k hk g) := by
  induction j,hj using Nat.le_induction with
  | base => rw [groupMap_self];rfl
  | succ t ht ih =>
    rw [family_succ (hk.trans ht),groupMap_succ ht]
    change stage (t+1) (adapt (family n t _) (embed (Bits t) (groupMap k t ht g))) = _
    rw [adapt_in]
    exact (stage_step t _).trans ih

theorem family_equivariant {n k : ℕ} (hk : n ≤ k) (a : G n) (p : G k) :
    left (groupMap n k hk a) (family n k hk p) = family n k hk (groupMap n k hk a * p) := by
  induction k,hk using Nat.le_induction with
  | base => simp only [groupMap_self,family_self,MonoidHom.id_apply,left_delta]
  | succ t ht ih =>
    rw [family_succ ht,groupMap_succ ht]
    exact left_adapt (groupMap n t ht a) ih p

theorem stage_spans {n k : ℕ} (hk : n ≤ k) : Submodule.span ℂ (Set.range (family n k hk)) = ⊤ :=
  (family_orth hk).linearIndependent.span_eq_top_of_card_eq_finrank (by
    change Fintype.card (G k) = Module.finrank ℂ (EuclideanSpace ℂ (G k))
    rw [finrank_euclideanSpace])

end
end

section
open UniformSpace

noncomputable section

theorem groupMap_injective (i j : ℕ) (h : i ≤ j) : Function.Injective (groupMap i j h) := by
  induction j,h using Nat.le_induction with
  | base => rw [groupMap_self]; exact fun _ _ h => h
  | succ t ht ih =>
    rw [groupMap_succ ht]
    exact (embed_injective (X := Bits t)).comp ih

theorem groupStage_injective (i : ℕ) : Function.Injective (groupStage i) :=
  DirectLimit.mk_injective groupMap groupMap_injective i

theorem group_compose {a b c : ℕ} (h : a ≤ b) (k : b ≤ c) (g : G a) :
    groupMap b c k (groupMap a b h g) = groupMap a c (h.trans k) g :=
  DirectedSystem.map_map (f := fun i j h => (groupMap i j h : G i → G j)) h k g

def laterVector (n k : ℕ) (g : G k) : SpaceLimit :=
  stage (max n k) (family n (max n k) (le_max_left n k) (groupMap k _ (le_max_right n k) g))

theorem later_compat (n i j : ℕ) (h : i ≤ j) (g : G i) :
    laterVector n i g = laterVector n j (groupMap i j h g) := by
  unfold laterVector
  have hh : max n i ≤ max n j := max_le_max_left n h
  rw [← family_consistent (le_max_left n i) hh,group_compose,group_compose]

def localVector (n : ℕ) (g : GroupLimit) : Hilbert :=
  ((DirectLimit.lift groupMap (laterVector n) (later_compat n) g : SpaceLimit) : Hilbert)

theorem vector_stage {n k : ℕ} (h : n ≤ k) (g : G k) :
    localVector n (groupStage k g) = hilbertStage k (family n k h g) := by
  change ((laterVector n k g : SpaceLimit) : Hilbert) = ((stage k (family n k h g) : SpaceLimit) : Hilbert)
  exact congrArg (fun x : SpaceLimit => (x : Hilbert)) (family_consistent h (le_max_right n k) g)

theorem local_orth (n : ℕ) : Orthonormal ℂ (localVector n) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  obtain ⟨k,x,y,ha,hb⟩ := DirectLimit.exists_eq_mk₂ groupMap a b
  change a = groupStage k x at ha
  change b = groupStage k y at hb
  let j := max n k
  have hj : n ≤ j := le_max_left .. 
  have hk : k ≤ j := le_max_right ..
  rw [ha,hb,raiseG hk x,raiseG hk y,vector_stage hj,vector_stage hj]
  simp only [LinearIsometry.inner_map_map,orthonormal_iff_ite.mp (family_orth hj),
    (groupStage_injective j).eq_iff]

theorem local_spans (n : ℕ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (localVector n))).topologicalClosure := by
  let S := Submodule.span ℂ (Set.range (localVector n))
  suffices h : Dense (S : Set Hilbert) by
    exact (Submodule.dense_iff_topologicalClosure_eq_top.mp h).ge
  apply (Completion.denseRange_coe (α := SpaceLimit)).mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨k,hk,v,rfl⟩ := aboveV n x
  have hle : Submodule.span ℂ (Set.range (family n k hk)) ≤ S.comap (hilbertStage k).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change hilbertStage k (family n k hk g) ∈ S
    rw [← vector_stage hk]
    exact Submodule.subset_span ⟨_,rfl⟩
  rw [stage_spans] at hle
  exact hle (show v ∈ (⊤ : Submodule ℂ (V k)) from trivial)

def localBasis (n : ℕ) : HilbertBasis GroupLimit ℂ Hilbert := HilbertBasis.mk (local_orth n) (local_spans n)

theorem permutes_basis (n : ℕ) (a : G n) (g : GroupLimit) :
    representation (groupStage n a) (localBasis n g) = localBasis n (groupStage n a * g) := by
  have hb : ⇑(localBasis n) = localVector n := HilbertBasis.coe_mk _ _
  rw [hb]
  obtain ⟨k,h,x,rfl⟩ := aboveG n g
  rw [raiseG h a]
  have hm (s t : G k) : groupStage k s * groupStage k t = groupStage k (s*t) := DirectLimit.mul_def ..
  rw [hm,vector_stage h,vector_stage h]
  change hilbertAct (groupStage k (groupMap n k h a)) ((stage k (family n k h x) : SpaceLimit) : Hilbert) =
    ((stage k (family n k h _) : SpaceLimit) : Hilbert)
  rw [hilbertAct_stage,act_stage,family_equivariant h]

end
end

section
noncomputable section

theorem groupStage_mul (n : ℕ) (g h : G n) : groupStage n (g*h) = groupStage n g * groupStage n h :=
  (DirectLimit.mul_def ..).symm

theorem groupStage_one (n : ℕ) : groupStage n 1 = 1 := (DirectLimit.one_def ..).symm

def orbitRel (n : ℕ) : Setoid GroupLimit where
  r a b := ∃ t : G n, groupStage n t * a = b
  iseqv := {
    refl a := ⟨1,by rw [groupStage_one,_root_.one_mul]⟩
    symm := by
      rintro a b ⟨t,rfl⟩
      exact ⟨t⁻¹,by rw [← _root_.mul_assoc,← groupStage_mul,inv_mul_cancel,groupStage_one,_root_.one_mul]⟩
    trans := by
      rintro a b c ⟨s,rfl⟩ ⟨t,rfl⟩
      exact ⟨t*s,by rw [groupStage_mul,_root_.mul_assoc]⟩ }

abbrev OrbitIndex (n : ℕ) := Quotient (orbitRel n)

def orbitKey (n : ℕ) (a : GroupLimit) : OrbitIndex n := Quotient.mk _ a

theorem orbit_key_shift (n : ℕ) (g : G n) (x : GroupLimit) :
    orbitKey n (groupStage n g * x) = orbitKey n x := by
  symm
  apply Quotient.sound (s := orbitRel n)
  exact ⟨g,rfl⟩

def orbitProduct (n : ℕ) (p : G n × OrbitIndex n) : GroupLimit := groupStage n p.1 * p.2.out

theorem orbit_map_bijective (n : ℕ) : Function.Bijective (orbitProduct n) := by
  constructor
  · rintro ⟨g,q⟩ ⟨h,r⟩ he
    change groupStage n g * q.out = groupStage n h * r.out at he
    have eqr := congrArg (orbitKey n) he
    rw [orbit_key_shift,orbit_key_shift] at eqr
    have qr : q=r := q.out_eq.symm.trans (eqr.trans r.out_eq)
    subst r
    exact Prod.ext (groupStage_injective n (mul_right_cancel he)) rfl
  · intro x
    let q := orbitKey n x
    have eq : @Quotient.mk _ (orbitRel n) q.out = Quotient.mk _ x := q.out_eq
    obtain ⟨g,hg⟩ := Quotient.exact eq
    exact ⟨(g,q),hg⟩

instance groupInfinite : Infinite GroupLimit := by
  apply not_finite_iff_infinite.mp
  intro hf
  letI := Fintype.ofFinite GroupLimit
  let n := Fintype.card GroupLimit
  have hc := Fintype.card_le_of_injective (groupStage n) (groupStage_injective n)
  change Fintype.card (Equiv.Perm (Bits n)) ≤ n at hc
  rw [Fintype.card_perm,bits_card] at hc
  have hn : n < 2^n := Nat.lt_two_pow_self
  have hb := Nat.self_le_factorial (2^n)
  omega

instance orbitInfinite (n : ℕ) : Infinite (OrbitIndex n) := by
  apply not_finite_iff_infinite.mp
  intro hf
  haveI : Finite GroupLimit := Finite.of_surjective (orbitProduct n) (orbit_map_bijective n).surjective
  exact not_finite GroupLimit

def orbitEnumeration (n : ℕ) : ℕ ≃ OrbitIndex n := nonempty_equiv_of_countable.some

def regularLabels (n : ℕ) : G n × ℕ ≃ GroupLimit :=
  ((Equiv.refl (G n)).prodCongr (orbitEnumeration n)).trans
    (Equiv.ofBijective (orbitProduct n) (orbit_map_bijective n))

theorem labels_action (n : ℕ) (a g : G n) (m : ℕ) :
    groupStage n a * regularLabels n (g,m) = regularLabels n (a*g,m) := by
  change groupStage n a * (groupStage n g * _) = groupStage n (a*g) * _
  rw [groupStage_mul,_root_.mul_assoc]
  rfl

def regularBasisAt (n : ℕ) : HilbertBasis (G n × ℕ) ℂ Hilbert :=
  HilbertBasis.mk ((local_orth n).comp _ (regularLabels n).injective) (by
    rw [(regularLabels n).surjective.range_comp];exact local_spans n)

theorem regular_action (n : ℕ) (a g : G n) (m : ℕ) :
    representation (groupStage n a) (regularBasisAt n (g,m)) = regularBasisAt n (a*g,m) := by
  have h : ⇑(regularBasisAt n) = localVector n ∘ regularLabels n := HilbertBasis.coe_mk _ _
  have b : ⇑(localBasis n) = localVector n := HilbertBasis.coe_mk _ _
  rw [h]
  simp only [Function.comp_apply, ← b,permutes_basis,labels_action]

end
end

section
noncomputable section

open UniformSpace

open scoped TensorProduct

theorem full :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧ ¬FiniteDimensional ℂ H ∧
      ∃ ρ : GroupLimit →* (H ≃ₗᵢ[ℂ] H),
        (∀ n : ℕ, ∃ b : HilbertBasis (G n × ℕ) ℂ H, ∀ (a g : G n) (m : ℕ),
          ρ (groupStage n a) (b (g,m)) = b (a*g,m)) ∧
        (∀ T : H →L[ℂ] Completion (H ⊗[ℂ] H),
          (∀ g x, T (ρ g x) = completedSquare (ρ g).toLinearIsometry (T x)) → T = 0) ∧
        ¬∃ S : H →ₗᵢ[ℂ] Completion (H ⊗[ℂ] H),
          ∀ g x, S (ρ g x) = completedSquare (ρ g).toLinearIsometry (S x) := by
  refine ⟨Hilbert,inferInstance,inferInstance,inferInstance,inferInstance,hilbert_infinite,
    representation,(fun n => ⟨regularBasisAt n,regular_action n⟩),no_intertwiner,?_⟩
  rintro ⟨S,hS⟩
  have he := no_intertwiner S.toContinuousLinearMap hS
  have hzero (x : Hilbert) : S x = 0 := DFunLike.congr_fun he x
  haveI : Nontrivial Hilbert := (hilbertStage 0).injective.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0 : Hilbert)
  exact hv (S.injective ((hzero v).trans (S.map_zero.symm)))

end
end

end OMA.S_mo_238684

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238684.main) := by
  intro hall
  obtain ⟨H,iAdd,iInner,iComplete,hsep,hinf,ρ,hreg,_,hno⟩ := OMA.S_mo_238684.full
  exact hno (@hall H iAdd iInner iComplete hsep hinf ρ hreg)
