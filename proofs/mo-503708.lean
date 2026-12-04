import OMAStatements.S_mo_503708

namespace FreeExpansionProof
open OMA.S_mo_503708
universe u
theorem eval_subst {σ X Y A : Type u} {a : σ → ℕ} (ops : Operations σ a A)
    (v : Y → A) (s : X → Term σ a Y) (t : Term σ a X) :
    eval ops v (subst s t) = eval ops (fun x => eval ops v (s x)) t := by
  induction t with
  | var => rfl
  | app g w ih => simp only [subst,eval,ih]

theorem eval_old {σ τ X A : Type u} {a : σ → ℕ} {b : τ → ℕ}
    (old : Operations σ a A) (extra : Operations τ b A) (gen : X → A)
    (t : Term σ a X) :
    eval (combined old extra) gen (oldTerm b t) = eval old gen t := by
  induction t with
  | var => rfl
  | app g w ih => exact congrArg (old g) (funext ih)

end FreeExpansionProof

namespace FreeExpansionProof
open OMA.S_mo_503708
universe u
variable {σ τ X A : Type u} {a : σ → ℕ} {b : τ → ℕ}
variable (old : Operations σ a A) (gen : X → A) (surj : Function.Surjective (eval old gen))
variable (E : Equations (σ ⊕ τ) (Sum.elim a b))
variable (R : Term (σ ⊕ τ) (Sum.elim a b) X → Term (σ ⊕ τ) (Sum.elim a b) X → Prop)

include surj

private theorem presents_of_kernel (extra : Operations τ b A) (laws : Models (combined old extra) E)
    (kernel : ∀ s t, R s t ↔ eval (combined old extra) gen s = eval (combined old extra) gen t) :
    Presents old gen E R where
  equiv := ⟨fun x => (kernel x x).mpr rfl,
    fun h => (kernel _ _).mpr ((kernel _ _).mp h).symm,
    fun h k => (kernel _ _).mpr (((kernel _ _).mp h).trans ((kernel _ _).mp k))⟩
  compat g s t h := (kernel _ _).mpr (congrArg ((combined old extra) g)
    (funext (fun j => (kernel _ _).mp (h j))))
  laws e he v := (kernel _ _).mpr (by simp only [eval_subst];apply laws e he)
  faithful s t := by rw [kernel,eval_old,eval_old]
  total t := by
    obtain ⟨s,hs⟩ := surj (eval (combined old extra) gen t)
    exact ⟨s,(kernel _ _).mpr (by rw [eval_old,hs])⟩

/-- The possible equational expansions of a generated algebra correspond
one-to-one to the congruences giving presentations with its prescribed reduct. -/
theorem presentation_criterion :
    Presents old gen E R ↔ ∃! extra : Operations τ b A, Models (combined old extra) E ∧
      ∀ s t, R s t ↔ eval (combined old extra) gen s = eval (combined old extra) gen t := by
  classical
  constructor
  · intro h
    let rep (x : A) := (surj x).choose
    have repVal (x : A) : eval old gen (rep x)=x := (surj x).choose_spec
    let embed (x : A) := oldTerm b (rep x)
    let norm (s : Term (σ ⊕ τ) (Sum.elim a b) X) := eval old gen (h.total s).choose
    have repr (t) : R t (embed (norm t)) := by
      apply h.equiv.trans (h.total t).choose_spec
      exact (h.faithful _ _).mpr (repVal _).symm
    have kernel (s t) : R s t ↔ norm s = norm t := by
      constructor
      · intro eq
        have e := h.equiv.trans (h.equiv.symm (repr s)) (h.equiv.trans eq (repr t))
        simpa only [repVal] using (h.faithful _ _).mp e
      · intro eq
        exact h.equiv.trans (repr s) (eq ▸ h.equiv.symm (repr t))
    have normOld (t) : norm (oldTerm b t)=eval old gen t := by
      have e := (h.faithful _ _).mp (repr (oldTerm b t))
      simpa only [repVal] using e.symm
    let extra : Operations τ b A := fun g v => norm (.app (.inr g) (fun j => embed (v j)))
    have evaluate (t) : eval (combined old extra) gen t = norm t := by
      induction t with
      | var x => exact (normOld (.var x)).symm
      | app g w ih =>
        obtain g|g := g
        · have step := (kernel _ _).mp (h.compat (.inl g) _ _ (fun j => repr (w j)))
          have base := normOld (.app g (fun j => rep (norm (w j))))
          change norm (.app (.inl g) _) = _ at base
          rw [step,base]
          simp only [eval,combined,repVal,ih]
          rfl
        · have step := (kernel _ _).mp (h.compat (.inr g) _ _ (fun j => repr (w j)))
          simpa only [eval,combined,extra,ih] using step.symm
    have agrees (s t) := (kernel s t).trans (by rw [← evaluate,← evaluate] :
      norm s=norm t ↔ eval (combined old extra) gen s=eval (combined old extra) gen t)
    refine ⟨extra,⟨?_,agrees⟩,?_⟩
    · intro e he v
      have law := (agrees _ _).mp (h.laws e he (fun x => embed (v x)))
      simpa only [eval_subst,embed,eval_old,repVal] using law
    · rintro other ⟨_,same⟩
      funext g v
      let t : Term (σ ⊕ τ) (Sum.elim a b) X := .app (.inr g) (fun j => embed (v j))
      have e := (same _ _).mp (repr t)
      simpa only [t,eval,combined,embed,eval_old,repVal] using e
  · rintro ⟨extra,⟨laws,kernel⟩,_⟩
    exact presents_of_kernel old gen surj E R extra laws kernel

/-- In particular, existence of an expansion can be tested entirely on the
expanded term algebra, for every generating family of the reduct. -/
theorem expansion_iff_presentation :
    (∃ extra : Operations τ b A, Models (combined old extra) E) ↔
    ∃ R, Presents old gen E R := by
  constructor
  · rintro ⟨extra,law⟩
    let K := fun s t => eval (combined old extra) gen s = eval (combined old extra) gen t
    exact ⟨K,presents_of_kernel old gen surj E K extra law (fun _ _ => Iff.rfl)⟩
  · rintro ⟨K,h⟩
    obtain ⟨extra,⟨law,_⟩,_⟩ := (presentation_criterion old gen surj E K).mp h
    exact ⟨extra,law⟩

end FreeExpansionProof

namespace FreeExpansionProof
open OMA.S_mo_503708
universe u
theorem zero_iff_factor {A : Type u} [AddCommMonoid A] {sub : A → A → A}
    (h : MonusLaws 0 (·+·) sub) (x y : A) :
    sub x y=0 ↔ ∃ z, x+z=y := by
  constructor
  · intro e
    exact ⟨sub y x,by simpa only [e,add_zero] using h.balance x y⟩
  · rintro ⟨w,rfl⟩
    rw [← h.iter,h.self,h.zero]

theorem monus_on_free (ι : Type u) :
    ∃! sub : (ι →₀ ℕ) → (ι →₀ ℕ) → (ι →₀ ℕ), MonusLaws 0 (·+·) sub := by
  classical
  have canon : MonusLaws (0 : ι →₀ ℕ) (·+·) (·-·) := by
    constructor
    · exact tsub_self
    · exact zero_tsub
    · intro x y
      ext j
      simp only [Finsupp.add_apply,Finsupp.tsub_apply]
      omega
    · intro x y z
      ext j
      simp only [Finsupp.add_apply,Finsupp.tsub_apply]
      omega
  refine ⟨(·-·),canon,?_⟩
  intro sub hs
  have zero (x y : ι →₀ ℕ) : sub x y=0 ↔ x≤y := by
    rw [zero_iff_factor hs]
    exact ⟨fun ⟨w,hw⟩ => hw ▸ le_self_add,fun h => ⟨y-x,add_tsub_cancel_of_le h⟩⟩
  have adj (x y z : ι →₀ ℕ) : sub x y ≤ z ↔ x ≤ y+z := by
    rw [← zero,hs.iter,zero]
  funext x y
  apply le_antisymm
  · apply (adj x y _).mpr
    exact le_add_tsub
  · exact tsub_le_iff_left.mpr ((adj x y _).mp le_rfl)

/-- The extra translation-cancellation equation holds on all expanded free
objects and fails on the Boolean commutative monoid with join as addition. -/
theorem separating_equation (ι : Type u) :
    (∀ x y z : ι →₀ ℕ, (x+z)-(y+z)=x-y) ∧
    (Std.Associative Bool.or ∧ Std.Commutative Bool.or ∧
     (∀ x, Bool.or false x=x) ∧ MonusLaws false Bool.or (fun x y => x && !y) ∧
     ∃ x y z : Bool, ((x || z) && !(y || z)) ≠ (x && !y)) := by
  constructor
  · intro x y z
    ext i
    simp only [Finsupp.tsub_apply,Finsupp.add_apply]
    omega
  · refine ⟨⟨?_⟩,⟨?_⟩,?_,⟨?_,?_,?_,?_⟩,true,false,true,by decide⟩
    all_goals decide

end FreeExpansionProof

namespace FreeExpansionProof
open OMA.S_mo_503708
open Finsupp
universe u v

private theorem basis_ext {I : Type u} {B : Type v} [AddCommMonoid B]
    {f g : (I →₀ ℕ) →+ B} (h : ∀ i, f (single i 1)=g (single i 1)) : f=g := by
  apply Finsupp.addHom_ext'
  intro i
  apply AddMonoidHom.ext_nat
  exact h i

/-- The usual universal property also fixes the meaning of free objects in
the example for generator sets of every cardinality, including zero. -/
theorem free_commutative_monoid (I : Type u) (B : Type v) [AddCommMonoid B] (v : I → B) :
    ∃! f : (I →₀ ℕ) →+ B, ∀ i, f (single i 1)=v i := by
  let F := Finsupp.liftAddHom (fun i => multiplesHom B (v i))
  have onBasis (i) : F (single i 1)=v i := by
    rw [show F (single i 1) = multiplesHom B (v i) 1 from Finsupp.liftAddHom_apply_single _ _ _]
    simp
  exact ⟨F,onBasis,fun g hg => basis_ext (fun i => (hg i).trans (onBasis i).symm)⟩

private theorem sub_independent_basis {I : Type u} {i k : I} (h : i ≠ k) :
    (single i 1 : I →₀ ℕ) - single k 1=single i 1 := by
  classical
  ext j
  by_cases a : i=j
  · subst j;simp [tsub_apply,single_eq_of_ne h]
  · simp [tsub_apply,single_eq_of_ne (Ne.symm a)]

/-- A map between free commutative monoids preserves the unique monus
exactly when different input generators have disjoint output supports. -/
theorem hom_criterion {I : Type u} {J : Type v} (f : (I →₀ ℕ) →+ (J →₀ ℕ)) :
    (∀ x y, f (x-y)=f x-f y) ↔
    ∀ i k : I, i ≠ k → ∀ j : J, f (single i 1) j=0 ∨ f (single k 1) j=0 := by
  classical
  constructor
  · intro preserves i k neq j
    have eq := congrArg (fun w : J →₀ ℕ => w j) (preserves (single i 1) (single k 1))
    rw [sub_independent_basis neq] at eq
    change f (single i 1) j=f (single i 1) j-f (single k 1) j at eq
    omega
  · intro sep x y
    ext j
    let row : (I →₀ ℕ) →+ ℕ := (Finsupp.applyAddHom j).comp f
    by_cases nonzero : ∃ i : I, row (single i 1) ≠ 0
    · obtain ⟨k,hk⟩ := nonzero
      let w := row (single k 1)
      let only : (I →₀ ℕ) →+ ℕ := (multiplesHom ℕ w).comp (Finsupp.applyAddHom k)
      have eq : row=only := by
        apply basis_ext
        intro i
        by_cases hi : i=k
        · subst i; simp [only,w]
        · have z := (sep i k hi j).resolve_right hk
          calc
            row (single i 1)=0 := z
            _ = only (single i 1) := by simp [only,Finsupp.single_eq_of_ne (Ne.symm hi)]
      have value (t : I →₀ ℕ) : f t j=t k*w := by
        have v := DFunLike.congr_fun eq t
        simpa [row,only] using v
      change f (x-y) j=f x j-f y j
      rw [value,value,value,Finsupp.tsub_apply,Nat.sub_mul]
    · push Not at nonzero
      have eq : row=0 := basis_ext (fun i => nonzero i)
      have value (t : I →₀ ℕ) : f t j=0 := DFunLike.congr_fun eq t
      change f (x-y) j=f x j-f y j
      rw [value,value,value,Nat.sub_self]

/-- Identifying two generators is a base homomorphism that cannot respect
the uniquely determined extra operation. -/
theorem folded_generators :
    ∃ f : (Bool →₀ ℕ) →+ (Unit →₀ ℕ), (∀ i, f (single i 1)=single () 1) ∧
      ¬ ∀ x y, f (x-y)=f x-f y := by
  obtain ⟨f,h,_⟩ := free_commutative_monoid Bool (Unit →₀ ℕ) (fun _ => single () 1)
  refine ⟨f,h,?_⟩
  intro good
  have bad := (hom_criterion f).mp good true false (by decide) ()
  simp [h] at bad

end FreeExpansionProof

namespace FreeExpansionProof
open OMA.S_mo_503708
universe u v
private theorem bag_coordinate {I : Type u} {V : Type v}
    (s : BagTerm V) (v : V → I →₀ ℕ) (i : I) :
    bagEval v s i = bagEval (fun x => v x i) s := by
  induction s with
  | zero => rfl
  | var => rfl
  | plus s t hs ht => simp only [bagEval,Finsupp.add_apply,hs,ht]
  | minus s t hs ht => simp only [bagEval,Finsupp.tsub_apply,hs,ht]

/-- Every nonempty-rank expanded free object has exactly the equational
theory of the nonnegative integers with truncated subtraction. -/
theorem identities_of_free (I : Type u) [Nonempty I] {V : Type v} (s t : BagTerm V) :
    (∀ v : V → I →₀ ℕ, bagEval v s=bagEval v t) ↔
    (∀ v : V → ℕ, bagEval v s=bagEval v t) := by
  constructor
  · intro h v
    let i := Classical.choice (inferInstance : Nonempty I)
    have e := congrArg (fun f : I →₀ ℕ => f i) (h (fun x => Finsupp.single i (v x)))
    simpa only [bag_coordinate,Finsupp.single_eq_same] using e
  · intro h v
    ext i
    rw [bag_coordinate,bag_coordinate,h]

end FreeExpansionProof

open FreeExpansionProof in
theorem OMA.solution : type_of% @OMA.S_mo_503708.main := by
  refine ⟨?_,free_commutative_monoid,monus_on_free,?_,?_,folded_generators,?_,?_⟩
  · intro σ τ X A a b old gen surj E
    exact ⟨expansion_iff_presentation old gen surj E, presentation_criterion old gen surj E⟩
  · intro I inst V s t
    exact identities_of_free I s t
  · intro I J f
    exact hom_criterion f
  · exact fun I => (separating_equation I).1
  · exact (separating_equation Unit).2
