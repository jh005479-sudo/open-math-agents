import OMAStatements.S_mo_392075

/-!
Use finite plays paired with possible outcomes and infinite plays paired with
actual outcomes. A finite history cylinder projects onto the open intersection
of its responses. Player I can refine that cylinder inside any specified open
neighborhood of an outcome. Along an infinite nested chain the winning
strategy supplies an outcome. Conversely, Player II chooses nested members
of the source π-base and projects them onto the target.
-/

namespace ChoquetImage
open OMA.S_mo_392075
universe u
variable {X : Type u} [TopologicalSpace X] (σ : Strategy X)

def Agree (n : ℕ) (a b : ℕ → Move X) := ∀ i < n, a i = b i

theorem state_agree {a b : ℕ → Move X} (n : ℕ) (h : Agree n a b) :
    σ.state a n = σ.state b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Strategy.state]
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]

theorem answer_agree {a b : ℕ → Move X} {n : ℕ} (h : Agree (n+1) a b) :
    σ.answer a n=σ.answer b n := by
  unfold Strategy.answer
  rw [state_agree σ n (fun i hi => h i (by omega)),h n (by omega)]

def Legal (a : ℕ → Move X) (n : ℕ) :=
  ∀ i, i+1 < n → (a (i+1)).carrier ⊆ (σ.answer a i).carrier

def area (a : ℕ → Move X) (n : ℕ) : Set X :=
  {x | ∀ i < n, x ∈ (σ.answer a i).carrier}

theorem open_area (a : ℕ → Move X) (n : ℕ) : IsOpen (area σ a n) := by
  induction n with
  | zero => simpa [area] using (isOpen_univ : IsOpen (Set.univ : Set X))
  | succ n ih =>
    have eqn : area σ a (n+1) = area σ a n ∩ (σ.answer a n).carrier := by
      ext x
      constructor
      · exact fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩
      · rintro ⟨h,k⟩ i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with t|rfl
        · exact h i t
        · exact k
    rw [eqn]
    exact ih.inter (σ.answer a n).isOpen

structure Point where
  x : X
  moves : ℕ → Move X
  seen : ℕ → Prop
  zero : seen 0
  down : ∀ {n m}, n ≤ m → seen m → seen n
  legal : ∀ n, seen n → Legal σ moves n
  mem : ∀ n, seen n → x ∈ area σ moves n

def finitePt (a : ℕ → Move X) (n : ℕ) (h : Legal σ a n) (x : X)
    (hx : x ∈ area σ a n) : Point σ where
  x := x
  moves := a
  seen k := k ≤ n
  zero := Nat.zero_le _
  down := fun le₁ le₂ => le₁.trans le₂
  legal := fun k hk i hi => h i (by omega)
  mem := fun k hk i hi => hx i (by omega)

def cylinder (a : ℕ → Move X) (n : ℕ) : Set (Point σ) :=
  {q | q.seen n ∧ Agree n q.moves a}

theorem cyl_mono {a b : ℕ → Move X} {n m : ℕ} (hn : n ≤ m) (he : Agree n b a) :
    cylinder σ b m ⊆ cylinder σ a n := by
  rintro q ⟨hq,hb⟩
  exact ⟨q.down hn hq, fun i hi => (hb i (by omega)).trans (he i hi)⟩

end ChoquetImage

namespace ChoquetImage
open OMA.S_mo_392075
universe u
variable {X : Type u} [TopologicalSpace X] (σ : Strategy X)

def BasicAt (q : Point σ) (W : Set (Point σ)) : Prop :=
  ∃ n, q.seen n ∧ ∃ U : Set X, IsOpen U ∧ q.x ∈ U ∧
    ∀ z ∈ cylinder σ q.moves n, z.x ∈ U → z ∈ W

instance : TopologicalSpace (Point σ) where
  IsOpen W := ∀ q ∈ W, BasicAt σ q W
  isOpen_univ := fun q _ => ⟨0,q.zero,Set.univ,isOpen_univ,Set.mem_univ _,fun _ _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro A B hA hB q hq
    obtain ⟨n,hn,U,hu,hx,h⟩ := hA q hq.1
    obtain ⟨m,hm,V,hv,hy,k⟩ := hB q hq.2
    have seen : q.seen (max n m) := by rcases le_total n m with e|e <;> simp [e,hn,hm]
    refine ⟨max n m,seen,U∩V,hu.inter hv,⟨hx,hy⟩,?_⟩
    intro z hz hh
    exact ⟨h z (cyl_mono σ (Nat.le_max_left ..) (fun _ _ => rfl) hz) hh.1,
      k z (cyl_mono σ (Nat.le_max_right ..) (fun _ _ => rfl) hz) hh.2⟩
  isOpen_sUnion := by
    intro S hS q hq
    obtain ⟨W,hw,hx⟩ := hq
    obtain ⟨n,hn,U,hu,hy,h⟩ := hS W hw q hx
    exact ⟨n,hn,U,hu,hy,fun z hz he => Set.mem_sUnion_of_mem (h z hz he) hw⟩

theorem open_cylinder (a : ℕ → Move X) (n : ℕ) : IsOpen (cylinder σ a n) := by
  intro q hq
  exact ⟨n,hq.1,Set.univ,isOpen_univ,Set.mem_univ _,fun _ hz _ => cyl_mono σ le_rfl hq.2 hz⟩

theorem continuous_x : Continuous (Point.x (σ:=σ)) := by
  apply continuous_def.mpr
  intro U hU q hq
  exact ⟨0,q.zero,U,hU,hq,fun _ _ h => h⟩

theorem open_x : IsOpenMap (Point.x (σ:=σ)) := by
  intro W hW
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨q,hq,rfl⟩
  obtain ⟨n,hn,U,hu,hx,h⟩ := hW q hq
  refine ⟨U ∩ area σ q.moves n,?_,hu.inter (open_area σ _ _),⟨hx,q.mem n hn⟩⟩
  intro y hy
  let z := finitePt σ q.moves n (q.legal n hn) y hy.2
  exact ⟨z,h z ⟨le_rfl,fun _ _ => rfl⟩ hy.1,rfl⟩

theorem onto_x [Nonempty X] : Function.Surjective (Point.x (σ:=σ)) := by
  intro x
  let u : Move X := ⟨Set.univ,isOpen_univ,Set.univ_nonempty⟩
  exact ⟨finitePt σ (fun _ => u) 0 (fun _ h => by omega) x (fun _ h => by omega),rfl⟩

end ChoquetImage

namespace ChoquetImage
open OMA.S_mo_392075
universe u
variable {X : Type u} [TopologicalSpace X] (σ : Strategy X)

def baseFamily : Set (Set (Point σ)) :=
  {C | C.Nonempty ∧ ∃ a n, C=cylinder σ a n}

theorem refine_open {W : Set (Point σ)} (hw : IsOpen W) (hne : W.Nonempty) :
    ∃ C ∈ baseFamily σ, C ⊆ W := by
  classical
  obtain ⟨q,hq⟩ := hne
  obtain ⟨n,hn,U,hu,hx,h⟩ := hw q hq
  let m : Move X := ⟨U ∩ area σ q.moves n, hu.inter (open_area σ _ _), ⟨q.x,hx,q.mem n hn⟩⟩
  let b := Function.update q.moves n m
  have old : Agree n b q.moves := fun i hi => Function.update_of_ne hi.ne m q.moves
  have bn : b n=m := Function.update_self ..
  have legal : Legal σ b (n+1) := by
    intro i hi
    have hr := answer_agree σ (n:=i) (fun j hj => old j (by omega))
    rw [hr]
    by_cases e : i+1=n
    · rw [e,bn]
      exact fun x hx => hx.2 i (by omega)
    · rw [old (i+1) (by omega)]
      exact q.legal n hn i (by omega)
  obtain ⟨y,hy⟩ := (σ.answer b n).nonempty
  have hbm : y ∈ m.carrier := bn ▸ σ.inside (σ.state b n) (b n) hy
  have harea : y ∈ area σ b (n+1) := by
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with t|rfl
    · rw [answer_agree σ (b:=q.moves) (fun j hj => old j (by omega))]
      exact hbm.2 i t
    · exact hy
  let z := finitePt σ b (n+1) legal y harea
  refine ⟨cylinder σ b (n+1),⟨⟨z,le_rfl,fun _ _ => rfl⟩,b,n+1,rfl⟩,?_⟩
  intro z hz
  apply h z (cyl_mono σ (Nat.le_succ n) old hz)
  have last := z.mem (n+1) hz.1 n (by omega)
  have sub := σ.inside (σ.state z.moves n) (z.moves n) last
  rw [hz.2 n (by omega),bn] at sub
  exact sub.1

theorem cylinder_order {a b : ℕ → Move X} {n m : ℕ}
    (hne : (cylinder σ b m).Nonempty) (h : cylinder σ b m ⊆ cylinder σ a n) :
    n ≤ m ∧ Agree n b a := by
  obtain ⟨q,hq⟩ := hne
  let z := finitePt σ q.moves m (q.legal m hq.1) q.x (q.mem m hq.1)
  have e := h (show z ∈ cylinder σ b m from ⟨le_rfl,hq.2⟩)
  have nm : n ≤ m := e.1
  exact ⟨nm,fun i hi => (hq.2 i (by omega)).symm.trans (e.2 i hi)⟩

end ChoquetImage

namespace ChoquetImage
open OMA.S_mo_392075
universe u
variable {X : Type u} [TopologicalSpace X] (σ : Strategy X)

theorem finish_branch (winning : Wins σ) (A : ℕ → Set (Point σ))
    (hb : ∀ n, A n ∈ baseFamily σ) (hnext : ∀ n, A (n+1) ⊆ A n) :
    ∃ z, ∀ n, z ∈ A n := by
  classical
  choose v d hd using (fun n => (hb n).2)
  have anti : Antitone A := antitone_nat_of_succ_le hnext
  have ne (k : ℕ) : (cylinder σ (v k) (d k)).Nonempty := hd k ▸ (hb k).1
  have cmp {j k : ℕ} (hjk : j ≤ k) :
      d j ≤ d k ∧ Agree (d j) (v k) (v j) := by
    apply cylinder_order σ (ne k)
    rw [← hd j,← hd k]
    exact anti hjk
  have compat {j k i : ℕ} (hj : i < d j) (hk : i < d k) : v j i=v k i := by
    rcases le_total j k with h|h
    · exact ((cmp h).2 i hj).symm
    · exact (cmp h).2 i hk
  by_cases unbounded : ∀ i, ∃ k, i < d k
  · choose stage hs using unbounded
    let a : ℕ → Move X := fun i => v (stage i) i
    have consistent (k : ℕ) : Agree (d k) a (v k) :=
      fun i hi => compat (hs i) hi
    have legal (i : ℕ) : (a (i+1)).carrier ⊆ (σ.answer a i).carrier := by
      let k := stage (i+1)
      have nd : i+1 < d k := hs (i+1)
      obtain ⟨q,hq⟩ := ne k
      have agr : Agree (d k) a q.moves :=
        fun j hj => (consistent k j hj).trans (hq.2 j hj).symm
      rw [agr (i+1) nd,answer_agree σ (b:=q.moves) (fun j hj => agr j (by omega))]
      exact q.legal (d k) hq.1 i nd
    obtain ⟨x,hx⟩ := winning a legal
    let z : Point σ := ⟨x,a,fun _ => True,trivial,fun _ _ => trivial,
      fun _ _ i _ => legal i,fun _ _ i _ => hx i⟩
    exact ⟨z,fun k => hd k ▸ (show z ∈ cylinder σ (v k) (d k) from ⟨trivial,consistent k⟩)⟩
  · push Not at unbounded
    obtain ⟨B,hB⟩ := unbounded
    have bd : BddAbove (Set.range d) := ⟨B,fun _ ⟨k,e⟩ => e ▸ hB k⟩
    obtain ⟨j,hj⟩ := Nat.sSup_mem (Set.range_nonempty d) bd
    have biggest (k : ℕ) : d k ≤ d j := by
      rw [hj]
      exact le_csSup bd (Set.mem_range_self k)
    obtain ⟨q,hq⟩ := ne j
    refine ⟨q,fun k => ?_⟩
    rw [hd k]
    exact cyl_mono σ (biggest k) (fun i hi => compat (lt_of_lt_of_le hi (biggest k)) hi) hq

theorem cover_has_base (h : Wins σ) : CompletePiBase (Point σ) := by
  refine ⟨baseFamily σ,?_,fun _ => refine_open σ,finish_branch σ h⟩
  rintro _ ⟨ne,a,n,rfl⟩
  exact ⟨open_cylinder σ a n,ne⟩

end ChoquetImage

namespace ChoquetImage
open OMA.S_mo_392075
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [nX : Nonempty X]
  (f : Y → X) (hc : Continuous f) (ho : IsOpenMap f) (hs : Function.Surjective f)

include f hc ho hs nX in
theorem image_wins (hb : CompletePiBase Y) : ∃ σ : Strategy X, Wins σ := by
  classical
  obtain ⟨B,good,refineB,complete⟩ := hb
  have step (S : Move Y) (U : Move X) :
      ∃ V : Move Y, V.carrier ∈ B ∧ V.carrier ⊆ f ⁻¹' U.carrier ∧
        ((S.carrier ∩ f ⁻¹' U.carrier).Nonempty → V.carrier ⊆ S.carrier) := by
    have op := U.isOpen.preimage hc
    by_cases h : (S.carrier ∩ f ⁻¹' U.carrier).Nonempty
    · obtain ⟨V,hv,sub⟩ := refineB _ (S.isOpen.inter op) h
      exact ⟨⟨V,(good _ hv).1,(good _ hv).2⟩,hv,
        fun x hx => (sub hx).2,fun _ x hx => (sub hx).1⟩
    · obtain ⟨x,hx⟩ := U.nonempty
      obtain ⟨y,rfl⟩ := hs x
      obtain ⟨V,hv,sub⟩ := refineB _ op ⟨y,hx⟩
      exact ⟨⟨V,(good _ hv).1,(good _ hv).2⟩,hv,sub,fun he => (h he).elim⟩
  choose g inB within prior using step
  have : Nonempty Y := by
    obtain ⟨y,_⟩ := hs (Classical.arbitrary X)
    exact ⟨y⟩
  let σ : Strategy X := {
    State := Move Y
    start := ⟨Set.univ,isOpen_univ,Set.univ_nonempty⟩
    next := g
    reply := fun s U => ⟨f '' (g s U).carrier,ho _ (g s U).isOpen,(g s U).nonempty.image f⟩
    inside := fun s U _ ⟨x,hx,e⟩ => e ▸ within s U hx }
  refine ⟨σ,fun U legal => ?_⟩
  let S (n : ℕ) := g (σ.state U n) (U n)
  have sub (n : ℕ) : (S (n+1)).carrier ⊆ (S n).carrier := by
    apply prior (S n) (U (n+1))
    obtain ⟨x,hx⟩ := (U (n+1)).nonempty
    obtain ⟨y,hy,e⟩ := legal n hx
    refine ⟨y,hy,?_⟩
    change f y ∈ (U (n+1)).carrier
    rw [e]
    exact hx
  obtain ⟨y,hy⟩ := complete (fun n => (S n).carrier) (fun n => inB _ _) sub
  exact ⟨f y,fun n => ⟨y,hy n,rfl⟩⟩

end ChoquetImage

namespace ChoquetImage
open OMA.S_mo_392075
universe u

theorem characterization (X : Type u) [TopologicalSpace X] [Nonempty X] :
    (∃ σ : Strategy X, Wins σ) ↔
    ∃ (Y : Type u) (_ : TopologicalSpace Y), CompletePiBase Y ∧
      ∃ f : Y → X, Continuous f ∧ IsOpenMap f ∧ Function.Surjective f := by
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨Point σ,inferInstance,cover_has_base σ h,Point.x,
      continuous_x σ,open_x σ,onto_x σ⟩
  · rintro ⟨Y,top,base,f,hc,ho,hs⟩
    exact image_wins f hc ho hs base

end ChoquetImage

theorem OMA.solution : type_of% @OMA.S_mo_392075.main := @ChoquetImage.characterization
