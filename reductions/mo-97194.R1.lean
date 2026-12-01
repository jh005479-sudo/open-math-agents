import OMAStatements.S_mo_97194
import Mathlib

/-!
# Hamilton factors and regular tournaments

The MathOverflow question asks for a decomposition of a regular bipartite graph into perfect matchings. A distinguished matching M is given. Joining M to each other matching should produce a single Hamiltonian circuit visiting every vertex on both sides.

The formal reduction identifies the problem, in both directions, with Kelly’s Hamilton decomposition conjecture for regular tournaments. Contract each matched pair and orient each other edge from its left endpoint to its right endpoint. The four-cycle condition forbids both orientations of a pair. Each vertex has k incoming and k outgoing neighbours among its 2k possible neighbours, so every pair has exactly one orientation. Conversely, adding a diagonal matching recovers a bipartite instance from any regular tournament. Permutations carry decompositions back and forth, preserving the Hamiltonian requirement.

Two unconditional conclusions hold at every order. The prescribed matching always extends to a complete ordinary factorization, by double counting, Hall’s theorem and repeated removal. For k>0 the factorization can be chosen so at least one partner forms a Hamiltonian circuit with M. The proof constructs a longest directed cycle in the regular tournament. An external vertex of mixed orientation can be inserted. Otherwise all external vertices see the cycle uniformly. Every nonempty proper cut has an incoming edge by the degree counts, and that forces a two-vertex insertion unless the cycle already spans. After transferring the Hamiltonian permutation back, Hall’s theorem completes the remaining factors.

The Lean file proves the full requested factorization for k≤2 and for every prime-order instance whose contracted edges are invariant under translations in cyclic coordinates. In the latter case every nonzero allowed difference defines one spanning cycle, and those cycles partition the arcs. A concrete regular tournament on five vertices also has an undirected Hamiltonian circuit which cannot be traversed in either direction. This illustrates why projection alone needs the orientation information.

H1 is the proved small-order case. H2 asks for directed Hamilton decompositions of regular tournaments on at least seven vertices. The file derives H2 from the original catalog statement and proves the catalog statement from H1 and H2. Kühn and Osthus proved the sufficiently-large-order theorem in the literature. The universal decomposition is the remaining step in this formalization.

The bipartite projection was suggested by Wolfgang in the original MathOverflow discussion. The proof of one spanning cycle uses Camion’s classical tournament theorem argument. The ordinary perfect-matching argument is Hall’s theorem, and the large-order result is due to Daniela Kühn and Deryk Osthus. Sources are https://mathoverflow.net/questions/97194/special-1-factorization-of-regular-bipartite-graphs and https://arxiv.org/abs/1202.6219.
-/

namespace OMA.DirectedMatching
open OMA.S_mo_97194 Set

private def contract {n : ℕ} (A : Fin n → Fin n → Prop) (μ : Equiv.Perm (Fin n))
    (x y : Fin n) : Prop := x≠y ∧ A x (μ y)

theorem contract_asymmetric {n : ℕ} {A : Fin n → Fin n → Prop} {μ : Equiv.Perm (Fin n)}
    (good : GoodMatching A μ) {x y : Fin n} (xy : contract A μ x y) : ¬contract A μ y x :=
  fun yx => good.2 x y xy.1 ⟨xy.2,yx.2⟩

theorem contract_degrees {n k : ℕ} {A : Fin n → Fin n → Prop} {μ : Equiv.Perm (Fin n)}
    (reg : Regular A (k+1)) (good : GoodMatching A μ) : Regular (contract A μ) k := by
  constructor
  · intro x
    let S := {y : Fin n | A x (μ y)}
    have size : S.ncard=k+1 := by
      have E : S=μ ⁻¹' {y | A x y} := rfl
      rw [E,Set.ncard_preimage_of_injective_subset_range μ.injective (by simp [μ.surjective.range_eq])]
      exact reg.1 x
    have hx : x∈S := good.1 x
    have cut : {y | contract A μ x y}=S \ {x} := by ext y;simp [S,contract,ne_comm,and_comm]
    rw [cut]; have sub := Set.ncard_sdiff_singleton_add_one hx;omega
  · intro y
    let S := {x : Fin n | A x (μ y)}
    have size : S.ncard=k+1 := reg.2 _
    have hy : y∈S := good.1 y
    have cut : {x | contract A μ x y}=S \ {y} := by ext x;simp [S,contract,and_comm]
    rw [cut];have sub := Set.ncard_sdiff_singleton_add_one hy;omega

theorem contract_tournament {k : ℕ} {A : Fin (2*k+1) → Fin (2*k+1) → Prop}
    {μ : Equiv.Perm (Fin (2*k+1))} (reg : Regular A (k+1)) (good : GoodMatching A μ)
    {x y : Fin (2*k+1)} (ne : x≠y) : contract A μ x y ∨ contract A μ y x := by
  let O := {z | contract A μ x z}
  let I := {z | contract A μ z x}
  have dis : Disjoint O I := Set.disjoint_left.mpr fun _ hz hy => contract_asymmetric good hz hy
  have d := contract_degrees reg good
  have u : (O ∪ I).ncard=2*k := by rw [Set.ncard_union_eq dis,d.1 x,d.2 x];omega
  have sub : O∪I⊆({x}ᶜ : Set (Fin (2*k+1))) := by
    rintro z (hz|hz)
    · exact fun e => hz.1 (Set.mem_singleton_iff.mp e).symm
    · exact fun e => hz.1 (Set.mem_singleton_iff.mp e)
  have cap : ({x}ᶜ : Set (Fin (2*k+1))).ncard=2*k := by
    rw [Set.ncard_compl];simp
  have eq := Set.eq_of_subset_of_ncard_le sub (by omega)
  have mem : y∈O∪I := eq.symm ▸ (show y∈({x}ᶜ : Set (Fin (2*k+1))) from fun e => ne (Set.mem_singleton_iff.mp e).symm)
  exact mem
end OMA.DirectedMatching

namespace OMA.DirectedMatching
open OMA.S_mo_97194 Finset

theorem card_neighbors {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (univ.filter p).card={x | p x}.ncard := by
  rw [←Set.ncard_coe_finset]
  congr 1
  ext x;simp

theorem regular_permutation {n k : ℕ} {A : Fin n → Fin n → Prop} (reg : Regular A k) (hk : 0<k) :
    ∃ f : Equiv.Perm (Fin n),∀ x,A x (f x) := by
  classical
  have hall (s : Finset (Fin n)) : s.card≤(univ.filter (fun y => ∃ x∈s,A x y)).card := by
    let t := univ.filter (fun y => ∃ x∈s,A x y)
    have rows (x) (hx : x∈s) : t.bipartiteAbove A x = univ.filter (A x) := by
      ext y;simp only [bipartiteAbove,t,mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun h => ⟨⟨x,hx,h⟩,h⟩⟩
    have bounds := card_nsmul_le_card_nsmul (R:=ℕ) A (s:=s) (t:=t) (m:=k) (n:=k)
      (fun x hx => by rw [rows x hx,card_neighbors,reg.1];rfl) (fun y _ => by
        rw [←reg.2 y,←card_neighbors]
        exact card_le_card (filter_subset_filter _ (subset_univ _)))
    exact Nat.le_of_mul_le_mul_right (by simpa using bounds : s.card*k≤t.card*k) hk
  obtain ⟨f,inj,valid⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective A).mp (fun s => by
    convert hall s using 1
    congr 1;ext y;simp only [mem_filter,mem_univ,true_and])
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,valid⟩

theorem delete_matching {n k : ℕ} {A : Fin n → Fin n → Prop} (reg : Regular A (k+1))
    {f : Equiv.Perm (Fin n)} (hf : ∀ x,A x (f x)) : Regular (fun x y => A x y ∧ y≠f x) k := by
  constructor
  · intro x
    have eq : {y | A x y ∧ y≠f x}={y | A x y} \ {f x} := rfl
    rw [eq]
    have c := Set.ncard_sdiff_singleton_add_one (s:={y | A x y}) (a:=f x) (hf x)
    have b := reg.1 x;omega
  · intro y
    have eq : {x | A x y ∧ y≠f x}={x | A x y} \ {f.symm y} := by
      ext x;simp only [Set.mem_setOf_eq,Set.mem_sdiff,Set.mem_singleton_iff]
      rw [←f.apply_eq_iff_eq,f.apply_symm_apply];tauto
    rw [eq]
    have hy : A (f.symm y) y := by simpa using hf (f.symm y)
    have c := Set.ncard_sdiff_singleton_add_one (s:={x | A x y}) (a:=f.symm y) hy
    have b := reg.2 y;omega

private def split {n : ℕ} (k : ℕ) (A : Fin n → Fin n → Prop) : Prop :=
  ∃ σ : Fin k → Equiv.Perm (Fin n), (∀ i x,A x (σ i x)) ∧
    (∀ i j x,i≠j → σ i x≠σ j x) ∧ ∀ x y,A x y → ∃ i, y=σ i x

theorem regular_split {n k : ℕ} {A : Fin n → Fin n → Prop} (reg : Regular A k) : split k A := by
  induction k generalizing A with
  | zero =>
    refine ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,?_⟩
    intro x y h
    have e : {y | A x y}=∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (reg.1 x)
    exact (show False from (Set.eq_empty_iff_forall_notMem.mp e y h)).elim
  | succ k ih =>
    obtain ⟨f,hf⟩ := regular_permutation reg (by omega)
    obtain ⟨σ,valid,disj,cover⟩ := ih (delete_matching reg hf)
    refine ⟨Fin.cases f σ,?_,?_,?_⟩
    · exact Fin.cases hf (fun i x => (valid i x).1)
    · intro i j x dij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact (dij rfl).elim
        | succ j => exact (valid j x).2.symm
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (valid i x).2
        | succ j => exact disj i j x (fun e => dij (congrArg Fin.succ e))
    · intro x y xy
      by_cases matchf : y=f x
      · exact ⟨0,matchf⟩
      obtain ⟨i,hi⟩ := cover x y ⟨xy,matchf⟩
      exact ⟨i.succ,hi⟩
end OMA.DirectedMatching

namespace OMA.DirectedMatching
open OMA.S_mo_97194 Equiv Finset

private def normalized {n k : ℕ} (R : Fin n → Fin n → Prop) (π : Fin k → Perm (Fin n)) : Prop :=
  (∀ i x,R x (π i x)) ∧ (∀ i j x,i≠j → π i x≠π j x) ∧ ∀ x y,R x y → ∃ i,y=π i x

theorem lift_normalized {n k : ℕ} {A : Fin n → Fin n → Prop} {μ : Perm (Fin n)}
    {π : Fin k → Perm (Fin n)} (p : normalized (contract A μ) π) :
    OneFactorization A μ (fun i => μ*π i) := by
  refine ⟨fun i x => (p.1 i x).2,?_,?_,?_⟩
  · intro i x eq; exact (p.1 i x).1 (μ.injective eq).symm
  · intro i j x ne eq; exact p.2.1 i j x ne (μ.injective eq)
  · intro x y xy;by_cases matchf : y=μ x
    · exact .inl matchf
    · have off : contract A μ x (μ.symm y) := by
        refine ⟨fun e => matchf ?_,by simpa using xy⟩
        simpa using (congrArg μ e).symm
      obtain ⟨i,eq⟩ := p.2.2 x _ off
      exact .inr ⟨i,by simpa using congrArg μ eq⟩

theorem lower_factorization {n k : ℕ} {A : Fin n → Fin n → Prop} {μ : Perm (Fin n)}
    {σ : Fin k → Perm (Fin n)} (p : OneFactorization A μ σ) :
    normalized (contract A μ) (fun i => μ⁻¹*σ i) := by
  refine ⟨?_,?_,?_⟩
  · intro i x
    refine ⟨?_,by simpa using p.1 i x⟩
    intro eq
    exact p.2.1 i x (by simpa using (congrArg μ eq).symm)
  · intro i j x ne eq;exact p.2.2.1 i j x ne (by simpa using congrArg μ eq)
  · intro x y xy
    rcases p.2.2.2 x (μ y) xy.2 with equal|⟨i,m⟩
    · exact (xy.1 (μ.injective equal).symm).elim
    · exact ⟨i,by simpa using congrArg μ.symm m⟩

theorem extend_to_factorization {n k : ℕ} {A : Fin n → Fin n → Prop} {μ : Perm (Fin n)}
    (reg : Regular A (k+1)) (good : GoodMatching A μ) :
    ∃ σ : Fin k → Perm (Fin n), OneFactorization A μ σ := by
  obtain ⟨π,hπ⟩ := regular_split (contract_degrees reg good)
  exact ⟨_,lift_normalized (π:=π) hπ⟩

theorem hamilton_iff {n k : ℕ} {A : Fin n → Fin n → Prop} (μ : Perm (Fin n)) :
    (∃ σ : Fin k → Perm (Fin n), OneFactorization A μ σ ∧
      ∀ i,(μ⁻¹*σ i).IsCycle ∧ (μ⁻¹*σ i).support=univ) ↔
    (∃ π : Fin k → Perm (Fin n),normalized (contract A μ) π ∧
      ∀ i,(π i).IsCycle ∧ (π i).support=univ) := by
  constructor
  · rintro ⟨σ,h,cycles⟩;exact ⟨_,lower_factorization h,cycles⟩
  · rintro ⟨π,h,cycles⟩;exact ⟨_,lift_normalized h,fun i => by simpa using cycles i⟩

private def expand {n : ℕ} (R : Fin n → Fin n → Prop) (x y : Fin n) : Prop := y=x ∨ R x y

theorem expand_regular {n k : ℕ} {R : Fin n → Fin n → Prop} (irr : ∀ x,¬R x x)
    (reg : Regular R k) : Regular (expand R) (k+1) := by
  constructor
  · intro x;have eq : {y | expand R x y}=insert x {y | R x y} := rfl
    rw [eq,Set.ncard_insert_of_notMem (s:={y | R x y}) (irr x),reg.1]
  · intro y;have eq : {x | expand R x y}=insert y {x | R x y} := by ext x;simp [expand,eq_comm]
    rw [eq,Set.ncard_insert_of_notMem (s:={x | R x y}) (irr y),reg.2]

theorem expand_good {n : ℕ} {R : Fin n → Fin n → Prop}
    (asym : ∀ x y,R x y → ¬R y x) : GoodMatching (expand R) 1 := by
  refine ⟨fun _ => .inl rfl,?_⟩
  intro x y ne both
  exact asym x y (both.1.resolve_left ne.symm) (both.2.resolve_left ne)

theorem contract_expand {n : ℕ} {R : Fin n → Fin n → Prop} (irr : ∀ x, ¬R x x) :
    contract (expand R) 1=R := by
  funext x y;apply propext
  change (x≠y ∧ (y=x ∨ R x y)) ↔ R x y
  exact ⟨fun ⟨ne,ok⟩ => ok.resolve_left ne.symm,fun xy => ⟨fun e => irr _ (e ▸ xy),.inr xy⟩⟩
end OMA.DirectedMatching

namespace OMA.DirectedMatching
open Equiv Finset OMA.S_mo_97194

private def shift {n p : ℕ} (e : Fin n ≃ ZMod p) (d : ZMod p) : Perm (Fin n) :=
  (e.trans (Equiv.addRight d)).trans e.symm

theorem shift_apply {n p : ℕ} (e : Fin n ≃ ZMod p) (d : ZMod p) (x : Fin n) :
    e (shift e d x)= e x+d := by simp [shift]

theorem shift_pow {n p : ℕ} (e : Fin n ≃ ZMod p) (d : ZMod p) (m : ℕ) (x : Fin n) :
    e ((shift e d ^m) x)=e x+m*d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,shift_apply,ih];push_cast;ring

theorem shift_cycles {n p : ℕ} [Fact p.Prime] (e : Fin n ≃ ZMod p) {d : ZMod p} (hd : d≠0) :
    (shift e d).IsCycle ∧ (shift e d).support=univ := by
  have moved (x) : shift e d x≠x := by
    intro eq
    have t := shift_apply e d x;rw [eq] at t;exact hd (by simpa using (add_left_cancel (show e x+d=e x+0 by simpa using t.symm)))
  constructor
  · refine ⟨e.symm 0,moved _,?_⟩
    intro y _
    let a : ZMod p := e y/d
    refine ⟨(a.val:ℤ),e.injective ?_⟩
    rw [zpow_natCast,shift_pow,ZMod.natCast_zmod_val,e.apply_symm_apply,zero_add]
    exact div_mul_cancel₀ _ hd
  · ext x;simp [Equiv.Perm.mem_support,moved]

theorem prime_difference_factorization {n k p : ℕ} [Fact p.Prime]
    {A : Fin n → Fin n → Prop} (μ : Perm (Fin n)) (e : Fin n ≃ ZMod p)
    (d : Fin k → ZMod p) (nz : ∀ i,d i≠0) (distinct : Function.Injective d)
    (pattern : ∀ x y, contract A μ x y ↔ ∃ i,e y=e x+d i) :
    ∃ σ : Fin k → Perm (Fin n), OneFactorization A μ σ ∧
      ∀ i,(μ⁻¹*σ i).IsCycle ∧ (μ⁻¹*σ i).support=univ := by
  apply (hamilton_iff μ).mpr
  refine ⟨fun i => shift e (d i),?_,fun i => shift_cycles e (nz i)⟩
  refine ⟨fun i x => (pattern _ _).mpr ⟨i,shift_apply e _ x⟩,?_,?_⟩
  · intro i j x ij eq
    have v := congrArg e eq
    simp only [shift_apply] at v
    exact ij (distinct (add_left_cancel v))
  · intro x y xy
    obtain ⟨i,eq⟩ := (pattern x y).mp xy
    exact ⟨i,e.injective (by rw [shift_apply,eq])⟩
end OMA.DirectedMatching

namespace OMA.DirectedMatching
open Equiv Finset OMA.S_mo_97194

theorem translation_invariant_prime {k p : ℕ} [Fact p.Prime]
    {A : Fin (2*k+1) → Fin (2*k+1) → Prop} (μ : Perm (Fin (2*k+1))) (e : Fin (2*k+1) ≃ ZMod p)
    (reg : Regular A (k+1)) (good : GoodMatching A μ)
    (trans : ∀ x y,contract A μ x y ↔ contract A μ (e.symm 0) (e.symm (e y-e x))) :
    ∃ σ : Fin k → Perm (Fin (2*k+1)),OneFactorization A μ σ ∧ ∀ i,
      (μ⁻¹*σ i).IsCycle ∧ (μ⁻¹*σ i).support=univ := by
  classical
  let S := univ.filter (contract A μ (e.symm 0))
  have cs : S.card=k := (card_neighbors _).trans ((contract_degrees reg good).1 _)
  let index : Fin k ≃ ↥S := Fintype.equivOfCardEq (by simpa using cs.symm)
  let d := fun i => e ((index i).val)
  have member (i) : contract A μ (e.symm 0) (index i).val := (mem_filter.mp (index i).property).2
  have nz (i) : d i≠0 := by
    intro eq
    apply (member i).1
    exact e.injective (by simpa [d] using eq.symm)
  have inj : Function.Injective d := fun _ _ eq => index.injective (Subtype.ext (e.injective eq))
  apply prime_difference_factorization μ e d nz inj
  intro x y;rw [trans]
  constructor
  · intro hit
    let j : ↥S := ⟨e.symm (e y-e x),mem_filter.mpr ⟨mem_univ _,hit⟩⟩
    refine ⟨index.symm j,?_⟩
    have v : d (index.symm j)=e y-e x := by simp [d,j]
    rw [v];abel
  · rintro ⟨i,eq⟩
    have v : e y-e x=d i := by rw [eq];abel
    rw [v];simpa [d] using member i

private abbrev demoArc (x y : Fin 5) : Prop := y=x+1 ∨ y=x+2
private def demoCycle : Perm (Fin 5) := Equiv.swap 2 3 * Equiv.addRight 1 * Equiv.swap 2 3

/-- A Hamilton circuit of the underlying complete graph can have incompatible directions even
when the tournament is regular. Neither orientation of this particular circuit lifts. -/
theorem orientation_matters :
    ∃ R : Fin 5 → Fin 5 → Prop, Regular R 2 ∧ (∀ x y,x≠y → R x y ∨ R y x) ∧
    (∀ x y,R x y → ¬R y x) ∧ ∃ t : Perm (Fin 5),t.IsCycle ∧ t.support=univ ∧
      (¬∀ x,R x (t x)) ∧ (¬∀ x,R (t x) x) := by
  have rows : ∀ x : Fin 5,(univ.filter (fun y => y=x+1 ∨ y=x+2)).card=2 := by decide
  have cols : ∀ y : Fin 5,(univ.filter (fun x => y=x+1 ∨ y=x+2)).card=2 := by decide
  refine ⟨demoArc,⟨fun x => (card_neighbors _).symm.trans (rows x),fun y => (card_neighbors _).symm.trans (cols y)⟩,?_,?_,demoCycle,?_,?_,?_,?_⟩
  · unfold demoArc;decide
  · unfold demoArc;decide
  · have orbit : ∀ y,∃ m : Fin 5,(demoCycle^m.val) 0=y := by decide
    refine ⟨0,by decide,?_⟩
    intro y _;obtain ⟨m,eq⟩ := orbit y
    exact ⟨(m.val:ℤ),by simpa using eq⟩
  · have moved : ∀ x,demoCycle x≠x := by decide
    ext x;simp [Equiv.Perm.mem_support,moved]
  · intro all;exact (by decide : ¬demoArc 3 (demoCycle 3)) (all _)
  · intro all;exact (by decide : ¬demoArc (demoCycle 0) 0) (all _)
end OMA.DirectedMatching

namespace OMA.DirectedMatching
open Equiv Equiv.Perm Finset

private def splice {α : Type*} [DecidableEq α] (f : Perm α) (a z : α) : Perm α := f*Equiv.swap a z

theorem splice_start {α : Type*} [DecidableEq α] (f : Perm α) (a z : α) (fixed : f z=z) :
    splice f a z a=z := by simp [splice,fixed]

theorem splice_new {α : Type*} [DecidableEq α] (f : Perm α) (a z : α) :
    splice f a z z=f a := by simp [splice]

theorem splice_other {α : Type*} [DecidableEq α] (f : Perm α) {a z x : α}
    (ha : x≠a) (hz : x≠z) : splice f a z x=f x := by simp [splice,Equiv.swap_apply_of_ne_of_ne ha hz]

theorem splice_support {α : Type*} [DecidableEq α] [Fintype α] (f : Perm α) {a z : α}
    (ha : f a≠a) (fixed : f z=z) : (splice f a z).support=insert z f.support := by
  have az : a≠z := fun e => ha (e ▸ fixed)
  have faz : f a≠z := fun e => az (f.injective (e.trans fixed.symm))
  ext x
  by_cases xa : x=a
  · subst x;simp [mem_support,splice_start _ _ _ fixed,ha,Ne.symm az]
  by_cases xz : x=z
  · subst x;simp [mem_support,splice_new,faz]
  · simp [mem_support,splice_other _ xa xz,xz]

theorem splice_cycle {α : Type*} [DecidableEq α] [Fintype α] {f : Perm α} (cycle : f.IsCycle)
    {a z : α} (move : f a≠a) (fixed : f z=z) : (splice f a z).IsCycle := by
  let g := splice f a z
  have ga : g a=z := splice_start _ _ _ fixed
  have gz : g z=f a := splice_new _ _ _
  have az : a≠z := fun e => move (e ▸ fixed)
  have gaz : g.SameCycle a z := ga ▸ (sameCycle_apply_right.mpr (SameCycle.refl _ _))
  have step (x : α) : g.SameCycle x (f x) := by
    by_cases xa : x=a
    · subst x;rw [←gz];exact sameCycle_apply_right.mpr gaz
    by_cases xz : x=z
    · subst x;rw [fixed]
    rw [←splice_other f xa xz];exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
  have reach (m : ℕ) : g.SameCycle a ((f^m) a) := by
    induction m with
    | zero => simp [SameCycle.refl]
    | succ m ih => rw [pow_succ',mul_apply];exact ih.trans (step _)
  refine ⟨a,by rw [ga];exact az.symm,?_⟩
  intro y hy
  have mem := mem_support.mpr hy
  change y∈(splice f a z).support at mem
  rw [splice_support f move fixed] at mem
  rcases mem_insert.mp mem with rfl|hm
  · exact gaz
  · obtain ⟨m,eq⟩ := cycle.exists_pow_eq move (mem_support.mp hm)
    exact eq ▸ reach m
end OMA.DirectedMatching

namespace OMA.DirectedMatching
open Equiv Equiv.Perm Finset OMA.S_mo_97194

/-- Every proper nonempty set of vertices in a regular odd-order tournament has an incoming arc. -/
theorem incoming_cut {k : ℕ} {R : Fin (2*k+1) → Fin (2*k+1) → Prop}
    (reg : Regular R k) (total : ∀ x y,x≠y → R x y ∨ R y x)
    (s : Finset (Fin (2*k+1))) (h₁ : s.Nonempty) (h₂ : sᶜ.Nonempty) :
    ∃ b∈sᶜ,∃ a∈s,R b a := by
  classical
  by_contra! bad
  have oriented (a) (ha : a∈s) (b) (hb : b∈sᶜ) : R a b :=
    (total a b (fun e => (mem_compl.mp hb) (e ▸ ha))).resolve_right (bad b hb a ha)
  obtain ⟨a,as⟩ := h₁
  obtain ⟨b,bs⟩ := h₂
  have A : sᶜ⊆univ.filter (R a) := fun y hy => mem_filter.mpr ⟨mem_univ _,oriented a as y hy⟩
  have B : s⊆univ.filter (fun x => R x b) := fun x hx => mem_filter.mpr ⟨mem_univ _,oriented x hx b bs⟩
  have c := card_le_card A;have d := card_le_card B
  rw [card_neighbors,reg.1] at c;rw [card_neighbors,reg.2] at d
  have e := card_compl_add_card s
  rw [Fintype.card_fin] at e;omega

/-- With no available one-vertex insertion, each external vertex has the same
orientation relative to every vertex of a directed cycle. -/
theorem uniform_side {n : ℕ} {R : Fin n → Fin n → Prop} (total : ∀ x y,x≠y → R x y ∨ R y x)
    {f : Perm (Fin n)} (cyc : f.IsCycle) {z : Fin n} (out : z∉f.support)
    (stuck : ∀ a∈f.support,¬(R a z ∧ R z (f a))) :
    (∀ a∈f.support,R a z) ∨ (∀ a∈f.support,R z a) := by
  classical
  by_cases some : ∃ a∈f.support,R a z
  · left;obtain ⟨a,ha,az⟩ := some
    intro b hb
    obtain ⟨m,hm⟩ := cyc.exists_pow_eq (mem_support.mp ha) (mem_support.mp hb)
    have all (t : ℕ) : R ((f^t) a) z := by
      induction t with
      | zero => simpa using az
      | succ t ih =>
        rw [pow_succ',mul_apply]
        have inside : (f^t) a ∈ f.support := (pow_apply_mem_support ..).mpr ha
        have next : f ((f^t) a)∈f.support := (apply_mem_support ..).mpr inside
        exact (total _ z (fun e => out (e ▸ next))).resolve_right (fun arrow => stuck _ inside ⟨ih,arrow⟩)
    exact hm ▸ all m
  · right;intro a ha
    exact (total a z (fun e => out (e ▸ ha))).resolve_left (fun az => some ⟨a,ha,az⟩)
end OMA.DirectedMatching

namespace OMA.DirectedMatching
open Equiv Equiv.Perm Finset OMA.S_mo_97194

private def follows {n : ℕ} (R : Fin n → Fin n → Prop) (f : Perm (Fin n)) : Prop :=
  ∀ x∈f.support,R x (f x)

theorem initial_cycle {k : ℕ} (hk : 0<k) {R : Fin (2*k+1) → Fin (2*k+1) → Prop}
    (reg : Regular R k) (irr : ∀ x,¬R x x) :
    ∃ f : Perm (Fin (2*k+1)), f.IsCycle ∧ follows R f := by
  classical
  obtain ⟨g,hg⟩ := regular_permutation reg hk
  have m : g 0≠0 := fun e => irr 0 (by simpa only [e] using hg 0)
  refine ⟨g.cycleOf 0,(isCycle_cycleOf_iff _).mpr m,?_⟩
  intro x hx
  rw [mem_support,cycleOf_apply] at hx
  rw [cycleOf_apply]
  split_ifs with same
  · exact hg x
  · simp [same] at hx

theorem splice_edges {n : ℕ} {R : Fin n → Fin n → Prop} {f : Perm (Fin n)} {a z : Fin n}
    (orig : ∀ x∈f.support,x≠a → R x (f x)) (inA : a∈f.support) (out : z∉f.support)
    (az : R a z) (zf : R z (f a)) : follows R (splice f a z) := by
  have fixz : f z=z := notMem_support.mp out
  have moved := mem_support.mp inA
  intro x hx
  by_cases xa : x=a
  · subst x;simpa [splice_start _ _ _ fixz] using az
  by_cases xz : x=z
  · subst x;simpa [splice_new] using zf
  · rw [splice_support _ moved fixz] at hx
    rw [splice_other _ xa xz];exact orig _ ((mem_insert.mp hx).resolve_left xz) xa

theorem double_splice_edges {n : ℕ} {R : Fin n → Fin n → Prop} {f : Perm (Fin n)}
    {a b d : Fin n} (orig : follows R f) (ia : a∈f.support) (ob : b∉f.support) (od : d∉f.support)
    (db : d≠b) (ad : R a d) (edge : R d b) (bf : R b (f a)) :
    follows R (splice (splice f a d) d b) := by
  have fd := notMem_support.mp od
  have supp := splice_support f (mem_support.mp ia) fd
  refine splice_edges (f:=splice f a d) (a:=d) (z:=b) (R:=R) ?_ ?_ ?_ ?_ ?_
  · intro x hx xd
    by_cases xa : x=a
    · subst x;simpa [splice_start _ _ _ fd] using ad
    · rw [supp] at hx
      rw [splice_other _ xa xd]
      exact orig _ ((mem_insert.mp hx).resolve_left xd)
  · rw [supp];simp
  · rw [supp];simp [Ne.symm db,ob]
  · exact edge
  · simpa [splice_new] using bf

theorem longest_cycle {k : ℕ} (hk : 0<k) {R : Fin (2*k+1) → Fin (2*k+1) → Prop}
    (reg : Regular R k) (irr : ∀ x,¬R x x) :
    ∃ f : Perm (Fin (2*k+1)), f.IsCycle ∧ follows R f ∧
      ∀ g : Perm (Fin (2*k+1)),g.IsCycle → follows R g → g.support.card≤f.support.card := by
  classical
  let C := (univ : Finset (Perm (Fin (2*k+1)))).filter (fun f => f.IsCycle ∧ follows R f)
  obtain ⟨f,cf,hf⟩ := initial_cycle hk reg irr
  have existsC : C.Nonempty := ⟨f,mem_filter.mpr ⟨mem_univ _,cf,hf⟩⟩
  obtain ⟨g,hg,best⟩ := exists_max_image C (fun f => f.support.card) existsC
  exact ⟨g,(mem_filter.mp hg).2.1,(mem_filter.mp hg).2.2,fun u cu hu => best u (mem_filter.mpr ⟨mem_univ _,cu,hu⟩)⟩

theorem maximal_uniform {n : ℕ} {R : Fin n → Fin n → Prop}
    (total : ∀ a b,a≠b → R a b ∨ R b a) {f : Perm (Fin n)} (cycle : f.IsCycle) (edges : follows R f)
    (best : ∀ g : Perm (Fin n),g.IsCycle → follows R g → g.support.card≤f.support.card)
    {z : Fin n} (out : z∉f.support) :
    (∀ a∈f.support,R a z) ∨ (∀ a∈f.support,R z a) := by
  apply uniform_side total cycle out
  intro a ha pair
  have fixz := notMem_support.mp out
  have longer := best _ (splice_cycle cycle (mem_support.mp ha) fixz)
    (splice_edges (fun x h _ => edges x h) ha out pair.1 pair.2)
  rw [splice_support _ (mem_support.mp ha) fixz,card_insert_of_notMem out] at longer;omega
end OMA.DirectedMatching

namespace OMA.DirectedMatching
open Equiv Equiv.Perm Finset OMA.S_mo_97194

/-- A regular tournament of positive outdegree has a spanning directed cycle. -/
theorem spanning_cycle {k : ℕ} (hk : 0<k) {R : Fin (2*k+1) → Fin (2*k+1) → Prop}
    (reg : Regular R k) (irr : ∀ x,¬R x x) (total : ∀ a b,a≠b → R a b ∨ R b a)
    (asym : ∀ a b,R a b → ¬R b a) :
    ∃ f : Perm (Fin (2*k+1)), f.IsCycle ∧ f.support=univ ∧ ∀ x,R x (f x) := by
  classical
  obtain ⟨f,cycle,edges,best⟩ := longest_cycle hk reg irr
  have nonempty : f.support.Nonempty := by obtain ⟨a,ha,_⟩ := cycle;exact ⟨a,mem_support.mpr ha⟩
  suffices all : f.support=univ from ⟨f,cycle,all,fun x => edges x (all ▸ mem_univ x)⟩
  by_contra proper
  have outside : f.supportᶜ.Nonempty := by
    by_contra! none
    apply proper;apply eq_univ_iff_forall.mpr;intro x;by_contra hx
    have hit : x∈f.supportᶜ := mem_compl.mpr hx
    rw [none] at hit;exact notMem_empty x hit
  obtain ⟨b,hb,a,ha,ba⟩ := incoming_cut reg total f.support nonempty outside
  let B := f.supportᶜ.filter (fun z => ∀ c∈f.support,R z c)
  have bB : b∈B := by
    apply mem_filter.mpr
    refine ⟨hb,?_⟩
    exact (maximal_uniform total cycle edges best (mem_compl.mp hb)).resolve_left (fun h => asym b a ba (h a ha))
  have aC : a∈Bᶜ := mem_compl.mpr (fun hm => (mem_compl.mp (mem_filter.mp hm).1) ha)
  obtain ⟨d,hD,b',hB,db⟩ := incoming_cut reg total B ⟨b,bB⟩ ⟨a,aC⟩
  obtain ⟨bout,bwins⟩ := mem_filter.mp hB
  have od : d∉f.support := fun hd => asym d b' db (bwins d hd)
  have ob := mem_compl.mp bout
  have nd : d≠b' := fun e => mem_compl.mp hD (e ▸ hB)
  have dwins : ∀ c∈f.support,R c d := by
    apply (maximal_uniform total cycle edges best od).resolve_right
    intro contrary
    exact mem_compl.mp hD (mem_filter.mpr ⟨mem_compl.mpr od,contrary⟩)
  have fd := notMem_support.mp od
  let g := splice f a d
  have cg : g.IsCycle := splice_cycle cycle (mem_support.mp ha) fd
  have sg : g.support=insert d f.support := splice_support f (mem_support.mp ha) fd
  have idg : d∈g.support := sg ▸ mem_insert_self ..
  have obg : b'∉g.support := by rw [sg];simp [nd.symm,ob]
  have fb := notMem_support.mp obg
  have cgg := splice_cycle cg (mem_support.mp idg) fb
  have egg := double_splice_edges edges ha ob od nd (dwins a ha) db
    (bwins _ ((apply_mem_support ..).mpr ha))
  have impossible := best _ cgg egg
  rw [splice_support g (mem_support.mp idg) fb,card_insert_of_notMem obg,sg,card_insert_of_notMem od] at impossible
  omega
end OMA.DirectedMatching

namespace OMA.DirectedMatching
open Equiv Equiv.Perm Finset OMA.S_mo_97194

theorem first_hamiltonian {k : ℕ} {R : Fin (2*(k+1)+1) → Fin (2*(k+1)+1) → Prop}
    (reg : Regular R (k+1)) (irr : ∀ x,¬R x x) (total : ∀ a b,a≠b → R a b ∨ R b a)
    (asym : ∀ a b,R a b → ¬R b a) :
    ∃ π : Fin (k+1) → Perm (Fin (2*(k+1)+1)),normalized R π ∧ (π 0).IsCycle ∧ (π 0).support=univ := by
  obtain ⟨f,cycle,all,path⟩ := spanning_cycle (by omega : 0<k+1) reg irr total asym
  obtain ⟨τ,valid,disj,cover⟩ := regular_split (delete_matching reg path)
  let π : Fin (k+1) → Perm (Fin (2*(k+1)+1)) := Fin.cases (motive:=fun _ => Perm (Fin (2*(k+1)+1))) f τ
  refine ⟨π,⟨Fin.cases path (fun j x => (valid j x).1),?_,?_⟩,cycle,all⟩
  · intro i j x ne
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => exact (valid j x).2.symm
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (valid i x).2
      | succ j => exact disj i j x (fun e => ne (congrArg Fin.succ e))
  · intro x y xy
    by_cases eq : y=f x
    · exact ⟨0,eq⟩
    obtain ⟨j,hit⟩ := cover x y ⟨xy,eq⟩
    exact ⟨j.succ,hit⟩

theorem short_cycle_covers {n : ℕ} (small : n≤5) (hn : 0<n) {R : Fin n → Fin n → Prop}
    (asym : ∀ x y,R x y → ¬R y x) {f : Perm (Fin n)} (valid : ∀ x,R x (f x)) :
    f.IsCycle ∧ f.support=univ := by
  classical
  have moved (x) : f x≠x := fun e => asym x (f x) (valid x) (by simpa only [e] using valid x)
  have sq (x) : f (f x)≠x := fun e => asym x (f x) (valid x) (by simpa only [e] using valid (f x))
  let a : Fin n := ⟨0,hn⟩
  let T (x : Fin n) : Finset (Fin n) := {x,f x,f (f x)}
  have size (x) : (T x).card=3 := by
    have h1 := (moved x).symm
    have h2 := (sq x).symm
    have h3 := (moved (f x)).symm
    simp [T,h1,h2,h3]
  have conn (x y) (hy : y∈T x) : f.SameCycle x y := by
    simp only [T,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact SameCycle.refl _ _
    · exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
    · exact sameCycle_apply_right.mpr (sameCycle_apply_right.mpr (SameCycle.refl _ _))
  refine ⟨⟨a,moved _,?_⟩,?_⟩
  · intro y _;by_contra separate
    have dis : Disjoint (T a) (T y) := disjoint_left.mpr (fun v va vy => separate ((conn _ _ va).trans (conn _ _ vy).symm))
    have count := card_le_univ (T a ∪ T y)
    rw [card_union_of_disjoint dis,size,size,Fintype.card_fin] at count;omega
  · ext x;simp [mem_support,moved]

theorem small_factorization {k : ℕ} (small : k≤2) {A : Fin (2*k+1) → Fin (2*k+1) → Prop}
    (μ : Perm (Fin (2*k+1))) (reg : Regular A (k+1)) (good : GoodMatching A μ) :
    ∃ σ : Fin k → Perm (Fin (2*k+1)),OneFactorization A μ σ ∧ ∀ i,
      (μ⁻¹*σ i).IsCycle ∧ (μ⁻¹*σ i).support=univ := by
  obtain ⟨π,p⟩ := regular_split (contract_degrees reg good)
  apply (hamilton_iff μ).mpr
  exact ⟨π,p,fun i => short_cycle_covers (R:=contract A μ) (f:=π i) (by omega) (by omega)
    (fun _ _ => contract_asymmetric good) (fun x => p.1 i x)⟩
end OMA.DirectedMatching

namespace OMA.DirectedMatching
open Equiv Equiv.Perm Finset OMA.S_mo_97194

theorem one_hamiltonian_factor {k : ℕ} {A : Fin (2*(k+1)+1) → Fin (2*(k+1)+1) → Prop}
    (μ : Perm (Fin (2*(k+1)+1))) (reg : Regular A ((k+1)+1)) (good : GoodMatching A μ) :
    ∃ σ : Fin (k+1) → Perm (Fin (2*(k+1)+1)),OneFactorization A μ σ ∧
      (μ⁻¹*σ 0).IsCycle ∧ (μ⁻¹*σ 0).support=univ := by
  obtain ⟨π,h,cycle,all⟩ := first_hamiltonian (R:=contract A μ) (contract_degrees reg good)
    (fun x hx => hx.1 rfl) (fun x y ne => contract_tournament reg good ne) (fun _ _ => contract_asymmetric good)
  refine ⟨fun i => μ*π i,lift_normalized h,?_,?_⟩
  · simpa using cycle
  · simpa using all
end OMA.DirectedMatching

namespace OMA.R_mo_97194_R1
open Equiv Finset OMA.S_mo_97194 OMA.DirectedMatching

/-- For sizes three and five, every factor disjoint from the distinguished matching is already
a spanning cycle after contraction. The zero-factor case is included. -/
def H1 : Prop := ∀ k : ℕ, k≤2 →
  ∀ (A : Fin (2*k+1) → Fin (2*k+1) → Prop) (μ : Perm (Fin (2*k+1))),
  Regular A (k+1) → GoodMatching A μ →
  ∃ σ : Fin k → Perm (Fin (2*k+1)),OneFactorization A μ σ ∧
    ∀ i,(μ⁻¹*σ i).IsCycle ∧ (μ⁻¹*σ i).support=univ

/-- Kelly's Hamilton decomposition statement for regular tournaments on at least seven vertices. -/
def H2 : Prop := ∀ k : ℕ, 3≤k →
  ∀ R : Fin (2*k+1) → Fin (2*k+1) → Prop,
  (∀ x,¬R x x) → (∀ x y,x≠y → R x y ∨ R y x) → (∀ x y,R x y → ¬R y x) →
  (∀ x,{y | R x y}.ncard=k) → (∀ y,{x | R x y}.ncard=k) →
  ∃ π : Fin k → Perm (Fin (2*k+1)), (∀ i x,R x (π i x)) ∧
    (∀ i j x,i≠j → π i x≠π j x) ∧ (∀ x y,R x y → ∃ i,y=π i x) ∧
    ∀ i,(π i).IsCycle ∧ (π i).support=univ

theorem small_orders : H1 := by
  intro k small A μ reg good;exact small_factorization small μ reg good

theorem tournaments_necessary (given : type_of% @OMA.S_mo_97194.main) : H2 := by
  intro k _ R irr total asym rows cols
  obtain ⟨σ,fact,cycles⟩ := given k (expand R) 1 (expand_regular irr ⟨rows,cols⟩) (expand_good asym)
  obtain ⟨π,n,all⟩ := (hamilton_iff (A:=expand R) 1).mp ⟨σ,fact,cycles⟩
  rw [contract_expand irr] at n
  exact ⟨π,n.1,n.2.1,n.2.2,all⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_97194.main := by
  intro small large k A μ reg good
  by_cases few : k≤2
  · exact small k few A μ reg good
  let R := contract A μ
  have d := contract_degrees reg good
  obtain ⟨π,valid,sep,cover,cycles⟩ := large k (by omega) R (fun _ hx => hx.1 rfl)
    (fun _ _ ne => contract_tournament reg good ne) (fun _ _ => contract_asymmetric good) d.1 d.2
  exact (hamilton_iff μ).mpr ⟨π,⟨valid,sep,cover⟩,cycles⟩
end OMA.R_mo_97194_R1
