import OMAStatements.S_mo_427292
import Mathlib

/-!
# Hamilton cycles in sparse random graphs

The question asks whether a uniformly chosen graph on 3m labelled vertices, with 4m edges and the specified degree and separation constraints, has a Hamilton cycle with probability asymptotic to a positive constant divided by √(3m). The author and Brendan McKay proposed describing the graphs using a cubic graph with a distinguished matching. This reduction makes the change of sample space exact, including cases where suppressing a degree-two vertex would create a parallel edge.

**Lean-certified results.** Each admissible graph has m vertices of degree two and 2m of degree three. The neighborhoods of the degree-two vertices partition all the degree-three vertices into pairs. The remaining graph on the high vertices is 2-regular. The file proves a bijection of labelled samples, with an explicit inverse. For a Hamilton cycle, every edge incident to a low vertex is forced. Exactly one edge of the 2-regular graph must be chosen at each high vertex, and the resulting spanning graph must be connected. The converse holds. An odd core component precludes a completion.

Let H be the number of such edge-set completions. Then P = E[H] times the mean of 1/H over samples with a distinguished completion (each marked sample is counted separately). This holds even when there are no marks. Cutting that second factor off at H ≤ B incurs an additive error of at most 1/(B+1), uniformly in m. The formal residuals ask for the explicit scaled first-moment limit and for convergence of fixed-cutoff counts with positive mass at some finite cutoff. These imply the original positive-limit claim. The Hamiltonicity probability and its limiting constant remain open here.

**Counting argument for the first residual, outside the Lean verification.** For m ≥ 2 let A(2m) count labelled simple 2-regular graphs on 2m vertices, and let D(m) count perfect matchings on those vertices avoiding the m edges of one fixed perfect matching. The exact first moment is 2^(m−1)(m−1)! D(m)/A(2m). To see this, the unmarked sample count is binom(3m,m) (2m)! A(2m)/2^m. Choose the low labels, distribute unordered pairs of high labels among them, and choose the 2-regular graph. For a marked sample choose an undirected Hamilton cycle, in (3m−1)!/2 ways. The low labels on that cycle are precisely every third vertex, giving three choices. The extra edges pair the high vertices and avoid the m high-to-high edges already on the chosen cycle. All resulting graphs satisfy the original conditions. Dividing the two counts gives the displayed moment.

Inclusion-exclusion gives D(m)/(2m−1)!! → exp(−1/2). For each fixed j the jth inclusion-exclusion term tends to (1/2)^j/j!, and the two Bonferroni truncations give the limit. The exponential generating function for A(n) is exp(−z/2−z²/4)/√(1−z), since all undirected cycle lengths are at least three. Its nth coefficient is asymptotic to exp(−3/4)/√(πn) by square-root coefficient transfer. Substitution yields √(3m) E[H] → exp(1/4)√(3π/2), and hence the same constant as an upper bound on limsup √(3m)P(m). Independent exact enumeration over cycle types and labelled matchings confirms the moment formula for m=2 through 7. This counting argument does not settle the second residual.

Original discussion: https://mathoverflow.net/questions/427292
Coefficient transfer: Flajolet and Odlyzko, https://doi.org/10.1137/0403019
-/

namespace OMA.SparseHamilton
open Finset SimpleGraph OMA.S_mo_427292
noncomputable section
open Classical
variable {m : ℕ}

private def low (G : SimpleGraph (Fin (3*m))) := univ.filter (fun x => G.degree x = 2)
private def high (G : SimpleGraph (Fin (3*m))) := (low G)ᶜ

theorem mem_low {G : SimpleGraph (Fin (3*m))} {v} : v ∈ low G ↔ G.degree v = 2 := by simp [low]
theorem mem_high {G : SimpleGraph (Fin (3*m))} {v} : v ∈ high G ↔ G.degree v ≠ 2 := by simp [high,low]

theorem neighborhoods_disjoint {G : SimpleGraph (Fin (3*m))} (h : Admissible m G) :
    (low G : Set (Fin (3*m))).PairwiseDisjoint (fun x => G.neighborFinset x) := by
  intro u hu v hv huv
  apply Finset.disjoint_left.mpr
  intro x hux hvx
  exact (h.2.2 u v huv (mem_low.mp hu) (mem_low.mp hv)).2
    ⟨x,(G.mem_neighborFinset _ _).mp hux,((G.mem_neighborFinset _ _).mp hvx).symm⟩

theorem neighbor_high {G : SimpleGraph (Fin (3*m))} (h : Admissible m G)
    {v x} (hv : v ∈ low G) (hx : G.Adj v x) : x ∈ high G := by
  apply mem_high.mpr
  intro he
  exact (h.2.2 v x hx.ne (mem_low.mp hv) he).1 hx

theorem degree_profile {G : SimpleGraph (Fin (3*m))} (h : Admissible m G) :
    (low G).card=m ∧ (high G).card=2*m ∧ (∀ v ∈ high G, G.degree v=3) ∧
    (low G).biUnion (fun x => G.neighborFinset x) = high G := by
  let L := low G
  let H := high G
  have cards : H.card+L.card=3*m := by simp [H,L,high]
  have sub : L.biUnion (fun x => G.neighborFinset x) ⊆ H := by
    intro x hx; obtain ⟨u,hu,hux⟩ := mem_biUnion.mp hx
    exact neighbor_high h hu ((G.mem_neighborFinset _ _).mp hux)
  have bc : (L.biUnion (fun x => G.neighborFinset x)).card=2*L.card := by
    rw [Finset.card_biUnion (neighborhoods_disjoint h)]
    calc
      _ = ∑ _u ∈ L, 2 := Finset.sum_congr rfl fun v hv => by
        simpa only [card_neighborFinset_eq_degree] using mem_low.mp hv
      _ = _ := by simp [Nat.mul_comm]
  have hl : ∑ v ∈ L, G.degree v = 2*L.card := by
    calc
      _ = ∑ _v ∈ L, 2 := Finset.sum_congr rfl fun _ hv => mem_low.mp hv
      _ = _ := by simp [Nat.mul_comm]
  have total : (∑ v ∈ H, G.degree v) + ∑ v ∈ L, G.degree v = 2*(4*m) := by
    change (∑ v ∈ (low G)ᶜ, G.degree v) + (∑ v ∈ low G, G.degree v) = _
    rw [add_comm,Finset.sum_add_sum_compl, G.sum_degrees_eq_twice_card_edges, h.1]
  have ge (v) (hv : v∈H) : 3 ≤ G.degree v := by
    have := mem_high.mp hv; have := h.2.1 v; omega
  have hh : 3*H.card ≤ ∑ v ∈ H, G.degree v := by
    calc
      _ = ∑ _v ∈ H, 3 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum ge
  have bound := Finset.card_le_card sub
  have lsize : L.card=m := by omega
  have hsize : H.card=2*m := by omega
  refine ⟨lsize,hsize,?_,Finset.eq_of_subset_of_card_le sub (show H.card ≤ (L.biUnion (fun x => G.neighborFinset x)).card by omega)⟩
  intro v hv
  by_contra hne
  have bigger : 3<G.degree v := lt_of_le_of_ne (ge v hv) (Ne.symm hne)
  have less := Finset.sum_lt_sum ge ⟨v,hv,bigger⟩
  simp only [Finset.sum_const,smul_eq_mul] at less
  omega

end
end OMA.SparseHamilton

namespace OMA.SparseHamilton
open Finset SimpleGraph OMA.S_mo_427292
noncomputable section
open Classical
variable {m : ℕ}

private def starsOn {V : Type*} (L : Finset V) (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ L ∨ y ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private def cyclesOn {V : Type*} (L : Finset V) (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ L ∧ y ∉ L
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem split_graph {V : Type*} (L : Finset V) (G : SimpleGraph V) :
    starsOn L G ⊔ cyclesOn L G = G := by
  ext u v
  change (G.Adj u v ∧ (_ ∨ _)) ∨ (G.Adj u v ∧ _ ∧ _) ↔ G.Adj u v
  tauto

theorem split_degree {V : Type*} [Fintype V] (L : Finset V) (G : SimpleGraph V) (v : V) :
    (starsOn L G).degree v + (cyclesOn L G).degree v = G.degree v := by
  have hd : Disjoint ((starsOn L G).neighborFinset v) ((cyclesOn L G).neighborFinset v) := by
    apply Finset.disjoint_left.mpr
    intro y h₁ h₂
    have a := ((starsOn L G).mem_neighborFinset v y).1 h₁
    have b := ((cyclesOn L G).mem_neighborFinset v y).1 h₂
    exact a.2.elim b.2.1 b.2.2
  calc
    _ = ((starsOn L G).neighborFinset v ∪ (cyclesOn L G).neighborFinset v).card :=
      (Finset.card_union_of_disjoint hd).symm
    _ = G.degree v := by
      change _ = (G.neighborFinset v).card
      apply congrArg Finset.card
      ext y
      simp only [Finset.mem_union,mem_neighborFinset]
      change (G.Adj v y ∧ (v∈L ∨ y∈L)) ∨ (G.Adj v y ∧ v∉L ∧ y∉L) ↔ G.Adj v y
      tauto

theorem star_degrees {G : SimpleGraph (Fin (3*m))} (h : Admissible m G) (v) :
    (starsOn (low G) G).degree v = if v ∈ low G then 2 else 1 := by
  by_cases hv : v ∈ low G
  · rw [if_pos hv,← mem_low.mp hv]
    change ((starsOn (low G) G).neighborFinset v).card = (G.neighborFinset v).card
    congr 1; ext x
    simp only [mem_neighborFinset]
    exact ⟨And.left,fun a => ⟨a,Or.inl hv⟩⟩
  · rw [if_neg hv]
    have hv' : v ∈ high G := Finset.mem_compl.mpr hv
    rw [← (degree_profile h).2.2.2] at hv'
    obtain ⟨u,hu,huv⟩ := Finset.mem_biUnion.mp hv'
    have huv' := (G.mem_neighborFinset u v).mp huv
    change ((starsOn (low G) G).neighborFinset v).card=1
    apply Finset.card_eq_one.mpr
    refine ⟨u, ?_⟩
    ext x
    simp only [mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro hx
      have xl : x∈low G := hx.2.resolve_left hv
      by_contra hne
      exact (h.2.2 x u hne (mem_low.mp xl) (mem_low.mp hu)).2 ⟨v,hx.1.symm,huv'.symm⟩
    · rintro rfl; exact ⟨huv'.symm,Or.inr hu⟩

theorem core_degrees {G : SimpleGraph (Fin (3*m))} (h : Admissible m G) (v) :
    (cyclesOn (low G) G).degree v = if v ∈ low G then 0 else 2 := by
  have hs := star_degrees h v
  have ht := split_degree (low G) G v
  by_cases hv : v ∈ low G
  · simp only [if_pos hv] at hs ⊢
    have he := mem_low.mp hv
    omega
  · simp only [if_neg hv] at hs ⊢
    have he := (degree_profile h).2.2.1 v (Finset.mem_compl.mpr hv)
    omega

/-- The labelled data consist of stars centered at the low vertices and cycles on the others. -/
private def Valid (L : Finset (Fin (3*m))) (S C : SimpleGraph (Fin (3*m))) : Prop :=
  L.card=m ∧ (∀ v, S.degree v=if v∈L then 2 else 1) ∧
  (∀ v, C.degree v=if v∈L then 0 else 2) ∧
  (∀ ⦃x y⦄, S.Adj x y → (x∈L ↔ y∉L)) ∧ (∀ ⦃x y⦄, C.Adj x y → x∉L ∧ y∉L)

theorem extract_valid {G : SimpleGraph (Fin (3*m))} (h : Admissible m G) :
    Valid (low G) (starsOn (low G) G) (cyclesOn (low G) G) := by
  refine ⟨(degree_profile h).1,star_degrees h,core_degrees h,?_,fun {_ _} a => a.2⟩
  intro x y a
  exact ⟨fun hx => Finset.mem_compl.mp (neighbor_high h hx a.1),fun hy => a.2.resolve_right hy⟩

end
end OMA.SparseHamilton

namespace OMA.SparseHamilton
open Finset SimpleGraph OMA.S_mo_427292
noncomputable section
open Classical
variable {m : ℕ} {L : Finset (Fin (3*m))} {S C : SimpleGraph (Fin (3*m))}

theorem degree_count {V : Type*} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = (G.neighborSet v).ncard := (Set.ncard_eq_toFinset_card' _).symm

theorem edge_count {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card = G.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm

theorem recover_parts (h : Valid L S C) :
    starsOn L (S ⊔ C) = S ∧ cyclesOn L (S ⊔ C) = C := by
  constructor
  · ext x y
    change ((S.Adj x y ∨ C.Adj x y) ∧ (x∈L ∨ y∈L)) ↔ S.Adj x y
    constructor
    · rintro ⟨hs | hc,hl⟩
      · exact hs
      · obtain ⟨h₁,h₂⟩ := h.2.2.2.2 hc
        exact (hl.elim h₁ h₂).elim
    · intro hs
      exact ⟨Or.inl hs, by by_cases hy : y∈L; exact Or.inr hy; exact Or.inl ((h.2.2.2.1 hs).2 hy)⟩
  · ext x y
    change ((S.Adj x y ∨ C.Adj x y) ∧ x∉L ∧ y∉L) ↔ C.Adj x y
    constructor
    · rintro ⟨hs | hc,hx,hy⟩
      · exact (hx ((h.2.2.2.1 hs).2 hy)).elim
      · exact hc
    · intro hc; exact ⟨Or.inr hc,h.2.2.2.2 hc⟩

theorem union_degrees (h : Valid L S C) (v) :
    (S ⊔ C).degree v = if v ∈ L then 2 else 3 := by
  have recov := recover_parts h
  have ht := split_degree L (S ⊔ C) v
  have hs := h.2.1 v
  have hc := h.2.2.1 v
  simp only [degree_count] at ht hs hc ⊢
  rw [recov.1,recov.2,hs,hc] at ht
  split_ifs at ht ⊢ <;> omega

theorem recover_low (h : Valid L S C) : low (S ⊔ C) = L := by
  ext v; rw [mem_low]; have hvv := union_degrees h v
  simp only [degree_count] at hvv ⊢
  rw [hvv]
  by_cases hv : v∈L <;> simp [hv]

theorem assemble_valid (h : Valid L S C) : Admissible m (S ⊔ C) := by
  have Hcard : Lᶜ.card = 2*m := by
    have hc := Finset.card_compl_add_card L
    simp only [Fintype.card_fin] at hc
    have hl := h.1; omega
  have sumL : (∑ v ∈ L,(S ⊔ C).degree v) = 2*m := by
    calc
      _ = ∑ _ ∈ L, 2 := Finset.sum_congr rfl (fun v hv => by simp [union_degrees h,hv])
      _ = _ := by simp [h.1,Nat.mul_comm]
  have sumH : (∑ v ∈ Lᶜ,(S ⊔ C).degree v) = 3*(2*m) := by
    calc
      _ = ∑ _ ∈ Lᶜ, 3 := Finset.sum_congr rfl (fun v hv => by simp [union_degrees h,Finset.mem_compl.mp hv])
      _ = _ := by simp [Hcard,Nat.mul_comm]
  have sum := Finset.sum_add_sum_compl L (fun v => (S ⊔ C).degree v)
  rw [sumL,sumH] at sum
  have hand := (S ⊔ C).sum_degrees_eq_twice_card_edges
  simp only [degree_count,edge_count] at sum hand
  rw [hand] at sum
  refine ⟨by rw [edge_count]; omega,fun v => ?_,?_⟩
  · have hvv := union_degrees h v
    simp only [degree_count] at hvv ⊢
    rw [hvv]; split_ifs <;> omega
  intro u v huv hu hv
  have uL : u∈L := by rw [← recover_low h]; exact mem_low.mpr hu
  have vL : v∈L := by rw [← recover_low h]; exact mem_low.mpr hv
  have star_of_low {x y} (hx : x∈L) (ha : (S ⊔ C).Adj x y) : S.Adj x y :=
    ha.elim id (fun hc => ((h.2.2.2.2 hc).1 hx).elim)
  constructor
  · intro ha; exact (h.2.2.2.1 (star_of_low uL ha)).1 uL vL
  · rintro ⟨w,ha,hb⟩
    have ua := star_of_low uL ha
    have va := star_of_low vL hb.symm
    have nw := (h.2.2.2.1 ua).1 uL
    have sd : (S.neighborFinset w).card = 1 := by
      rw [card_neighborFinset_eq_degree,h.2.1,if_neg nw]
    obtain ⟨a,ha'⟩ := Finset.card_eq_one.mp sd
    have wu := (S.mem_neighborFinset w u).mpr ua.symm
    have wv := (S.mem_neighborFinset w v).mpr va.symm
    rw [ha',Finset.mem_singleton] at wu wv
    exact huv (wu.trans wv.symm)

private abbrev Parts (m : ℕ) := Finset (Fin (3*m)) × SimpleGraph (Fin (3*m)) × SimpleGraph (Fin (3*m))

private def encoding (m : ℕ) :
    {G : SimpleGraph (Fin (3*m)) // Admissible m G} ≃ {p : Parts m // Valid p.1 p.2.1 p.2.2} where
  toFun g := ⟨(low g.val,starsOn (low g.val) g.val,cyclesOn (low g.val) g.val),extract_valid g.property⟩
  invFun p := ⟨p.val.2.1 ⊔ p.val.2.2, assemble_valid p.property⟩
  left_inv g := Subtype.ext (split_graph _ _)
  right_inv := by
    rintro ⟨⟨L,S,C⟩,h⟩
    apply Subtype.ext
    change (low (S ⊔ C),starsOn (low (S ⊔ C)) (S ⊔ C),cyclesOn (low (S ⊔ C)) (S ⊔ C)) = _
    rw [recover_low h,(recover_parts h).1,(recover_parts h).2]

end
end OMA.SparseHamilton

namespace OMA.SparseHamilton
open Finset SimpleGraph OMA.S_mo_427292
noncomputable section
open Classical
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem graph_hamilton_iff (G : SimpleGraph V) (hn : Fintype.card V ≠ 1) :
    G.IsHamiltonian ↔ ∃ K : SimpleGraph V, K ≤ G ∧ K.Connected ∧ ∀ v, K.degree v=2 := by
  constructor
  · intro hh
    obtain ⟨a,p,hp⟩ := hh hn
    let K := p.toSubgraph.spanningCoe
    have e' : ∀ e ∈ p.edges, e ∈ K.edgeSet := fun e he => p.mem_edges_toSubgraph.mpr he
    let q := p.transfer K e'
    have allq (v : V) : v ∈ q.support := by
      rw [show q.support=p.support from p.support_transfer _]; exact hp.mem_support v
    have conn : K.Connected := {
      preconnected := fun u v => ((q.takeUntil u (allq u)).reverse.append (q.takeUntil v (allq v))).reachable
      nonempty := ⟨a⟩ }
    refine ⟨K,p.toSubgraph.spanningCoe_le,conn,?_⟩
    intro v
    rw [degree_count]
    exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)
  · rintro ⟨K,hKG,hconn,hdeg⟩
    apply SimpleGraph.IsHamiltonian.mono hKG
    intro _
    let a : V := Classical.choice hconn.nonempty
    have hc : K.IsCycles := fun {v} _ => (degree_count K v).symm.trans (hdeg v)
    have hn' : (K.neighborSet a).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      rw [← degree_count,hdeg]; decide
    let c := K.connectedComponentMk a
    have allc (v : V) : v ∈ c.supp := ConnectedComponent.eq.mpr (hconn.preconnected v a)
    obtain ⟨p,hp,vs⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (allc a) hn'
    refine ⟨a,p,Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mpr ⟨hp,?_⟩⟩
    intro v
    apply List.count_eq_one_of_mem hp.support_nodup
    by_cases e : v=a
    · subst v; exact p.end_mem_tail_support hp.not_nil
    have hv := p.mem_verts_toSubgraph.mp (vs ▸ allc v)
    rw [← p.cons_tail_support, List.mem_cons] at hv
    exact hv.resolve_left e

end
end OMA.SparseHamilton

namespace OMA.SparseHamilton
open Finset SimpleGraph OMA.S_mo_427292
noncomputable section
open Classical
variable {m : ℕ} {L : Finset (Fin (3*m))} {S C : SimpleGraph (Fin (3*m))}

/-- Choose one cycle edge incident to each high vertex, and retain all subdivided edges. -/
private def Completes (L : Finset (Fin (3*m))) (S C J : SimpleGraph (Fin (3*m))) : Prop :=
  J ≤ C ∧ (∀ v, J.degree v = if v∈L then 0 else 1) ∧ (S ⊔ J).Connected

theorem forced_stars (h : Valid L S C) {K : SimpleGraph (Fin (3*m))}
    (hK : K ≤ S ⊔ C) (hd : ∀ v, K.degree v=2) : starsOn L K=S := by
  have filled (x) (hx : x∈L) : K.neighborFinset x = (S⊔C).neighborFinset x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; exact ((S ⊔ C).mem_neighborFinset x y).2 (hK ((K.mem_neighborFinset x y).1 hy))
    · rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,hd,union_degrees h,if_pos hx]
  have allStar {x y} (hx : x∈L) (ha : S.Adj x y) : K.Adj x y := by
    apply (K.mem_neighborFinset x y).1
    rw [filled x hx]; exact ((S⊔C).mem_neighborFinset x y).2 (Or.inl ha)
  ext x y
  change K.Adj x y ∧ (x∈L ∨ y∈L) ↔ S.Adj x y
  constructor
  · rintro ⟨a,side⟩
    rcases hK a with s | c
    · exact s
    · obtain ⟨cx,cy⟩ := h.2.2.2.2 c; exact (side.elim cx cy).elim
  · intro s
    by_cases hx : x∈L
    · exact ⟨allStar hx s,Or.inl hx⟩
    · have hy : y∈L := by by_contra hy; exact hx ((h.2.2.2.1 s).2 hy)
      exact ⟨(allStar hy s.symm).symm,Or.inr hy⟩

theorem extract_completion (h : Valid L S C) {K : SimpleGraph (Fin (3*m))}
    (hK : K ≤ S ⊔ C) (hconn : K.Connected) (hd : ∀ v, K.degree v=2) :
    Completes L S C (cyclesOn L K) ∧ S ⊔ cyclesOn L K = K := by
  have star := forced_stars h hK hd
  have recov := split_graph L K
  rw [star] at recov
  refine ⟨⟨?_,?_,by rwa [recov]⟩,recov⟩
  · intro x y a
    rcases hK a.1 with s | c
    · exact (a.2.1 ((h.2.2.2.1 s).2 a.2.2)).elim
    · exact c
  · intro v
    have ht := split_degree L K v
    have hs := h.2.1 v
    rw [hd] at ht
    simp only [degree_count] at hs ht ⊢
    rw [star,hs] at ht
    split_ifs at ht ⊢ <;> omega

theorem build_completion (h : Valid L S C) {J : SimpleGraph (Fin (3*m))}
    (hj : Completes L S C J) :
    S⊔J ≤ S⊔C ∧ (S⊔J).Connected ∧ (∀ v, (S⊔J).degree v=2) ∧ cyclesOn L (S⊔J)=J := by
  have noLow {x y} (a : J.Adj x y) := h.2.2.2.2 (hj.1 a)
  have core : cyclesOn L (S⊔J)=J := by
    ext x y
    change ((S.Adj x y ∨ J.Adj x y) ∧ x∉L ∧ y∉L) ↔ J.Adj x y
    constructor
    · rintro ⟨s | j,hx,hy⟩
      · exact (hx ((h.2.2.2.1 s).2 hy)).elim
      · exact j
    · intro j; exact ⟨Or.inr j,noLow j⟩
  have star : starsOn L (S⊔J)=S := by
    ext x y
    change ((S.Adj x y ∨ J.Adj x y) ∧ (x∈L ∨ y∈L)) ↔ S.Adj x y
    constructor
    · rintro ⟨s | j,side⟩
      · exact s
      · exact (side.elim (noLow j).1 (noLow j).2).elim
    · intro s
      exact ⟨Or.inl s, by by_cases hy : y∈L; exact Or.inr hy; exact Or.inl ((h.2.2.2.1 s).2 hy)⟩
  refine ⟨sup_le_sup_left hj.1 _,hj.2.2,?_,core⟩
  intro v
  have ht := split_degree L (S⊔J) v
  have hs := h.2.1 v
  have hd := hj.2.1 v
  simp only [degree_count] at hs ht hd ⊢
  rw [star,core,hs,hd] at ht
  split_ifs at ht <;> omega

theorem hamilton_completion_iff (h : Valid L S C) :
    (S ⊔ C).IsHamiltonian ↔ ∃ J, Completes L S C J := by
  have hcard : Fintype.card (Fin (3*m)) ≠ 1 := by rw [Fintype.card_fin]; omega
  have hc := graph_hamilton_iff (S ⊔ C) hcard
  constructor
  · intro hh
    obtain ⟨K,hK,hconn,hd⟩ := hc.mp hh
    exact ⟨_,(extract_completion h hK hconn hd).1⟩
  · rintro ⟨J,hj⟩
    obtain ⟨hK,hconn,hd,_⟩ := build_completion h hj
    apply hc.mpr
    refine ⟨_,hK,hconn,?_⟩
    simpa only [degree_count] using hd

end
end OMA.SparseHamilton

namespace OMA.SparseHamilton
open Finset SimpleGraph OMA.S_mo_427292
noncomputable section
open Classical
variable {m : ℕ}

theorem even_closed {L : Finset (Fin (3*m))} {S C J : SimpleGraph (Fin (3*m))}
    (hj : Completes L S C J) (T : Finset (Fin (3*m)))
    (highOnly : ∀ x ∈ T, x∉L) (closed : ∀ x ∈ T, ∀ y, C.Adj x y → y∈T) :
    Even T.card := by
  let U : Set (Fin (3*m)) := T
  have hd (x : U) : (J.induce U).degree x=1 := by
    have sub : J.neighborSet x.val ⊆ U := fun y hy => closed x.val x.property y (hj.1 hy)
    have eqd := J.degree_induce_of_neighborSet_subset sub
    have out := hj.2.1 x.val
    simp only [degree_count] at eqd out ⊢
    rw [eqd,out,if_neg (highOnly _ x.property)]
  have sum := (J.induce U).sum_degrees_eq_twice_card_edges
  simp only [hd,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at sum
  change Fintype.card {v // v∈T} = _ at sum
  rw [Fintype.card_coe] at sum
  exact ⟨_,sum.trans (two_mul _)⟩

private abbrev Population (m : ℕ) := {p : Parts m // Valid p.1 p.2.1 p.2.2}

private def choices (p : Population m) : Finset (SimpleGraph (Fin (3*m))) :=
  univ.filter (fun J => Completes p.val.1 p.val.2.1 p.val.2.2 J)

theorem choice_pos (p : Population m) :
    0 < (choices p).card ↔ (p.val.2.1 ⊔ p.val.2.2).IsHamiltonian := by
  rw [hamilton_completion_iff p.property, Finset.card_pos]
  simp [choices,Finset.Nonempty]

private def viable (m : ℕ) := (univ : Finset (Population m)).filter (fun p => 0 < (choices p).card)

theorem probability (m : ℕ) :
    P m = ((viable m).card : ℝ) / (Fintype.card (Population m) : ℝ) := by
  let e := encoding m
  have eq_iff (g : {G : SimpleGraph (Fin (3*m)) // Admissible m G}) :
      g.val.IsHamiltonian ↔ 0 < (choices (e g)).card := by
    rw [choice_pos]
    change _ ↔ (starsOn (low g.val) g.val ⊔ cyclesOn (low g.val) g.val).IsHamiltonian
    rw [split_graph]
  let f : {G : SimpleGraph (Fin (3*m)) // Admissible m G ∧ G.IsHamiltonian} ≃
      {p : Population m // 0 < (choices p).card} := {
    toFun := fun g => ⟨e ⟨g.val,g.property.1⟩,(eq_iff _).1 g.property.2⟩
    invFun := fun p => ⟨(e.symm p.val).val,(e.symm p.val).property,
      (eq_iff _).2 (by simpa only [Equiv.apply_symm_apply] using p.property)⟩
    left_inv := by intro g; apply Subtype.ext; simp
    right_inv := by intro p; apply Subtype.ext; simp }
  have top := Fintype.card_congr f
  have bot := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_subtype] at top
  rw [Fintype.card_subtype] at bot
  unfold P viable
  rw [top,bot]

private def marks (m : ℕ) := ∑ p : Population m, (choices p).card

private def firstMoment (m : ℕ) : ℝ := (marks m : ℝ) / (Fintype.card (Population m) : ℝ)

private def reciprocalMean (m : ℕ) : ℝ :=
  (∑ p : Population m, ∑ _ ∈ choices p, (1 : ℝ)/(choices p).card) / (marks m : ℝ)

theorem viable_le_marks (m : ℕ) : (viable m).card ≤ marks m := by
  calc
    _ = ∑ p ∈ viable m, 1 := by simp
    _ ≤ ∑ p ∈ viable m,(choices p).card := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
    _ ≤ marks m := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem reciprocal_eq (m : ℕ) : reciprocalMean m = ((viable m).card : ℝ)/(marks m : ℝ) := by
  unfold reciprocalMean
  congr 1
  calc
    _ = ∑ p : Population m, (if 0<(choices p).card then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_const, nsmul_eq_mul]
      by_cases hp : 0<(choices p).card
      · rw [if_pos hp]; have hn : ((choices p).card : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
        field_simp
      · simp [Nat.eq_zero_of_not_pos hp]
    _ = _ := by simp [viable,Finset.sum_boole]

theorem count_product (m : ℕ) : P m = firstMoment m * reciprocalMean m := by
  rw [probability,firstMoment,reciprocal_eq]
  by_cases h : marks m=0
  · have hz : (viable m).card=0 := by have := viable_le_marks m;omega
    simp [h,hz]
  · have hn : (marks m : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

theorem first_upper (m : ℕ) : P m ≤ firstMoment m := by
  rw [probability,firstMoment]
  exact div_le_div_of_nonneg_right (by exact_mod_cast viable_le_marks m) (by positivity)

theorem reciprocal_bounds (m : ℕ) : 0 ≤ reciprocalMean m ∧ reciprocalMean m ≤ 1 := by
  rw [reciprocal_eq]
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast viable_le_marks m) (by positivity)⟩

end
end OMA.SparseHamilton

namespace OMA.SparseHamilton
open Finset Filter SimpleGraph
open scoped Topology
noncomputable section
open Classical

private def small (m B : ℕ) := (viable m).filter (fun p => (choices p).card ≤ B)
private def large (m B : ℕ) := (viable m).filter (fun p => B < (choices p).card)
private def boundedMean (m B : ℕ) : ℝ := ((small m B).card : ℝ) / (marks m : ℝ)

theorem cutoff_card (m B : ℕ) :
    (small m B).card + (large m B).card = (viable m).card ∧
    (B+1)*(large m B).card ≤ marks m := by
  constructor
  · simpa only [small,large,not_le] using (viable m).card_filter_add_card_filter_not (fun p => (choices p).card≤B)
  · calc
      _ = ∑ _ ∈ large m B, (B+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ large m B, (choices p).card := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
      _ ≤ marks m := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem cutoff_error (m B : ℕ) : boundedMean m B ≤ reciprocalMean m ∧
    reciprocalMean m ≤ boundedMean m B + 1/((B:ℝ)+1) := by
  obtain ⟨partition,budget⟩ := cutoff_card m B
  rw [boundedMean,reciprocal_eq]
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (show (small m B).card ≤ (viable m).card by omega)) (by positivity)
  by_cases h : marks m = 0
  · simp [h]; positivity
  · have hm : (0:ℝ) < marks m := by exact_mod_cast Nat.pos_of_ne_zero h
    have hb : (0:ℝ)<(B:ℝ)+1 := by positivity
    have ht : ((large m B).card : ℝ) / marks m ≤ 1/((B:ℝ)+1) := by
      apply (div_le_div_iff₀ hm hb).mpr
      rw [one_mul,mul_comm]
      exact_mod_cast budget
    rw [← partition,Nat.cast_add,add_div]
    linarith

theorem reciprocal_limit (h : ∀ B, ∃ b : ℝ, Tendsto (fun m => boundedMean m B) atTop (𝓝 b)) :
    ∃ b : ℝ, Tendsto reciprocalMean atTop (𝓝 b) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨B,hB⟩ := exists_nat_one_div_lt (show (0:ℝ)<ε/4 by linarith)
  obtain ⟨b,hb⟩ := h B
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hb.cauchySeq (ε/2) (by linarith)
  refine ⟨N,fun j hj k hk => ?_⟩
  have close := hN j hj k hk
  rw [Real.dist_eq,abs_lt] at close ⊢
  obtain ⟨jl,ju⟩ := cutoff_error j B
  obtain ⟨kl,ku⟩ := cutoff_error k B
  constructor <;> linarith

end
end OMA.SparseHamilton

namespace OMA.R_mo_427292_R1
open OMA.SparseHamilton OMA.S_mo_427292 Filter
open scoped Topology
noncomputable section

/-- Count cycles with a distinguished completion. This limit concerns the mean number of completions. -/
def H1 : Prop := Tendsto (fun m : ℕ => Real.sqrt (3*m) * firstMoment m) atTop
  (𝓝 (Real.exp (1/4) * Real.sqrt (3*Real.pi/2)))

/-- For each fixed cutoff the normalized finite-multiplicity counts converge. At some
cutoff they eventually carry positive weight. The uniform reciprocal tail is already proved. -/
def H2 : Prop := (∀ B : ℕ, ∃ b : ℝ, Tendsto (fun m => boundedMean m B) atTop (𝓝 b)) ∧
  ∃ (B : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ m in atTop, δ ≤ boundedMean m B

theorem main : H1 → H2 → type_of% @OMA.S_mo_427292.main := by
  intro hmean hbounded
  obtain ⟨b,hb⟩ := reciprocal_limit hbounded.1
  obtain ⟨B,δ,hδ,lower⟩ := hbounded.2
  have bound : δ ≤ b := ge_of_tendsto hb (lower.mono fun m h => h.trans (cutoff_error m B).1)
  have hbpos := hδ.trans_le bound
  refine ⟨(Real.exp (1/4) * Real.sqrt (3*Real.pi/2))*b,by positivity,?_⟩
  have lim := Filter.Tendsto.mul hmean hb
  simpa only [count_product,mul_assoc] using lim

end
end OMA.R_mo_427292_R1
