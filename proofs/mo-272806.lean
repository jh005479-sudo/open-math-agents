import OMAStatements.S_mo_272806

/-!
# Binomial random graphs with a prescribed subgraph

Question by Nicolas Boerger, https://mathoverflow.net/questions/272806.
Formal statement by marcusbuffett, lefttosolve2/open-math-agents#153806.

Draw independent Bernoulli edges on the complement of the prescribed edges.
Inserting the prescribed copy gives the probability measure in the statement.
For an unlabelled pattern there can be several placements in a single graph.
The thinning lemma computes the point mass obtained by choosing a placement
uniformly, forcing its edges, then accepting with reciprocal multiplicity.
Normalizing gives the binomial law conditioned on the presence of a placement.
-/

open MeasureTheory ProbabilityTheory unitInterval
open SimpleGraph

namespace PrescribedSubgraph

/-- Sample exactly the available edges, then insert the prescribed ones. -/
theorem fixed_copy {V : Type*} [Fintype V] (H : SimpleGraph V) (p : I) :
    ∃ P : Measure (SimpleGraph V),
      IsProbabilityMeasure P ∧ (∀ᵐ G ∂P, H ≤ G) ∧
      P.map (fun G => G.edgeSet \ H.edgeSet) =
        setBernoulli (Sym2.diagSetᶜ \ H.edgeSet) p := by
  classical
  let μ := setBernoulli (Sym2.diagSetᶜ \ H.edgeSet) p
  let add : Set (Sym2 V) → SimpleGraph V := fun s => fromEdgeSet (H.edgeSet ∪ s)
  have hm : Measurable add := Measurable.of_discrete
  have hr : Measurable (fun G : SimpleGraph V => G.edgeSet \ H.edgeSet) :=
    (Measurable.of_discrete (f := fun s : Set (Sym2 V) => s \ H.edgeSet)).comp measurable_edgeSet
  have event : MeasurableSet {G : SimpleGraph V | H ≤ G} := by
    have he : MeasurableSet {s : Set (Sym2 V) | H.edgeSet ⊆ s} := .of_discrete
    simpa only [Set.preimage_setOf_eq, edgeSet_subset_edgeSet] using he.preimage measurable_edgeSet
  refine ⟨μ.map add, Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
  · apply (ae_map_iff hm.aemeasurable event).2
    apply Filter.Eventually.of_forall
    intro s
    change H ≤ fromEdgeSet (H.edgeSet ∪ s)
    simp only [le_fromEdgeSet_iff]
    exact Set.subset_union_left
  · rw [Measure.map_map hr hm]
    change μ.map _ = μ
    conv_rhs => rw [← Measure.map_id (μ := μ)]
    apply Measure.map_congr
    filter_upwards [setBernoulli_ae_subset (u := Sym2.diagSetᶜ \ H.edgeSet) (p := p)] with s hs
    change (fromEdgeSet (H.edgeSet ∪ s)).edgeSet \ H.edgeSet = s
    rw [edgeSet_fromEdgeSet]
    ext e
    constructor
    · rintro ⟨⟨h | h, _⟩, hn⟩
      · exact (hn h).elim
      · exact h
    · intro h
      exact ⟨⟨Or.inr h, (hs h).1⟩, (hs h).2⟩

end PrescribedSubgraph

namespace PrescribedSubgraph
open Finset
open scoped Classical

/-- For a uniformly chosen template, impose its edges and draw the other
edges independently. At a graph with e edges, each compatible template
of size m has the following Bernoulli mass. Dividing the mixture by the
number of present templates leaves the original binomial point mass on the
containing event, up to a constant independent of the graph. -/
theorem thinning {V : Type*} [Fintype V] (templates : Finset (SimpleGraph V))
    (ys : templates.Nonempty) (m : ℕ) (hm : ∀ H ∈ templates, H.edgeSet.ncard = m)
    (p : ℝ) (hp : 0 < p) (G : SimpleGraph V) :
    let e := G.edgeSet.ncard
    let missing := (Sym2.diagSetᶜ \ G.edgeSet).ncard
    let base := p ^ e * (1-p) ^ missing
    let count := (templates.filter (fun H => H ≤ G)).card
    let planted := (∑ H ∈ templates,
      if H ≤ G then p ^ (e - H.edgeSet.ncard) * (1-p) ^ missing else 0) / templates.card
    planted / count =
      (if count = 0 then 0 else base) / ((templates.card : ℝ) * p ^ m) := by
  classical
  dsimp only
  let c := (templates.filter (fun H => H ≤ G)).card
  let missing := (Sym2.diagSetᶜ \ G.edgeSet).ncard
  let e := G.edgeSet.ncard
  have collapse : (∑ H ∈ templates, if H ≤ G then
      p ^ (e - H.edgeSet.ncard) * (1-p) ^ missing else 0) =
      (c : ℝ) * (p ^ (e - m) * (1-p) ^ missing) := by
    rw [← sum_filter]
    calc
      _ = ∑ _H ∈ templates.filter (fun H => H ≤ G), p ^ (e-m) * (1-p) ^ missing := by
        apply sum_congr rfl
        intro H inH
        rw [hm H (mem_filter.mp inH).1]
      _ = _ := by simp [c]
  change _ / (templates.card : ℝ) / (c : ℝ) =
    (if c = 0 then 0 else p ^ e * (1 - p) ^ missing) / _
  rw [collapse]
  by_cases empty : c = 0
  · simp [empty]
  have witness : (templates.filter (fun H => H ≤ G)).Nonempty :=
    card_pos.mp (Nat.pos_of_ne_zero empty)
  obtain ⟨H,hH⟩ := witness
  obtain ⟨inT,hHG⟩ := mem_filter.mp hH
  have sub : H.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono hHG
  have le : m ≤ e := (hm H inT) ▸ Set.ncard_le_ncard sub
  have split : p ^ e = p ^ (e-m) * p ^ m := by
    rw [← pow_add, Nat.sub_add_cancel le]
  rw [if_neg empty, split]
  have cc : (c:ℝ) ≠ 0 := by exact_mod_cast empty
  have tc : (templates.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ys).ne'
  field_simp [cc, tc, hp.ne']

end PrescribedSubgraph

theorem OMA.solution : type_of% @OMA.S_mo_272806.main := @PrescribedSubgraph.fixed_copy
