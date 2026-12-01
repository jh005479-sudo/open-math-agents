import A362809CutCertificate
import A362809FastTree
namespace A362809Fast
open A362809FactorSearch

theorem closePiece (B fuel : ℕ) (n : Node) (lo : 2 ≤ n.l) (cut : List Node)
    (children : ∀ c ∈ cut, Closed B c)
    (computation : cutVisit (atCut cut) fuel B n.u n.s n.l = false) : Closed B n := by
  intro m candidate
  have sealed : ∀ x y z t, Candidate B x y z t → atCut cut x y z = false := by
    intro x y z t h
    have absent : (⟨x,y,z⟩ : Node) ∉ cut := fun mem => children _ mem t h
    simpa [atCut] using absent
  have yes := cut_sound _ fuel B n.u n.s n.l m sealed lo candidate
  rw [computation] at yes
  contradiction

end A362809Fast
