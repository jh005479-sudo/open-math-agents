import A362809Tree
namespace A362809FactorSearch

structure Node where
  u : ℕ
  s : ℕ
  l : ℕ
  deriving DecidableEq

def Closed (B : ℕ) (n : Node) : Prop := ∀ m, ¬Candidate B n.u n.s n.l m

def atCut (cut : List Node) (u s l : ℕ) : Bool := decide ((⟨u,s,l⟩ : Node) ∈ cut)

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

theorem allClosedNil (B : ℕ) : ∀ c ∈ ([] : List Node), Closed B c := by simp

theorem allClosedCons {B : ℕ} {n : Node} {tail : List Node} (h : Closed B n)
    (hs : ∀ c ∈ tail, Closed B c) : ∀ c ∈ n::tail, Closed B c := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hi
  · exact h
  · exact hs c hi

theorem ofRoot (B : ℕ) (root : Closed B ⟨1,1,13⟩) (m : ℕ) (hm : 0 < m)
    (hr : m ≤ B) (rough : m.Coprime 2310) :
    2*ArithmeticFunction.sigma 1 m ≠ 3*(m+1) := by
  intro e
  apply root m
  have start : Starts 13 m := by
    intro p hp hd
    have hc := rough.coprime_dvd_left hd
    by_contra! small
    have c : ∀ i : Fin 13, i.val.Prime → ¬i.val.Coprime 2310 := by decide +kernel
    exact c ⟨p,small⟩ hp hc
  exact ⟨by decide,hm,by simp,by simp,by simpa using rough,by simpa using hr,start,by simpa using e⟩

end A362809FactorSearch
