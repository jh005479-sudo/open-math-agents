import A057905Symmetry

namespace A057905Ternary

abbrev ascending (a b : ℤ) : Bool := decide (a≤b)

/-- A structurally recursive merge for reduction inside the Lean kernel. -/
def mergeK : ℕ → List ℤ → List ℤ → List ℤ
  | 0, xs, ys => xs++ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
    if x≤y then x::mergeK n xs (y::ys) else y::mergeK n (x::xs) ys
termination_by structural n => n

theorem mergeK_eq (n : ℕ) (xs ys : List ℤ) (room : xs.length+ys.length≤n) :
    mergeK n xs ys = xs.merge ys ascending := by
  induction n generalizing xs ys with
  | zero =>
    have e1 : xs.length=0 := by omega
    have e2 : ys.length=0 := by omega
    simp_all [mergeK]
  | succ n ih =>
    cases xs with
    | nil => simp [mergeK]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeK]
      | cons y ys =>
        simp only [List.length_cons] at room
        rw [mergeK,List.merge]
        by_cases h : x≤y
        · simpa [ascending,h] using congrArg (x :: ·) (ih xs (y::ys) (by simp only [List.length_cons]; omega))
        · simpa [ascending,h] using congrArg (y :: ·) (ih (x::xs) ys (by simp only [List.length_cons]; omega))

/-- Build a sorted list of the present values on a dyadic interval. -/
def orderedTree (f : ℕ → Option ℤ) : ℕ → ℕ → List ℤ
  | 0, x => (f x).toList
  | h+1, x =>
    mergeK (2^(h+1)) (orderedTree f h x) (orderedTree f h (x+2^h))

theorem tree_spec (f : ℕ → Option ℤ) (h start : ℕ) :
    (orderedTree f h start).length ≤ 2^h ∧ (orderedTree f h start).Pairwise (·≤·) ∧
    ∀ (x : ℕ) (a : ℤ), start≤x → x<start+2^h → f x=some a → a ∈ orderedTree f h start := by
  induction h generalizing start with
  | zero =>
    cases e : f start with
    | none =>
      simp [orderedTree,e]
      intro x a lo hi
      have : x=start := by omega
      simp [this,e]
    | some v =>
      simp [orderedTree,e]
      intro x a lo hi
      have : x=start := by omega
      simp [this,e,eq_comm]
  | succ h ih =>
    obtain ⟨llen,ls,lmem⟩ := ih start
    obtain ⟨rlen,rs,rmem⟩ := ih (start+2^h)
    have room : (orderedTree f h start).length+(orderedTree f h (start+2^h)).length≤2^(h+1) := by
      rw [pow_succ]; omega
    rw [orderedTree,mergeK_eq _ _ _ room]
    refine ⟨?_,?_,?_⟩
    · simpa only [List.length_merge] using room
    · exact ls.merge rs
    · intro x a lo hi eqn
      rw [List.mem_merge]
      rw [pow_succ] at hi
      by_cases low : x<start+2^h
      · exact Or.inl (lmem x a lo low eqn)
      · exact Or.inr (rmem x a (by omega) (by omega) eqn)

end A057905Ternary
