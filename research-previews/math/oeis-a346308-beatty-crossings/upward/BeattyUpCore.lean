import Mathlib

namespace BeattySharpUpward

/-- The number of positive integers strictly below (v+1)/√p for nonsquare p. -/
def singles (p v : ℕ) : ℕ := Nat.sqrt ((v+1)^2 / p)

def hit (p v : ℕ) : Bool := singles p v != Nat.sqrt (v^2/p)

def commonHit (v : ℕ) : Bool := hit 2 v && hit 3 v

/-- Common hits among the consecutive integer sites start, …, start+len-1. -/
def block (start len : ℕ) : ℕ :=
  ((List.range' start len).filter commonHit).length

theorem block_split (start a b : ℕ) : block start (a+b) = block start a + block (start+a) b := by
  unfold block
  rw [← List.range'_append_1 (s:=start) (m:=a) (n:=b), List.filter_append, List.length_append]

/-- At each hit test equality with the shifted √6 event of the same rank, then advance. -/
def scan (level start len rank : ℕ) : List ℕ :=
  ((List.range' start len).foldl (fun (state : ℕ × List ℕ) v =>
    let next := state.1 + (commonHit v).toNat
    let found := commonHit v && hit 6 (v-level) && next == singles 6 (v-level)
    (next, if found then v :: state.2 else state.2)) (rank,[])).2.reverse

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2400000 in
theorem local_observations :
    scan 2 52041 225 21244 = [52041] ∧
    block 52041 113 = 47 ∧
    ((List.range' 52153 5).filter commonHit) = [52153,52157] ∧
    Nat.sqrt (6*21291^2) = 52152 ∧ Nat.sqrt (6*21292^2) = 52154 := by
  decide +kernel

end BeattySharpUpward
#print axioms BeattySharpUpward.block_split
#print axioms BeattySharpUpward.local_observations
