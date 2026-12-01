import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

namespace BinaryPauliRank

/-- Binary phase coordinates are x+8z for this explicit three-qubit example. -/
def heavy : List Nat := [0,5,15,22,37,47,54,60]
def light : List Nat := [1,2,6,14,18,26,29,30,35,40,52,63]
def support : List Nat := heavy ++ light

def oddY (w : Nat) : Bool :=
  let a := w &&& (w >>> 3)
  xor (xor (a.testBit 0) (a.testBit 1)) (a.testBit 2)

def noncommuting (u v : Nat) : Bool :=
  xor (xor (oddY u) (oddY v)) (oddY (u ^^^ v))

def sign (w : Nat) : Int := if oddY w then -1 else 1

def transposeNumerator (y : Nat) : Int :=
  (heavy.map (fun x => 2 * sign (y ^^^ x))).sum +
    (light.map (fun x => sign (y ^^^ x))).sum

/-- All 64 partially transposed eigenvalue numerators are nonnegative. -/
theorem ppt_test :
    (List.range 64).all (fun y => decide (0 ≤ transposeNumerator y)) = true := by
  decide

/-- The positive origin belongs to no supported commuting binary plane. -/
theorem no_supported_plane :
    support.all (fun u => support.all (fun v =>
      u == 0 || v == 0 || u == v || noncommuting u v || !(support.contains (u ^^^ v)))) = true := by
  decide

/-- In the two small registers the Parseval inequality excludes the entire gap. -/
theorem parseval_base (d m : ℕ) (dimension : d = 4 ∨ d = 8)
    (lower : d ≤ m) (upper : 2*m < 3*d) :
    (d*d-1)*(m-d)^2 < m*(d*d-m) := by
  rcases dimension with rfl | rfl
  · have h : m ≤ 5 := by omega
    interval_cases m <;> decide
  · have h : m ≤ 11 := by omega
    interval_cases m <;> decide

end BinaryPauliRank

#print axioms BinaryPauliRank.ppt_test
#print axioms BinaryPauliRank.no_supported_plane
#print axioms BinaryPauliRank.parseval_base
