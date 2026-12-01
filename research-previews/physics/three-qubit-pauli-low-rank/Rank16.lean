import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Int.Basic

namespace BinaryPauliRankSixteen

def support : List Nat := [3,5,11,14,18,21,25,29,33,34,48,50,57,59,60,63]

def quadratic (x : Nat) : Bool :=
  let a := x &&& (x >>> 3)
  xor (xor (a.testBit 0) (a.testBit 1)) (a.testBit 2)

def pair (x y : Nat) : Bool :=
  xor (xor (quadratic x) (quadratic y)) (quadratic (x ^^^ y))

def ptNumerator (y : Nat) : Int :=
  (support.map fun x => if quadratic (x ^^^ y) then (-1 : Int) else 1).sum

def multiplierNumerator (y : Nat) : Int :=
  (support.map fun x => if pair x y then (-1 : Int) else 1).sum

/-- The 64 partial-transpose numerators are zero or eight, with sixteen nonzero. -/
theorem partial_transpose_spectrum :
    ((List.range 64).all fun y => ptNumerator y == 0 || ptNumerator y == 8) = true ∧
    ((List.range 64).filter fun y => ptNumerator y == 8).length = 16 := by decide

/-- Every nonconstant symplectic functional takes both values on the support. -/
theorem full_affine_span_test :
    ((List.range 64).all fun v =>
      v == 0 || (support.any (fun x => pair v x) && support.any (fun x => !(pair v x)))) = true := by
  decide

/-- The sum of absolute unnormalized multipliers exceeds the separability bound 128. -/
theorem correlation_sum :
    ((List.range 64).map fun y => (multiplierNumerator y).natAbs).sum = 176 := by decide

end BinaryPauliRankSixteen
#print axioms BinaryPauliRankSixteen.partial_transpose_spectrum
#print axioms BinaryPauliRankSixteen.full_affine_span_test
#print axioms BinaryPauliRankSixteen.correlation_sum
