import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace HybridWeylDepth

/-- The change in the sufficient length when the terminal exponent increases by one. -/
theorem depth_step (e n : ℤ) (s : ℕ) :
    (e * (n - ((s+1 : ℕ) : ℤ) + 1) - 1 + 2 * (2 ^ (s+1) - 1)) -
    (e * (n - (s : ℤ) + 1) - 1 + 2 * (2 ^ s - 1)) = 2 ^ (s+1) - e := by
  push_cast
  rw [pow_succ]
  ring

/-- Raw joint probabilities. y=3u+f, with u the displacement and f the frequency. -/
def weight (b y : Nat) : Nat :=
  let u := y / 3
  let f := y % 3
  let h := if u = 0 then (if f = 0 then 6 else 0) else (if u = 1 then 4 else 1)
  1 + 20 * (if b = 0 ∨ b = 2 then h else 0) +
    (if b = 1 ∧ y = 1 then 5 else 0)

def eisRoot (n : Nat) : Int × Int :=
  if n % 3 = 0 then (1, 0) else if n % 3 = 1 then (0, 1) else (-1, -1)

def freq (v a : Nat) : Int × Int := Id.run do
  let mut re := (0 : Int)
  let mut im := (0 : Int)
  for b in List.range 4 do
    let parity := ((v % 2) * (b / 2) + (v / 2) * (b % 2)) % 2
    for y in List.range 9 do
      let exp := ((a % 3) * (y / 3) + 6 - (a / 3) * (y % 3)) % 3
      let root := eisRoot exp
      let factor : Int := (if parity = 0 then 1 else -1) * ((weight b y : Nat) : Int)
      re := re + factor * root.1
      im := im + factor * root.2
  return (re, im)

def squaredNorm (v a : Nat) : Nat :=
  let z := freq v a
  (z.1*z.1-z.1*z.2+z.2*z.2).toNat

def lowerNumerators : List Nat := [881, 316, 316, 237, 237, 237, 237, 237, 237, 5, 5, 5, 5, 5, 5, 5, 5, 5, 835, 318, 318, 242, 242, 242, 242, 242, 242, 5, 5, 5, 5, 5, 5, 5, 5, 5]

/-- Each certified lower numerator has square below the exact Fourier norm squared. -/
theorem entanglement_witness :
    ((List.range 4).map (fun b => ((List.range 9).map (weight b)).sum)).sum = 881 ∧
    ((List.range 36).all (fun i => lowerNumerators[i]!^2 ≤ squaredNorm (i/9) (i%9))) = true ∧
    lowerNumerators.sum = 5948 ∧ 6 * 881 < 5948 := by decide

/-- Selecting an error on the other factor invalidates both individual PPT overlap bounds. -/
theorem conditional_peaks :
    ((List.range 4).map (fun b => weight b 1)).sum < 2 * weight 1 1 ∧
    ((List.range 9).map (weight 1)).sum < 3 * weight 1 1 := by decide

end HybridWeylDepth

#print axioms HybridWeylDepth.depth_step
#print axioms HybridWeylDepth.entanglement_witness
#print axioms HybridWeylDepth.conditional_peaks
