import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

/-! Rational matrix entries of the two-qutrit LOCC filter. Each outcome k omits
one computational-basis coordinate. The effect and output state contain the
square of Alice's common Kraus scalar, so all of these entries are rational. -/
namespace QutritFilter

abbrev Letter := Fin 3
abbrev Bit := Fin 2

def delta {α : Type} [DecidableEq α] (i j : α) : Rat :=
  if i = j then 1 else 0

-- Pair k consists of the two letters other than k, in increasing order.
def embed (k : Letter) (a : Bit) : Letter :=
  if k = 0 then (if a = 0 then 1 else 2)
  else if k = 1 then (if a = 0 then 0 else 2)
  else (if a = 0 then 0 else 1)

def antisym {α : Type} [DecidableEq α] (normalization : Rat)
    (a b c d : α) : Rat :=
  (delta a c * delta b d - delta a d * delta b c) / normalization

def input (a b c d : Letter) : Rat := antisym 6 a b c d

-- Amplitude vector of the antisymmetric two-qubit state before normalization.
def wedge (a b : Bit) : Rat := delta a 0 * delta b 1 - delta a 1 * delta b 0
def singlet (a b c d : Bit) : Rat := wedge a b * wedge c d / 2

def aliceEffect (k i j : Letter) : Rat :=
  if i = k then 0 else delta i j / 2

-- Compression in the announced two-dimensional basis on each subsystem.
def acceptedState (k : Letter) (a b c d : Bit) : Rat :=
  input (embed k a) (embed k b) (embed k c) (embed k d) / 2

def branchProbability (k : Letter) : Rat :=
  (acceptedState k 0 0 0 0 + acceptedState k 0 1 0 1) +
  (acceptedState k 1 0 1 0 + acceptedState k 1 1 1 1)

theorem pair_isometry : ∀ (k : Letter) (a b : Bit),
    embed k a ≠ k ∧ (embed k a = embed k b ↔ a = b) := by decide

-- The announced coordinate compression has Gram matrix twice the POVM effect.
theorem alice_effect_gram : ∀ (k i j : Letter),
    aliceEffect k i j =
    (delta i (embed k 0) * delta j (embed k 0) +
     delta i (embed k 1) * delta j (embed k 1)) / 2 := by
  intro k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [aliceEffect, delta]

theorem alice_complete : ∀ i j : Letter,
    aliceEffect 0 i j + aliceEffect 1 i j + aliceEffect 2 i j = delta i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [aliceEffect, delta] <;> norm_num

theorem accepted_state_exact : ∀ (k : Letter) (a b c d : Bit),
    acceptedState k a b c d = (1/6 : Rat) * singlet a b c d := by
  intro k a b c d
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp (config := { decide := true }) [acceptedState, input, antisym, singlet, wedge, delta] <;>
    norm_num

theorem branch_probability : ∀ k : Letter, branchProbability k = 1/6 := by
  intro k
  norm_num [branchProbability, accepted_state_exact, singlet, wedge, delta, Bit]

theorem success_probability :
    branchProbability 0 + branchProbability 1 + branchProbability 2 = 1/2 := by
  norm_num [branch_probability]

#print axioms pair_isometry
#print axioms alice_effect_gram
#print axioms alice_complete
#print axioms accepted_state_exact
#print axioms branch_probability
#print axioms success_probability

end QutritFilter
