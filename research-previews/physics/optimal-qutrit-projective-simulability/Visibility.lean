import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace QutritVisibility

def eta : ℚ := 40/49
def mixture : ℚ := 8083278881655/8265673883989
def visibility : ℚ := 34117122340179380853/60419720374902653135

structure Channels where
  signal : ℚ
  white : ℚ
  frame : ℚ

def average (qq off pp rq rp pq : ℚ) : Channels :=
  ⟨qq+2*off, rq+rp+pq, qq-2*off+pp+rq-rp-pq⟩

def protocol (g l : ℚ) : Channels :=
  let h : ℚ := 425/457
  let k : ℚ := 168/457
  let a := k*l
  let d := h*g-1
  let c := (3*h*h-1)/2
  let f := average (1+d+d*d/6) (a*(1+d/2)) (a*a) (d*d/6) (g*g*k*k/2) (h*h*l*l/2)
  let q := average (a*a/6) (h*g*a/2) (a*a) (1-(k*k+l*l)/2+a*a/6)
    (k*k*(1-l*l/2)) (l*l*(1-k*k/2))
  ⟨c/3+eta*f.signal/3+(1-eta)*q.signal/6,
   (1-c)/9+eta*f.white/3+(1-eta)*q.white/6,
   eta*f.frame/3+(1-eta)*q.frame/6⟩

def first : Channels := protocol (133/205) (156/205)
def second : Channels := protocol (88/137) (105/137)

theorem admissible :
    0 ≤ eta ∧ 3*eta^2 < 2 ∧ 0 < mixture ∧ mixture < 1 ∧
    56466/100000 < visibility ∧ visibility < 56467/100000 := by
  norm_num [eta, mixture, visibility]

theorem coefficients :
    mixture*first.signal+(1-mixture)*second.signal = visibility ∧
    mixture*first.white+(1-mixture)*second.white = (1-visibility)/3 ∧
    mixture*first.frame+(1-mixture)*second.frame = 0 := by
  norm_num [mixture, visibility, first, second, protocol, average, eta]

def applyChannels {V : Type*} [AddCommGroup V] [Module ℚ V]
    (c : Channels) (x u t : V) : V :=
  c.signal • x + c.white • u + c.frame • t

/-- Exact cancellation in any rational vector space, in particular for
complex Hermitian matrices of arbitrary finite size. -/
theorem mixed_map {V : Type*} [AddCommGroup V] [Module ℚ V] (x u t : V) :
    mixture • applyChannels first x u t + (1-mixture) • applyChannels second x u t =
      visibility • x + ((1-visibility)/3) • u := by
  obtain ⟨hs, hw, hf⟩ := coefficients
  calc
    _ = (mixture*first.signal+(1-mixture)*second.signal) • x +
        (mixture*first.white+(1-mixture)*second.white) • u +
        (mixture*first.frame+(1-mixture)*second.frame) • t := by
          simp only [applyChannels, smul_add, smul_smul, add_smul]
          abel
    _ = _ := by rw [hs, hw, hf, zero_smul, add_zero]

end QutritVisibility

#print axioms QutritVisibility.admissible
#print axioms QutritVisibility.coefficients
#print axioms QutritVisibility.mixed_map
