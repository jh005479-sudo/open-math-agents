import Mathlib

namespace PauliDeterminism

/-- Chords of four times the squared edge weight on the two half intervals. -/
theorem edge_chords (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (x ≤ 1/2 → 4*x^2 ≤ 2*x) ∧ (1/2 ≤ x → 4*x^2 ≤ 6*x-2) := by
  constructor
  · intro h
    nlinarith [mul_nonneg hx (show 0 ≤ 1-2*x by linarith)]
  · intro h
    nlinarith [mul_nonneg (show 0 ≤ 2*x-1 by linarith) (sub_nonneg.mpr hx')]

/-- The symmetrized comparison when exactly one edge is above one half. -/
theorem one_edge (h u v : ℝ) (hh : 1/2 ≤ h) (hu : u+h ≤ 1) :
    6*h-2+16*u+12*v ≤ 8*h+10*u+12*max u v := by
  linarith [le_max_right u v]

/-- The symmetrized comparison when the heavy matching has two edges. -/
theorem two_edges (h c u v : ℝ) (hu : u ≤ 1/2) (hv : v ≤ 1/2) :
    12*h-4+8*c+16*u+2*v ≤
        4*max c u+4*max (h+c) (2*u)+8*h+10*u := by
  linarith [le_max_left c u, le_max_left (h+c) (2*u)]

/-- The comparison for three matched edges (all six vertices covered). -/
theorem three_edges (h c : ℝ) (hc : h+c ≤ 1) :
    18*h-6+24*c ≤ 12*h+18*c := by linarith

/-- Combine the incidence-graph inequality and the two-design identity. -/
theorem purity_bound (x y z : ℝ) (hgraph : 4*x+y ≤ 15)
    (hdesign : y+5*z ≤ 5+x) : (3+3*x+y+z)/8 ≤ 2 := by
  linarith

/-- The ordered logical-deficit quadratic governing the open neighborhood. -/
theorem sorted_deficits (a b c : ℝ) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    (a^2+7*b^2+7*c^2)/4+3*b*c ≤ 3*(a+b+c)^2/4 := by
  have hb : 0 ≤ b := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hbc) (show 0 ≤ b+c by linarith),
    mul_nonneg hb (sub_nonneg.mpr hab), mul_nonneg hc (sub_nonneg.mpr hab),
    sq_nonneg (a-b)]

/-- Conversion of the universal cone estimate into the sharp conjectural norm cap. -/
theorem neighborhood_bound (g q : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1/3)
    (h : q ≤ 2-2*g+6*g^2) : q ≤ 2 := by
  nlinarith [mul_nonneg hg (show 0 ≤ 1-3*g by linarith)]

end PauliDeterminism

#print axioms PauliDeterminism.edge_chords
#print axioms PauliDeterminism.one_edge
#print axioms PauliDeterminism.two_edges
#print axioms PauliDeterminism.three_edges
#print axioms PauliDeterminism.purity_bound

#print axioms PauliDeterminism.sorted_deficits
#print axioms PauliDeterminism.neighborhood_bound
