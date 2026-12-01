import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace RealQutritSimulation

theorem six_ray_cap (v : ℝ) (hv : 1 + 2*v + (1-v)/20 ≤ 141/52) :
    v ≤ 144/169 := by linarith

theorem simplex_coefficient (d t : ℝ) (hd : 0 < d) (ht : d*t^2 + 2*t = 1) :
    (d+2*t-t^2)/(d+1) = 1-t^2 := by
  apply (div_eq_iff (by linarith : d+1 ≠ 0)).2
  nlinarith

def tangent (m n : ℚ) := ((n*n-m*m)/(n*n+m*m), 2*m*n/(n*n+m*m))
def eta : ℚ := 433/500
def weight : ℚ := 144230512894338092/189123429813474629
def vis : ℚ := 46830944833303027454356302/71985696483471947771340625

structure Channel where
  signal : ℚ
  white : ℚ
  frame : ℚ

def collect (qq off pp rq rp pq : ℚ) : Channel :=
  ⟨qq+2*off, rq+rp+pq, qq-2*off+pp+rq-rp-pq⟩

def protocol (m n : ℚ) : Channel :=
  let (h,k) := tangent 8 41
  let (g,l) := tangent m n
  let a := k*l
  let b := h*g-1
  let c := (3*h*h-1)/2
  let f := collect (1+b+b*b/4) (a*(1+b/2+h*g/2)) (a*a)
    (b*b/8) (g*g*k*k/2) (h*h*l*l/2)
  let r := collect (a*a/4) (h*g*a) (a*a) (1-(k*k+l*l)/2+a*a/8)
    (k*k*(1-l*l/2)) (l*l*(1-k*k/2))
  ⟨c/3+eta*f.signal/3+(1-eta)*r.signal/6,
   (1-c)/9+eta*f.white/3+(1-eta)*r.white/6,
   eta*f.frame/3+(1-eta)*r.frame/6⟩

theorem real_mixture :
    0 < weight ∧ weight < 1 ∧ 0 < eta ∧ 4*eta^2 < 3 ∧
    65055/100000 < vis ∧ vis < 65056/100000 ∧
    weight*(protocol 9 25).signal+(1-weight)*(protocol 4 11).signal = vis ∧
    weight*(protocol 9 25).white+(1-weight)*(protocol 4 11).white = (1-vis)/3 ∧
    weight*(protocol 9 25).frame+(1-weight)*(protocol 4 11).frame = 0 := by
  norm_num [weight, eta, vis, protocol, tangent, collect]

end RealQutritSimulation

#print axioms RealQutritSimulation.six_ray_cap
#print axioms RealQutritSimulation.simplex_coefficient
#print axioms RealQutritSimulation.real_mixture
