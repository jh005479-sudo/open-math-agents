import Mathlib

/-! Exact incompatibility of the two necessary fourth-order Gaussian boundary
jets for an exponential-kernel potential in five Euclidean dimensions. -/
namespace GaussianBallFive
private def elim (s : ℝ) := (16740) + (53460)*s + (75600)*s^2 + (61911)*s^3 + (32346)*s^4 + (11187)*s^5 + (2556)*s^6 + (369)*s^7 + (30)*s^8 + (1)*s^9
private def negElim (s : ℝ) := (-16740) + (-53460)*s + (-75600)*s^2 + (-61911)*s^3 + (-32346)*s^4 + (-11187)*s^5 + (-2556)*s^6 + (-369)*s^7 + (-30)*s^8 + (-1)*s^9
private def den (s : ℝ) := (93) + (117)*s + (45)*s^2 + (5)*s^3
private def negDen (s : ℝ) := (-93) + (-117)*s + (-45)*s^2 + (-5)*s^3
private def num (s : ℝ) := (72)*s + (123)*s^2 + (69)*s^3 + (15)*s^4 + (1)*s^5
private def posNum (s : ℝ) := (165)*s + (240)*s^2 + (114)*s^3 + (20)*s^4 + (1)*s^5

private theorem left_ray (s : ℝ) (hs : s ≤ -12) : 0 < negElim s := by
  have hz : 0  ≤  ((-12)-s) := by linarith
  rw [show negElim s = (59769036) + (128187684)*((-12)-s) + (82417068)*((-12)-s)^2 + (26873559)*((-12)-s)^3 + (5242266)*((-12)-s)^4 + (652707)*((-12)-s)^5 + (52632)*((-12)-s)^6 + (2673)*((-12)-s)^7 + (78)*((-12)-s)^8 + (1)*((-12)-s)^9 by unfold negElim; ring]
  positivity

private theorem cap_den (s : ℝ) (lo : -12 ≤ s) (hi : s ≤ -11) : 0 < negDen s := by
  have hl : 0  ≤  s-(-12) := by linarith
  have hr : 0  ≤  (-11)-s := by linarith
  have id : (1:ℝ)^3*(negDen s) = 2404*(1:ℝ)^3+(1067*(s-(-12))^0*((-11)-s)^3 + 2004*(s-(-12))^1*((-11)-s)^2 + 942*(s-(-12))^2*((-11)-s)^1) := by unfold negDen; ring
  have hz : 0 < 2404*(1:ℝ)^3+(1067*(s-(-12))^0*((-11)-s)^3 + 2004*(s-(-12))^1*((-11)-s)^2 + 942*(s-(-12))^2*((-11)-s)^1) := by positivity
  have pos : 0 < (1:ℝ)^3*(negDen s) := id ▸ hz
  exact (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<(1:ℝ)^3)).mp pos

private theorem cap_num (s : ℝ) (lo : -12 ≤ s) (hi : s ≤ -11) : 0 < posNum s := by
  have hl : 0  ≤  s-(-12) := by linarith
  have hr : 0  ≤  (-11)-s := by linarith
  have id : (1:ℝ)^5*(posNum s) = 1476*(1:ℝ)^5+(9093*(s-(-12))^1*((-11)-s)^4 + 32508*(s-(-12))^2*((-11)-s)^3 + 43560*(s-(-12))^3*((-11)-s)^2 + 25928*(s-(-12))^4*((-11)-s)^1 + 5784*(s-(-12))^5*((-11)-s)^0) := by unfold posNum; ring
  have hz : 0 < 1476*(1:ℝ)^5+(9093*(s-(-12))^1*((-11)-s)^4 + 32508*(s-(-12))^2*((-11)-s)^3 + 43560*(s-(-12))^3*((-11)-s)^2 + 25928*(s-(-12))^4*((-11)-s)^1 + 5784*(s-(-12))^5*((-11)-s)^0) := by positivity
  have pos : 0 < (1:ℝ)^5*(posNum s) := id ▸ hz
  exact (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<(1:ℝ)^5)).mp pos

private theorem band11 (s : ℝ) (lo : -11 ≤ s) (hi : s ≤ -3) : 0 < elim s := by
  have hl : 0  ≤  s-(-11) := by linarith
  have hr : 0  ≤  (-3)-s := by linarith
  have id : (8:ℝ)^9*(elim s) = 216*(8:ℝ)^9+(8235328*(s-(-11))^0*((-3)-s)^9 + 281885952*(s-(-11))^1*((-3)-s)^8 + 201277440*(s-(-11))^2*((-3)-s)^7 + 79619328*(s-(-11))^3*((-3)-s)^6 + 21612672*(s-(-11))^4*((-3)-s)^5 + 4513536*(s-(-11))^5*((-3)-s)^4 + 760320*(s-(-11))^6*((-3)-s)^3 + 89856*(s-(-11))^7*((-3)-s)^2 + 5184*(s-(-11))^8*((-3)-s)^1) := by unfold elim; ring
  have hz : 0 < 216*(8:ℝ)^9+(8235328*(s-(-11))^0*((-3)-s)^9 + 281885952*(s-(-11))^1*((-3)-s)^8 + 201277440*(s-(-11))^2*((-3)-s)^7 + 79619328*(s-(-11))^3*((-3)-s)^6 + 21612672*(s-(-11))^4*((-3)-s)^5 + 4513536*(s-(-11))^5*((-3)-s)^4 + 760320*(s-(-11))^6*((-3)-s)^3 + 89856*(s-(-11))^7*((-3)-s)^2 + 5184*(s-(-11))^8*((-3)-s)^1) := by positivity
  have pos : 0 < (8:ℝ)^9*(elim s) := id ▸ hz
  exact (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<(8:ℝ)^9)).mp pos

private theorem band3 (s : ℝ) (lo : -3 ≤ s) (hi : s ≤ -2) : 0 < elim s := by
  have hl : 0  ≤  s-(-3) := by linarith
  have hr : 0  ≤  (-2)-s := by linarith
  have id : (1:ℝ)^9*(elim s) = 1*(1:ℝ)^9+(215*(s-(-3))^0*((-2)-s)^9 + 1287*(s-(-3))^1*((-2)-s)^8 + 3312*(s-(-3))^2*((-2)-s)^7 + 4668*(s-(-3))^3*((-2)-s)^6 + 3816*(s-(-3))^4*((-2)-s)^5 + 1746*(s-(-3))^5*((-2)-s)^4 + 375*(s-(-3))^6*((-2)-s)^3 + 18*(s-(-3))^7*((-2)-s)^2 + 3*(s-(-3))^8*((-2)-s)^1 + 3*(s-(-3))^9*((-2)-s)^0) := by unfold elim; ring
  have hz : 0 < 1*(1:ℝ)^9+(215*(s-(-3))^0*((-2)-s)^9 + 1287*(s-(-3))^1*((-2)-s)^8 + 3312*(s-(-3))^2*((-2)-s)^7 + 4668*(s-(-3))^3*((-2)-s)^6 + 3816*(s-(-3))^4*((-2)-s)^5 + 1746*(s-(-3))^5*((-2)-s)^4 + 375*(s-(-3))^6*((-2)-s)^3 + 18*(s-(-3))^7*((-2)-s)^2 + 3*(s-(-3))^8*((-2)-s)^1 + 3*(s-(-3))^9*((-2)-s)^0) := by positivity
  have pos : 0 < (1:ℝ)^9*(elim s) := id ▸ hz
  exact (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<(1:ℝ)^9)).mp pos

private theorem band2 (s : ℝ) (lo : -2 ≤ s) (hi : s ≤ 0) : 0 < elim s := by
  have hl : 0  ≤  s-(-2) := by linarith
  have hr : 0  ≤  (0)-s := by linarith
  have id : (2:ℝ)^9*(elim s) = 4*(2:ℝ)^9+(48*(s-(-2))^1*((0)-s)^8 + 792*(s-(-2))^2*((0)-s)^7 + 3552*(s-(-2))^3*((0)-s)^6 + 8712*(s-(-2))^4*((0)-s)^5 + 17424*(s-(-2))^5*((0)-s)^4 + 33576*(s-(-2))^6*((0)-s)^3 + 49536*(s-(-2))^7*((0)-s)^2 + 43704*(s-(-2))^8*((0)-s)^1 + 16736*(s-(-2))^9*((0)-s)^0) := by unfold elim; ring
  have hz : 0 < 4*(2:ℝ)^9+(48*(s-(-2))^1*((0)-s)^8 + 792*(s-(-2))^2*((0)-s)^7 + 3552*(s-(-2))^3*((0)-s)^6 + 8712*(s-(-2))^4*((0)-s)^5 + 17424*(s-(-2))^5*((0)-s)^4 + 33576*(s-(-2))^6*((0)-s)^3 + 49536*(s-(-2))^7*((0)-s)^2 + 43704*(s-(-2))^8*((0)-s)^1 + 16736*(s-(-2))^9*((0)-s)^0) := by positivity
  have pos : 0 < (2:ℝ)^9*(elim s) := id ▸ hz
  exact (mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<(2:ℝ)^9)).mp pos

private theorem right_ray (s : ℝ) (hs : 0 ≤ s) : 0 < elim s := by
  have hz : 0  ≤  (s-(0)) := by linarith
  rw [show elim s = (16740) + (53460)*(s-(0)) + (75600)*(s-(0))^2 + (61911)*(s-(0))^3 + (32346)*(s-(0))^4 + (11187)*(s-(0))^5 + (2556)*(s-(0))^6 + (369)*(s-(0))^7 + (30)*(s-(0))^8 + (1)*(s-(0))^9 by unfold elim; ring]
  positivity

/-- The first jet equation sets the fourth derivative to zero. The second is the
compatibility of the constant and linear coefficients of the cubic exterior jet. -/
theorem jets_impossible (s t : ℝ) (ht : 0<t) (hl : 0<s+t)
    (four : s^4+12*s^3+36*s^2+24*s-(6*s^2+36*s+36)*t+3*t^2=0)
    (matchJet : s^4+9*s^3+27*s^2+24*s+(s^3+3*s^2-9*s-21)*t-(3*s+6)*t^2=0) : False := by
  have lin : den s*t = num s := by unfold den num; linear_combination -(s+2)*four-matchJet
  have zeros : -2*s*elim s=0 := by
    unfold elim
    unfold den num at lin
    linear_combination ((93+117*s+45*s^2+5*s^3)^2)*four -
      (3*((93+117*s+45*s^2+5*s^3)*t+(72*s+123*s^2+69*s^3+15*s^4+s^5))-
       (6*s^2+36*s+36)*(93+117*s+45*s^2+5*s^3))*lin
  rcases mul_eq_zero.mp zeros with zero|root
  · have hs : s=0 := by rcases mul_eq_zero.mp zero with h|h <;> linarith
    subst s
    norm_num [den,num] at lin
    linarith
  by_cases left : s ≤  -12
  · have h := left_ray s left
    have id : negElim s= -(elim s) := by unfold negElim elim; ring
    rw [id,root] at h
    linarith
  by_cases cap : s ≤  -11
  · have dn := cap_den s (by linarith) cap
    have pn := cap_num s (by linarith) cap
    have id : den s*(s+t)=posNum s := by
      rw [mul_add,lin]
      unfold den num posNum
      ring
    have neg : den s < 0 := by
      have h : den s= -(negDen s) := by unfold den negDen; ring
      linarith
    exact (not_lt_of_ge pn.le) (id ▸ mul_neg_of_neg_of_pos neg hl)
  by_cases b11 : s  ≤  -3
  · exact (ne_of_gt (band11 s (by linarith) b11)) root
  by_cases b3 : s  ≤  -2
  · exact (ne_of_gt (band3 s (by linarith) b3)) root
  by_cases b2 : s  ≤  0
  · exact (ne_of_gt (band2 s (by linarith) b2)) root
  exact (ne_of_gt (right_ray s (by linarith))) root


/-- Gaussian and decaying exterior cubic jets cannot match through order four
at any positive radius for any positive exponential rate. -/
theorem no_matching_exterior {R rate : ℝ} (hR : 0<R) (hr : 0<rate) :
    let t := R^2
    let s := R*(rate-R)
    ¬ ∃ A B C : ℝ,
      1=A+B+C*(1+s+t) ∧
      s+3=3*A+2*B+C*(s+t) ∧
      s^2-t+6*s+6=2*(3*A+B) ∧
      s^3-3*s*t+9*s^2-9*t+18*s+6=6*A ∧
      s^4+12*s^3+36*s^2+24*s-(6*s^2+36*s+36)*t+3*t^2=0 := by
  dsimp only
  rintro ⟨A,B,C,h0,h1,h2,h3,h4⟩
  let s := R*(rate-R)
  let t := R^2
  have ht : 0<t := sq_pos_of_pos hR
  have hl : 0<s+t := by change 0<R*(rate-R)+R^2; nlinarith [mul_pos hR hr]
  apply jets_impossible s t ht hl h4
  dsimp only [s,t]
  linear_combination (6+6*(R*(rate-R)+R^2))*h1-
    (6+3*(R*(rate-R)+R^2))*h2+(3+R*(rate-R)+R^2)*h3-
    6*(R*(rate-R)+R^2)*h0

end GaussianBallFive

#print axioms GaussianBallFive.jets_impossible

#print axioms GaussianBallFive.no_matching_exterior
