import OMAStatements.S_mo_304042
import Mathlib

/-!
# Hypergeometric endpoint maxima on the unit circle

The question asks where the normalized modulus of a terminating Gauss hypergeometric polynomial is largest on the unit circle. This reduction proves the proposed endpoint in degrees 1 through 6 for every admissible real parameter and every point on the circle. Odd degrees attain a maximum at +1 and even degrees at −1. Degrees 7 and higher remain open.

For every degree, put t = Re(√z), so Re(z) = 2t²−1 and |1+√z|² = 2+2t. Every t in [0,1] occurs. A two-component recurrence expresses the squared modulus using real polynomials. Multiplying through by positive rising factorials and positive powers of the denominator gives an explicit bivariate polynomial difference. Continuity and rational density show that the two residual sign tests, one for each parity above degree 6, are jointly equivalent to the original problem. A strictly negative value at a rational pair would give a counterexample.

For each of the six settled degrees, the file supplies an integer coefficient table and proves its polynomial identity by ring normalization. All entries are nonnegative, and the basis consists of products of powers of 2a, 1−2a, t and 1−t. The certificates therefore cover the entire rectangle.

Original question: https://mathoverflow.net/questions/304042
-/

namespace OMA.HypergeometricCircle
open OMA.S_mo_304042
noncomputable section

private def realPoch (a : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (a+j)

private def coef (n : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  realPoch (-n) k * realPoch (-n-a) k / (realPoch (1-a) k * k.factorial)

theorem poch_coe (a : ℝ) (k : ℕ) : poch (a:ℂ) k = (realPoch a k : ℝ) := by
  simp [poch,realPoch,Complex.ofReal_prod]

theorem F_sum (n : ℕ) (a : ℝ) (z : ℂ) :
    F n a z = ∑ k ∈ Finset.range (n+1), (coef n a k:ℂ)*z^k := by
  unfold F
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [coef,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
    ← poch_coe,Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_one]

private def pair (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | k+1 => let (u,v) := pair x k; (x*u-(1-x^2)*v,u+x*v)

theorem unit_identity (z : ℂ) (hz : ‖z‖=1) : z.re^2+z.im^2=1 := by
  have h := Complex.normSq_eq_norm_sq z
  rw [hz,Complex.normSq_apply] at h
  nlinarith

theorem power_parts (z : ℂ) (hz : ‖z‖=1) (k : ℕ) :
    (z^k).re=(pair z.re k).1 ∧ (z^k).im=z.im*(pair z.re k).2 := by
  induction k with
  | zero => simp [pair]
  | succ k ih =>
    rw [pow_succ,Complex.mul_re,Complex.mul_im,ih.1,ih.2]
    have h : z.im^2=1-z.re^2 := by linarith [unit_identity z hz]
    constructor
    · change _ = z.re*_-(1-z.re^2)*_
      rw [← h]; ring
    · change _ = z.im*(_+z.re*_)
      ring

private def numer (n : ℕ) (a x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n+1),coef n a k*(pair x k).1)^2 +
  (1-x^2)*(∑ k ∈ Finset.range (n+1),coef n a k*(pair x k).2)^2

theorem numer_eq (n : ℕ) (a : ℝ) (z : ℂ) (hz : ‖z‖=1) :
    ‖F n a z‖^2 = numer n a z.re := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,F_sum,Complex.re_sum,Complex.im_sum]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,add_zero, (power_parts z hz _).1, (power_parts z hz _).2]
  have hsum : (∑ k ∈ Finset.range (n+1), coef n a k*(z.im*(pair z.re k).2)) =
      z.im * ∑ k ∈ Finset.range (n+1), coef n a k*(pair z.re k).2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [hsum]
  have hi : 1-z.re^2=z.im^2 := by linarith [unit_identity z hz]
  unfold numer
  rw [hi]; ring

private def halfReal (z : ℂ) : ℝ := (z^(1/2:ℂ)).re

theorem half_range (z : ℂ) (hz : ‖z‖=1) :
    0 ≤ halfReal z ∧ halfReal z ≤ 1 ∧ z.re=2*(halfReal z)^2-1 := by
  have hle : |z.re| ≤ 1 := hz ▸ Complex.abs_re_le_norm z
  have h : 0 ≤ (1+z.re)/2 := by have := (abs_le.mp hle).1; linarith
  simp only [halfReal,one_div,Complex.cpow_inv_two_re,hz]
  have hh := Real.sq_sqrt h
  have h' := (abs_le.mp hle).2
  constructor
  · exact Real.sqrt_nonneg _
  · constructor <;> nlinarith [Real.sqrt_nonneg ((1+z.re)/2)]

theorem denom (z : ℂ) (hz : ‖z‖=1) : ‖1+z^(1/2:ℂ)‖^2=2+2*halfReal z := by
  let w := z^(1/2:ℂ)
  have hw : w^2=z := by simp [w,one_div]
  have h : ‖w‖^2=1 := by rw [← norm_pow,hw,hz]
  have h' := Complex.normSq_eq_norm_sq w
  rw [Complex.normSq_apply,h] at h'
  change ‖1+w‖^2=2+2*w.re
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,zero_add]
  nlinarith

private def profile (n : ℕ) (a t : ℝ) := numer n a (2*t^2-1)/(2+2*t)^(2*n)

theorem ratio_sq (n : ℕ) (a : ℝ) (z : ℂ) (hz : ‖z‖=1) :
    (ratio n a z)^2=profile n a (halfReal z) := by
  rw [ratio,div_pow,numer_eq n a z hz,pow_right_comm,denom z hz,profile,← (half_range z hz).2.2]

end
end OMA.HypergeometricCircle

namespace OMA.HypergeometricCircle
open OMA.S_mo_304042
noncomputable section

private def edge (n : ℕ) : ℝ := if n%2=1 then 1 else 0

theorem half_edge (n : ℕ) :
    halfReal (if n%2=1 then 1 else -1) = edge n := by
  unfold edge halfReal
  split_ifs
  · norm_num
  · rw [one_div,Complex.cpow_inv_two_re]; norm_num

theorem sample (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ z : ℂ, ‖z‖=1 ∧ halfReal z=t := by
  let w : ℂ := ⟨t, Real.sqrt (1-t^2)⟩
  have hs := Real.sq_sqrt (show 0 ≤ 1-t^2 by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ 1+t)])
  have hw : ‖w‖=1 := by
    have he := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at he
    change t*t+Real.sqrt (1-t^2)*Real.sqrt (1-t^2)=‖w‖^2 at he
    nlinarith [norm_nonneg w]
  have hz : ‖w^2‖=1 := by simp [norm_pow,hw]
  refine ⟨w^2,hz,?_⟩
  obtain ⟨hp,_,h⟩ := half_range (w^2) hz
  rw [pow_two,Complex.mul_re] at h
  change t*t-Real.sqrt (1-t^2)*Real.sqrt (1-t^2)=_ at h
  rw [← pow_two w] at h
  exact (sq_eq_sq₀ hp h0).mp (by nlinarith)

theorem interval_iff (n : ℕ) (a : ℝ) :
    (∀ z : ℂ, ‖z‖=1 → ratio n a z ≤ ratio n a (if n%2=1 then 1 else -1)) ↔
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → profile n a t ≤ profile n a (edge n) := by
  let e : ℂ := if n%2=1 then 1 else -1
  have he : ‖e‖=1 := by unfold e; split_ifs <;> simp
  have ep : (ratio n a e)^2 = profile n a (edge n) := by
    rw [ratio_sq n a e he]; exact congrArg (profile n a) (half_edge n)
  have hn (z : ℂ) : 0 ≤ ratio n a z := by unfold ratio; positivity
  constructor
  · intro hh t ht ht'
    obtain ⟨z,hz,hzt⟩ := sample t ht ht'
    rw [← hzt,← ratio_sq n a z hz,← ep]
    exact pow_le_pow_left₀ (hn z) (hh z hz) _
  · intro hh z hz
    obtain ⟨h0,h1,_⟩ := half_range z hz
    have h := hh (halfReal z) h0 h1
    rw [← ratio_sq n a z hz,← ep] at h
    change ratio n a z ≤ ratio n a e
    nlinarith [hn e]

private def delta (n : ℕ) (a t : ℝ) :=
  numer n a (2*(edge n)^2-1)*(2+2*t)^(2*n) -
  numer n a (2*t^2-1)*(2+2*edge n)^(2*n)

theorem delta_iff (n : ℕ) (a t : ℝ) (ht : 0 ≤ t) :
    0 ≤ delta n a t ↔ profile n a t ≤ profile n a (edge n) := by
  have hh : 0 ≤ edge n := by unfold edge; split_ifs <;> norm_num
  unfold profile delta
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact sub_nonneg

end
end OMA.HypergeometricCircle

namespace OMA.HypergeometricCircle
open OMA.S_mo_304042
noncomputable section

theorem realPoch_add (b : ℝ) (j k : ℕ) : realPoch b (j+k) = realPoch b j * realPoch (b+j) k := by
  simp only [realPoch, Finset.prod_range_add, Nat.cast_add]
  congr 1
  apply Finset.prod_congr rfl
  intros; ring

theorem realPoch_pos {b : ℝ} (hb : 0<b) (n : ℕ) : 0 < realPoch b n := by
  apply Finset.prod_pos
  intros; positivity

private def scaledCoef (n : ℕ) (a : ℝ) (k : ℕ) :=
  realPoch (-n) k * realPoch (-n-a) k / (k.factorial : ℝ) * realPoch (1-a+k) (n-k)

theorem scaled_coef_eq {n k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a < 1/2) :
    scaledCoef n a k = realPoch (1-a) n * coef n a k := by
  have hp := realPoch_pos (by linarith : 0<1-a) k
  have h := realPoch_add (1-a) k (n-k)
  rw [Nat.add_sub_of_le hk] at h
  rw [scaledCoef,coef,h]
  field_simp

private def scaledNumer (n : ℕ) (a x : ℝ) :=
  (∑ k ∈ Finset.range (n+1),scaledCoef n a k*(pair x k).1)^2 +
  (1-x^2)*(∑ k ∈ Finset.range (n+1),scaledCoef n a k*(pair x k).2)^2

theorem scaled_numer_eq (n : ℕ) {a : ℝ} (ha : a < 1/2) (x : ℝ) :
    scaledNumer n a x = (realPoch (1-a) n)^2*numer n a x := by
  have hsum (f : ℕ → ℝ) :
      (∑ k ∈ Finset.range (n+1), scaledCoef n a k*f k) =
      realPoch (1-a) n * ∑ k ∈ Finset.range (n+1), coef n a k*f k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [scaled_coef_eq (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) ha,mul_assoc]
  unfold scaledNumer numer
  rw [hsum,hsum]; ring

private def diff (n : ℕ) (a t : ℝ) :=
  scaledNumer n a (2*(edge n)^2-1)*(2+2*t)^(2*n) -
  scaledNumer n a (2*t^2-1)*(2+2*edge n)^(2*n)

theorem diff_iff (n : ℕ) {a t : ℝ} (ha : a < 1/2) (ht : 0 ≤ t) :
    0 ≤ diff n a t ↔ profile n a t ≤ profile n a (edge n) := by
  have h : diff n a t = (realPoch (1-a) n)^2 * delta n a t := by
    unfold diff delta; rw [scaled_numer_eq n ha,scaled_numer_eq n ha]; ring
  rw [h,mul_nonneg_iff_of_pos_left (sq_pos_of_pos (realPoch_pos (by linarith : 0<1-a) n)),delta_iff n a t ht]

end
end OMA.HypergeometricCircle

namespace OMA.HypergeometricCircle
noncomputable section

theorem continuous_pair (k : ℕ) :
    Continuous (fun x : ℝ => (pair x k).1) ∧ Continuous (fun x : ℝ => (pair x k).2) := by
  induction k with
  | zero => simp [pair,continuous_const]
  | succ k ih =>
    obtain ⟨hu,hv⟩ := ih
    dsimp only [pair]
    constructor <;> fun_prop

theorem continuous_diff_parameter (n : ℕ) (t : ℝ) : Continuous (fun a : ℝ => diff n a t) := by
  unfold diff scaledNumer scaledCoef realPoch
  fun_prop

theorem continuous_diff_argument (n : ℕ) (a : ℝ) : Continuous (diff n a) := by
  have hu (k : ℕ) : Continuous (fun t : ℝ => (pair (2*t^2-1) k).1) :=
    (continuous_pair k).1.comp (by fun_prop : Continuous (fun t : ℝ => 2*t^2-1))
  have hv (k : ℕ) : Continuous (fun t : ℝ => (pair (2*t^2-1) k).2) :=
    (continuous_pair k).2.comp (by fun_prop : Continuous (fun t : ℝ => 2*t^2-1))
  unfold diff scaledNumer
  fun_prop

theorem extend_interior {f : ℝ → ℝ} (hf : Continuous f) {lo hi x : ℝ}
    (h : ∀ q : ℚ, lo < (q : ℝ) → (q : ℝ) < hi → 0 ≤ f q)
    (hl : lo < x) (hr : x < hi) : 0 ≤ f x := by
  by_contra! hn
  let U := Set.Ioo lo hi ∩ {v : ℝ | f v < 0}
  have hopen : IsOpen U := isOpen_Ioo.inter (isOpen_lt hf continuous_const)
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨x,⟨hl,hr⟩,hn⟩
  exact (h q hq.1.1 hq.1.2).not_gt hq.2

theorem rectangle (n : ℕ)
    (h : ∀ a t : ℚ, 0 < a → a < 1/2 → 0 ≤ t → t ≤ 1 → 0 ≤ diff n a t)
    {a t : ℝ} (ha : 0 < a) (ha' : a < 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ diff n a t := by
  have hv (q : ℚ) (h0 : 0≤q) (h1 : q≤1) : 0 ≤ diff n a q := by
    apply extend_interior (continuous_diff_parameter n q) _ ha ha'
    intro p hp hp'
    have hhalf : p < 1/2 := by
      apply (lt_div_iff₀ (by norm_num : (0:ℚ)<2)).2
      have hh : (p:ℝ)*2 < 1 := by linarith
      exact_mod_cast hh
    exact h p q (by exact_mod_cast hp) hhalf h0 h1
  rcases ht.eq_or_lt with e | h0
  · subst t; simpa only [Rat.cast_zero] using hv 0 (by norm_num) (by norm_num)
  rcases ht'.eq_or_lt with e | h1
  · subst t; simpa only [Rat.cast_one] using hv 1 (by norm_num) (by norm_num)
  apply extend_interior (continuous_diff_argument n a) _ h0 h1
  intro q hl hr
  exact hv q (by exact_mod_cast hl.le) (by exact_mod_cast hr.le)

end
end OMA.HypergeometricCircle

namespace OMA.HypergeometricCircle
noncomputable section

private def homogeneous (u v : ℝ) : ℕ → List ℝ → ℝ
  | _, [] => 0
  | d, c::cs => c*v^d + u*homogeneous u v (d-1) cs

theorem homogeneous_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (d : ℕ) (cs : List ℝ)
    (hcs : ∀ c ∈ cs, 0 ≤ c) : 0 ≤ homogeneous u v d cs := by
  induction cs generalizing d with
  | nil => simp [homogeneous]
  | cons c cs ih =>
    rw [homogeneous]
    exact add_nonneg (mul_nonneg (hcs _ (by simp)) (pow_nonneg hv _))
      (mul_nonneg hu (ih _ (fun b hb => hcs _ (by simp [hb]))))

private def cert (d : ℕ) (a t : ℝ) (rows : List (List ℕ)) :=
  homogeneous (2*a) (1-2*a) d (rows.map fun row =>
    homogeneous t (1-t) d (row.map (fun c : ℕ => (c:ℝ))))

theorem cert_nonneg (d : ℕ) (rows : List (List ℕ)) {a t : ℝ}
    (h0 : 0≤a) (h1 : a≤1/2) (ht : 0≤t) (ht' : t≤1) : 0 ≤ cert d a t rows := by
  unfold cert
  apply homogeneous_nonneg (by positivity) (by linarith)
  intro v hv
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hv
  apply homogeneous_nonneg ht (by linarith)
  intro c hc
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
  positivity

end
end OMA.HypergeometricCircle

namespace OMA.HypergeometricCircle
noncomputable section

private def table1 : List (List ℕ) := [
    [1, 4, 0],
    [2, 8, 0],
    [0, 2, 0]]

set_option maxHeartbeats 4000000 in
theorem certificate1 (a t : ℝ) :
    diff 1 a t = 16 * cert 2 a t table1 := by
  norm_num [diff,scaledNumer,scaledCoef,realPoch,edge,pair,Finset.sum_range_succ,
    Finset.prod_range_succ,cert,table1,homogeneous,List.map]
  ring

theorem endpoint1 {a t : ℝ} (h0 : 0≤a) (h1 : a≤1/2) (ht : 0≤t) (ht' : t≤1) :
    0 ≤ diff 1 a t := by
  rw [certificate1]
  exact mul_nonneg (by norm_num) (cert_nonneg _ _ h0 h1 ht ht')

end
end OMA.HypergeometricCircle

namespace OMA.HypergeometricCircle
noncomputable section

private def table2 : List (List ℕ) := [
    [0, 16, 56, 80, 28],
    [0, 64, 224, 320, 112],
    [0, 88, 293, 410, 136],
    [0, 48, 138, 180, 48],
    [0, 9, 18, 18, 0]]

set_option maxHeartbeats 4000000 in
theorem certificate2 (a t : ℝ) :
    diff 2 a t = 64 * cert 4 a t table2 := by
  norm_num [diff,scaledNumer,scaledCoef,realPoch,edge,pair,Finset.sum_range_succ,
    Finset.prod_range_succ,cert,table2,homogeneous,List.map]
  ring

theorem endpoint2 {a t : ℝ} (h0 : 0≤a) (h1 : a≤1/2) (ht : 0≤t) (ht' : t≤1) :
    0 ≤ diff 2 a t := by
  rw [certificate2]
  exact mul_nonneg (by norm_num) (cert_nonneg _ _ h0 h1 ht ht')

end
end OMA.HypergeometricCircle

namespace OMA.HypergeometricCircle
noncomputable section

private def table3 : List (List ℕ) := [
    [225, 2700, 8316, 15264, 15984, 8640, 0],
    [1350, 16200, 49896, 91584, 95904, 51840, 0],
    [3119, 38964, 121476, 226144, 238272, 128160, 0],
    [3476, 47856, 153264, 294016, 313728, 167040, 0],
    [1871, 31476, 105516, 212224, 230736, 120960, 0],
    [390, 10440, 37560, 80640, 89760, 46080, 0],
    [0, 1350, 5400, 12600, 14400, 7200, 0]]

set_option maxHeartbeats 4000000 in
theorem certificate3 (a t : ℝ) :
    diff 3 a t = 4096 * cert 6 a t table3 := by
  norm_num [diff,scaledNumer,scaledCoef,realPoch,edge,pair,Finset.sum_range_succ,
    Finset.prod_range_succ,cert,table3,homogeneous,List.map]
  ring

theorem endpoint3 {a t : ℝ} (h0 : 0≤a) (h1 : a≤1/2) (ht : 0≤t) (ht' : t≤1) :
    0 ≤ diff 3 a t := by
  rw [certificate3]
  exact mul_nonneg (by norm_num) (cert_nonneg _ _ h0 h1 ht ht')

end
end OMA.HypergeometricCircle

namespace OMA.HypergeometricCircle
noncomputable section

private def table4 : List (List ℕ) := [
    [0, 20736, 176256, 767232, 1919808, 2951424, 2761344, 1444608, 310752],
    [0, 165888, 1410048, 6137856, 15358464, 23611392, 22090752, 11556864, 2486016],
    [0, 569088, 4805128, 20863536, 52114224, 79989632, 74681352, 38949264, 8332416],
    [0, 1092096, 9090096, 39251232, 97666848, 149378304, 138817584, 71899488, 15190272],
    [0, 1280608, 10408128, 44520256, 110041314, 167268232, 154171712, 78867824, 16283456],
    [0, 938368, 7352768, 30979456, 75744264, 113963552, 103596992, 51869504, 10270976],
    [0, 419056, 3108531, 12784402, 30702048, 45401224, 40286504, 19392368, 3531392],
    [0, 104160, 711270, 2809380, 6536880, 9362640, 7924560, 3504480, 510720],
    [0, 11025, 66150, 242550, 529200, 705600, 529200, 176400, 0]]

set_option maxHeartbeats 4000000 in
theorem certificate4 (a t : ℝ) :
    diff 4 a t = 2048 * cert 8 a t table4 := by
  norm_num [diff,scaledNumer,scaledCoef,realPoch,edge,pair,Finset.sum_range_succ,
    Finset.prod_range_succ,cert,table4,homogeneous,List.map]
  ring

theorem endpoint4 {a t : ℝ} (h0 : 0≤a) (h1 : a≤1/2) (ht : 0≤t) (ht' : t≤1) :
    0 ≤ diff 4 a t := by
  rw [certificate4]
  exact mul_nonneg (by norm_num) (cert_nonneg _ _ h0 h1 ht ht')

end
end OMA.HypergeometricCircle

namespace OMA.HypergeometricCircle
noncomputable section

private def table5 : List (List ℕ) := [
    [893025, 17860500, 108904500, 442584000, 1272564000, 2639433600, 3802320000, 3588480000, 1997856000, 508032000, 0],
    [8930250, 178605000, 1089045000, 4425840000, 12725640000, 26394336000, 38023200000, 35884800000, 19978560000, 5080320000, 0],
    [39137549, 793236740, 4857138980, 19819430080, 57126555040, 118592818048, 170850422400, 161211294720, 89736192000, 22810636800, 0],
    [98774392, 2059373920, 12720031840, 52335280640, 151597080320, 315278480384, 454246579200, 428455157760, 238404096000, 60557414400, 0],
    [158338962, 3458742120, 21656596200, 90242958720, 263361274560, 549193695744, 791371023360, 746009026560, 414862963200, 105264230400, 0],
    [167305084, 3923473840, 25042955440, 106180271360, 312971530880, 654962828288, 943933071360, 889140510720, 494079667200, 125179084800, 0],
    [116584082, 3041193320, 19916609960, 86344240000, 257669082640, 541563326944, 780636696000, 734611006080, 407812608000, 103130496000, 0],
    [51685752, 1588487520, 10756237920, 47926202880, 145129704000, 306557745024, 441959520000, 415415831040, 230340096000, 58118860800, 0],
    [13233069, 534191940, 3775366440, 17382324960, 53523623520, 113686890048, 163920882240, 153864426240, 85194144000, 21438950400, 0],
    [1491210, 104214600, 777787920, 3721152960, 11672216640, 24940379520, 35962496640, 33702842880, 18630259200, 4673894400, 0],
    [0, 8930250, 71442000, 357210000, 1143072000, 2457604800, 3543523200, 3314908800, 1828915200, 457228800, 0]]

set_option maxHeartbeats 4000000 in
theorem certificate5 (a t : ℝ) :
    diff 5 a t = 1048576 * cert 10 a t table5 := by
  norm_num [diff,scaledNumer,scaledCoef,realPoch,edge,pair,Finset.sum_range_succ,
    Finset.prod_range_succ,cert,table5,homogeneous,List.map]
  ring

theorem endpoint5 {a t : ℝ} (h0 : 0≤a) (h1 : a≤1/2) (ht : 0≤t) (ht' : t≤1) :
    0 ≤ diff 5 a t := by
  rw [certificate5]
  exact mul_nonneg (by norm_num) (cert_nonneg _ _ h0 h1 ht ht')

end
end OMA.HypergeometricCircle

namespace OMA.HypergeometricCircle
noncomputable section

private def table6 : List (List ℕ) := [
    [0, 622080000, 8398080000, 61171200000, 281646720000, 894551040000, 2040712704000, 3393321984000, 4089025152000, 3478215168000, 1976410368000, 670477824000, 101687270400],
    [0, 7464960000, 100776960000, 734054400000, 3379760640000, 10734612480000, 24488552448000, 40719863808000, 49068301824000, 41738582016000, 23716924416000, 8045733888000, 1220247244800],
    [0, 40699238400, 548093723904, 3988631831040, 18354975252480, 58275704033280, 132893512128000, 220885011514368, 266037537784320, 226156202956800, 128404774022400, 43513237670400, 6589148313600],
    [0, 133277184000, 1785782039040, 12970990310400, 59625195724800, 189154582732800, 431021531520000, 715788442183680, 861204310963200, 731147355648000, 414427178304000, 140122134144000, 21149084160000],
    [0, 291881342208, 3880052119296, 28098205312000, 128938996861440, 408526163632128, 929756956963328, 1541890382982144, 1852023042129600, 1569043319663360, 886957318419456, 298793362665984, 44857393521664],
    [0, 450231281664, 5918392977408, 42675449446400, 195345150136320, 617791119949824, 1403524130074624, 2322896481656832, 2783301994944000, 2350800456570880, 1323584965275648, 443464846159872, 66044643418112],
    [0, 501390814464, 6492369563760, 46539365773920, 212301333857280, 669710675629824, 1517720334458304, 2504838794557056, 2991006497825280, 2515286087047680, 1408166082805248, 468119366710272, 68901380493312],
    [0, 406001868288, 5154288882336, 36656153652800, 166437563381760, 523209148205568, 1181690180457088, 1942681218057984, 2308656270366720, 1929650690575360, 1071598576137216, 352219111348224, 50947670319104],
    [0, 237140431824, 2934210337848, 20646954211600, 93154080267240, 291442457060544, 655148806580864, 1071226899652992, 1264474040209920, 1047726283873280, 575047451808768, 185854107927552, 26172496110592],
    [0, 97383991104, 1165443063648, 8083684296000, 36153296080800, 112357527976704, 250903596893184, 407081444639232, 475842095585280, 389237676564480, 209869406281728, 66059628244992, 8897540984832],
    [0, 26673596568, 305601051555, 2077978641390, 9178584212520, 28251739302768, 62477106483888, 100200241382112, 115390921777920, 92503036085760, 48448724126976, 14567424459264, 1801729234944],
    [0, 4372386480, 47282634630, 312505508700, 1355096025360, 4110176014560, 8952311380320, 14093614180800, 15833286120960, 12254617267200, 6080334543360, 1661848151040, 164648816640],
    [0, 324168075, 3241680750, 20530644750, 86444820000, 255876667200, 542873469600, 826412479200, 885194956800, 636233875200, 276623424000, 55324684800, 0]]

set_option maxHeartbeats 4000000 in
theorem certificate6 (a t : ℝ) :
    diff 6 a t = 16384 * cert 12 a t table6 := by
  norm_num [diff,scaledNumer,scaledCoef,realPoch,edge,pair,Finset.sum_range_succ,
    Finset.prod_range_succ,cert,table6,homogeneous,List.map]
  ring

theorem endpoint6 {a t : ℝ} (h0 : 0≤a) (h1 : a≤1/2) (ht : 0≤t) (ht' : t≤1) :
    0 ≤ diff 6 a t := by
  rw [certificate6]
  exact mul_nonneg (by norm_num) (cert_nonneg _ _ h0 h1 ht ht')

end
end OMA.HypergeometricCircle

namespace OMA.HypergeometricCircle
open OMA.S_mo_304042
noncomputable section

theorem small_degrees {n : ℕ} (hn : 1 ≤ n) (hs : n ≤ 6) {a t : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ diff n a t := by
  interval_cases n
  · exact endpoint1 ha ha' ht ht'
  · exact endpoint2 ha ha' ht ht'
  · exact endpoint3 ha ha' ht ht'
  · exact endpoint4 ha ha' ht ht'
  · exact endpoint5 ha ha' ht ht'
  · exact endpoint6 ha ha' ht ht'

theorem circle_small {n : ℕ} (hn : 1 ≤ n) (hs : n ≤ 6) {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) :
    ∀ z : ℂ, ‖z‖ = 1 → ratio n a z ≤ ratio n a (if n % 2 = 1 then 1 else -1) := by
  apply (interval_iff n a).2
  intro t ht ht'
  exact (diff_iff n ha' ht).1 (small_degrees hn hs ha.le ha'.le ht ht')

end
end OMA.HypergeometricCircle

namespace OMA.R_mo_304042_R1
open OMA.HypergeometricCircle

/-- The remaining odd degrees, on a rational rectangle. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → n % 2 = 1 → ∀ a t : ℚ,
  0 < a → a < 1/2 → 0 ≤ t → t ≤ 1 → 0 ≤ diff n a t

/-- The remaining even degrees, on the same rational rectangle. -/
def H2 : Prop := ∀ n : ℕ, 6 < n → n % 2 = 0 → ∀ a t : ℚ,
  0 < a → a < 1/2 → 0 ≤ t → t ≤ 1 → 0 ≤ diff n a t

theorem necessary (h : type_of% @OMA.S_mo_304042.main) : H1 ∧ H2 := by
  have all_deg (n : ℕ) (hn : 6<n) (a t : ℚ) (ha : 0<a) (ha' : a<1/2)
      (ht : 0≤t) (ht' : t≤1) : 0 ≤ diff n a t := by
    have haR : (a:ℝ)<1/2 := by
      have mh := (lt_div_iff₀ (by norm_num : (0:ℚ)<2)).mp ha'
      apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).2
      exact_mod_cast mh
    have htR : (0:ℝ)≤t := by exact_mod_cast ht
    apply (diff_iff n haR htR).2
    exact (interval_iff n a).1 (h n a (by omega) (by exact_mod_cast ha) haR) t htR (by exact_mod_cast ht')
  exact ⟨fun n hn _ => all_deg n hn,fun n hn _ => all_deg n hn⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_304042.main := by
  intro odd_case even_case n a hn ha ha'
  by_cases hs : n ≤ 6
  · exact circle_small hn hs ha ha'
  apply (interval_iff n a).2
  intro t ht ht'
  apply (diff_iff n ha' ht).1
  apply rectangle n _ ha ha' ht ht'
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · exact even_case n (by omega) he
  · exact odd_case n (by omega) ho

end OMA.R_mo_304042_R1
