import OMAStatements.S_mo_510391

/-!
# A shorter walk to a connected subway network of fixed length

The small-length straight-segment conjecture is false at every positive length.
For a centered segment with endpoints at ±a, replace its central subsegment by
a triangular tent with half-width d and slopes ±t. Retract each outer endpoint
by d(√(1+t²)−1). This preserves the length budget.

Pair each traveller at (x,y) with the one at (x,−y). In the central region,
the cost of translating the vertical projection is supported on a rectangle
of area at most 4td², while the perpendicular projection onto a sloping leg
improves on the vertical bound by a factor of 1/√(1+t²). The first-order cost
of withdrawing an endpoint is controlled by its Gaussian half-plane flux,
which is strictly smaller than at the origin. The explicit parameter choice
in bend_parameters retains the resulting strict improvement.

Question: David Aldous, https://mathoverflow.net/questions/510391.
The Left to Solve problem statement credits Sudharsan Rajendiran.
Model: David Aldous and Marc Barthelemy, *Optimal geometry of transportation
networks*, https://doi.org/10.1103/PhysRevE.99.052303.
For related second-variation calculations in a squared-distance principal-curve
model, see Slav Kirov and Dejan Slepčev, *Multiple penalized principal curves:
analysis and computation*, section 2.
-/

namespace GaussianSubway

noncomputable def radius (u v : ℝ) : ℝ := Real.sqrt (u ^ 2 + v ^ 2)

/-- Norm on a line perpendicular to an affine leg, evaluated at its exact foot. -/
theorem foot_sq (x y m b : ℝ) :
    let h := y - (m * x + b)
    let t := x + m * h / (1 + m ^ 2)
    (t - x)^2 + (m * t + b - y)^2 = h^2 / (1 + m^2) := by
  dsimp
  have hd : (1 + m ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem foot_dist (x y m b : ℝ) :
    let h := y - (m*x+b)
    let t := x + m*h/(1+m^2)
    radius (t-x) (m*t+b-y) = |h| / Real.sqrt (1+m^2) := by
  dsimp only
  unfold radius
  rw [foot_sq x y m b, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Exact excess after pairing positive and negative ordinates. -/
theorem symmetric_vertical_excess {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    |y-h| + |-y-h| - 2*|y| = 2 * max (h-|y|) 0 := by
  rcases le_total y 0 with hy | hy
  · rw [abs_of_nonpos hy, abs_of_nonpos (by linarith : y - h ≤ 0)]
    rcases le_total (-y) h with hle | hle
    · rw [abs_of_nonpos (by linarith : -y-h ≤ 0), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ -y-h), max_eq_right (by linarith)]
      ring
  · rw [abs_of_nonneg hy, abs_of_nonpos (by linarith : -y-h ≤ 0)]
    rcases le_total y h with hle | hle
    · rw [abs_of_nonpos (by linarith : y-h ≤ 0), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ y-h), max_eq_right (by linarith)]
      ring

/-- Marginal distance cost of retracting an endpoint. -/
theorem retract_endpoint {r s y : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    radius r y - radius s y ≤ (r-s) * r / radius r y := by
  have hrpos : 0 < radius r y := by unfold radius; positivity
  have hspos : 0 ≤ radius s y := Real.sqrt_nonneg _
  have hR : radius r y ^ 2 = r^2+y^2 := Real.sq_sqrt (by positivity)
  have hS : radius s y ^ 2 = s^2+y^2 := Real.sq_sqrt (by positivity)
  have hprod : r*s+y^2 ≤ radius r y * radius s y := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg hrpos.le hspos)).mp
    rw [mul_pow, hR, hS]
    nlinarith [sq_nonneg ((r-s)*y)]
  apply (le_div_iff₀ hrpos).mpr
  nlinarith

/-- A shift of the right endpoint introduces a strict Gaussian damping factor. -/
theorem gaussian_endpoint_bound {u a y : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) :
    Real.exp (-((u+a)^2+y^2)/2) ≤
      Real.exp (-(a^2)/2) * Real.exp (-(u^2+y^2)/2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg hu ha]

end GaussianSubway

open Real MeasureTheory MeasureTheory.Measure Set

namespace GaussianSubway

theorem radial_full :
    (∫ x in Ioi (0 : ℝ), x * exp (-x ^ 2 / 2)) = 1 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.rpow_two, Real.Gamma_one, Real.rpow_neg_one] at h
  apply Eq.trans _ h
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  congr 2 <;> ring

theorem radial_truncated (R : ℝ) :
    (∫ x in (0 : ℝ)..R, x * exp (-x ^ 2 / 2)) = 1 - exp (-R ^ 2 / 2) := by
  have hd (x : ℝ) : HasDerivAt (fun u : ℝ => -exp (-u ^ 2 / 2)) (x * exp (-x ^ 2 / 2)) x := by
    have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-(2*x)/2) x := by
      simpa using (((hasDerivAt_id x).pow 2).neg.div_const (2 : ℝ))
    convert! h1.exp.neg using 1 <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp <;> ring

theorem angular_positive :
    (∫ θ in Ioo (-π) π, max 0 (sin θ)) = 2 := by
  have hsub : Ioo (0 : ℝ) π ⊆ Ioo (-π) π := fun θ h => ⟨by linarith [h.1, pi_pos], h.2⟩
  calc
    _ = ∫ θ in Ioo (-π) π, (Ioo 0 π).indicator sin θ := by
      refine setIntegral_congr_fun measurableSet_Ioo (fun θ h => ?_)
      by_cases hs : 0 < θ
      · rw [Set.indicator_of_mem (show θ ∈ Ioo 0 π from ⟨hs, h.2⟩), max_eq_right (sin_nonneg_of_nonneg_of_le_pi hs.le h.2.le)]
      · rw [Set.indicator_of_notMem (fun (hm : θ ∈ Ioo 0 π) => hs hm.1), max_eq_left
          (sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt hs) h.1.le)]
    _ = ∫ θ in (0 : ℝ)..π, sin θ := by
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub,
        intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
    _ = 2 := by rw [integral_sin]; norm_num

noncomputable def positiveFlux (p : ℝ × ℝ) :=
  max 0 p.2 / sqrt (p.1 ^ 2 + p.2 ^ 2) * exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)

theorem positive_flux_integral : (∫ p, positiveFlux p) = 2 := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (p.1 * exp (-p.1 ^ 2 / 2)) * max 0 (sin p.2) := by
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp => ?_)
      have hr : 0 < p.1 := hp.1
      have hs : (p.1 * cos p.2)^2 + (p.1 * sin p.2)^2 = p.1^2 := by
        linear_combination p.1^2 * cos_sq_add_sin_sq p.2
      simp only [smul_eq_mul, positiveFlux, polarCoord_symm_apply, hs, sqrt_sq hr.le]
      rw [show max 0 (p.1 * sin p.2) = p.1 * max 0 (sin p.2) by
        rw [mul_max_of_nonneg _ _ hr.le, mul_zero]]
      field_simp
    _ = (∫ r in Ioi (0 : ℝ), r * exp (-r ^ 2 / 2)) * ∫ θ in Ioo (-π) π, max 0 (sin θ) := by
      rw [← setIntegral_prod_mul, volume_eq_prod]
    _ = 2 := by rw [radial_full, angular_positive, one_mul]

end GaussianSubway

open Real

namespace GaussianSubway

theorem bend_parameters {a : ℝ} (ha : 0 < a) :
    ∃ d g R t : ℝ, 0 < d ∧ d ≤ a / 4 ∧ 0 < g ∧ g < 1 / 2 ∧
      0 < R ∧ 0 < t ∧ t * (R + t*d) ≤ g*d ∧
      let s := sqrt (1 + t^2)
      d*(s-1) < a/2 ∧
      2 * exp (-a^2/8) + 2*d^2*(s+1) <
        (1-2*g) * exp (-d^2/2) * 2 * (1-exp (-R^2/2)) / s := by
  let E := exp (-a^2 / 8)
  have hEp : 0 < E := exp_pos _
  have hE : E < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos ha])
  let g := (1-E) / 16
  have hg : 0 < g := by dsimp [g]; linarith
  have hg' : g < 1 / 16 := by dsimp [g]; linarith
  let d := min (a/4) g
  have hd : 0 < d := lt_min (by positivity) hg
  have hda : d ≤ a/4 := min_le_left _ _
  have hdg : d ≤ g := min_le_right _ _
  let R := 2/g
  have hR : 0 < R := by dsimp [R]; positivity
  have hRg : R*g = 2 := div_mul_cancel₀ _ hg.ne'
  let t := min g (g*d/(R+d+1))
  have hden : 0 < R+d+1 := by linarith
  have ht : 0 < t := lt_min hg (div_pos (mul_pos hg hd) hden)
  have htg : t ≤ g := min_le_left _ _
  have htd : t*(R+d+1) ≤ g*d := (le_div_iff₀ hden).mp (min_le_right _ _)
  have hslope : t*(R+t*d) ≤ g*d := by
    apply le_trans _ htd
    apply mul_le_mul_of_nonneg_left _ ht.le
    nlinarith [mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith) hd.le]
  refine ⟨d,g,R,t,hd,hda,hg,by linarith,hR,ht,hslope,?_⟩
  let s := sqrt (1+t^2)
  change d*(s-1) < a/2 ∧ 2*E+2*d^2*(s+1) < _
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have hsU : s ≤ 1+g := by
    nlinarith [sq_nonneg g, sq_le_sq₀ ht.le hg.le |>.mpr htg]
  have hcut : d*(s-1) < a/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : s-1 ≤ 1) hd.le]
  refine ⟨hcut, ?_⟩
  have hd2 : d^2 ≤ g := by
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : d ≤ 1) hd.le]
  have hcentral : 1-g ≤ exp (-d^2/2) := by linarith [Real.add_one_le_exp (-d^2/2)]
  have hRbig : 1 ≤ R := by nlinarith [mul_le_mul_of_nonneg_right (by linarith : g ≤ 1) hR.le]
  have htail : exp (-R^2 / 2) ≤ g := by
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hg]
    apply le_trans _ (Real.add_one_le_exp _)
    apply (inv_le_iff_one_le_mul₀ hg).mpr
    nlinarith [mul_le_mul_of_nonneg_right hRbig (mul_nonneg hR.le hg.le)]
  have hC : 0 ≤ 1-2*g := by linarith
  have hD : 0 ≤ 1-g := by linarith
  have hprod : (1-2*g)*(1-g)*(1-g) ≤
      (1-2*g)*exp (-d^2/2)*(1-exp (-R^2/2)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hcentral hC) (by linarith) hD
    positivity
  have hthree : 1-4*g ≤ (1-2*g)*(1-g)*(1-g) := by
    nlinarith [mul_nonneg (sq_nonneg g) (show 0 ≤ 5-2*g by linarith)]
  have hbefore : 2*d^2*(s+1) ≤ 6*g := by
    nlinarith [mul_le_mul hd2 (by linarith : s+1 ≤ 3) (by linarith) hg.le]
  apply (lt_div_iff₀ hs).mpr
  have hpositive : 0 ≤ 2*E+2*d^2*(s+1) := by positivity
  have hbound := mul_le_mul_of_nonneg_left hsU hpositive
  have hbound' := mul_le_mul_of_nonneg_right (show 2*E+2*d^2*(s+1) ≤ 2*E+6*g by linarith) (show 0 ≤ 1+g by linarith)
  have hEG : E = 1-16*g := by dsimp [g]; ring
  change (2*E+2*d^2*(s+1))*s < (1-2*g)*exp (-d^2/2)*2*(1-exp (-R^2/2))
  nlinarith [hbound.trans hbound', sq_nonneg g]

end GaussianSubway

open Set MeasureTheory Metric

noncomputable section

namespace GaussianSubway

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

@[simp] theorem point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] theorem point_one (x y : ℝ) : point x y 1 = y := rfl

theorem point_dist (x y X Y : ℝ) : dist (point x y) (point X Y) = radius (x-X) (y-Y) := by
  have h : dist (point x y) (point X Y)^2 = (x-X)^2 + (y-Y)^2 := by
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  rw [radius, ← h, Real.sqrt_sq dist_nonneg]

theorem point_origin : point 0 0 = 0 := by ext i; fin_cases i <;> rfl

theorem plane_integral (f : Plane → ℝ) :
    (∫ u, f u) = ∫ p : ℝ × ℝ, f (point p.1 p.2) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  rw [← (volume_preserving_finTwoArrow ℝ).symm.integral_comp
    MeasurableEquiv.finTwoArrow.symm.measurableEmbedding]
  rfl

def leg (l r m b : ℝ) : Set Plane :=
  segment ℝ (point l (m*l+b)) (point r (m*r+b))

theorem leg_mem {l r m b u : ℝ} (hl : l ≤ u) (hr : u ≤ r) :
    point u (m*u+b) ∈ leg l r m b := by
  by_cases he : r = l
  · have hu := le_antisymm (hr.trans he.le) hl
    simp [hu, he, leg]
  have hpos : l < r := lt_of_le_of_ne (hl.trans hr) (Ne.symm he)
  let k := (u-l)/(r-l)
  have hk : k ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hl) (by linarith),
    (div_le_one (by linarith : 0 < r-l)).mpr (by linarith)⟩
  have hku : k*(r-l) = u-l := div_mul_cancel₀ _ (by linarith)
  rw [leg,segment_eq_image]
  refine ⟨k,hk,?_⟩
  ext i
  fin_cases i
  · change (1-k)*l+k*r=u
    linarith only [hku]
  · change (1-k)*(m*l+b)+k*(m*r+b)=m*u+b
    linear_combination m*hku

theorem horizontal_iff {l r : ℝ} (hlr : l ≤ r) (p : Plane) :
    p ∈ leg l r 0 0 ↔ ∃ u ∈ Icc l r, p = point u 0 := by
  constructor
  · rw [leg,segment_eq_image]
    rintro ⟨k,hk,rfl⟩
    refine ⟨(1-k)*l+k*r, ⟨?_,?_⟩,?_⟩
    · nlinarith [mul_nonneg hk.1 (sub_nonneg.mpr hlr)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr hlr)]
    · ext i; fin_cases i <;> simp [PiLp.smul_apply, PiLp.add_apply]
  · rintro ⟨u, ⟨hu, hv⟩, rfl⟩
    simpa using (leg_mem (m:=0) (b:=0) hu hv)

theorem horizontal_distance {l r : ℝ} (hlr : l ≤ r) (x y : ℝ) :
    infDist (point x y) (leg l r 0 0) = radius (x - max l (min x r)) y := by
  let v := max l (min x r)
  have hv : v ∈ Icc l r := ⟨le_max_left _ _, max_le hlr (min_le_right _ _)⟩
  have hm := (horizontal_iff hlr (point v 0)).mpr ⟨v,hv,rfl⟩
  apply le_antisymm
  · simpa [point_dist] using (infDist_le_dist_of_mem (x:=point x y) hm)
  · refine (isGLB_infDist (x:=point x y) ⟨_,hm⟩).2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (horizontal_iff hlr p).mp hp
    change radius (x-v) y ≤ dist (point x y) (point u 0)
    rw [point_dist,sub_zero]
    apply Real.sqrt_le_sqrt
    change (x-v)^2+y^2 ≤ (x-u)^2+y^2
    have hd : |x-v| ≤ |x-u| := by
      rcases le_total x l with h | h
      · simp only [v, min_eq_left (h.trans hlr), max_eq_left h,
          abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (h.trans hu.1))]
        linarith [hu.1]
      · rcases le_total x r with h' | h'
        · simp [v,min_eq_left h',max_eq_right h]
        · simp only [v,min_eq_right h',max_eq_right hlr,
            abs_of_nonneg (sub_nonneg.mpr h'), abs_of_nonneg (sub_nonneg.mpr (hu.2.trans h'))]
          linarith [hu.2]
    nlinarith [sq_le_sq.mpr hd]

end GaussianSubway

end

open Set Real MeasureTheory MeasureTheory.Measure

noncomputable section

namespace GaussianSubway

def chain (A B C D E : Plane) : Set Plane :=
  (segment ℝ A B ∪ segment ℝ B C) ∪ (segment ℝ C D ∪ segment ℝ D E)

theorem segment_compact (A B : Plane) : IsCompact (segment ℝ A B) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem chain_compact (A B C D E : Plane) : IsCompact (chain A B C D E) :=
  ((segment_compact A B).union (segment_compact B C)).union
    ((segment_compact C D).union (segment_compact D E))

theorem chain_connected (A B C D E : Plane) : IsConnected (chain A B C D E) := by
  have hc (P Q : Plane) : IsConnected (segment ℝ P Q) :=
    (convex_segment ..).isConnected ⟨_, left_mem_segment ..⟩
  have hc2 (P Q R : Plane) : IsConnected (segment ℝ P Q ∪ segment ℝ Q R) :=
    IsConnected.union ⟨Q, right_mem_segment .., left_mem_segment ..⟩ (hc ..) (hc ..)
  exact IsConnected.union ⟨C, Or.inr (right_mem_segment ..), Or.inl (left_mem_segment ..)⟩
    (hc2 A B C) (hc2 C D E)

theorem chain_length (A B C D E : Plane) :
    hausdorffMeasure 1 (chain A B C D E) ≤
      ENNReal.ofReal ((dist A B + dist B C) + (dist C D + dist D E)) := by
  set μ := hausdorffMeasure (X:=Plane) 1
  change μ (_ ∪ _) ≤ _
  apply le_trans (measure_union_le _ _)
  apply le_trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
  simp [μ, edist_dist, ENNReal.ofReal_add, dist_nonneg, add_nonneg]

def tentPath (b d t : ℝ) := chain (point (-b) 0) (point (-d) 0) (point 0 (t*d))
  (point d 0) (point b 0)

theorem tent_legs (b d t : ℝ) : tentPath b d t =
    (leg (-b) (-d) 0 0 ∪ leg (-d) 0 t (t*d)) ∪
    (leg 0 d (-t) (t*d) ∪ leg d b 0 0) := by
  simp [tentPath, leg, chain, mul_neg, neg_mul]

theorem tent_length {b d t : ℝ} (hd : 0 ≤ d) (hb : d ≤ b) :
    hausdorffMeasure 1 (tentPath b d t) ≤ ENNReal.ofReal (2*(b-d+d*sqrt (1+t^2))) := by
  apply (chain_length ..).trans
  apply ENNReal.ofReal_le_ofReal
  simp only [point_dist, radius, zero_sub, sub_zero, neg_sq, show (0:ℝ)^2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs]
  have hab : 0 ≤ b-d := sub_nonneg.mpr hb
  have hf : Real.sqrt (d^2+(t*d)^2) = d * Real.sqrt (1+t^2) := by
    rw [show d^2+(t*d)^2 = d^2*(1+t^2) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  simp only [hf]
  rw [abs_of_nonpos (by linarith : -b- -d ≤ 0), abs_of_nonpos (by linarith : d-b ≤ 0)]
  linarith

end GaussianSubway

end

open Set Metric Real

noncomputable section

namespace GaussianSubway

def height (d t x : ℝ) := t*(d-|x|)

theorem tent_graph {b d t x : ℝ} (hx : |x| ≤ d) :
    point x (height d t x) ∈ tentPath b d t := by
  rw [tent_legs]
  rcases le_total x 0 with hn | hp
  · left; right
    have h := leg_mem (m:=t) (b:=t*d) (show -d ≤ x by linarith [(abs_le.mp hx).1]) hn
    simpa only [height,abs_of_nonpos hn,sub_neg_eq_add,mul_add,add_comm] using h
  · right; left
    have h := leg_mem (m:= -t) (b:=t*d) hp (abs_le.mp hx).2
    convert h using 2
    simp [height,abs_of_nonneg hp]
    ring

theorem vertical_distance {b d t x : ℝ} (hx : |x| ≤ d) (y : ℝ) :
    infDist (point x y) (tentPath b d t) ≤ |y-height d t x| := by
  simpa [point_dist,radius,Real.sqrt_sq_eq_abs] using
    (infDist_le_dist_of_mem (x:=point x y) (tent_graph (b:=b) (t:=t) hx))

theorem outer_distance {b d t x : ℝ} (hd : 0 < d) (hb : d ≤ b) (hx : d ≤ |x|) (y : ℝ) :
    infDist (point x y) (tentPath b d t) ≤ infDist (point x y) (leg (-b) b 0 0) := by
  have hbb : -b ≤ b := by linarith
  let u := max (-b) (min x b)
  have hu : u ∈ Icc (-b) b := ⟨le_max_left _ _,max_le hbb (min_le_right _ _)⟩
  have hm : point u 0 ∈ tentPath b d t := by
    rw [tent_legs]
    rcases le_total x 0 with hn | hp
    · left; left
      rw [abs_of_nonpos hn] at hx
      have hl : u ≤ -d := max_le (by linarith) ((min_le_left _ _).trans (by linarith))
      simpa using (leg_mem (m:=0) (b:=0) hu.1 hl)
    · right; right
      rw [abs_of_nonneg hp] at hx
      have hl : d ≤ u := le_max_of_le_right (le_min hx hb)
      simpa using (leg_mem (m:=0) (b:=0) hl hu.2)
  rw [horizontal_distance hbb]
  simpa [point_dist] using (infDist_le_dist_of_mem (x:=point x y) hm)

theorem leg_projection {l r m b x y w : ℝ}
    (hleft : l+w ≤ x) (hright : x ≤ r-w)
    (hreach : |m*(y-(m*x+b))/(1+m^2)| ≤ w) :
    infDist (point x y) (leg l r m b) ≤ |y-(m*x+b)|/sqrt (1+m^2) := by
  let v := x + m*(y-(m*x+b))/(1+m^2)
  have hv := abs_le.mp hreach
  have hl : l ≤ v := by dsimp [v]; linarith [hv.1]
  have hr : v ≤ r := by dsimp [v]; linarith [hv.2]
  have hm := (infDist_le_dist_of_mem (x:=point x y) (leg_mem (m:=m) (b:=b) hl hr))
  rw [dist_comm, point_dist] at hm
  exact hm.trans_eq (foot_dist x y m b)

theorem foot_reach {m x b y t R d : ℝ} (hm : |m| = t) (hR : |y| ≤ R)
    (hh : |m*x+b| ≤ t*d) :
    |m*(y-(m*x+b))/(1+m^2)| ≤ t*(R+t*d) := by
  have hd : 1 ≤ 1+m^2 := by nlinarith [sq_nonneg m]
  have ht : 0 ≤ t := hm ▸ abs_nonneg m
  have hab := abs_sub (y) (m*x+b)
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ)<1+m^2), abs_mul, hm]
  apply le_trans (div_le_self (by positivity) hd)
  apply mul_le_mul_of_nonneg_left _ ht
  linarith

theorem tent_projection {b d t g R x y : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hL : g*d ≤ |x|) (hU : |x| ≤ (1-g)*d) (hY : |y| ≤ R)
    (hreach : t*(R+t*d) ≤ g*d) :
    infDist (point x y) (tentPath b d t) ≤ |y-height d t x| / sqrt (1+t^2) := by
  have hx : |x| ≤ d := by nlinarith [mul_nonneg hg hd.le]
  have hz : 0 ≤ height d t x := mul_nonneg ht (sub_nonneg.mpr hx)
  have hz' : |height d t x| ≤ t*d := by
    rw [abs_of_nonneg hz]
    unfold height
    nlinarith [mul_nonneg ht (abs_nonneg x)]
  rw [tent_legs]
  rcases le_total x 0 with hn | hp
  · have he : t*x+t*d = height d t x := by simp [height,abs_of_nonpos hn]; ring
    rw [abs_of_nonpos hn] at hL hU
    have h := leg_projection (m:=t) (b:=t*d) (y:=y) (w:=g*d)
      (show -d+g*d ≤ x by linarith) (show x ≤ 0-g*d by linarith)
      ((foot_reach (abs_of_nonneg ht) hY (he ▸ hz')).trans hreach)
    rw [he] at h
    refine le_trans (infDist_le_infDist_of_subset ?_ ?_) h
    · intro u hu; exact Or.inl (Or.inr hu)
    · exact ⟨_,left_mem_segment ..⟩
  · have he : (-t)*x+t*d = height d t x := by simp [height,abs_of_nonneg hp]; ring
    rw [abs_of_nonneg hp] at hL hU
    have h := leg_projection (m:= -t) (b:=t*d) (y:=y) (w:=g*d)
      (show 0+g*d ≤ x by linarith) (show x ≤ d-g*d by linarith)
      ((foot_reach (by simpa using abs_of_nonneg ht : |-t| = t) hY (he ▸ hz')).trans hreach)
    rw [he,neg_sq] at h
    refine le_trans (infDist_le_infDist_of_subset ?_ ?_) h
    · intro u hu; exact Or.inr (Or.inl hu)
    · exact ⟨_,left_mem_segment ..⟩

end GaussianSubway

end

open Real Metric

noncomputable section

namespace GaussianSubway

def weight (x : ℝ) := exp (-x^2/2)
def weight₂ (x y : ℝ) := exp (-(x^2+y^2)/2)
def outFlux (u y : ℝ) := max 0 u / radius u y * weight₂ u y

theorem weight_prod (x y : ℝ) : weight₂ x y = weight x * weight y := by
  unfold weight₂ weight
  rw [← Real.exp_add]; congr 1; ring

theorem weight_even (x : ℝ) : weight (-x) = weight x := by simp [weight]
theorem weight_pos (x : ℝ) : 0 < weight x := exp_pos _

theorem axis_distance {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    infDist (point x y) (leg (-a) a 0 0) = radius (max 0 (|x|-a)) y := by
  rw [horizontal_distance (by linarith)]
  unfold radius
  congr 2
  rcases le_total x (-a) with hx | hx
  · rw [min_eq_left (by linarith), max_eq_left hx, abs_of_nonpos (by linarith),
      max_eq_right (by linarith)]
    ring
  · rcases le_total x a with h | h
    · rw [min_eq_left h,max_eq_right hx,sub_self,
          max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨hx,h⟩))]
    · rw [min_eq_right h, max_eq_right (by linarith), abs_of_nonneg (by linarith),
          max_eq_right (by linarith)]

theorem outFlux_zero {u : ℝ} (hu : u ≤ 0) (y : ℝ) : outFlux u y = 0 := by
  simp [outFlux,max_eq_left hu]

theorem endpoint_pointwise {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (x y : ℝ) :
    (infDist (point x y) (leg (-b) b 0 0) - infDist (point x y) (leg (-a) a 0 0)) *
      weight₂ x y ≤
        (a-b) * exp (-b^2/2) * (outFlux (x-b) y + outFlux (-x-b) y) := by
  rw [axis_distance hb, axis_distance (hb.trans hba)]
  have hsum : outFlux (x-b) y + outFlux (-x-b) y = outFlux (|x|-b) y := by
    rcases le_total x 0 with h | h
    · rw [abs_of_nonpos h, outFlux_zero (by linarith : x-b ≤ 0), zero_add]
    · rw [abs_of_nonneg h, outFlux_zero (by linarith : -x-b ≤ 0), add_zero]
  rw [hsum]
  rcases le_or_gt (|x|) b with hx | hx
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),outFlux_zero (by linarith)]
    simp
  let u := |x|-b
  let v := max 0 (|x|-a)
  have hu : 0 < u := sub_pos.mpr hx
  have hv : 0 ≤ v := le_max_left .. 
  have hgap : u-v ≤ a-b := by dsimp [u,v]; linarith [le_max_right 0 (|x|-a)]
  have hR : 0 < radius u y := by unfold radius; positivity
  have hweight : weight₂ x y ≤ exp (-b^2/2)*weight₂ u y := by
    unfold weight₂
    have h := gaussian_endpoint_bound (y:=y) hu.le hb
    simpa only [u, sub_add_cancel, sq_abs] using h
  rw [max_eq_right (sub_nonneg.mpr hx.le)]
  change (radius u y - radius v y) * weight₂ x y ≤ (a-b)*exp (-b^2/2)*outFlux u y
  have hm : radius u y - radius v y ≤ (a-b)*(u / radius u y) := by
    calc
      _ ≤ (u-v)*u/radius u y := retract_endpoint hu hv
      _ = (u-v)*(u/radius u y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hgap (by positivity)
  refine (mul_le_mul hm hweight (exp_pos _).le (mul_nonneg (sub_nonneg.mpr hba) (by positivity))).trans_eq ?_
  unfold outFlux
  rw [max_eq_right hu.le]
  ring

end GaussianSubway

end

open Real Metric Set

noncomputable section

namespace GaussianSubway

def reflectedDistance (N : Set Plane) (x y : ℝ) :=
  (infDist (point x y) N + infDist (point x (-y)) N)/2

def inBand (d g x : ℝ) := g*d ≤ |x| ∧ |x| ≤ (1-g)*d

def cutBox (d t x y : ℝ) := if |x| ≤ d ∧ |y| ≤ t*d then t*d else 0

def saved (d g R t x y : ℝ) :=
  if g*d ≤ |x| ∧ |x| ≤ (1-g)*d ∧ |y| ≤ R then (1-1/sqrt (1+t^2))*|y| else 0

theorem reflected_axis {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    reflectedDistance (leg (-a) a 0 0) x y = infDist (point x y) (leg (-a) a 0 0) := by
  simp only [reflectedDistance,axis_distance ha,radius,neg_sq]
  ring

theorem bend_pointwise {b d g R t : ℝ} (hd : 0 < d) (hb : d ≤ b) (hg : 0 ≤ g)
    (ht : 0 ≤ t) (hr : t*(R+t*d) ≤ g*d) (x y : ℝ) :
    reflectedDistance (tentPath b d t) x y - infDist (point x y) (leg (-b) b 0 0)
      ≤ cutBox d t x y - saved d g R t x y := by
  have hh := mul_nonneg hg hd.le
  have hbd : 0 ≤ b := hd.le.trans hb
  by_cases hx : |x| ≤ d
  · have hh0 : 0 ≤ height d t x := mul_nonneg ht (sub_nonneg.mpr hx)
    have hh1 : height d t x ≤ t*d := by unfold height; nlinarith [mul_nonneg ht (abs_nonneg x)]
    have haxis : infDist (point x y) (leg (-b) b 0 0) = |y| := by
      simp [axis_distance hbd, max_eq_left (sub_nonpos.mpr (hx.trans hb)),radius,Real.sqrt_sq_eq_abs]
    rw [haxis]
    let M := (|y-height d t x| + |-y-height d t x|)/2
    have hpair : M-|y| = max (height d t x - |y|) 0 := by
      dsimp [M]; linarith only [symmetric_vertical_excess hh0 y]
    have hm : |y| ≤ M := by linarith [le_max_right (height d t x - |y|) 0]
    have hbox : M-|y| ≤ cutBox d t x y := by
      rw [hpair]
      dsimp only [cutBox]
      split_ifs with hc
      · exact max_le (by linarith [abs_nonneg y]) (mul_nonneg ht hd.le)
      · have hY : t*d < |y| := lt_of_not_ge (fun h => hc ⟨hx,h⟩)
        rw [max_eq_right (by linarith)]
    by_cases hgood : g*d ≤ |x| ∧ |x| ≤ (1-g)*d ∧ |y| ≤ R
    · rw [saved,if_pos hgood]
      let s := sqrt (1+t^2)
      have hs : 0 < s := by dsimp [s]; positivity
      have hs1 : 1 ≤ s := by
        have hsq : s^2=1+t^2 := Real.sq_sqrt (by positivity)
        nlinarith [sq_nonneg t]
      have hcoeff : 0 ≤ 1-1/s := sub_nonneg.mpr ((div_le_one hs).mpr hs1)
      have hp := tent_projection (b:=b) hd hg ht hgood.1 hgood.2.1 hgood.2.2 hr
      have hn := tent_projection (b:=b) hd hg ht hgood.1 hgood.2.1
        (show |-y| ≤ R by simpa using hgood.2.2) hr
      have hproj : reflectedDistance (tentPath b d t) x y ≤ M/s := by
        dsimp only [reflectedDistance,M,s]
        calc
          _ ≤ (|y-height d t x|/sqrt (1+t^2) + |-y-height d t x|/sqrt (1+t^2))/2 := by linarith
          _ = _ := by ring
      have hsave := mul_le_mul_of_nonneg_left hm hcoeff
      change reflectedDistance (tentPath b d t) x y - |y| ≤ cutBox d t x y - (1-1/s)*|y|
      linarith only [hproj,hbox,hsave,show (1-1/s)*M=M-M/s by ring]
    · rw [saved, if_neg hgood, sub_zero]
      apply le_trans _ hbox
      dsimp [M,reflectedDistance]
      linarith [vertical_distance (b:=b) (t:=t) hx y,vertical_distance (b:=b) (t:=t) hx (-y)]
  · have hgood : ¬ (g*d ≤ |x| ∧ |x| ≤ (1-g)*d ∧ |y| ≤ R) := fun h => hx (by linarith [h.2.1])
    simp only [cutBox,hx,false_and,if_false,saved,hgood,sub_zero]
    have hp := outer_distance (t:=t) hd hb (le_of_not_ge hx) y
    have hn := outer_distance (t:=t) hd hb (le_of_not_ge hx) (-y)
    rw [← reflected_axis hbd]
    dsimp only [reflectedDistance]
    linarith

end GaussianSubway

end

open MeasureTheory MeasureTheory.Measure Real Metric

noncomputable section

namespace GaussianSubway

abbrev Pair := ℝ × ℝ

def reflectedY : Pair ≃ᵐ Pair := (MeasurableEquiv.refl ℝ).prodCongr (Homeomorph.neg ℝ).toMeasurableEquiv
def reflectedX : Pair ≃ᵐ Pair := (Homeomorph.neg ℝ).toMeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
def shiftX (b : ℝ) : Pair ≃ᵐ Pair := (MeasurableEquiv.addRight (-b)).prodCongr (MeasurableEquiv.refl ℝ)

theorem refY_pres : MeasurePreserving reflectedY volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_neg volume)

theorem refX_pres : MeasurePreserving reflectedX volume volume :=
  (measurePreserving_neg volume).prod (MeasurePreserving.id (volume : Measure ℝ))

theorem shiftX_pres (b : ℝ) : MeasurePreserving (shiftX b) volume volume :=
  (measurePreserving_add_right volume (-b)).prod (MeasurePreserving.id (volume : Measure ℝ))

theorem translated_flux (b : ℝ) : (∫ p : Pair, outFlux (p.1-b) p.2) = 2 := by
  have hswap : (∫ p : Pair, outFlux p.1 p.2) = 2 := by
    have he : (fun p : Pair => outFlux p.1 p.2) = (fun p : Pair => positiveFlux p.swap) := by
      funext p
      simp only [outFlux, positiveFlux,radius,weight₂,Prod.fst_swap,Prod.snd_swap,add_comm]
    rw [he]
    exact (integral_prod_swap positiveFlux).trans positive_flux_integral
  exact ((shiftX_pres b).integral_comp' (fun p => outFlux p.1 p.2)).trans hswap

theorem translated_flux_left (b : ℝ) : (∫ p : Pair, outFlux (-p.1-b) p.2) = 2 :=
  (refX_pres.integral_comp' (fun p => outFlux (p.1-b) p.2)).trans (translated_flux b)

def costDensity (N : Set Plane) (p : Pair) := infDist (point p.1 p.2) N * weight₂ p.1 p.2

theorem weight_integrable : Integrable weight := by
  convert! integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2) using 2 with x
  unfold weight; congr 1; ring

theorem first_integrable : Integrable (fun u : ℝ => |u| *weight u) := by
  have h := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).abs
  convert! h using 2 with x
  rw [abs_mul,abs_of_pos (exp_pos _)]
  unfold weight; congr 2; ring

theorem cost_integrable {N : Set Plane} {X Y : ℝ} (hm : point X Y ∈ N) : Integrable (costDensity N) := by
  let C := |X|+|Y|
  have hI := ((first_integrable.mul_prod weight_integrable).add
    (weight_integrable.mul_prod first_integrable)).add ((weight_integrable.mul_prod weight_integrable).const_mul C)
  apply hI.mono'
  · have hcont : Continuous (fun p : Pair => point p.1 p.2) := by
      apply (PiLp.continuous_toLp 2 _).comp
      exact continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd
    exact ((measurable_infDist.comp hcont.measurable).mul (by unfold weight₂; fun_prop)).aestronglyMeasurable
  · filter_upwards with p
    change |infDist (point p.1 p.2) N * weight₂ p.1 p.2| ≤
      |p.1| *weight p.1*weight p.2 + weight p.1*(|p.2| *weight p.2) + C*(weight p.1*weight p.2)
    have hW : 0 < weight₂ p.1 p.2 := exp_pos _
    rw [abs_of_nonneg (mul_nonneg infDist_nonneg hW.le)]
    have hn : radius (p.1-X) (p.2-Y) ≤ |p.1-X|+|p.2-Y| := by
      unfold radius
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [sq_abs (p.1-X),sq_abs (p.2-Y),mul_nonneg (abs_nonneg (p.1-X)) (abs_nonneg (p.2-Y))]
    have hdist := (infDist_le_dist_of_mem (x:=point p.1 p.2) hm).trans ((point_dist ..).le.trans hn)
    have hb : infDist (point p.1 p.2) N ≤ |p.1|+|p.2|+C := by
      dsimp [C]; linarith [abs_sub p.1 X,abs_sub p.2 Y]
    refine (mul_le_mul_of_nonneg_right hb hW.le).trans_eq ?_
    rw [weight_prod]; ring

theorem reflected_cost_integral {N : Set Plane} {X Y : ℝ} (hm : point X Y ∈ N) :
    (∫ p : Pair, reflectedDistance N p.1 p.2 * weight₂ p.1 p.2) = ∫ p, costDensity N p := by
  have hi := cost_integrable hm
  have hi' := (refY_pres.integrable_comp_emb reflectedY.measurableEmbedding).mpr hi
  have he : (fun p : Pair => reflectedDistance N p.1 p.2 * weight₂ p.1 p.2) =
      (fun p => (costDensity N p + (costDensity N ∘ reflectedY) p)/2) := by
    funext p
    change (_+_)/2*weight₂ p.1 p.2 =
      (infDist (point p.1 p.2) N * weight₂ p.1 p.2 +
       infDist (point p.1 (-p.2)) N * weight₂ p.1 (-p.2))/2
    simp only [weight₂,neg_sq]; ring
  rw [he,integral_div,integral_add hi hi']
  have h := refY_pres.integral_comp' (costDensity N)
  change ( _ + (∫ p, costDensity N (reflectedY p)))/2 = _
  rw [h]; ring

end GaussianSubway

end

open Set Real MeasureTheory MeasureTheory.Measure

noncomputable section

namespace GaussianSubway

def mask (l r : ℝ) : ℝ → ℝ := (Icc l r).indicator (fun _ => 1)

theorem mask_value (l r x : ℝ) : mask l r x = if l ≤ x ∧ x ≤ r then 1 else 0 := by
  classical
  simp [mask,Set.indicator,Set.mem_Icc]

theorem mask_integral {l r : ℝ} (hlr : l ≤ r) : (∫ x, mask l r x) = r-l := by
  rw [mask, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hlr]
  simp

theorem mask_int (l r : ℝ) : Integrable (mask l r) := by
  exact (integrableOn_const isCompact_Icc.measure_ne_top).integrable_indicator measurableSet_Icc

def bands (p q x : ℝ) := mask p q x + mask (-q) (-p) x

theorem bands_value {p q : ℝ} (hp : 0 < p) (x : ℝ) :
    bands p q x = if p ≤ |x| ∧ |x| ≤ q then 1 else 0 := by
  simp only [bands,mask_value]
  rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx,if_neg (fun h => (by linarith [h.1] : False))]
    have h : (-q ≤ x ∧ x ≤ -p) ↔ (p ≤ -x ∧ -x ≤ q) := by constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    rw [if_congr h rfl rfl,zero_add]
  · rw [abs_of_nonneg hx,if_neg (show ¬(-q ≤ x ∧ x ≤ -p) from fun h => by linarith [h.2]),add_zero]

theorem bands_integral {p q : ℝ} (hpq : p ≤ q) : (∫ x, bands p q x) = 2*(q-p) := by
  rw [show (fun x => bands p q x) = fun x => mask p q x + mask (-q) (-p) x from rfl,
    integral_add (mask_int ..) (mask_int ..),mask_integral hpq,mask_integral (neg_le_neg hpq)]
  ring

theorem box_factor (d t x y : ℝ) :
    cutBox d t x y = (t*d) * (mask (-d) d x * mask (-(t*d)) (t*d) y) := by
  simp only [cutBox,mask_value,abs_le]
  split_ifs <;> simp_all

theorem box_integral {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    (∫ p : ℝ × ℝ, cutBox d t p.1 p.2) = 4*d^3*t^2 := by
  simp only [box_factor,integral_const_mul]
  rw [volume_eq_prod,integral_prod_mul,mask_integral (by linarith),mask_integral (by nlinarith [mul_nonneg ht hd])]
  ring

theorem box_int (d t : ℝ) : Integrable (fun p : ℝ × ℝ => cutBox d t p.1 p.2) := by
  simp only [box_factor]
  exact ((mask_int ..).mul_prod (mask_int ..)).const_mul _

def winMoment (R : ℝ) := (Icc (-R) R).indicator (fun y : ℝ => |y| * weight y)

theorem winMoment_integral {R : ℝ} (hR : 0 ≤ R) :
    (∫ y, winMoment R y) = 2*(1-weight R) := by
  have hcont : Continuous (fun y : ℝ => |y| * weight y) := by unfold weight; fun_prop
  have hpos : (∫ y in (0:ℝ)..R, |y| * weight y) = 1-weight R := by
    change _ = 1-exp (-R^2/2)
    rw [← radial_truncated R]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hR] at hy
    change |y| * weight y = y*weight y
    rw [abs_of_nonneg hy.1]
  have hneg : (∫ y in (-R)..0, |y| * weight y) = ∫ y in (0:ℝ)..R, |y| * weight y := by
    have h := intervalIntegral.integral_comp_neg (a:=0) (b:=R) (fun y : ℝ => |y| * weight y)
    simpa [weight_even] using h.symm
  rw [winMoment,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-R) 0)
    (hcont.intervalIntegrable 0 R),hneg,hpos]
  ring

def guaranteed (d g R t : ℝ) (p : ℝ × ℝ) :=
  ((1-1/sqrt (1+t^2))*weight d) * (bands (g*d) ((1-g)*d) p.1 * winMoment R p.2)

theorem guaranteed_integral {d g R : ℝ} (t : ℝ) (hd : 0 ≤ d) (hg : g ≤ 1/2) (hR : 0 ≤ R) :
    (∫ p, guaranteed d g R t p) =
      (1-1/sqrt (1+t^2))*(2*d)*(1-2*g)*weight d*(2*(1-weight R)) := by
  unfold guaranteed
  rw [integral_const_mul,volume_eq_prod,integral_prod_mul,
    bands_integral (mul_le_mul_of_nonneg_right (by linarith : g ≤ 1-g) hd),winMoment_integral hR]
  ring

end GaussianSubway

end

open Set Real Metric MeasureTheory MeasureTheory.Measure

noncomputable section

namespace GaussianSubway

theorem weighted_box (d t x y : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    cutBox d t x y * weight₂ x y ≤ cutBox d t x y := by
  have hW : weight₂ x y ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x,sq_nonneg y])
  have hc : 0 ≤ cutBox d t x y := by unfold cutBox; split_ifs <;> positivity
  simpa using mul_le_mul_of_nonneg_left hW hc

theorem weighted_saved {d g R t : ℝ} (hd : 0 < d) (hg : 0 < g) (x y : ℝ) :
    guaranteed d g R t (x,y) ≤ saved d g R t x y * weight₂ x y := by
  have hp := mul_pos hg hd
  unfold guaranteed saved winMoment
  rw [bands_value hp, weight_prod]
  simp only [Set.indicator, Set.mem_Icc]
  by_cases hx : g*d ≤ |x| ∧ |x| ≤ (1-g)*d
  · have hx' : |x| ≤ d := by nlinarith [mul_nonneg hg.le hd.le,hx.2]
    have hW : weight d ≤ weight x := by
      unfold weight
      rw [exp_le_exp]
      nlinarith [sq_le_sq.mpr (show |x| ≤ |d| by simpa [abs_of_pos hd] using hx')]
    have hs : 1 ≤ sqrt (1+t^2) := by
      nlinarith [sq_sqrt (by positivity : 0 ≤ 1+t^2),sqrt_nonneg (1+t^2),sq_nonneg t]
    have hh : 0 ≤ 1-1/sqrt (1+t^2) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hs)
    by_cases hy : |y| ≤ R
    · simp only [if_pos hx, if_pos (abs_le.mp hy), if_pos (And.intro hx.1 (And.intro hx.2 hy)), one_mul]
      have hm := mul_le_mul_of_nonneg_left hW (mul_nonneg (mul_nonneg hh (abs_nonneg y)) (weight_pos y).le)
      linarith only [hm]
    · simp [hx.1,hx.2,hy,show ¬(-R ≤ y ∧ y ≤ R) from fun h => hy (abs_le.mpr h)]
  · have h' : ¬ (g*d ≤ |x| ∧ |x| ≤ (1-g)*d ∧ |y| ≤ R) := fun h => hx ⟨h.1,h.2.1⟩
    simp [hx,h']

theorem guaranteed_int (d g R t : ℝ) : Integrable (guaranteed d g R t) := by
  have h1 : Integrable (bands (g*d) ((1-g)*d)) := (mask_int ..).add (mask_int ..)
  have h2 : Integrable (winMoment R) := first_integrable.indicator measurableSet_Icc
  exact (h1.mul_prod h2).const_mul _

def rawCost (N : Set Plane) := ∫ p, costDensity N p

theorem reflect_int {N : Set Plane} {X Y : ℝ} (hm : point X Y ∈ N) :
    Integrable (fun p : Pair => reflectedDistance N p.1 p.2 * weight₂ p.1 p.2) := by
  have hi := cost_integrable hm
  have hi' := (refY_pres.integrable_comp_emb reflectedY.measurableEmbedding).mpr hi
  convert! (hi.add hi').div_const 2 using 2 with p
  change (_+_)/2*weight₂ p.1 p.2 =
    (infDist (point p.1 p.2) N * weight₂ p.1 p.2 +
     infDist (point p.1 (-p.2)) N * weight₂ p.1 (-p.2))/2
  simp only [weight₂,neg_sq]; ring

theorem cost_change {a b d g R t : ℝ} (hd : 0 < d) (hb : d ≤ b) (hba : b ≤ a)
    (hg : 0 < g) (hg' : g ≤ 1/2) (ht : 0 ≤ t) (hR : 0 ≤ R) (hr : t*(R+t*d) ≤ g*d) :
    rawCost (tentPath b d t) - rawCost (leg (-a) a 0 0) ≤
      4*(a-b)*exp (-b^2/2) + 4*d^3*t^2 -
      (1-1/sqrt (1+t^2))*(2*d)*(1-2*g)*weight d*(2*(1-weight R)) := by
  let N := tentPath b d t
  let A := leg (-a) a 0 0
  let K := (a-b)*exp (-b^2/2)
  let f := fun p : Pair => outFlux (p.1-b) p.2
  let j := fun p : Pair => outFlux (-p.1-b) p.2
  have hf : Integrable f := Integrable.of_integral_ne_zero (by rw [show (∫ p, f p) = 2 from translated_flux b]; norm_num)
  have hj : Integrable j := Integrable.of_integral_ne_zero (by rw [show (∫ p, j p) = 2 from translated_flux_left b]; norm_num)
  have hN : point (-b) 0 ∈ N := Or.inl (Or.inl (left_mem_segment ..))
  have hA : point (-a) 0 ∈ A := by simpa [A,leg] using left_mem_segment ℝ (point (-a) 0) (point a 0)
  have hp (p : Pair) : reflectedDistance N p.1 p.2 * weight₂ p.1 p.2 - costDensity A p ≤
      K*(f p+j p) + cutBox d t p.1 p.2 - guaranteed d g R t p := by
    obtain ⟨x,y⟩ := p
    have he := endpoint_pointwise (hd.le.trans hb) hba x y
    have hc := mul_le_mul_of_nonneg_right (bend_pointwise hd hb hg.le ht hr x y) (le_of_lt (exp_pos _):0 ≤ weight₂ x y)
    have hs := weighted_saved (R:=R) (t:=t) hd hg x y
    have hv := weighted_box d t x y hd.le ht
    change reflectedDistance (tentPath b d t) x y * weight₂ x y -
      infDist (point x y) (leg (-a) a 0 0) * weight₂ x y ≤
      ((a-b)*exp (-b^2/2))*(outFlux (x-b) y + outFlux (-x-b) y) + cutBox d t x y - guaranteed d g R t (x,y)
    linarith only [he,hc,hs,hv]
  have I := integral_mono ((reflect_int hN).sub (cost_integrable hA))
    ((((hf.add hj).const_mul K).add (box_int d t)).sub (guaranteed_int d g R t)) hp
  have hsumI : Integrable (fun p : Pair => K*(f p+j p)) := (hf.add hj).const_mul K
  have hplusI : Integrable (fun p : Pair => K*(f p+j p) + cutBox d t p.1 p.2) := hsumI.add (box_int d t)
  simp only [Pi.sub_apply, Pi.add_apply] at I
  rw [integral_sub (reflect_int hN) (cost_integrable hA),reflected_cost_integral hN,
    integral_sub hplusI (guaranteed_int d g R t),
    integral_add hsumI (box_int d t),integral_const_mul,integral_add hf hj,
    box_integral hd.le ht,guaranteed_integral t hd.le hg' hR] at I
  rw [show (∫ p, f p) = 2 from translated_flux b,show (∫ p, j p) = 2 from translated_flux_left b] at I
  change rawCost N - rawCost A ≤ _
  unfold rawCost
  dsimp only [K] at I
  linarith only [I]

end GaussianSubway

end

open Real Metric Set MeasureTheory MeasureTheory.Measure

noncomputable section

namespace GaussianSubway

theorem competitor {a : ℝ} (ha : 0 < a) :
    ∃ N : Set Plane, IsCompact N ∧ IsConnected N ∧
      hausdorffMeasure 1 N ≤ ENNReal.ofReal (2*a) ∧
      rawCost N < rawCost (leg (-a) a 0 0) := by
  obtain ⟨d,g,R,t,hd,hda,hg,hg',hR,ht,hreach,hlen,hloss⟩ := bend_parameters ha
  let s := sqrt (1+t^2)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hsq : s^2 = 1+t^2 := sq_sqrt (by positivity)
  have hs1 : 1 < s := by nlinarith [sq_pos_of_pos ht]
  let b := a-d*(s-1)
  have hab : a/2 < b := by change a/2 < a-d*(s-1); linarith only [hlen]
  have hdb : d ≤ b := by linarith
  have hba : b ≤ a := by dsimp [b]; nlinarith [mul_pos hd (sub_pos.mpr hs1)]
  refine ⟨tentPath b d t, chain_compact .., chain_connected .., ?_, ?_⟩
  · refine (tent_length hd.le hdb).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change 2*(a-d*(s-1)-d+d*s) ≤ 2*a
    linarith
  have hdrop : exp (-b^2/2) ≤ exp (-a^2/8) := by
    rw [exp_le_exp]
    nlinarith [mul_nonneg (by linarith : 0 ≤ b-a/2) (by linarith : 0 ≤ b+a/2)]
  have hdr := mul_le_mul_of_nonneg_left hdrop (show 0 ≤ 4*(a-b) by linarith)
  have hcost := cost_change hd hdb hba hg hg'.le ht.le hR.le hreach
  have hmul : 0 < (2*d)*(s-1) := by positivity
  change 2*exp (-a^2/8) + 2*d^2*(s+1) <
    (1-2*g)*weight d*2*(1-weight R)/s at hloss
  have hscaled := mul_lt_mul_of_pos_left hloss hmul
  have ht2 : t^2 = (s-1)*(s+1) := by nlinarith
  have hsave : (1-1/s)*(2*d)*(1-2*g)*weight d*(2*(1-weight R)) =
      (2*d)*(s-1)*((1-2*g)*weight d*2*(1-weight R)/s) := by
    field_simp
  change rawCost (tentPath b d t) - rawCost (leg (-a) a 0 0) ≤
    4*(a-b)*exp (-b^2/2)+4*d^3*t^2-(1-1/s)*(2*d)*(1-2*g)*weight d*(2*(1-weight R)) at hcost
  rw [hsave,ht2] at hcost
  have hEq : 4*(a-b)*exp (-a^2/8)+4*d^3*((s-1)*(s+1)) =
    (2*d)*(s-1)*(2*exp (-a^2/8)+2*d^2*(s+1)) := by dsimp [b]; ring
  linarith only [hcost,hdr,hscaled,hEq]

end GaussianSubway

end

open Real Metric Set MeasureTheory
open OMA.S_mo_510391

namespace GaussianSubway

theorem point_axis (x : ℝ) : point x 0 = EuclideanSpace.single (0 : Fin 2) x := by
  ext i; fin_cases i <;> simp

theorem centered_axis (a : ℝ) : centeredSegment (2*a) = leg (-a) a 0 0 := by
  simp [centeredSegment,leg,point_axis]

theorem original_cost (N : Set Plane) : cost N = rawCost N / (2*π) := by
  rw [cost,plane_integral]
  unfold rawCost
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ (fun p => ?_))
  have hnorm : ‖point p.1 p.2‖^2 = p.1^2+p.2^2 := by
    simp [EuclideanSpace.norm_eq,Fin.sum_univ_two, sq_abs,Real.sq_sqrt (by positivity : 0 ≤ p.1^2+p.2^2)]
  unfold gaussDensity costDensity weight₂
  dsimp only
  rw [hnorm]
  ring

end GaussianSubway

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510391.main) := by
  rintro ⟨L,hL,hmin⟩
  let a := L/4
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N,hcompact,hconnected,hlength,hbest⟩ := GaussianSubway.competitor ha
  have h := hmin (2*a) (by positivity) (by dsimp [a]; linarith) N hcompact hconnected hlength
  rw [GaussianSubway.centered_axis,GaussianSubway.original_cost,GaussianSubway.original_cost,
      div_le_div_iff_of_pos_right (by positivity)] at h
  exact hbest.not_ge h
