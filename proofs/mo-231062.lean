import OMAStatements.S_mo_231062

/-!
# Sharp minimum width of planar unimodal convex curves

Manfred Weis asked for the smallest possible ratio between the smallest and largest widths of a
unimodal curve. The lens cut out by the radius-two disks centered at (0,1) and (0,−1) attains
1/√3. The first part parametrizes both bounding arcs and checks unimodality for every starting
point. The second part proves optimality for every convex body in the registered formulation.
A minimum-width strip contains a perpendicular chord of full width. Each endpoint sees the
entire boundary within one strip width, by a connected-superlevel obstruction on thin slices.
Apollonius's theorem then bounds the diameter by √3 times the minimum width.

Source: https://mathoverflow.net/questions/231062
Statement registration: @jonradoff
Credit: @jh005479-sudo
-/

/-! Coordinates and rational parametrization of the upper circular arc. -/

noncomputable section
open Set Metric
open scoped RealInnerProductSpace
namespace LensGeometry
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
@[simp] theorem xy_zero (x y : ℝ) : xy x y 0 = x := rfl
@[simp] theorem xy_one (x y : ℝ) : xy x y 1 = y := rfl
theorem xy_repr (v : Plane) : xy (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl
theorem xy_dist_sq (x y X Y : ℝ) :
    dist (xy x y) (xy X Y) ^ 2 = (x-X)^2+(y-Y)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
theorem xy_norm_sq (x y : ℝ) : ‖xy x y‖ ^ 2 = x^2 + y^2 := by
  have h : xy 0 0 = 0 := by ext i; fin_cases i <;> rfl
  simpa [h] using xy_dist_sq x y 0 0
theorem xy_inner (x y X Y : ℝ) : ⟪xy x y, xy X Y⟫ = x*X+y*Y := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
theorem xy_neg (x y : ℝ) : -(xy x y) = xy (-x) (-y) := by
  ext i
  fin_cases i <;> rfl
theorem continuous_xy {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => xy (f t) (g t)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => by fin_cases i; exact hf; exact hg
theorem root_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem root_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
def top (t : ℝ) : Plane := xy (4 * Real.sqrt 3 * t / (3+t^2)) (3*(1-t^2)/(3+t^2))
def up : Plane := xy 0 1
def down : Plane := xy 0 (-1)
def lens : Set Plane := closedBall up 2 ∩ closedBall down 2
theorem denominator (t : ℝ) : 0 < 3+t^2 := by positivity
theorem top_continuous : Continuous top := by
  unfold top
  apply continuous_xy <;> apply Continuous.div₀ <;> first | fun_prop | exact fun t => (denominator t).ne'
theorem circle_top (t : ℝ) : dist (top t) down = 2 := by
  have h : dist (top t) down ^ 2 = 4 := by
    rw [top, down, xy_dist_sq]
    field_simp [ne_of_gt (denominator t)]
    nlinarith only [root_sq,congrArg (fun z : ℝ => z*t^2) root_sq]
  nlinarith only [h,dist_nonneg (x := top t) (y := down)]
theorem top_zero : top 0 = up := by norm_num [top,up]
theorem top_minus_one : top (-1) = xy (-Real.sqrt 3) 0 := by
  unfold top; congr 1 <;> ring
theorem top_plus_one : top 1 = xy (Real.sqrt 3) 0 := by
  unfold top; congr 1 <;> ring
end LensGeometry
end

/-! Chord lengths within and across the two arcs. -/

noncomputable section
open Set Metric
namespace LensGeometry
theorem unit_products {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    -(1:ℝ) ≤ x*y ∧ x*y ≤ 1 := by
  change -1 ≤ x ∧ x ≤ 1 at hx
  change -1 ≤ y ∧ y ≤ 1 at hy
  rw [← abs_le] at hx hy ⊢
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
theorem same_sq (s t : ℝ) : dist (top s) (top t)^2 =
    48*(s-t)^2/((3+s^2)*(3+t^2)) := by
  rw [top,top,xy_dist_sq]
  field_simp [ne_of_gt (denominator s), ne_of_gt (denominator t)]
  ring_nf
  norm_num [Real.sq_sqrt]
  ring
theorem cross_sq (s t : ℝ) : dist (top s) (-top t)^2 =
    (36 + 12*(s^2+t^2) + 96*s*t + 36*s^2*t^2)/((3+s^2)*(3+t^2)) := by
  rw [top,top,xy_neg,xy_dist_sq]
  field_simp [ne_of_gt (denominator s), ne_of_gt (denominator t)]
  ring_nf
  norm_num [Real.sq_sqrt]
  ring
theorem same_delta (s u v : ℝ) :
    dist (top s) (top v)^2 - dist (top s) (top u)^2 =
    48*(v-u)*((u-s)*(3+s*v)+(v-s)*(3+s*u)) /
    ((3+s^2)*(3+u^2)*(3+v^2)) := by
  rw [same_sq,same_sq]
  field_simp [ne_of_gt (denominator s), ne_of_gt (denominator u), ne_of_gt (denominator v)]
  ring
theorem cross_delta (s u v : ℝ) :
    dist (top s) (-top v)^2 - dist (top s) (-top u)^2 =
    96*s*(v-u)*(3-u*v+s*u+s*v) / ((3+s^2)*(3+u^2)*(3+v^2)) := by
  rw [cross_sq,cross_sq]
  field_simp [ne_of_gt (denominator s), ne_of_gt (denominator u), ne_of_gt (denominator v)]
  ring
theorem same_right {s u v : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) (hu : u ∈ Icc (-1:ℝ) 1)
    (hv : v ∈ Icc (-1:ℝ) 1) (hsu : s ≤ u) (huv : u ≤ v) :
    dist (top s) (top u) ≤ dist (top s) (top v) := by
  have ha : 0 ≤ (u-s)*(3+s*v) := mul_nonneg (by linarith) (by linarith [(unit_products hs hv).1])
  have hb : 0 ≤ (v-s)*(3+s*u) := mul_nonneg (by linarith) (by linarith [(unit_products hs hu).1])
  have h : 0 ≤ dist (top s) (top v)^2-dist (top s) (top u)^2 := by
    rw [same_delta]; exact div_nonneg (mul_nonneg (by linarith) (add_nonneg ha hb)) (by positivity)
  nlinarith only [h,dist_nonneg (x := top s) (y := top u),dist_nonneg (x := top s) (y := top v)]
theorem same_left {s u v : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) (hu : u ∈ Icc (-1:ℝ) 1)
    (hv : v ∈ Icc (-1:ℝ) 1) (huv : u ≤ v) (hvs : v ≤ s) :
    dist (top s) (top v) ≤ dist (top s) (top u) := by
  have ha : (u-s)*(3+s*v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [(unit_products hs hv).1])
  have hb : (v-s)*(3+s*u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [(unit_products hs hu).1])
  have h : dist (top s) (top v)^2-dist (top s) (top u)^2 ≤ 0 := by
    rw [same_delta]; exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (add_nonpos ha hb)) (by positivity)
  nlinarith only [h,dist_nonneg (x := top s) (y := top u),dist_nonneg (x := top s) (y := top v)]
theorem cross_orders {s u v : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) (hu : u ∈ Icc (-1:ℝ) 1)
    (hv : v ∈ Icc (-1:ℝ) 1) (huv : u ≤ v) :
    (0 ≤ s → dist (top s) (-top u) ≤ dist (top s) (-top v)) ∧
    (s ≤ 0 → dist (top s) (-top v) ≤ dist (top s) (-top u)) := by
  have h : 0 ≤ 3-u*v+s*u+s*v := by
    linarith [(unit_products hu hv).2,(unit_products hs hu).1,(unit_products hs hv).1]
  have den : 0 < (3+s^2)*(3+u^2)*(3+v^2) := by positivity
  have hu' := dist_nonneg (x := top s) (y := -top u)
  have hv' := dist_nonneg (x := top s) (y := -top v)
  constructor
  · intro H
    have k : 0 ≤ dist (top s) (-top v)^2-dist (top s) (-top u)^2 := by
      rw [cross_delta]; exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) h) den.le
    nlinarith only [k,hu',hv']
  · intro H
    have k : dist (top s) (-top v)^2-dist (top s) (-top u)^2 ≤ 0 := by
      rw [cross_delta]; exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) h) den.le
    nlinarith only [k,hu',hv']
end LensGeometry
end

/-! The two arcs exhaust the boundary of the convex lens. -/

noncomputable section
open Set Metric
namespace LensGeometry

theorem lens_closed : IsClosed lens := isClosed_closedBall.inter isClosed_closedBall
theorem lens_compact : IsCompact lens := (isCompact_closedBall up 2).inter_right isClosed_closedBall
theorem lens_convex : Convex ℝ lens := (convex_closedBall up 2).inter (convex_closedBall down 2)
theorem lens_int : interior lens = ball up 2 ∩ ball down 2 := by
  rw [lens,interior_inter, interior_closedBall _ (by norm_num),interior_closedBall _ (by norm_num)]
theorem lens_interior : (interior lens).Nonempty := by
  refine ⟨xy 0 0, ?_⟩
  rw [lens_int]
  constructor
  · change dist (xy 0 0) (xy 0 1) < 2
    nlinarith only [xy_dist_sq 0 0 0 1,dist_nonneg (x := xy 0 0) (y := xy 0 1)]
  · change dist (xy 0 0) (xy 0 (-1)) < 2
    nlinarith only [xy_dist_sq 0 0 0 (-1),dist_nonneg (x := xy 0 0) (y := xy 0 (-1))]

theorem frontier_iff (v : Plane) : v ∈ frontier lens ↔
    (dist v up ≤ 2 ∧ dist v down ≤ 2) ∧ (dist v up = 2 ∨ dist v down = 2) := by
  rw [frontier,lens_closed.closure_eq,lens_int]
  change ((dist v up ≤ 2 ∧ dist v down ≤ 2) ∧ ¬ (dist v up < 2 ∧ dist v down < 2)) ↔ _
  grind
theorem neg_frontier (v : Plane) : -v ∈ frontier lens ↔ v ∈ frontier lens := by
  have u : -up = down := by simp [up,down,xy_neg]
  have d : -down = up := by simp [up,down,xy_neg]
  have hu : dist (-v) up = dist v down := by conv_lhs => rw [← d, dist_neg_neg]
  have hd : dist (-v) down = dist v up := by conv_lhs => rw [← u, dist_neg_neg]
  rw [frontier_iff,frontier_iff,hu,hd]
  tauto

theorem compare_up_down (x y : ℝ) (hy : 0 ≤ y) :
    dist (xy x y) up ≤ dist (xy x y) down := by
  have hu := xy_dist_sq x y 0 1
  have hd := xy_dist_sq x y 0 (-1)
  change dist (xy x y) (xy 0 1) ≤ dist (xy x y) (xy 0 (-1))
  nlinarith only [hy,hu,hd,dist_nonneg (x:=xy x y) (y:=xy 0 1),
    dist_nonneg (x:=xy x y) (y:=xy 0 (-1))]

theorem top_mem (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : top t ∈ frontier lens := by
  rw [frontier_iff]
  have a : 0 ≤ 1-t^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 1+t by linarith [ht.1])]
  have b : dist (top t) up ≤ dist (top t) down := compare_up_down _ _ (div_nonneg (by linarith) (denominator t).le)
  rw [circle_top] at b
  exact ⟨⟨b,(circle_top t).le⟩,Or.inr (circle_top t)⟩

theorem top_inverse (x y : ℝ) (hy : 0 ≤ y) (hv : xy x y ∈ frontier lens) :
    ∃ t ∈ Icc (-1:ℝ) 1, xy x y = top t := by
  obtain ⟨⟨_,hd⟩,h|h⟩ := (frontier_iff _).mp hv
  all_goals
    have hcircle : dist (xy x y) down = 2 := by
      first | exact h | exact le_antisymm hd (h ▸ compare_up_down x y hy)
    have he : x^2+(y+1)^2=4 := by
      have H := xy_dist_sq x y 0 (-1)
      change dist (xy x y) (xy 0 (-1)) = 2 at hcircle
      rw [hcircle] at H
      nlinarith only [H]
    let t := Real.sqrt 3*x/(y+3)
    have den : 0 < y+3 := by linarith
    have htx : t*(y+3)=Real.sqrt 3*x := by dsimp [t]; field_simp
    have ht2 : t^2*(y+3)=3*(1-y) := by
      apply (mul_right_cancel₀ den.ne' : ∀ {a b : ℝ}, a*(y+3)=b*(y+3) → a=b)
      calc
        t^2*(y+3)*(y+3)=(t*(y+3))^2 := by ring
        _ = 3*x^2 := by rw [htx,mul_pow,root_sq]
        _ = _ := by nlinarith only [he]
    have htt : t^2 ≤ 1 := by
      apply (le_of_mul_le_mul_right _ den)
      nlinarith only [ht2,hy]
    refine ⟨t,⟨by nlinarith only [htt,sq_nonneg (t+1)],by nlinarith only [htt,sq_nonneg (t-1)]⟩,?_⟩
    unfold top
    congr 1
    · apply (eq_div_iff (denominator t).ne').2
      apply (mul_right_cancel₀ den.ne' : ∀ {a b : ℝ}, a*(y+3)=b*(y+3) → a=b)
      calc
        x*(3+t^2)*(y+3) = x*(3*(y+3)+t^2*(y+3)) := by ring
        _ = 12*x := by rw [ht2];ring
        _ = 4*Real.sqrt 3*(t*(y+3)) := by rw [htx];nlinarith only [congrArg (fun z : ℝ => 4*z*x) root_sq]
        _ = _ := by ring
    · apply (eq_div_iff (denominator t).ne').2
      nlinarith only [ht2]
theorem arcs_cover : frontier lens = top '' Icc (-1:ℝ) 1 ∪ (fun t => -top t) '' Icc (-1:ℝ) 1 := by
  ext v
  constructor
  · intro hv
    by_cases h : 0 ≤ v 1
    · obtain ⟨t,ht,eq⟩ := top_inverse (v 0) (v 1) h (by simpa [xy_repr] using hv)
      exact Or.inl ⟨t,ht,eq.symm.trans (xy_repr v)⟩
    · have hn : 0 ≤ (-v) 1 := by change 0 ≤ -(v 1); linarith
      have hh := (neg_frontier v).2 hv
      obtain ⟨t,ht,eq⟩ := top_inverse ((-v) 0) ((-v) 1) hn (by rw [xy_repr]; exact hh)
      have hvt : -v = top t := (xy_repr (-v)).symm.trans eq
      exact Or.inr ⟨t,ht,by simp [← hvt]⟩
  · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact top_mem t ht
    · exact (neg_frontier _).2 (top_mem t ht)
end LensGeometry
end

/-! A periodic, injective-on-one-period boundary parametrization. -/

noncomputable section
open Set Metric
namespace LensGeometry
private instance four_pos : Fact (0 < (4:ℝ)) := ⟨by norm_num⟩
def piece (t : ℝ) : Plane := if t ≤ 2 then top (t-1) else -top (t-3)
def curve (t : ℝ) : Plane := AddCircle.liftIco (4:ℝ) 0 piece (t : AddCircle (4:ℝ))
theorem neg_ends : -top (-1) = top 1 := by simp [top_minus_one,top_plus_one,xy_neg]
theorem neg_ends' : -top 1 = top (-1) := by simp [top_minus_one,top_plus_one,xy_neg]
theorem piece_cont : Continuous piece := by
  unfold piece
  apply continuous_if_le continuous_id continuous_const
  · exact (top_continuous.comp (continuous_id.sub continuous_const)).continuousOn
  · exact (top_continuous.comp (continuous_id.sub continuous_const)).neg.continuousOn
  · intro x hx
    change x=2 at hx
    subst x
    norm_num [neg_ends]
theorem piece_ends : piece 0 = piece 4 := by norm_num [piece,neg_ends']
theorem curve_cont : Continuous curve := by
  apply (AddCircle.liftIco_zero_continuous piece_ends piece_cont.continuousOn).comp
  exact continuous_quotient_mk'
theorem period : Function.Periodic curve 4 := by
  intro x;unfold curve;rw [AddCircle.coe_add_period]
theorem curve_piece {x : ℝ} (hx : x ∈ Ico (0:ℝ) 4) : curve x = piece x := by
  apply AddCircle.liftIco_coe_apply; simpa using hx
theorem curve_at_top {x : ℝ} (h : x ∈ Icc (0:ℝ) 2) : curve x = top (x-1) := by
  rw [curve_piece ⟨h.1,by linarith [h.2]⟩,piece,if_pos h.2]
theorem curve_at_lower {x : ℝ} (h : x ∈ Icc (2:ℝ) 4) : curve x = -top (x-3) := by
  rcases eq_or_lt_of_le h.1 with e|h₁
  · subst x; rw [curve_at_top (by norm_num : (2:ℝ) ∈ Icc 0 2)]
    norm_num [neg_ends]
  rcases lt_or_eq_of_le h.2 with h₂|e
  · rw [curve_piece ⟨by linarith,h₂⟩,piece,if_neg (by linarith)]
  · subst x
    have h₄ := period 0
    norm_num at h₄
    rw [h₄,curve_at_top (by norm_num : (0:ℝ) ∈ Icc 0 2)]
    norm_num [neg_ends']
theorem periodic_reduce {Y : Type*} {f : ℝ → Y} {a : ℝ} (ha : 0<a)
    (hf : Function.Periodic f a) (x : ℝ) : ∃ r ∈ Ico (0:ℝ) a, f x = f r := by
  let r := toIcoMod ha 0 x
  obtain ⟨hr,n,hn⟩ := (toIcoMod_eq_iff ha).mp (rfl : toIcoMod ha 0 x = r)
  exact ⟨r,by simpa using hr,hn ▸ hf.zsmul n r⟩
theorem half_period (x : ℝ) : curve (x+2) = -curve x := by
  have h : Function.Periodic (fun x => (curve (x+2),curve x)) 4 := by
    intro t; simp only [Prod.mk.injEq]; constructor
    · convert period (t+2) using 2; ring
    · exact period t
  obtain ⟨r,hr,e⟩ := periodic_reduce (by norm_num : (0:ℝ)<4) h x
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  change curve (x+2) = curve (r+2) at h₁
  change curve x = curve r at h₂
  rw [h₁,h₂]
  by_cases h : r ≤ 2
  · rw [curve_at_lower (by constructor <;> linarith [hr.1] : r+2 ∈ Icc (2:ℝ) 4),
       curve_at_top ⟨hr.1,h⟩]
    congr 2; ring
  · have hh : curve (r+2) = curve (r-2) := by
      convert period (r-2) using 2; ring
    rw [hh,curve_at_top (by constructor <;> linarith [hr.2] : r-2 ∈ Icc (0:ℝ) 2),
      curve_at_lower ⟨by linarith,hr.2.le⟩,neg_neg]
    congr 1; ring

theorem top_injective {s t : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1) (h : top s = top t) : s=t := by
  have hx := congrArg (fun v : Plane => v 0) h
  change 4*Real.sqrt 3*s/(3+s^2)=4*Real.sqrt 3*t/(3+t^2) at hx
  obtain hx := (div_eq_div_iff (denominator s).ne' (denominator t).ne').1 hx
  have e : (4*Real.sqrt 3)*((s-t)*(3-s*t))=0 := by linear_combination hx
  have hn : 0 < 3-s*t := by linarith [(unit_products hs ht).2]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity)) with hst|bad
  · linarith
  · exact (hn.ne' bad).elim
theorem top_abscissa_y {s : ℝ} (hs : s ∈ Ico (-1:ℝ) 1) : 0 ≤ top s 1 ∧ (top s 1 = 0 → s = -1) := by
  change 0 ≤ 3*(1-s^2)/(3+s^2) ∧ _
  have h : 0 ≤ 1-s^2 := by nlinarith only [mul_nonneg (show 0 ≤ 1+s by linarith [hs.1]) (show 0 ≤ 1-s by linarith [hs.2])]
  refine ⟨div_nonneg (by linarith) (denominator s).le,?_⟩
  intro e;change 3*(1-s^2)/(3+s^2)=0 at e
  rw [div_eq_zero_iff] at e
  rcases e with e|e
  · have H : (s-1)*(s+1)=0 := by nlinarith only [e]
    rcases mul_eq_zero.mp H with H|H <;> linarith [hs.2]
  · exact ((denominator s).ne' e).elim
theorem cross_ne {s t : ℝ} (hs : s ∈ Ico (-1:ℝ) 1) (ht : t ∈ Ico (-1:ℝ) 1) :
    top s ≠ -top t := by
  intro e
  have h := congrArg (fun v : Plane => v 1) e
  change top s 1 = -(top t 1) at h
  have a := top_abscissa_y hs
  have b := top_abscissa_y ht
  have es := a.2 (by linarith [b.1])
  have et := b.2 (by linarith [a.1])
  rw [es,et,neg_ends,top_minus_one,top_plus_one] at e
  have F := congrArg (fun v : Plane => v 0) e
  change -Real.sqrt 3 = Real.sqrt 3 at F
  linarith [root_pos]
theorem curve_inj : InjOn curve (Ico (0:ℝ) 4) := by
  intro s hs t ht e
  by_cases bs : s<2 <;> by_cases bt : t<2
  · rw [curve_at_top ⟨hs.1,bs.le⟩,curve_at_top ⟨ht.1,bt.le⟩] at e
    have he := top_injective ⟨by linarith [hs.1],by linarith⟩ ⟨by linarith [ht.1],by linarith⟩ e
    linarith
  · rw [curve_at_top ⟨hs.1,bs.le⟩, curve_at_lower ⟨le_of_not_gt bt,ht.2.le⟩] at e
    exact (cross_ne ⟨by linarith [hs.1],by linarith⟩ ⟨by linarith,by linarith [ht.2]⟩ e).elim
  · rw [curve_at_lower ⟨le_of_not_gt bs,hs.2.le⟩,curve_at_top ⟨ht.1,bt.le⟩] at e
    exact (cross_ne ⟨by linarith [ht.1],by linarith⟩ ⟨by linarith,by linarith [hs.2]⟩ e.symm).elim
  · rw [curve_at_lower ⟨le_of_not_gt bs,hs.2.le⟩, curve_at_lower ⟨le_of_not_gt bt,ht.2.le⟩,neg_inj] at e
    have he := top_injective ⟨by linarith,by linarith [hs.2]⟩ ⟨by linarith,by linarith [ht.2]⟩ e
    linarith
end LensGeometry
end

/-! Distance from each origin increases to a maximum and then decreases. -/

noncomputable section
open Set Metric OMA.S_mo_231062
namespace LensGeometry
theorem curve_image : curve '' Ico (0:ℝ) 4 = frontier lens := by
  rw [arcs_cover];ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases h : x ≤ 2
    · exact Or.inl ⟨x-1,⟨by linarith [hx.1],by linarith⟩,(curve_at_top ⟨hx.1,h⟩).symm⟩
    · exact Or.inr ⟨x-3,⟨by linarith,by linarith [hx.2]⟩,(curve_at_lower ⟨by linarith,hx.2.le⟩).symm⟩
  · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · refine ⟨x+1,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
      rw [curve_at_top (by constructor <;> linarith [hx.1,hx.2] : x+1 ∈ Icc (0:ℝ) 2)]
      congr 1;ring
    · rcases lt_or_eq_of_le hx.2 with h|h
      · refine ⟨x+3,⟨by linarith [hx.1],by linarith⟩,?_⟩
        rw [curve_at_lower (by constructor <;> linarith [hx.1] : x+3 ∈ Icc (2:ℝ) 4)]
        congr 2;ring
      · subst x
        exact ⟨0,by norm_num,by rw [curve_at_top (by norm_num : (0:ℝ) ∈ Icc 0 2)];norm_num [neg_ends']⟩

theorem mono_glue {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : MonotoneOn f (Icc a b)) (k : MonotoneOn f (Icc b c)) :
    MonotoneOn f (Icc a c) := by
  intro x hx y hy hxy
  by_cases h₁ : y ≤ b
  · exact h ⟨hx.1,hxy.trans h₁⟩ ⟨hy.1,h₁⟩ hxy
  by_cases h₂ : b ≤ x
  · exact k ⟨h₂,hx.2⟩ ⟨h₂.trans hxy,hy.2⟩ hxy
  exact (h ⟨hx.1,by linarith⟩ ⟨hab,le_rfl⟩ (by linarith)).trans
    (k ⟨le_rfl,hbc⟩ ⟨by linarith,hy.2⟩ (by linarith))
theorem anti_glue {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : AntitoneOn f (Icc a b)) (k : AntitoneOn f (Icc b c)) :
    AntitoneOn f (Icc a c) := by
  have hm : MonotoneOn (fun x => -f x) (Icc a b) := fun _ hx _ hy hxy => neg_le_neg (h hx hy hxy)
  have km : MonotoneOn (fun x => -f x) (Icc b c) := fun _ hx _ hy hxy => neg_le_neg (k hx hy hxy)
  exact fun _ hx _ hy hxy => neg_le_neg_iff.mp (mono_glue hab hbc hm km hx hy hxy)
def radial (t x : ℝ) : ℝ := dist (curve t) (curve (t+x))
theorem travel {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) : UnimodalOn (radial t) 0 4 := by
  let s := t-1
  have hs : s ∈ Icc (-1:ℝ) 1 := ⟨by dsimp [s];linarith [ht.1],by dsimp [s];linarith [ht.2]⟩
  have first {x : ℝ} (hx : x ∈ Icc 0 (2-t)) :
      radial t x = dist (top s) (top (t+x-1)) := by
    rw [radial,curve_at_top ht,curve_at_top ⟨by linarith [ht.1,hx.1],by linarith [hx.2]⟩]
  have mid {x : ℝ} (hx : x ∈ Icc (2-t) (4-t)) :
      radial t x = dist (top s) (-top (t+x-3)) := by
    rw [radial,curve_at_top ht,curve_at_lower ⟨by linarith [hx.1],by linarith [hx.2]⟩]
  have last {x : ℝ} (hx : x ∈ Icc (4-t) 4) :
      radial t x = dist (top s) (top (t+x-5)) := by
    have hp : curve (t+x) = curve (t+x-4) := by convert period (t+x-4) using 2;ring
    rw [radial,curve_at_top ht,hp,curve_at_top ⟨by linarith [hx.1],by linarith [hx.2,ht.2]⟩]
    congr 2;ring
  have f : MonotoneOn (radial t) (Icc 0 (2-t)) := by
    intro x hx y hy hxy;rw [first hx,first hy]
    exact same_right hs ⟨by linarith [hx.1,ht.1],by linarith [hx.2]⟩
      ⟨by linarith [hy.1,ht.1],by linarith [hy.2]⟩ (by dsimp [s];linarith [hx.1]) (by linarith)
  have l : AntitoneOn (radial t) (Icc (4-t) 4) := by
    intro x hx y hy hxy;rw [last hx,last hy]
    exact same_left hs ⟨by linarith [hx.1],by linarith [hx.2,ht.2]⟩
      ⟨by linarith [hy.1],by linarith [hy.2,ht.2]⟩ (by linarith) (by dsimp [s];linarith [hy.2])
  by_cases h : 0 ≤ s
  · refine ⟨4-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,mono_glue (by linarith [ht.2]) (by linarith) f ?_,l⟩
    intro x hx y hy hxy;rw [mid hx,mid hy]
    exact (cross_orders hs ⟨by linarith [hx.1],by linarith [hx.2]⟩
      ⟨by linarith [hy.1],by linarith [hy.2]⟩ (by linarith)).1 h
  · refine ⟨2-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,f,anti_glue (by linarith) (by linarith [ht.1]) ?_ l⟩
    intro x hx y hy hxy;rw [mid hx,mid hy]
    exact (cross_orders hs ⟨by linarith [hx.1],by linarith [hx.2]⟩
      ⟨by linarith [hy.1],by linarith [hy.2]⟩ (by linarith)).2 (by linarith)
theorem lens_unimodal : IsUnimodalCurve lens := by
  refine ⟨curve,4,⟨by norm_num,curve_cont,period,curve_inj,curve_image⟩,?_⟩
  intro t
  have h : Function.Periodic radial 2 := by
    intro x;funext y
    rw [radial,radial,show x+2+y=x+y+2 by ring,half_period,half_period,dist_neg_neg]
  obtain ⟨r,hr,e⟩ := periodic_reduce (by norm_num : (0:ℝ)<2) h t
  change UnimodalOn (radial t) 0 4
  rw [e]
  exact travel ⟨hr.1,hr.2.le⟩
end LensGeometry
end

/-! Attainment of directional widths and the two axial width estimates. -/

noncomputable section
open Set Metric OMA.S_mo_231062
open scoped RealInnerProductSpace
namespace LensGeometry
theorem attained_width {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) (u : Plane) :
    ∃ x ∈ K, ∃ y ∈ K, width K u = ⟪x,u⟫ - ⟪y,u⟫ ∧
    (∀ a ∈ K, ∀ b ∈ K, ⟪a,u⟫ - ⟪b,u⟫ ≤ width K u) := by
  let f := fun x : Plane => ⟪x,u⟫
  have hc : Continuous f := continuous_id.inner continuous_const
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  obtain ⟨y,hy,hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  have sup : sSup (f '' K) = f x := by
    exact IsGreatest.csSup_eq ⟨⟨x,hx,rfl⟩,by rintro _ ⟨b,hb,rfl⟩;exact hmax hb⟩
  have inf : sInf (f '' K) = f y := by
    exact IsLeast.csInf_eq ⟨⟨y,hy,rfl⟩,by rintro _ ⟨b,hb,rfl⟩;exact hmin hb⟩
  have eq : width K u = f x - f y := by change sSup (f '' K)-sInf (f '' K) = _;rw [sup,inf]
  exact ⟨x,hx,y,hy,eq,fun a ha b hb => eq ▸ sub_le_sub (hmax ha) (hmin hb)⟩
theorem unit_width_bounds {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (u : sphere (0:Plane) 1) : 0 ≤ width K u ∧ width K u ≤ diam K := by
  obtain ⟨x,hx,y,hy,e,H⟩ := attained_width hK hne u
  have h := H x hx x hx
  have hu : ‖(u:Plane)‖ = 1 := by simp
  refine ⟨by simpa using h,?_⟩
  rw [e,← inner_sub_left]
  calc
    ⟪x-y,(u:Plane)⟫ ≤ ‖x-y‖*‖(u:Plane)‖ := real_inner_le_norm _ _
    _ = dist x y := by rw [hu,mul_one,dist_eq_norm]
    _ ≤ diam K := dist_le_diam_of_mem hK.isBounded hx hy
theorem axes_estimates : minWidth lens ≤ 2 ∧ 2*Real.sqrt 3 ≤ maxWidth lens := by
  let haxis : sphere (0:Plane) 1 := ⟨xy 1 0,by
    rw [mem_sphere,dist_zero_right]
    nlinarith only [xy_norm_sq 1 0,norm_nonneg (xy 1 0)]⟩
  let vaxis : sphere (0:Plane) 1 := ⟨up,by
    rw [mem_sphere,dist_zero_right];change ‖xy 0 1‖ = 1
    nlinarith only [xy_norm_sq 0 1,norm_nonneg (xy 0 1)]⟩
  have hn : lens.Nonempty := lens_interior.mono interior_subset
  have lb : BddBelow (range fun u : sphere (0:Plane) 1 => width lens u) :=
    ⟨0,by rintro _ ⟨u,rfl⟩;exact (unit_width_bounds lens_compact hn u).1⟩
  have ub : BddAbove (range fun u : sphere (0:Plane) 1 => width lens u) :=
    ⟨diam lens,by rintro _ ⟨u,rfl⟩;exact (unit_width_bounds lens_compact hn u).2⟩
  have minle : minWidth lens ≤ width lens vaxis := ciInf_le lb vaxis
  have maxle : width lens haxis ≤ maxWidth lens := le_ciSup ub haxis
  have hpm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : top t ∈ lens :=
    lens_closed.frontier_subset (top_mem t ht)
  obtain ⟨_,_,_,_,_,H⟩ := attained_width lens_compact hn haxis
  have hw := H (top 1) (hpm 1 (by norm_num)) (top (-1)) (hpm (-1) (by norm_num))
  change _ ≤ width lens (xy 1 0) at hw
  rw [top_plus_one,top_minus_one,xy_inner,xy_inner] at hw
  have hor : 2*Real.sqrt 3 ≤ maxWidth lens := by
    change width lens (xy 1 0) ≤ _ at maxle
    linarith only [hw,maxle]
  have heights (a : Plane) (ha : a ∈ lens) : -1 ≤ a 1 ∧ a 1 ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := ha
    change dist a (xy 0 1) ≤ 2 at h₁
    change dist a (xy 0 (-1)) ≤ 2 at h₂
    have lo := xy_dist_sq (a 0) (a 1) 0 1
    have hi := xy_dist_sq (a 0) (a 1) 0 (-1)
    rw [xy_repr] at lo hi
    have up2 := sq_le_sq₀ (dist_nonneg (x:=a) (y:=xy 0 1)) (by norm_num : (0:ℝ) ≤ 2)
    have down2 := sq_le_sq₀ (dist_nonneg (x:=a) (y:=xy 0 (-1))) (by norm_num : (0:ℝ) ≤ 2)
    constructor
    · nlinarith only [lo,sq_nonneg (a 0),up2.mpr h₁,sq_nonneg (a 1+1)]
    · nlinarith only [hi,sq_nonneg (a 0),down2.mpr h₂,sq_nonneg (a 1-1)]
  obtain ⟨x,hx,y,hy,E,_⟩ := attained_width lens_compact hn vaxis
  have vert (v : Plane) : ⟪v,(vaxis:Plane)⟫ = v 1 := by
    change ⟪v,xy 0 1⟫ = _
    nth_rw 1 [← xy_repr v];rw [xy_inner];ring
  rw [E,vert,vert] at minle
  have upper : minWidth lens ≤ 2 := by linarith [(heights x hx).2,(heights y hy).1]
  exact ⟨upper,hor⟩
theorem axes_width : ¬ maxWidth lens / Real.sqrt 2 ≤ minWidth lens := by
  obtain ⟨upper,hor⟩ := axes_estimates
  intro claimed
  have pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have bad := (div_le_iff₀ pos).mp (claimed.trans upper)
  have small := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ)<3)
  linarith
end LensGeometry
end

/-! Strict distance superlevels are connected. -/

noncomputable section
open Set Metric OMA.S_mo_231062
namespace LensGeometry
def LevelConnected (K : Set Plane) : Prop :=
  ∀ p ∈ frontier K, ∀ h : ℝ, IsPreconnected {x | x ∈ frontier K ∧ h < dist p x}
theorem connected_levels {K : Set Plane} (hk : IsUnimodalCurve K) : LevelConnected K := by
  obtain ⟨γ,T,⟨hT,hγ,hper,_,himg⟩,hu⟩ := hk
  intro p hp h
  obtain ⟨a,_,ha⟩ : p ∈ γ '' Ico 0 T := himg ▸ hp
  let G := fun s : ℝ => γ (a+s)
  let S := {s : ℝ | s ∈ Icc 0 T ∧ h < dist p (G s)}
  obtain ⟨m,hm,inc,dec⟩ := hu a
  have ord : S.OrdConnected := by
    constructor
    intro x hx y hy z hz
    refine ⟨⟨hx.1.1.trans hz.1,hz.2.trans hy.1.2⟩,?_⟩
    by_cases H : z ≤ m
    · have k := inc ⟨hx.1.1,hz.1.trans H⟩ ⟨hx.1.1.trans hz.1,H⟩ hz.1
      rw [ha] at k
      exact hx.2.trans_le k
    · have k := dec ⟨by linarith,hz.2.trans hy.1.2⟩ ⟨by linarith [hz.2],hy.1.2⟩ hz.2
      rw [ha] at k
      exact hy.2.trans_le k
  have cG : Continuous G := hγ.comp (continuous_const.add continuous_id)
  have image_eq : G '' S = {x | x ∈ frontier K ∧ h < dist p x} := by
    ext v
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨?_,ht.2⟩
      obtain ⟨r,hr,e⟩ := periodic_reduce hT hper (a+t)
      exact himg ▸ ⟨r,hr,e.symm⟩
    · intro hv
      obtain ⟨b,hb,hbv⟩ : v ∈ γ '' Ico 0 T := himg ▸ hv.1
      have hpG : Function.Periodic G T := by
        intro x; change γ (a+(x+T))=γ (a+x);rw [← add_assoc,hper]
      obtain ⟨r,hr,e⟩ := periodic_reduce hT hpG (b-a)
      have rg : G r = v := by
        rw [← e];change γ (a+(b-a))=v;convert hbv using 2;ring
      exact ⟨r,⟨⟨hr.1,hr.2.le⟩,rg ▸ hv.2⟩,rg⟩
  rw [← image_eq]
  exact ord.isPreconnected.image G cG.continuousOn

theorem xy_dist_le_l1 (x y X Y : ℝ) : dist (xy x y) (xy X Y) ≤ |x-X|+|y-Y| := by
  have h := xy_dist_sq x y X Y
  have p := mul_nonneg (abs_nonneg (x-X)) (abs_nonneg (y-Y))
  nlinarith only [h,p,sq_abs (x-X),sq_abs (y-Y),abs_nonneg (x-X),abs_nonneg (y-Y),
    dist_nonneg (x:=xy x y) (y:=xy X Y)]
theorem xy_vertical (x y z : ℝ) : dist (xy x y) (xy x z)=|y-z| := by
  have hh := xy_dist_sq x y x z
  nlinarith only [hh,sq_abs (y-z),abs_nonneg (y-z),dist_nonneg (x:=xy x y) (y:=xy x z)]
theorem xcont : Continuous (fun x : Plane => x 0) := PiLp.continuous_apply 2 _ _
theorem ycont : Continuous (fun x : Plane => x 1) := PiLp.continuous_apply 2 _ _
theorem top_slice_frontier {K : Set Plane} (closed : IsClosed K) {b : Plane} (hb : b ∈ K)
    (hmax : ∀ v ∈ K, v 0=b 0 → v 1 ≤ b 1) : b ∈ frontier K := by
  rw [frontier,closed.closure_eq]
  refine ⟨hb,?_⟩;intro h
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  let v := xy (b 0) (b 1 + ε/2)
  have hin : v ∈ ball b ε := by
    change dist (xy (b 0) (b 1+ε/2)) b < ε
    have eq := xy_vertical (b 0) (b 1+ε/2) (b 1)
    rw [xy_repr] at eq
    rw [eq,abs_of_nonneg (by linarith)]
    linarith
  have hh := hmax v (hball hin) rfl
  change b 1 + ε/2 ≤ b 1 at hh
  linarith
end LensGeometry
end

/-! A perpendicular supporting chord forces a disk bound on the boundary. -/

noncomputable section
open Set Metric
namespace LensGeometry
theorem slip_bound {K : Set Plane} (hc : IsCompact K) (hconv : Convex ℝ K)
    (levels : LevelConnected K) {w : ℝ} (hw : 0 ≤ w)
    (pK : xy 0 w ∈ K) (qF : xy 0 0 ∈ frontier K)
    (slab : ∀ x ∈ K, 0 ≤ x 1 ∧ x 1 ≤ w)
    {z : Plane} (hz : z ∈ frontier K) : dist (xy 0 w) z ≤ w := by
  by_contra! bad
  have zK : z ∈ K := hc.isClosed.frontier_subset hz
  have zx : z 0 ≠ 0 := by
    intro e
    have h : z=xy 0 (z 1) := by rw [← e,xy_repr]
    rw [h,xy_vertical,abs_of_nonneg (sub_nonneg.mpr (slab z zK).2)] at bad
    linarith [(slab z zK).1]
  let C := |z 0| + w + 1
  have cpos : 0 < C := by dsimp [C]; linarith [abs_nonneg (z 0)]
  let frac := min (1/2:ℝ) ((dist (xy 0 w) z-w)/(2*C))
  have lpos : 0 < frac := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have lone : frac ≤ 1 := (min_le_left _ _).trans (by norm_num : (1/2:ℝ) ≤ 1)
  have lsmall : frac * C < dist (xy 0 w) z - w := by
    have h : frac ≤ (dist (xy 0 w) z-w)/(2*C) := min_le_right _ _
    have hh := (le_div_iff₀ (by positivity : 0<2*C)).mp h
    nlinarith only [hh,bad]
  let δ := frac*(z 0)
  let a : Plane := (1-frac) • xy 0 w + frac • z
  have aK : a ∈ K := hconv pK zK (by linarith) lpos.le (by ring)
  have ax : a 0 = δ := by change (1-frac)*0+frac*(z 0)=_;dsimp [δ];ring
  have ay : a 1 = (1-frac)*w+frac*(z 1) := by rfl
  let S := K ∩ (fun x : Plane => x 0) ⁻¹' {δ}
  have aS : a ∈ S := ⟨aK,ax⟩
  have sc : IsCompact S := hc.inter_right (isClosed_singleton.preimage xcont)
  obtain ⟨b,hb,hmax⟩ := sc.exists_isMaxOn ⟨a,aS⟩ ycont.continuousOn
  have bx : b 0=δ := hb.2
  have by0 := (slab b hb.1).1
  have byw := (slab b hb.1).2
  have low : (1-frac)*w ≤ b 1 := by
    have H : a 1 ≤ b 1 := hmax aS
    rw [ay] at H
    linarith [mul_nonneg lpos.le (slab z zK).1]
  have bF : b ∈ frontier K := top_slice_frontier hc.isClosed hb.1 (fun v hv hvx =>
    hmax (show v∈S from ⟨hv,hvx.trans bx⟩))
  have bp : dist (xy 0 w) b ≤ frac*C := by
    calc
      dist (xy 0 w) b = dist (xy 0 w) (xy δ (b 1)) := by rw [← bx, xy_repr]
      _ ≤ |0-δ|+|w-b 1| := xy_dist_le_l1 _ _ _ _
      _ ≤ frac*C := by
        rw [zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr byw)]
        dsimp [δ,C];rw [abs_mul,abs_of_pos lpos]
        nlinarith only [low,lpos]
  have far : b 1 < dist b z := by
    linarith [dist_triangle (xy 0 w) b z]
  have nonzeroδ : δ ≠ 0 := mul_ne_zero lpos.ne' zx
  have neard : b 1 < dist b (xy 0 0) := by
    have eq := xy_dist_sq (b 0) (b 1) 0 0
    rw [xy_repr,bx] at eq
    nlinarith only [eq,sq_pos_of_ne_zero nonzeroδ,by0,dist_nonneg (x:=b) (y:=xy 0 0)]
  let A := {v : Plane | v ∈ frontier K ∧ b 1 < dist b v}
  have con : IsPreconnected A := levels b bF (b 1)
  have zA : z ∈ A := ⟨hz,far⟩
  have qA : xy 0 0 ∈ A := ⟨qF,neard⟩
  have pick : δ ∈ (fun v : Plane => v 0) '' A := by
    rcases lt_or_gt_of_ne zx with zn|zp
    · apply con.intermediate_value zA qA xcont.continuousOn
      change z 0 ≤ frac*(z 0) ∧ frac*(z 0) ≤ 0
      exact ⟨by nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lone) zn.le],
        mul_nonpos_of_nonneg_of_nonpos lpos.le zn.le⟩
    · apply con.intermediate_value qA zA xcont.continuousOn
      change 0 ≤ frac*(z 0) ∧ frac*(z 0) ≤ z 0
      exact ⟨mul_nonneg lpos.le zp.le,by nlinarith only [mul_nonneg (sub_nonneg.mpr lone) zp.le]⟩
  obtain ⟨v,hv,vx⟩ := pick
  change v 0=δ at vx
  have vK : v∈K := hc.isClosed.frontier_subset hv.1
  have vy : v 1 ≤ b 1 := hmax (show v∈S from ⟨vK,vx⟩)
  have vd : dist b v = b 1-v 1 := by
    calc
      dist b v = dist (xy δ (b 1)) (xy δ (v 1)) := by rw [← bx,xy_repr,show b 0=v 0 by rw [bx,vx],xy_repr]
      _ = _ := by rw [xy_vertical,abs_of_nonneg (sub_nonneg.mpr vy)]
  linarith [hv.2,(slab v vK).1]
end LensGeometry
end

/-! Transfer the slice argument to an arbitrary strip. -/

noncomputable section
open Set Metric
open scoped RealInnerProductSpace
namespace LensGeometry
theorem unit_coords (u : sphere (0:Plane) 1) : ((u:Plane) 0)^2+((u:Plane) 1)^2=1 := by
  have H := xy_norm_sq ((u:Plane) 0) ((u:Plane) 1)
  have h : ‖(u:Plane)‖=1 := by simp
  rw [xy_repr,h] at H
  linarith only [H]
def rect (u q x : Plane) : Plane :=
  xy ((x 0-q 0)*u 1-(x 1-q 1)*u 0) ((x 0-q 0)*u 0+(x 1-q 1)*u 1)
def unrect (u q x : Plane) : Plane :=
  xy (q 0+x 0*u 1+x 1*u 0) (q 1-x 0*u 0+x 1*u 1)
theorem frame_left (n : sphere (0:Plane) 1) (q x : Plane) :
    unrect n q (rect n q x) = x := by
  refine Eq.trans ?_ (xy_repr x)
  unfold unrect rect
  congr 1 <;> simp only [xy_zero,xy_one]
  · linear_combination (x 0-q 0)*unit_coords n
  · linear_combination (x 1-q 1)*unit_coords n
theorem frame_right (n : sphere (0:Plane) 1) (q x : Plane) :
    rect n q (unrect n q x) = x := by
  refine Eq.trans ?_ (xy_repr x)
  unfold unrect rect
  congr 1 <;> simp only [xy_zero,xy_one]
  · linear_combination (x 0)*unit_coords n
  · linear_combination (x 1)*unit_coords n
theorem frame_dist (n : sphere (0:Plane) 1) (q a b : Plane) :
    dist (rect n q a) (rect n q b) = dist a b := by
  have H := xy_dist_sq (a 0) (a 1) (b 0) (b 1)
  rw [xy_repr,xy_repr] at H
  have h : dist (rect n q a) (rect n q b)^2 = dist a b^2 := by
    rw [rect,rect,xy_dist_sq,H]
    linear_combination ((a 0-b 0)^2+(a 1-b 1)^2)*unit_coords n
  nlinarith only [h,dist_nonneg (x:=rect n q a) (y:=rect n q b),dist_nonneg (x:=a) (y:=b)]
def frame (n : sphere (0:Plane) 1) (q : Plane) : Plane ≃ᵢ Plane where
  toFun := rect n q
  invFun := unrect n q
  left_inv := frame_left n q
  right_inv := frame_right n q
  isometry_toFun := isometry_iff_dist_eq.mpr (frame_dist n q)

theorem level_image (F : Plane ≃ᵢ Plane) {K : Set Plane} (h : LevelConnected K) :
    LevelConnected (F '' K) := by
  have ef : F '' frontier K=frontier (F '' K) := F.toHomeomorph.image_frontier K
  intro p hp v
  obtain ⟨a,ha,rfl⟩ : p∈F '' frontier K := ef ▸ hp
  have eq : F '' {z | z∈frontier K ∧ v<dist a z} =
      {z | z∈frontier (F '' K) ∧ v<dist (F a) z} := by
    ext z;constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨ef ▸ ⟨y,hy.1,rfl⟩,by simpa only [F.dist_eq] using hy.2⟩
    · intro hz
      obtain ⟨y,hy,rfl⟩ : z∈F '' frontier K := ef ▸ hz.1
      exact ⟨y,⟨hy,by simpa only [F.dist_eq] using hz.2⟩,rfl⟩
  rw [← eq]
  exact (h a ha v).image F F.continuous.continuousOn

theorem frame_convex (n : sphere (0:Plane) 1) (q : Plane) {K : Set Plane} (hk : Convex ℝ K) :
    Convex ℝ (frame n q '' K) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb e
  refine ⟨a • x+b • y,hk hx hy ha hb e,?_⟩
  ext i;fin_cases i
  · change (a*x 0+b*y 0-q 0)*((n:Plane) 1)-(a*x 1+b*y 1-q 1)*((n:Plane) 0)=
      a*((x 0-q 0)*((n:Plane) 1)-(x 1-q 1)*((n:Plane) 0))+
      b*((y 0-q 0)*((n:Plane) 1)-(y 1-q 1)*((n:Plane) 0))
    linear_combination (q 0*((n:Plane) 1)-q 1*((n:Plane) 0))*e
  · change (a*x 0+b*y 0-q 0)*((n:Plane) 0)+(a*x 1+b*y 1-q 1)*((n:Plane) 1)=
      a*((x 0-q 0)*((n:Plane) 0)+(x 1-q 1)*((n:Plane) 1))+
      b*((y 0-q 0)*((n:Plane) 0)+(y 1-q 1)*((n:Plane) 1))
    linear_combination (q 0*((n:Plane) 0)+q 1*((n:Plane) 1))*e
theorem rect_y (u q x : Plane) : rect u q x 1 = ⟪x-q,u⟫ := by
  calc
    rect u q x 1 = (x 0-q 0)*u 0+(x 1-q 1)*u 1 := rfl
    _ = ⟪xy ((x-q) 0) ((x-q) 1),xy (u 0) (u 1)⟫ := (xy_inner _ _ _ _).symm
    _ = _ := by rw [xy_repr,xy_repr]
theorem bottom_at_zero {K : Set Plane} (hk : IsClosed K) (h0 : xy 0 0∈K)
    (lo : ∀ v∈K,0 ≤ v 1) : xy 0 0 ∈ frontier K := by
  rw [frontier,hk.closure_eq]
  refine ⟨h0,?_⟩;intro h
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hv : xy 0 (-ε/2) ∈ ball (xy 0 0) ε := by
    change dist _ _ < _
    rw [xy_vertical,sub_zero,abs_of_nonpos (by linarith)]
    linarith
  have neg := lo _ (hb hv)
  change 0 ≤ -ε/2 at neg
  linarith

theorem radius_from_chord {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    (hl : LevelConnected K) {w : ℝ} (hw : 0 ≤ w) (n : sphere (0:Plane) 1)
    {p q : Plane} (hp : p ∈ K) (hq : q ∈ K) (diff : p-q=w • (n:Plane))
    (slab : ∀ v∈K, 0 ≤ ⟪v-q,(n:Plane)⟫ ∧ ⟪v-q,(n:Plane)⟫ ≤ w)
    {z : Plane} (hz : z ∈ frontier K) : dist p z ≤ w := by
  let F := frame n q
  let S := F '' K
  have topid : F p=xy 0 w := by
    have h₀ := congrArg (fun v : Plane => v 0) diff
    have h₁ := congrArg (fun v : Plane => v 1) diff
    change p 0-q 0=w*((n:Plane) 0) at h₀;change p 1-q 1=w*((n:Plane) 1) at h₁
    change rect n q p = _
    unfold rect;rw [h₀,h₁]
    congr 1
    · ring
    · linear_combination w*unit_coords n
  have botid : F q=xy 0 0 := by change rect n q q=_;simp [rect]
  have se : ∀ v∈S,0 ≤ v 1 ∧ v 1 ≤ w := by
    rintro _ ⟨v,hv,rfl⟩;change 0 ≤ rect n q v 1 ∧ rect n q v 1 ≤ _;rw [rect_y];exact slab v hv
  have fs : IsCompact S := hk.image F.continuous
  have qF := bottom_at_zero fs.isClosed (botid ▸ (mem_image_of_mem F hq)) (fun v hv => (se v hv).1)
  have ef : F '' frontier K=frontier S := F.toHomeomorph.image_frontier K
  have h := slip_bound fs (frame_convex n q hc) (level_image F hl) hw (topid ▸ (mem_image_of_mem F hp))
    qF se (ef ▸ (mem_image_of_mem F hz))
  rwa [← topid,F.dist_eq] at h
end LensGeometry
end

/-! A minimum-width normal admits a full perpendicular chord by separation. -/

noncomputable section
open Set Metric OMA.S_mo_231062
open scoped RealInnerProductSpace Pointwise
namespace LensGeometry
theorem width_sub_bound {K : Set Plane} (hk : IsCompact K) (hn : K.Nonempty) (u v : Plane) :
    width K u - width K v ≤ diam K * dist u v := by
  obtain ⟨x,hx,y,hy,e,_⟩ := attained_width hk hn u
  obtain ⟨_,_,_,_,_,h⟩ := attained_width hk hn v
  have comp := h x hx y hy
  have eq : ⟪x-y,u-v⟫=⟪x,u⟫-⟪y,u⟫-(⟪x,v⟫-⟪y,v⟫) := by rw [inner_sub_right,inner_sub_left,inner_sub_left]
  have bord : ‖x-y‖ ≤ diam K := by
    rw [← dist_eq_norm];exact dist_le_diam_of_mem hk.isBounded hx hy
  calc
    width K u - width K v ≤ ⟪x-y,u-v⟫ := by rw [eq,e];linarith only [comp]
    _ ≤ ‖x-y‖*‖u-v‖ := real_inner_le_norm _ _
    _ ≤ diam K*dist u v := by rw [dist_eq_norm];exact mul_le_mul_of_nonneg_right bord (norm_nonneg _)
theorem width_cont {K : Set Plane} (hk : IsCompact K) (hn : K.Nonempty) : Continuous (width K) := by
  have H : LipschitzWith ⟨diam K,diam_nonneg⟩ (width K) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change |width K u-width K v| ≤ diam K*dist u v
    rw [abs_le]
    have lo := width_sub_bound hk hn v u
    rw [dist_comm v u] at lo
    exact ⟨by linarith, width_sub_bound hk hn u v⟩
  exact H.continuous

theorem shortest_support {K : Set Plane} (hk : IsCompact K) (hn : K.Nonempty) :
    ∃ u : sphere (0:Plane) 1, minWidth K = width K u ∧
    ∀ v : sphere (0:Plane) 1, width K u ≤ width K v := by
  have sne : (sphere (0:Plane) 1).Nonempty := by
    refine ⟨xy 1 0,?_⟩;rw [mem_sphere,dist_zero_right]
    nlinarith only [xy_norm_sq 1 0,norm_nonneg (xy 1 0)]
  obtain ⟨u,hu,H⟩ := (isCompact_sphere (0:Plane) 1).exists_isMinOn sne (width_cont hk hn).continuousOn
  have all (v : sphere (0:Plane) 1) : width K u ≤ width K v := H v.property
  have : Nonempty (sphere (0:Plane) 1) := ⟨⟨u,hu⟩⟩
  have lo : BddBelow (range (fun v : sphere (0:Plane) 1 => width K v)) :=
    ⟨0,by rintro _ ⟨v,rfl⟩;exact (unit_width_bounds hk hn v).1⟩
  exact ⟨⟨u,hu⟩,le_antisymm (ciInf_le lo ⟨u,hu⟩) (le_ciInf all),all⟩

theorem chord_at_shortest {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (n : sphere (0:Plane) 1) (smallest : ∀ v : sphere (0:Plane) 1, width K n ≤ width K v) :
    ∃ p ∈ K, ∃ q ∈ K, p-q=width K n • (n:Plane) := by
  let w := width K n
  have wnon : 0 ≤ w := (unit_width_bounds hk hn n).1
  have member : w • (n:Plane) ∈ K-K := by
    by_contra ne
    have compact : IsCompact (K-K) := by
      rw [sub_eq_add_neg]
      exact hk.add hk.neg
    obtain ⟨g,c,bound,sep⟩ := geometric_hahn_banach_closed_point (hc.sub hc) compact.isClosed ne
    let v := (InnerProductSpace.toDual ℝ Plane).symm g
    have rep (a : Plane) : ⟪a,v⟫ = g a := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
    obtain ⟨a,ha⟩ := hn
    have zmem : (0:Plane)∈K-K := ⟨a,ha,a,ha,sub_self _⟩
    have pos : 0 < g (w • (n:Plane)) := by have h := bound _ zmem;rw [map_zero] at h;linarith
    have vne : v ≠ 0 := by
      intro e
      have h := rep (w • (n:Plane));rw [e,inner_zero_right] at h
      linarith
    have nv := norm_pos_iff.mpr vne
    let d : sphere (0:Plane) 1 := ⟨‖v‖⁻¹ • v,by rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr nv.le),inv_mul_cancel₀ nv.ne']⟩
    obtain ⟨x,hx,y,hy,e,_⟩ := attained_width hk ⟨a,ha⟩ d
    have submem : x-y ∈ K-K := ⟨x,hx,y,hy,rfl⟩
    have h := bound _ submem
    have wd : width K d = ‖v‖⁻¹ * g (x-y) := by
      rw [e,← inner_sub_left]
      change ⟪x-y,‖v‖⁻¹ • v⟫=_
      rw [real_inner_smul_right,rep]
    have hs : w ≤ width K d := smallest d
    have h₁ : w*‖v‖ ≤ g (x-y) := by
      rw [wd,← div_eq_inv_mul] at hs
      exact (le_div_iff₀ nv).mp hs
    have hnorm : ‖(n:Plane)‖=1 := by simp
    have hv := real_inner_le_norm (n:Plane) v
    rw [hnorm,one_mul] at hv
    have h₂ : g (w • (n:Plane)) ≤ w*‖v‖ := by
      rw [← rep,real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left hv wnon
    linarith
  obtain ⟨p,hp,q,hq,e⟩ := member
  exact ⟨p,hp,q,hq,e⟩
end LensGeometry
end

/-! The universal bound and equality for the lens. -/

noncomputable section
open Set Metric OMA.S_mo_231062
open scoped RealInnerProductSpace Pointwise
namespace LensGeometry

theorem extremum_frontier {K : Set Plane} (hk : IsClosed K) (u : sphere (0:Plane) 1)
    {x : Plane} (hx : x∈K) (maxim : ∀ y∈K, ⟪y,(u:Plane)⟫ ≤ ⟪x,(u:Plane)⟫) :
    x ∈ frontier K := by
  rw [frontier,hk.closure_eq]
  refine ⟨hx,?_⟩
  intro hi
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let v : Plane := x+(ε/2) • (u:Plane)
  have un : ‖(u:Plane)‖=1 := by simp
  have hn : v∈ball x ε := by
    change dist (x+(ε/2) • (u:Plane)) x < ε
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity),un,mul_one]
    linarith
  have H := maxim v (hball hn)
  change ⟪x+(ε/2) • (u:Plane),(u:Plane)⟫ ≤ _ at H
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,un] at H
  linarith

theorem sharp_width {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    (hn : K.Nonempty) (hu : IsUnimodalCurve K) : maxWidth K / Real.sqrt 3 ≤ minWidth K := by
  obtain ⟨n,minimal,smallest⟩ := shortest_support hk hn
  let w := width K n
  have hw : 0 ≤ w := (unit_width_bounds hk hn n).1
  obtain ⟨p,hp,q,hq,diff⟩ := chord_at_shortest hk hc hn n smallest
  change p-q=w • (n:Plane) at diff
  have un : ‖(n:Plane)‖=1 := by simp
  have pitch : ⟪p,(n:Plane)⟫-⟪q,(n:Plane)⟫ = w := by
    rw [←inner_sub_left,diff,real_inner_smul_left,real_inner_self_eq_norm_sq,un];ring
  obtain ⟨_,_,_,_,_,H⟩ := attained_width hk hn n
  have slab (v : Plane) (hv : v∈K) : 0 ≤ ⟪v-q,(n:Plane)⟫ ∧ ⟪v-q,(n:Plane)⟫ ≤ w := by
    have h₁ : ⟪p,(n:Plane)⟫-⟪v,(n:Plane)⟫ ≤ w := H p hp v hv
    rw [inner_sub_left]
    exact ⟨by linarith,H v hv q hq⟩
  let nn : sphere (0:Plane) 1 := ⟨-(n:Plane),by simp⟩
  have diff' : q-p=w • (nn:Plane) := by
    change q-p=w • (-(n:Plane))
    rw [smul_neg,←diff,neg_sub]
  have slab' (v : Plane) (hv : v∈K) : 0 ≤ ⟪v-p,(nn:Plane)⟫ ∧ ⟪v-p,(nn:Plane)⟫ ≤ w := by
    obtain ⟨lo,hi⟩ := slab v hv
    rw [inner_sub_left] at lo hi
    change 0 ≤ ⟪v-p,-(n:Plane)⟫ ∧ ⟪v-p,-(n:Plane)⟫ ≤ w
    rw [inner_neg_right,inner_sub_left]
    constructor <;> linarith
  have widthdist : dist p q=w := by
    rw [dist_eq_norm,diff,norm_smul,Real.norm_of_nonneg hw,un,mul_one]
  have circ {z : Plane} (hz : z∈frontier K) :
      dist z (midpoint ℝ p q) ≤ Real.sqrt 3*w/2 := by
    have lp := radius_from_chord hk hc (connected_levels hu) hw n hp hq diff slab hz
    have lq := radius_from_chord hk hc (connected_levels hu) hw nn hq hp diff' slab' hz
    rw [dist_comm p z] at lp
    rw [dist_comm q z] at lq
    have sp := (sq_le_sq₀ dist_nonneg hw).mpr lp
    have sq := (sq_le_sq₀ dist_nonneg hw).mpr lq
    have ap := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z p q
    rw [widthdist] at ap
    apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ Real.sqrt 3*w/2)).mp
    rw [div_pow,mul_pow,root_sq]
    linarith only [sp,sq,ap]
  rw [minimal]
  apply (div_le_iff₀ root_pos).mpr
  change maxWidth K ≤ w*Real.sqrt 3
  have : Nonempty (sphere (0:Plane) 1) := ⟨n⟩
  apply ciSup_le
  intro u
  obtain ⟨x,hx,y,hy,E,F⟩ := attained_width hk hn u
  have xf : x∈frontier K := by
    apply extremum_frontier hk.isClosed u hx
    intro v hv
    have h := F v hv y hy;rw [E] at h;linarith only [h]
  let opposite : sphere (0:Plane) 1 := ⟨-(u:Plane),by simp⟩
  have yf : y∈frontier K := by
    apply extremum_frontier hk.isClosed opposite hy
    intro v hv
    have h := F x hx v hv;rw [E] at h
    change ⟪v,-(u:Plane)⟫ ≤ ⟪y,-(u:Plane)⟫
    rw [inner_neg_right,inner_neg_right];linarith only [h]
  have tr := dist_triangle x (midpoint ℝ p q) y
  rw [dist_comm (midpoint ℝ p q) y] at tr
  have ds : dist x y ≤ w*Real.sqrt 3 := by linarith only [tr,circ xf,circ yf]
  rw [E,←inner_sub_left]
  calc
    ⟪x-y,(u:Plane)⟫ ≤ ‖x-y‖*‖(u:Plane)‖ := real_inner_le_norm _ _
    _ = dist x y := by simp [dist_eq_norm]
    _ ≤ _ := ds

theorem lens_widths_exact : minWidth lens=2 ∧ maxWidth lens=2*Real.sqrt 3 := by
  obtain ⟨lo,hi⟩ := axes_estimates
  have h := (div_le_iff₀ root_pos).mp (sharp_width lens_compact lens_convex
    (lens_interior.mono interior_subset) lens_unimodal)
  have min_ge := le_of_mul_le_mul_right (hi.trans h) root_pos
  have e : minWidth lens=2 := le_antisymm lo min_ge
  rw [e] at h
  exact ⟨e,le_antisymm h hi⟩
end LensGeometry
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231062.main) := by
  intro h
  exact LensGeometry.axes_width (h _ LensGeometry.lens_compact LensGeometry.lens_convex
    LensGeometry.lens_interior LensGeometry.lens_unimodal)
