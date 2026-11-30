import OMAStatements.S_mo_514729
import Mathlib

/-!
# Entropy concavity for weighted Bernoulli sums with separable additive relations

The conjecture asks whether the Shannon entropy of the sum of independent weighted coins is concave in their common bias. This file gives an end-to-end Lean proof for an infinite class with no bound on the number of coins or additive relations. In every block, assume that all nontrivial equalities between subset sums reduce, after cancelling common coordinates, to a single pair of disjoint nonempty sides up to reversal. Collision-free blocks are allowed. If the total uniquely determines the separate block totals, the entropy is concave on the entire closed bias interval. This applies to the exact recursive distribution in the registered statement.

For example, take weights 1, 2, 4, ..., 2^(r-1), 2^r-1 for any r≥2. The only ambiguous sum is the last weight, which can also be made using all the earlier ones. One can combine arbitrarily many such blocks by scaling each successive block by more than the sum of the preceding weights; integer division and remainder then separate their totals. Thus blocks can have unequal sides of unbounded size and the whole list can contain arbitrarily many independent collisions.

The key estimate bounds the entropy loss when two complementary Bernoulli outcomes with probabilities A and B merge. On 0<p<1 its second derivative is at least −(r+s)/(p(1−p)), where r,s are the two side sizes. The estimate controls the logarithms by the geometric mean of A and B. Continuity gives both endpoints. Spectator coins add binary entropy and uniquely decodable independent blocks add their entropies exactly.

H1 (single-block concavity) is proved unconditionally. H2 asks only about the remaining registered profiles that admit no such partition. Every candidate partition and its subset sums are finite; empty blocks can be removed. The reduction proves both that H2 suffices and that the original global conjecture implies H2. The general overlapping case remains open.

Prior work: the original MathOverflow question treats the three-weight case, including 1+2=3 (https://mathoverflow.net/questions/514729/). R1 by @manolosake reduces to derivative inequalities (https://github.com/lefttosolve2/open-math-agents/pull/121689). R2 by @SantaDemolisher proves reflection and reduces to bounded finite representatives (https://github.com/lefttosolve2/open-math-agents/pull/161535). That contributor's companion also gives a stronger written result for comparison spaces of rank at most two, a sharper single-relation estimate, and discusses independence for disjoint supports (https://github.com/SantaDemolisher/open-math-agents/blob/ed31f927ab915d4b11b71ed5be8a202e37358b7f/research/bernoulli-entropy/seven/Rank-two-entropy.txt). Their finite certificates cover seven positive weights. We claim the end-to-end Lean verification of the single-relation case and arbitrary uniquely decodable products in the exact catalog recurrence. The mathematical single-relation concavity result was already known.
-/

namespace OMA.BernoulliCollisions

/-- A logarithmic estimate for the information lost when two atoms coincide. -/
theorem log_one_add_square (t : ℝ) (ht : 0 ≤ t) : Real.log (1 + t^2) ≤ t := by
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  have h := Real.sum_le_exp_of_nonneg ht 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [mul_nonneg ht (sq_nonneg (2*t-3)), sq_nonneg t]

theorem weighted_log_ratio (a b d : ℝ) (ha : 0 < a) (_hb : 0 < b) (hd : 0 ≤ d)
    (root : d^2 = a*b) : a * Real.log ((a+b)/a) ≤ d := by
  have eq : (a+b)/a = 1 + (d/a)^2 := by field_simp; nlinarith
  rw [eq]
  have h := mul_le_mul_of_nonneg_left (log_one_add_square (d/a) (by positivity)) ha.le
  exact h.trans_eq (by field_simp)

private noncomputable def atomCurvature (a a' a'' : ℝ) : ℝ := a''*(Real.log a+1)+(a')^2/a

theorem merge_identity (a b x y v w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    atomCurvature (a+b) (x+y) (v+w) - atomCurvature a x v - atomCurvature b y w =
      v*Real.log ((a+b)/a)+w*Real.log ((a+b)/b)-
      a*b/(a+b)*(x/a-y/b)^2 := by
  rw [Real.log_div (by positivity) ha.ne', Real.log_div (by positivity) hb.ne']
  unfold atomCurvature
  field_simp
  ring

theorem merge_curvature_lower (a b x y v w g h d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (root : d^2=a*b)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hv : -a*g ≤ v) (hw : -b*h ≤ w) :
    -(g+h)*d-d/2*(x/a-y/b)^2 ≤
      atomCurvature (a+b) (x+y) (v+w) - atomCurvature a x v - atomCurvature b y w := by
  have logA := weighted_log_ratio a b d ha hb hd root
  have logB := weighted_log_ratio b a d hb ha hd (by rw [mul_comm b a];exact root)
  rw [add_comm b a] at logB
  have pa : 0 ≤ Real.log ((a+b)/a) := Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
  have pb : 0 ≤ Real.log ((a+b)/b) := Real.log_nonneg ((le_div_iff₀ hb).mpr (by linarith))
  have da : -g*d ≤ v*Real.log ((a+b)/a) := by
    nlinarith [mul_le_mul_of_nonneg_left logA hg, mul_le_mul_of_nonneg_right hv pa]
  have db : -h*d ≤ w*Real.log ((a+b)/b) := by
    nlinarith [mul_le_mul_of_nonneg_left logB hh, mul_le_mul_of_nonneg_right hw pb]
  have am : 2*d ≤ a+b := by nlinarith [sq_nonneg (a-b), sq_nonneg (a+b-2*d)]
  have small : a*b/(a+b) ≤ d/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left am hd]
  rw [merge_identity _ _ _ _ _ _ ha hb]
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (x/a-y/b))]

end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions

private noncomputable def massLog (a : ℝ → ℝ) (x : ℝ) : ℝ := a x * Real.log (a x)

theorem positive_atom_second {a : ℝ → ℝ} {x x' x'' : ℝ} (ha : ContDiff ℝ 2 a)
    (hx : 0 < a x) (first : HasDerivAt a x' x) (second : HasDerivAt (deriv a) x'' x) :
    deriv (deriv (massLog a)) x = atomCurvature (a x) x' x'' := by
  have near : ∀ᶠ y in nhds x, deriv (massLog a) y = deriv a y * (Real.log (a y)+1) := by
    filter_upwards [(ha.continuous.continuousAt (x:=x)).eventually (lt_mem_nhds hx)] with y hy
    have dy := (ha.differentiable (by norm_num) y).hasDerivAt
    have d := dy.mul (dy.log hy.ne')
    change deriv (fun t => a t * Real.log (a t)) y = _
    exact d.deriv.trans (by field_simp [hy.ne'])
  have dy := second.mul ((first.log hx.ne').add_const 1)
  rw [Filter.EventuallyEq.deriv_eq near]
  exact dy.deriv.trans (by rw [first.deriv]; unfold atomCurvature; ring)

end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions

/-- Uniform bound for the geometric mean of complementary Bernoulli atoms.
The two mandatory coordinates are separated from the remaining m. -/
theorem bias_geometric_mean {p q d : ℝ} (hp : 0 < p) (hq : 0 < q) (sum : p+q=1)
    (m : ℕ) (_hd : 0 ≤ d) (root : d^2=(p*q)^(m+2)) :
    d*(2:ℝ)^m ≤ p*q := by
  have quarter : (p*q)*4 ≤ 1 := by nlinarith [sq_nonneg (p-q)]
  have bound : ((p*q)*4)^m ≤ 1 := pow_le_one₀ (by positivity) quarter
  have sqr : (d*(2:ℝ)^m)^2 ≤ (p*q)^2 := by
    calc
      (d*(2:ℝ)^m)^2 = (p*q)^2 * ((p*q)*4)^m := by
        rw [mul_pow d, root, pow_add, mul_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul]
        norm_num
        ring
      _ ≤ (p*q)^2 := by nlinarith [mul_le_mul_of_nonneg_left bound (sq_nonneg (p*q))]
  nlinarith [show 0 ≤ d*(2:ℝ)^m by positivity, show 0 < p*q by positivity,
    sq_nonneg (d*(2:ℝ)^m-p*q)]

theorem imbalance_allowance (t : ℕ) :
    (t:ℝ)+2+(t:ℝ)^2/2 ≤ ((t:ℝ)+2)*2^t := by
  have growth : (t:ℝ)+1 ≤ 2^t := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [show (0:ℝ) ≤ t by positivity]
  nlinarith [mul_le_mul_of_nonneg_left growth (show 0 ≤ (t:ℝ)+2 by positivity),
    sq_nonneg (t:ℝ), show (0:ℝ) ≤ t by positivity]

/-- Relative curvature loads of a complementary pair of product atoms. -/
theorem single_relation_allowance {p q d : ℝ} (hp : 0 < p) (hq : 0 < q) (sum : p+q=1)
    (t : ℕ) (hd : 0 ≤ d) (root : d^2=(p*q)^(t+2))
    {z : ℝ} (imbalance : z^2 ≤ (t:ℝ)^2) :
    d*((t+2:ℝ)*(p^2+q^2)+z^2/2) ≤ (t+2:ℝ)*(p*q) := by
  have H := bias_geometric_mean hp hq sum t hd root
  have total : p^2+q^2 ≤ 1 := by nlinarith [mul_nonneg hp.le hq.le, sq_nonneg (p+q-1)]
  calc
    _ ≤ d*((t:ℝ)+2+(t:ℝ)^2/2) := by
      apply mul_le_mul_of_nonneg_left _ hd
      nlinarith [mul_le_mul_of_nonneg_left total (show 0 ≤ (t:ℝ)+2 by positivity)]
    _ ≤ d*(((t:ℝ)+2)*2^t) := mul_le_mul_of_nonneg_left (imbalance_allowance t) hd
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left H (show 0 ≤ (t:ℝ)+2 by positivity)]
end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions

private def atom (r s : ℕ) (p : ℝ) : ℝ := p^r*(1-p)^s
private noncomputable def score (r s : ℕ) (p : ℝ) : ℝ := r/p-s/(1-p)
private noncomputable def cost (r s : ℕ) (p : ℝ) : ℝ := r/p^2+s/(1-p)^2

theorem power_index (x : ℝ) (hx : x ≠ 0) (r : ℕ) :
    (r:ℝ)*x^(r-1) = x^r*(r/x) := by
  cases r with
  | zero => simp
  | succ r => simp only [Nat.succ_sub_one, pow_succ]; field_simp

theorem atom_first (r s : ℕ) {p : ℝ} (hp : 0 < p) (hq : 0 < 1-p) :
    HasDerivAt (atom r s) (atom r s p*score r s p) p := by
  have h1 := (hasDerivAt_id p).pow r
  have h2 := ((hasDerivAt_id p).const_sub 1).pow s
  apply (h1.mul h2).congr_deriv
  simp only [id_eq, Pi.pow_apply, mul_one]
  unfold atom score
  rw [power_index p hp.ne' r, power_index (1-p) hq.ne' s]
  ring

theorem score_first (r s : ℕ) {p : ℝ} (hp : 0 < p) (hq : 0 < 1-p) :
    HasDerivAt (score r s) (-(cost r s p)) p := by
  have h1 := (hasDerivAt_const p (r:ℝ)).div (hasDerivAt_id p) hp.ne'
  have h2 := (hasDerivAt_const p (s:ℝ)).div ((hasDerivAt_id p).const_sub 1) hq.ne'
  apply (h1.sub h2).congr_deriv
  simp [cost]
  ring

theorem atom_second (r s : ℕ) {p : ℝ} (hp : 0 < p) (hq : 0 < 1-p) :
    HasDerivAt (deriv (atom r s)) (atom r s p*((score r s p)^2-cost r s p)) p := by
  have first := atom_first r s hp hq
  have h := first.mul (score_first r s hp hq)
  have near : deriv (atom r s) =ᶠ[nhds p] (fun y => atom r s y*score r s y) := by
    filter_upwards [lt_mem_nhds hp, gt_mem_nhds (show p<1 by linarith)] with y hy hz
    exact (atom_first r s hy (by linarith)).deriv
  apply (h.congr_of_eventuallyEq near).congr_deriv
  ring

theorem atom_jet (r s : ℕ) {p : ℝ} (hp : 0 < p) (hq : 0 < 1-p) :
    deriv (deriv (massLog (atom r s))) p =
      atomCurvature (atom r s p) (atom r s p*score r s p)
        (atom r s p*((score r s p)^2-cost r s p)) := by
  apply positive_atom_second _ _ (atom_first r s hp hq) (atom_second r s hp hq)
  · unfold atom
    fun_prop
  · unfold atom
    positivity

end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions

/-- The two colliding outcomes choose complementary nonempty groups of weights. -/
theorem complementary_loss_lower (i j : ℕ) {p : ℝ} (hp : 0 < p) (hq : 0 < 1-p) :
    let A := atom (i+1) (j+1) p
    let B := atom (j+1) (i+1) p
    let x := A*score (i+1) (j+1) p
    let y := B*score (j+1) (i+1) p
    let v := A*((score (i+1) (j+1) p)^2-cost (i+1) (j+1) p)
    let w := B*((score (j+1) (i+1) p)^2-cost (j+1) (i+1) p)
    (-((i:ℝ)+j+2)/(p*(1-p))) ≤
      atomCurvature (A+B) (x+y) (v+w) - atomCurvature A x v - atomCurvature B y w := by
  dsimp only
  let r := i+1
  let s := j+1
  let A := atom r s p
  let B := atom s r p
  let u := p*(1-p)
  let D := Real.sqrt (A*B)
  have a : 0 < A := by dsimp [A,atom]; positivity
  have b : 0 < B := by dsimp [B,atom]; positivity
  have hu : 0 < u := mul_pos hp hq
  have pos : 0 ≤ D := Real.sqrt_nonneg _
  have root : D^2=A*B := Real.sq_sqrt (by positivity)
  have prod : A*B=u^(i+j+2) := by
    dsimp [A,B,atom,r,s,u]
    simp only [pow_add, pow_succ, mul_pow]
    ring
  have imb : ((i:ℝ)-j)^2 ≤ ((i+j:ℕ):ℝ)^2 := by push_cast; nlinarith [show (0:ℝ) ≤ i*j by positivity]
  have small := single_relation_allowance hp hq (by ring) (i+j) pos (root.trans prod) imb
  push_cast at small
  let g := cost r s p
  let h := cost s r p
  let a₁ := score r s p
  let b₁ := score s r p
  have h₁ : 0 ≤ g := by dsimp [g,cost];positivity
  have h₂ : 0 ≤ h := by dsimp [h,cost];positivity
  have low := merge_curvature_lower A B (A*a₁) (B*b₁) (A*(a₁^2-g))
    (B*(b₁^2-h)) g h D a b pos root h₁ h₂ (by nlinarith [mul_nonneg a.le (sq_nonneg a₁)])
    (by nlinarith [mul_nonneg b.le (sq_nonneg b₁)])
  refine le_trans ?_ low
  simp only [mul_div_cancel_left₀ _ a.ne', mul_div_cancel_left₀ _ b.ne']
  have cost_eq : (g+h)*u^2=((i:ℝ)+j+2)*(p^2+(1-p)^2) := by
    dsimp [g,h,u,cost,r,s]
    push_cast
    field_simp
    ring
  have dist_eq : (a₁-b₁)*u=(i:ℝ)-j := by
    dsimp [a₁,b₁,score,u,r,s]
    push_cast
    field_simp
    ring
  have dist_sq := congrArg (fun z : ℝ => z^2) dist_eq
  simp only [mul_pow] at dist_sq
  change -((i:ℝ)+j+2)/u ≤ _
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hu)).mp
  have cut : -((i:ℝ)+j+2)/u*u^2 = -((i:ℝ)+j+2)*u := by field_simp
  rw [cut]
  calc
    _ ≤ -D*(((i:ℝ)+j+2)*(p^2+(1-p)^2)+((i:ℝ)-j)^2/2) := by linarith
    _ = _ := by rw [← cost_eq,← dist_sq];ring
end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions
open Set

private noncomputable def oneLoss (r s : ℕ) : ℝ → ℝ :=
  massLog (atom r s + atom s r) - massLog (atom r s) - massLog (atom s r)

private noncomputable def mergedEntropy (r s : ℕ) : ℝ → ℝ :=
  (fun p => ((r+s:ℕ):ℝ)*Real.binEntropy p) - oneLoss r s

theorem smooth_atom (r s : ℕ) : ContDiff ℝ 2 (atom r s) := by unfold atom; fun_prop

theorem smooth_massLog {f : ℝ → ℝ} {p : ℝ} (hf : ContDiff ℝ 2 f) (pos : 0 < f p) :
    ContDiffAt ℝ 2 (massLog f) p := hf.contDiffAt.mul (hf.contDiffAt.log pos.ne')

theorem continuous_massLog {f : ℝ → ℝ} (hf : Continuous f) : Continuous (massLog f) :=
  Real.continuous_mul_log.comp hf

theorem merged_continuous (r s : ℕ) : Continuous (mergedEntropy r s) := by
  have a := (smooth_atom r s).continuous
  have b := (smooth_atom s r).continuous
  exact (continuous_const.mul Real.binEntropy_continuous).sub
    (((continuous_massLog (a.add b)).sub (continuous_massLog a)).sub (continuous_massLog b))

theorem interior_smooth (r s : ℕ) {p : ℝ} (hp : 0 < p) (hq : 0 < 1-p) :
    ContDiffAt ℝ 2 (mergedEntropy r s) p := by
  have a : 0 < atom r s p := by dsimp [atom]; positivity
  have b : 0 < atom s r p := by dsimp [atom]; positivity
  have hbin : ContDiffAt ℝ 2 Real.binEntropy p := by
    unfold Real.binEntropy
    fun_prop (disch := first | positivity | assumption)
  exact (contDiffAt_const.mul hbin).sub
    (((smooth_massLog ((smooth_atom r s).add (smooth_atom s r)) (add_pos a b)).sub
      (smooth_massLog (smooth_atom r s) a)).sub (smooth_massLog (smooth_atom s r) b))

theorem oneLoss_curvature (r s : ℕ) {p : ℝ} (hp : 0 < p) (hq : 0 < 1-p) :
    let A := atom r s p
    let B := atom s r p
    let x := A*score r s p
    let y := B*score s r p
    let v := A*((score r s p)^2-cost r s p)
    let w := B*((score s r p)^2-cost s r p)
    iteratedDeriv 2 (oneLoss r s) p =
      atomCurvature (A+B) (x+y) (v+w) - atomCurvature A x v - atomCurvature B y w := by
  have a : 0 < atom r s p := by dsimp [atom]; positivity
  have b : 0 < atom s r p := by dsimp [atom]; positivity
  have ca := smooth_massLog (smooth_atom r s) a
  have cb := smooth_massLog (smooth_atom s r) b
  have ab := (smooth_atom r s).add (smooth_atom s r)
  have cab := smooth_massLog ab (add_pos a b)
  have sum_first := (atom_first r s hp hq).add (atom_first s r hp hq)
  have sum_second := (atom_second r s hp hq).add (atom_second s r hp hq)
  have deriv_add_eq : deriv (atom r s + atom s r) = deriv (atom r s) + deriv (atom s r) := by
    ext x
    exact deriv_add ((smooth_atom r s).differentiable (by norm_num) x)
      ((smooth_atom s r).differentiable (by norm_num) x)
  rw [← deriv_add_eq] at sum_second
  have sum_jet := positive_atom_second ab (add_pos a b) sum_first sum_second
  dsimp only
  let AB := massLog (atom r s + atom s r)
  let A := massLog (atom r s)
  let B := massLog (atom s r)
  calc
    _ = iteratedDeriv 2 (AB-A) p - iteratedDeriv 2 B p := iteratedDeriv_sub (cab.sub ca) cb
    _ = iteratedDeriv 2 AB p - iteratedDeriv 2 A p - iteratedDeriv 2 B p :=
      congrArg (fun t => t - iteratedDeriv 2 B p) (iteratedDeriv_sub cab ca)
    _ = _ := by
      simp only [iteratedDeriv_eq_iterate]
      change deriv (deriv AB) p - deriv (deriv A) p - deriv (deriv B) p = _
      exact congrArg₂ (· - ·) (congrArg₂ (· - ·) sum_jet (atom_jet r s hp hq)) (atom_jet s r hp hq)

theorem single_relation_concave (i j : ℕ) :
    ConcaveOn ℝ (Icc 0 1) (mergedEntropy (i+1) (j+1)) := by
  let r := i+1
  let s := j+1
  let f := mergedEntropy r s
  have smooth (p : ℝ) (hp : p ∈ interior (Icc (0:ℝ) 1)) : ContDiffAt ℝ 2 f p := by
    rw [interior_Icc] at hp
    exact interior_smooth r s hp.1 (sub_pos.mpr hp.2)
  apply concaveOn_of_deriv2_nonpos (convex_Icc ..) (merged_continuous r s).continuousOn
  · exact fun p hp => ((smooth p hp).differentiableAt (by norm_num)).differentiableWithinAt
  · intro p hp
    exact ((smooth p hp).derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num) |>.differentiableWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have hp0 : 0 < p := hp.1
    have hq : 0 < 1-p := sub_pos.mpr hp.2
    have posA : 0 < atom r s p := by dsimp [atom]; positivity
    have posB : 0 < atom s r p := by dsimp [atom]; positivity
    have cA := smooth_massLog (smooth_atom r s) posA
    have cB := smooth_massLog (smooth_atom s r) posB
    have cAB := smooth_massLog ((smooth_atom r s).add (smooth_atom s r)) (add_pos posA posB)
    have hbin : ContDiffAt ℝ 2 Real.binEntropy p := by
      unfold Real.binEntropy; fun_prop (disch := first | positivity | exact hp.1.ne' | exact hq.ne')
    have low := complementary_loss_lower i j hp.1 hq
    have main : iteratedDeriv 2 f p = ((r+s:ℕ):ℝ)*(-1/(p*(1-p))) - iteratedDeriv 2 (oneLoss r s) p := by
      let b := fun p => ((r+s:ℕ):ℝ)*Real.binEntropy p
      calc
        _ = iteratedDeriv 2 b p - iteratedDeriv 2 (oneLoss r s) p :=
          iteratedDeriv_sub (contDiffAt_const.mul hbin) ((cAB.sub cA).sub cB)
        _ = _ := by
          have m : iteratedDeriv 2 b p = ((r+s:ℕ):ℝ)*iteratedDeriv 2 Real.binEntropy p :=
            iteratedDeriv_const_mul _ hbin
          rw [m,iteratedDeriv_eq_iterate, Real.deriv2_binEntropy]
    rw [← iteratedDeriv_eq_iterate]
    change iteratedDeriv 2 f p ≤ 0
    rw [main,oneLoss_curvature r s hp.1 hq]
    dsimp [r,s] at *
    push_cast
    convert sub_nonpos.mpr low using 1
    ring
end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions
open Finset
variable {I : Type*} [DecidableEq I]

private def probability (U S : Finset I) (p : ℝ) : ℝ := ∏ i ∈ U, if i ∈ S then 1-p else p

theorem prob_skip {U S : Finset I} {i : I} (new : i ∉ U) (sub : S ⊆ U) (p : ℝ) :
    probability (insert i U) S p = p * probability U S p := by
  simp [probability, prod_insert new, notMem_mono sub new]

theorem prob_take {U S : Finset I} {i : I} (new : i ∉ U) (p : ℝ) :
    probability (insert i U) (insert i S) p = (1-p)*probability U S p := by
  simp only [probability, prod_insert new, mem_insert, true_or, if_true]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [(ne_of_mem_of_not_mem hj new)]

theorem prob_sum (U : Finset I) (p : ℝ) : ∑ S ∈ U.powerset, probability U S p = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [probability]
  | insert i U new ih =>
    rw [sum_powerset_insert new]
    calc
      _ = (∑ S ∈ U.powerset, p*probability U S p) +
          ∑ S ∈ U.powerset, (1-p)*probability U S p := by
        congr 1
        · exact sum_congr rfl (fun S hS => prob_skip new (mem_powerset.mp hS) p)
        · exact sum_congr rfl (fun S _ => prob_take new p)
      _ = 1 := by simp [←mul_sum,ih]

theorem cube_entropy (U : Finset I) (p : ℝ) :
    ∑ S ∈ U.powerset, Real.negMulLog (probability U S p) = (U.card:ℝ)*Real.binEntropy p := by
  induction U using Finset.induction_on with
  | empty => simp [probability,Real.negMulLog]
  | insert i U new ih =>
    rw [sum_powerset_insert new,card_insert_of_notMem new, Nat.cast_add, Nat.cast_one]
    have term : ∀ S ∈ U.powerset, Real.negMulLog (probability (insert i U) S p) +
        Real.negMulLog (probability (insert i U) (insert i S) p) =
        probability U S p * Real.binEntropy p + Real.negMulLog (probability U S p) := by
      intro S hS
      rw [prob_skip new (mem_powerset.mp hS),prob_take new,Real.negMulLog_mul,
        Real.negMulLog_mul,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring
    rw [←sum_add_distrib, sum_congr rfl term, sum_add_distrib, ←sum_mul,prob_sum,ih]
    ring

private noncomputable def histogram (w : I → ℕ) (U : Finset I) (p : ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ U.powerset, if ∑ i ∈ S, w i = k then probability U S p else 0

theorem insert_histogram (w : I → ℕ) {U : Finset I} {i : I} (new : i ∉ U) (p : ℝ) (k : ℕ) :
    histogram w (insert i U) p k = p*histogram w U p k +
      (if w i ≤ k then (1-p)*histogram w U p (k-w i) else 0) := by
  unfold histogram
  rw [sum_powerset_insert new,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro S hS
    rw [prob_skip new (mem_powerset.mp hS)]
    split <;> simp_all
  · split_ifs with hk
    · rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      rw [sum_insert (notMem_mono (mem_powerset.mp hS) new),prob_take new]
      by_cases eq : w i + ∑ j ∈ S, w j = k
      · rw [if_pos eq, if_pos (show ∑ j ∈ S, w j = k - w i by omega)]
      · simp [eq,show ¬ ∑ j ∈ S, w j = k - w i by omega]
    · apply sum_eq_zero
      intro S hS
      rw [sum_insert (notMem_mono (mem_powerset.mp hS) new)]
      simp [show ¬ w i + ∑ j ∈ S, w j = k by omega]

end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions
open Finset OMA.S_mo_514729

private def weight (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => a (i+1)-a i

theorem weight_sum (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) :
    (∑ i ∈ range (n+1), weight a i)+1=a n := by
  induction n with
  | zero => simp [weight,start]
  | succ n ih =>
    rw [sum_range_succ]
    have le : a n ≤ a (n+1) := (inc (Nat.lt_succ_self n)).le
    change (∑ i ∈ range (n+1), weight a i) + (a (n+1)-a n)+1=a (n+1)
    omega

theorem histogram_outside {I : Type*} [DecidableEq I] (w : I → ℕ) (U : Finset I) (p : ℝ)
    {k : ℕ} (beyond : (∑ i ∈ U, w i)<k) : histogram w U p k=0 := by
  unfold histogram
  apply sum_eq_zero
  intro S hS
  have le := sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hS) (fun i _ _ => Nat.zero_le (w i))
  simp [show ¬ (∑ i ∈ S, w i)=k by omega]

theorem mass_histogram (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (p : ℝ) (n k : ℕ) :
    mass a p n k = histogram (weight a) (range (n+1)) p k := by
  induction n generalizing k with
  | zero =>
    rw [range_add_one, insert_histogram _ (notMem_range_self (n:=0))]
    simp only [range_zero, histogram, powerset_empty, sum_singleton, sum_empty, probability, prod_empty, weight]
    by_cases zero : k=0
    · subst k;simp [mass]
    by_cases one : k=1
    · subst k;simp [mass]
    · simp [mass,zero,one,show 1 ≤ k by omega,show ¬ 0=k-1 by omega, Ne.symm zero]
  | succ n ih =>
    rw [mass, range_add_one, insert_histogram _ (notMem_range_self (n:=n+1))]
    apply congrArg₂ (· + ·)
    · by_cases small : k < a n
      · rw [if_pos small,ih]
      · rw [if_neg small, histogram_outside (weight a) _ p (by have := weight_sum a inc start n;omega : (∑ i ∈ range (n+1), weight a i)<k)]
    · change ((1-p)*(if weight a (n+1) ≤ k ∧ k<a (n+1) then mass a p n (k-weight a (n+1)) else 0)) = _
      by_cases startOffset : weight a (n+1) ≤ k
      · rw [if_pos startOffset]
        by_cases within : k < a (n+1)
        · simp [within,startOffset,ih]
        · have mono : a n ≤ a (n+1) := (inc (Nat.lt_succ_self n)).le
          have out : (∑ i ∈ range (n+1), weight a i) < k-weight a (n+1) := by
            change _ < k-(a (n+1)-a n)
            have : a (n+1)-a n ≤ k := startOffset
            have := weight_sum a inc start n
            omega
          simp [within,histogram_outside _ _ _ out]
      · simp [startOffset]

end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions
open Finset
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

private def fiberTotal (D : Finset X) (f : X → Y) (P : X → ℝ) (z : Y) : ℝ :=
  ∑ x ∈ D.filter (fun v => f v=z), P x

omit [DecidableEq X] in
theorem total_over_bins (D : Finset X) (K : Finset Y) (f : X → Y) (P : X → ℝ)
    (inside : ∀ x ∈ D, f x ∈ K) : ∑ z ∈ K, fiberTotal D f P z = ∑ x ∈ D, P x := by
  simp only [fiberTotal, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp [inside x hx]

/-- A map that identifies exactly two outcomes changes the entropy by the
merge loss of their two masses. The formula also works for zero masses. -/
theorem pair_pool (D : Finset X) (K : Finset Y) (f : X → Y) (P : X → ℝ)
    (inside : ∀ x ∈ D, f x ∈ K) {a b : X} (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ b)
    (same : f a=f b) (clean : ∀ x ∈ D, ∀ y ∈ D, f x=f y →
      x=y ∨ (x=a ∧ y=b) ∨ (x=b ∧ y=a)) :
    (∑ z ∈ K, Real.negMulLog (fiberTotal D f P z)) =
      (∑ x ∈ D, Real.negMulLog (P x)) +
      (Real.negMulLog (P a + P b)-Real.negMulLog (P a)-Real.negMulLog (P b)) := by
  let loss := Real.negMulLog (P a+P b)-Real.negMulLog (P a)-Real.negMulLog (P b)
  have terms (z : Y) : Real.negMulLog (fiberTotal D f P z) =
      fiberTotal D f (fun x => Real.negMulLog (P x)) z + if z=f a then loss else 0 := by
    by_cases eq : z=f a
    · subst z
      have F : D.filter (fun x => f x = f a) = {a,b} := by
        ext x
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx,fx⟩
          rcases clean x hx a ha fx with h|h|h
          · exact .inl h
          · exact .inl h.1
          · exact .inr h.1
        · rintro (rfl|rfl)
          · exact ⟨ha,rfl⟩
          · exact ⟨hb,same.symm⟩
      simp [fiberTotal,F,ne,loss]
    · simp only [if_neg eq,add_zero]
      by_cases some : (D.filter (fun x => f x=z)).Nonempty
      · obtain ⟨x,hx⟩ := some
        have prop := mem_filter.mp hx
        have F : D.filter (fun v => f v=z)={x} := by
          ext y
          rw [mem_singleton]
          constructor
          · intro hy
            obtain ⟨inD,fy⟩ := mem_filter.mp hy
            rcases clean y inD x prop.1 (fy.trans prop.2.symm) with h|h|h
            · exact h
            · exact (eq (fy.symm.trans (congrArg f h.1))).elim
            · exact (eq (prop.2.symm.trans (congrArg f h.2))).elim
          · rintro rfl; exact hx
        simp [fiberTotal,F]
      · simp [fiberTotal,Finset.not_nonempty_iff_eq_empty.mp some]
  calc
    _ = ∑ z ∈ K, (fiberTotal D f (fun x => Real.negMulLog (P x)) z + if z=f a then loss else 0) :=
      sum_congr rfl (fun z _ => terms z)
    _ = _ := by rw [sum_add_distrib,total_over_bins _ _ _ _ inside];simp [inside a ha,loss]

end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions
open Finset
variable {I : Type*} [DecidableEq I]

private def value (w : I → ℕ) (S : Finset I) : ℕ := ∑ i ∈ S, w i
private def totals (w : I → ℕ) (U : Finset I) : Finset ℕ := U.powerset.image (value w)
private noncomputable def weightedEntropy (w : I → ℕ) (U : Finset I) (p : ℝ) : ℝ :=
  ∑ z ∈ totals w U, Real.negMulLog (histogram w U p z)

theorem histogram_as_fiber (w : I → ℕ) (U : Finset I) (p : ℝ) (z : ℕ) :
    histogram w U p z = fiberTotal U.powerset (value w) (fun S => probability U S p) z := by
  unfold histogram fiberTotal value
  rw [sum_filter]

theorem prob_left (C E : Finset I) (dis : Disjoint C E) (p : ℝ) :
    probability (C ∪ E) C p = atom E.card C.card p := by
  unfold probability atom
  rw [prod_union dis]
  have left : (∏ i ∈ C, if i ∈ C then 1-p else p) = ∏ _i ∈ C, (1-p) :=
    prod_congr rfl (fun _ hi => if_pos hi)
  have right : (∏ i ∈ E, if i ∈ C then 1-p else p) = ∏ _i ∈ E, p :=
    prod_congr rfl (fun _ hi => if_neg (fun hc => Finset.disjoint_left.mp dis hc hi))
  rw [left,right]
  simp [mul_comm]

theorem entropy_one_pair (w : I → ℕ) {C E : Finset I}
    (dis : Disjoint C E) (ne : C≠E) (same : value w C=value w E)
    (clean : ∀ S ⊆ C∪E, ∀ T ⊆ C∪E, value w S=value w T →
      S=T ∨ (S=C ∧ T=E) ∨ (S=E ∧ T=C)) (p : ℝ) :
    weightedEntropy w (C∪E) p=mergedEntropy E.card C.card p := by
  let U := C∪E
  have hc : C ∈ U.powerset := mem_powerset.mpr subset_union_left
  have he : E ∈ U.powerset := mem_powerset.mpr subset_union_right
  have pair := pair_pool U.powerset (totals w U) (value w) (fun S => probability U S p)
    (fun S hS => mem_image_of_mem _ hS) hc he ne same
    (fun S hS T hT => clean S (mem_powerset.mp hS) T (mem_powerset.mp hT))
  have right : probability U E p = atom C.card E.card p := by
    simpa only [U,union_comm E C] using prob_left E C dis.symm p
  unfold weightedEntropy
  simp_rw [histogram_as_fiber]
  rw [pair,cube_entropy,prob_left C E dis,right]
  dsimp [mergedEntropy,oneLoss,massLog]
  rw [card_union_of_disjoint dis]
  simp only [Nat.cast_add,Real.negMulLog]
  ring

theorem entropy_one_pair_concave (w : I → ℕ) {C E : Finset I}
    (hc : C.Nonempty) (he : E.Nonempty) (dis : Disjoint C E) (same : value w C=value w E)
    (clean : ∀ S ⊆ C∪E, ∀ T ⊆ C∪E, value w S=value w T →
      S=T ∨ (S=C ∧ T=E) ∨ (S=E ∧ T=C)) :
    ConcaveOn ℝ (Set.Icc 0 1) (weightedEntropy w (C∪E)) := by
  obtain ⟨c,hc₀⟩ := hc
  have ne : C ≠ E := by intro eq;exact Finset.disjoint_left.mp dis hc₀ (eq ▸ hc₀)
  have eq := funext (entropy_one_pair w dis ne same clean)
  rw [eq]
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr he)
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr ⟨c,hc₀⟩)
  rw [hr,hs]
  exact single_relation_concave r s
end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions
open Finset
variable {I : Type*} [DecidableEq I]

theorem prob_over_totals (w : I → ℕ) (U : Finset I) (p : ℝ) :
    ∑ k ∈ totals w U, histogram w U p k=1 := by
  simp_rw [histogram_as_fiber]
  exact (total_over_bins _ _ _ _ (fun S hS => mem_image_of_mem _ hS)).trans (prob_sum U p)

theorem histogram_off {w : I → ℕ} {U : Finset I} {k : ℕ} (ho : k ∉ totals w U) (p : ℝ) :
    histogram w U p k=0 := by
  unfold histogram
  apply sum_eq_zero
  intro S hS
  exact if_neg (fun eq => ho (mem_image.mpr ⟨S,hS,eq⟩))

theorem totals_insert (w : I → ℕ) {U : Finset I} {i : I} (new : i ∉ U) :
    totals w (insert i U) = totals w U ∪ (totals w U).image (w i + ·) := by
  unfold totals
  rw [powerset_insert,image_union,image_image,image_image]
  congr 1
  apply image_congr
  intro S hS
  change (∑ j ∈ insert i S,w j) = w i+∑ j ∈ S,w j
  exact sum_insert (notMem_mono (mem_powerset.mp hS) new)

theorem entropy_separated (w : I → ℕ) {U : Finset I} {i : I} (new : i ∉ U)
    (sep : ∀ k ∈ totals w U, ∀ l ∈ totals w U, k≠w i+l) (p : ℝ) :
    weightedEntropy w (insert i U) p = weightedEntropy w U p + Real.binEntropy p := by
  let H := totals w U
  have dis : Disjoint H (H.image (w i+·)) := by
    apply disjoint_left.mpr
    rintro k hk h
    obtain ⟨l,hl,eq⟩ := mem_image.mp h
    exact sep _ hk _ hl eq.symm
  have left (k : ℕ) (hk : k∈H) : histogram w (insert i U) p k=p*histogram w U p k := by
    rw [insert_histogram w new]
    by_cases le : w i≤k
    · have out : k-w i ∉ H := fun hm => sep k hk (k-w i) hm (by omega)
      simp [le, histogram_off out p]
    · simp [le]
  have right (l : ℕ) (hl : l∈H) : histogram w (insert i U) p (w i+l)=(1-p)*histogram w U p l := by
    have out : w i+l ∉ H := fun hm => sep _ hm l hl rfl
    rw [insert_histogram w new, histogram_off out]
    simp
  have inj : Function.Injective (w i + ·) := fun _ _ h => Nat.add_left_cancel h
  rw [weightedEntropy,totals_insert _ new, sum_union dis,sum_image inj.injOn]
  rw [←sum_add_distrib]
  calc
    _ = ∑ k ∈ H, (histogram w U p k*Real.binEntropy p+Real.negMulLog (histogram w U p k)) := by
      apply sum_congr rfl
      intro k hk
      rw [left _ hk,right _ hk,Real.negMulLog_mul, Real.negMulLog_mul,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      ring
    _ = _ := by
      rw [sum_add_distrib,←sum_mul,prob_over_totals]
      simp [weightedEntropy,H,add_comm]

end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions
open Finset
variable {I : Type*} [DecidableEq I]

/-- Every equality between distinct subset sums has the same two sides
after canceling their common coordinates. -/
private def onlyRelation (w : I → ℕ) (U C E : Finset I) : Prop :=
  ∀ S ⊆ U, ∀ T ⊆ U, value w S=value w T →
    S=T ∨ (S\T=C ∧ T\S=E) ∨ (S\T=E ∧ T\S=C)

theorem core_sides {C E S T : Finset I} (hs : S⊆C∪E) (ht : T⊆C∪E)
    (left : S\T=C) (right : T\S=E) : S=C ∧ T=E := by
  have facts (x : I) := And.intro (Finset.ext_iff.mp left x) (Finset.ext_iff.mp right x)
  constructor
  · ext x
    have ⟨l,r⟩ := facts x
    simp only [mem_sdiff] at l r
    constructor
    · intro hx
      rcases mem_union.mp (hs hx) with h|h
      · exact h
      · exact ((r.mpr h).2 hx).elim
    · exact fun h => (l.mpr h).1
  · ext x
    have ⟨l,r⟩ := facts x
    simp only [mem_sdiff] at l r
    constructor
    · intro hx
      rcases mem_union.mp (ht hx) with h|h
      · exact ((l.mpr h).2 hx).elim
      · exact h
    · exact fun h => (r.mpr h).1

theorem separated_spectator (w : I → ℕ) {C E U : Finset I} {i : I} (new : i∉U)
    (notC : i∉C) (notE : i∉E) (clean : onlyRelation w (insert i U) C E) :
    ∀ k ∈ totals w U, ∀ l ∈ totals w U, k≠w i+l := by
  rintro k hk l hl eq
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hk
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hl
  have ss := mem_powerset.mp hS
  have ts := mem_powerset.mp hT
  have nis := notMem_mono ss new
  have nit := notMem_mono ts new
  have v : value w S=value w (insert i T) := by simpa only [value,sum_insert nit] using eq
  have fi : i ∈ insert i T \ S := mem_sdiff.mpr ⟨mem_insert_self _ _,nis⟩
  rcases clean S (ss.trans (subset_insert _ _)) (insert i T) (insert_subset_insert _ ts) v with same|h|h
  · exact nis (same ▸ mem_insert_self _ _)
  · exact notE (h.2 ▸ fi)
  · exact notC (h.2 ▸ fi)

theorem with_spectators (w : I → ℕ) {C E : Finset I} (hc : C.Nonempty) (he : E.Nonempty)
    (dis : Disjoint C E) (same : value w C=value w E) (F : Finset I)
    (apart : Disjoint F (C∪E)) (clean : onlyRelation w ((C∪E)∪F) C E) :
    ConcaveOn ℝ (Set.Icc 0 1) (weightedEntropy w ((C∪E)∪F)) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [union_empty] at clean ⊢
    apply entropy_one_pair_concave w hc he dis same
    intro S hs T ht eq
    rcases clean S hs T ht eq with equal|e|e
    · exact .inl equal
    · exact .inr (.inl (core_sides hs ht e.1 e.2))
    · exact .inr (.inr (core_sides (by simpa [union_comm E C] using hs)
        (by simpa [union_comm E C] using ht) e.1 e.2))
  | insert i F new ih =>
    have ni : i ∉ C∪E := fun hh => disjoint_left.mp apart (mem_insert_self _ _) hh
    have old : Disjoint F (C∪E) := apart.mono_left (subset_insert _ _)
    let U := (C∪E)∪F
    have fresh : i ∉ U := fun h => (mem_union.mp h).elim ni new
    have eq : (C∪E)∪insert i F = insert i U := by ext j;simp [U]
    rw [eq] at clean ⊢
    have prior := ih old (fun S hs T ht => clean S (hs.trans (subset_insert _ _)) T (ht.trans (subset_insert _ _)))
    have sep := separated_spectator w fresh (fun h => ni (mem_union_left _ h))
      (fun h => ni (mem_union_right _ h)) clean
    rw [show weightedEntropy w (insert i U)=weightedEntropy w U + Real.binEntropy by
      funext p;exact entropy_separated w fresh sep p]
    exact prior.add Real.strictConcave_binEntropy.concaveOn

end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions
open Finset
variable {I : Type*} [DecidableEq I]

private def decodes (w : I → ℕ) (U V : Finset I) : Prop :=
  Set.InjOn (fun t : ℕ × ℕ => t.1+t.2) (↑((totals w U) ×ˢ (totals w V)))

theorem split_masks {U V S T : Finset I} (dis : Disjoint U V) (hs : S⊆U) (ht : T⊆V) :
    (S∪T)∩U=S ∧ (S∪T)∩V=T := by
  constructor <;> ext i <;> simp only [mem_inter,mem_union]
  · constructor
    · rintro ⟨hh,hu⟩
      exact hh.elim id (fun h => (disjoint_left.mp dis hu (ht h)).elim)
    · exact fun hi => ⟨.inl hi,hs hi⟩
  · constructor
    · rintro ⟨hh,hv⟩
      exact hh.elim (fun h => (disjoint_left.mp dis (hs h) hv).elim) id
    · exact fun hi => ⟨.inr hi,ht hi⟩

theorem union_masks (U V : Finset I) :
    (U∪V).powerset = (U.powerset ×ˢ V.powerset).image (fun t => t.1 ∪ t.2) := by
  ext S
  constructor
  · intro hS
    have inside := mem_powerset.mp hS
    refine mem_image.mpr ⟨(S∩U,S∩V),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    ext i
    simp only [mem_union,mem_inter]
    exact ⟨fun h => h.elim And.left And.left,fun h => (mem_union.mp (inside h)).elim
      (fun hu => .inl ⟨h,hu⟩) (fun hv => .inr ⟨h,hv⟩)⟩
  · rintro h
    obtain ⟨⟨A,B⟩,hm,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp (mem_product.mp hm).1)
      (mem_powerset.mp (mem_product.mp hm).2))

theorem sums_split {U V : Finset I} (dis : Disjoint U V) (f : Finset I → ℝ) :
    ∑ S ∈ (U∪V).powerset, f S = ∑ S ∈ U.powerset, ∑ T ∈ V.powerset, f (S∪T) := by
  rw [union_masks, sum_image]
  · exact sum_product U.powerset V.powerset (fun t => f (t.1∪t.2))
  · rintro ⟨A,B⟩ hm ⟨C,D⟩ hn eq
    have a := split_masks dis (mem_powerset.mp (mem_product.mp hm).1) (mem_powerset.mp (mem_product.mp hm).2)
    have b := split_masks dis (mem_powerset.mp (mem_product.mp hn).1) (mem_powerset.mp (mem_product.mp hn).2)
    change A∪B=C∪D at eq
    rw [eq] at a
    exact Prod.ext (a.1.symm.trans b.1) (a.2.symm.trans b.2)

theorem prob_blocks {U V S T : Finset I} (dis : Disjoint U V) (hs : S⊆U) (ht : T⊆V) (p : ℝ) :
    probability (U∪V) (S∪T) p=probability U S p*probability V T p := by
  unfold probability
  rw [prod_union dis]
  congr 1
  · apply prod_congr rfl
    intro i hi
    simp [show i ∉ T from fun t => disjoint_left.mp dis hi (ht t)]
  · apply prod_congr rfl
    intro i hi
    simp [show i ∉ S from fun s => disjoint_left.mp dis (hs s) hi]

theorem total_blocks (w : I → ℕ) {U V : Finset I} (dis : Disjoint U V) :
    totals w (U∪V) = ((totals w U) ×ˢ (totals w V)).image (fun t => t.1+t.2) := by
  ext z
  constructor
  · intro hz
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hz
    rw [union_masks] at hs
    obtain ⟨⟨A,B⟩,hm,rfl⟩ := mem_image.mp hs
    have ⟨hA,hB⟩ := mem_product.mp hm
    refine mem_image.mpr ⟨(value w A,value w B),mem_product.mpr
      ⟨mem_image_of_mem _ hA,mem_image_of_mem _ hB⟩,?_⟩
    exact (sum_union (dis.mono (mem_powerset.mp hA) (mem_powerset.mp hB))).symm
  · intro hz
    obtain ⟨⟨k,l⟩,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨A,hA,rfl⟩ := mem_image.mp (mem_product.mp hm).1
    obtain ⟨B,hB,rfl⟩ := mem_image.mp (mem_product.mp hm).2
    refine mem_image.mpr ⟨A∪B,mem_powerset.mpr (union_subset_union (mem_powerset.mp hA) (mem_powerset.mp hB)),?_⟩
    exact sum_union (dis.mono (mem_powerset.mp hA) (mem_powerset.mp hB))

end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions
open Finset
variable {I : Type*} [DecidableEq I]

theorem histogram_product (w : I → ℕ) {U V : Finset I} (dis : Disjoint U V) (decode : decodes w U V)
    {k l : ℕ} (hk : k∈totals w U) (hl : l∈totals w V) (p : ℝ) :
    histogram w (U∪V) p (k+l)=histogram w U p k*histogram w V p l := by
  unfold histogram
  rw [sums_split dis,sum_mul]
  apply sum_congr rfl
  intro S hs
  rw [mul_sum]
  apply sum_congr rfl
  intro T ht
  have ss := mem_powerset.mp hs
  have ts := mem_powerset.mp ht
  rw [sum_union (dis.mono ss ts),prob_blocks dis ss ts]
  have unique : value w S+value w T=k+l ↔ value w S=k ∧ value w T=l := by
    constructor
    · intro h
      have eq := decode (x₁:=(value w S,value w T)) (x₂:=(k,l))
        (mem_product.mpr ⟨mem_image_of_mem _ hs,mem_image_of_mem _ ht⟩) (mem_product.mpr ⟨hk,hl⟩) h
      exact Prod.mk.inj eq
    · rintro ⟨h,g⟩;rw [h,g]
  change (if value w S + value w T=k+l then _ else _) =
    (if value w S=k then _ else _)*(if value w T=l then _ else _)
  by_cases s : value w S=k <;> by_cases t : value w T=l <;> simp [unique,s,t]

theorem entropy_product (w : I → ℕ) {U V : Finset I} (dis : Disjoint U V) (decode : decodes w U V)
    (p : ℝ) : weightedEntropy w (U∪V) p=weightedEntropy w U p+weightedEntropy w V p := by
  unfold weightedEntropy
  rw [total_blocks w dis,sum_image decode, sum_product]
  calc
    _ = ∑ k ∈ totals w U, ∑ l ∈ totals w V, (histogram w V p l * Real.negMulLog (histogram w U p k) +
        histogram w U p k * Real.negMulLog (histogram w V p l)) := by
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro l hl
      exact congrArg Real.negMulLog (histogram_product w dis decode hk hl p) |>.trans (Real.negMulLog_mul _ _)
    _ = _ := by
      simp_rw [sum_add_distrib, ←sum_mul, ←mul_sum, prob_over_totals, one_mul]
      rw [←sum_mul,prob_over_totals,one_mul]
end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions
open Finset OMA.S_mo_514729
theorem canonical (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) :
    entropy a n = weightedEntropy (weight a) (range (n+1)) := by
  funext p
  let U := range (n+1)
  have bounds : totals (weight a) U ⊆ range (a n) := by
    intro k hk
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hk
    have le := sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hS)
      (fun i _ _ => Nat.zero_le (weight a i))
    have size := weight_sum a inc start n
    change (∑ i ∈ S, weight a i) ≤ ∑ i ∈ range (n+1), weight a i at le
    change (∑ i ∈ S, weight a i) ∈ range (a n)
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ k ∈ range (a n), Real.negMulLog (histogram (weight a) U p k) := by
      simp only [entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, U, mass_histogram a inc start]
    _ = _ := (sum_subset bounds (fun k _ hk => by simp [histogram_off hk p])).symm

variable {I : Type*} [DecidableEq I]
theorem no_collisions (w : I → ℕ) (U : Finset I)
    (unique : Set.InjOn (value w) (↑U.powerset)) :
    ConcaveOn ℝ (Set.Icc 0 1) (weightedEntropy w U) := by
  have mass (p : ℝ) (S : Finset I) (hs : S ∈ U.powerset) :
      histogram w U p (value w S)=probability U S p := by
    unfold histogram
    rw [sum_eq_single_of_mem S hs]
    · simp [value]
    · intro T ht ne
      exact if_neg (fun eq => ne (unique ht hs eq))
  have ent (p : ℝ) : weightedEntropy w U p=(U.card:ℝ)*Real.binEntropy p := by
    unfold weightedEntropy totals
    rw [sum_image unique,←cube_entropy]
    exact sum_congr rfl (fun S hs => congrArg Real.negMulLog (mass p S hs))
  rw [funext ent]
  exact Real.strictConcave_binEntropy.concaveOn.smul (Nat.cast_nonneg _)

theorem one_relation (w : I → ℕ) {U C E : Finset I} (cu : C⊆U) (eu : E⊆U)
    (hc : C.Nonempty) (he : E.Nonempty) (dis : Disjoint C E) (eq : value w C=value w E)
    (clean : onlyRelation w U C E) : ConcaveOn ℝ (Set.Icc 0 1) (weightedEntropy w U) := by
  have sub := union_subset cu eu
  have un : C∪E ∪ (U \ (C∪E))=U := by
    ext i
    simp only [mem_union,mem_sdiff]
    by_cases inC : i∈C <;> by_cases inE : i∈E <;> simp_all <;> first | exact cu inC | exact eu inE
  have apart : Disjoint (U \ (C∪E)) (C∪E) :=
    disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  exact un ▸ with_spectators w hc he dis eq _ apart (un.symm ▸ clean)
end OMA.BernoulliCollisions

namespace OMA.BernoulliCollisions
open Finset
private def simpleBlock (w : ℕ → ℕ) (U : Finset ℕ) : Prop :=
  Set.InjOn (value w) (↑U.powerset) ∨ ∃ C ⊆ U, ∃ E ⊆ U,
    C.Nonempty ∧ E.Nonempty ∧ Disjoint C E ∧ value w C=value w E ∧ onlyRelation w U C E

private def blockUnion (L : List (Finset ℕ)) : Finset ℕ := L.foldr (· ∪ ·) ∅

private def certifiedBlocks (w : ℕ → ℕ) (L : List (Finset ℕ)) : Prop :=
  (∀ U ∈ L, simpleBlock w U) ∧ ∀ (A B : List (Finset ℕ)) (U : Finset ℕ), L=A++U::B →
    Disjoint U (blockUnion B) ∧ decodes w U (blockUnion B)

theorem simple_concave (w : ℕ → ℕ) (U : Finset ℕ) (proof : simpleBlock w U) :
    ConcaveOn ℝ (Set.Icc 0 1) (weightedEntropy w U) := by
  rcases proof with inj|⟨C,hC,E,hE,c,e,d,v,r⟩
  · exact no_collisions w U inj
  · exact one_relation w hC hE c e d v r

theorem blocks_concave (base : ∀ (w : ℕ → ℕ) (U : Finset ℕ), simpleBlock w U →
    ConcaveOn ℝ (Set.Icc 0 1) (weightedEntropy w U)) (w : ℕ → ℕ) (L : List (Finset ℕ))
    (ok : certifiedBlocks w L) : ConcaveOn ℝ (Set.Icc 0 1) (weightedEntropy w (blockUnion L)) := by
  induction L with
  | nil =>
    apply base
    left
    simp [blockUnion,Set.InjOn]
  | cons U L ih =>
    obtain ⟨sep, dec⟩ := ok.2 [] L U rfl
    have rest : certifiedBlocks w L := by
      refine ⟨fun V hv => ok.1 V (List.mem_cons_of_mem U hv),?_⟩
      intro A B V eq
      exact ok.2 (U::A) B V (by rw [eq];rfl)
    change ConcaveOn ℝ (Set.Icc 0 1) (weightedEntropy w (U ∪ blockUnion L))
    rw [show weightedEntropy w (U ∪ blockUnion L)=weightedEntropy w U+weightedEntropy w (blockUnion L)
      by funext p;exact entropy_product w sep dec p]
    exact (base w U (ok.1 U (List.mem_cons_self ..))).add (ih rest)
end OMA.BernoulliCollisions

namespace OMA.R_mo_514729_R3
open Finset OMA.S_mo_514729 OMA.BernoulliCollisions

/-- Entropy concavity for a block with no collision, or with one additive
relation after common coordinates have been cancelled. -/
def H1 : Prop := ∀ (w : ℕ → ℕ) (U : Finset ℕ),
  let v (S : Finset ℕ) := ∑ i ∈ S, w i
  (Set.InjOn v (↑U.powerset) ∨ ∃ C ⊆ U, ∃ E ⊆ U,
    C.Nonempty ∧ E.Nonempty ∧ Disjoint C E ∧ v C=v E ∧
      ∀ S ⊆ U, ∀ T ⊆ U, v S=v T →
        S=T ∨ (S\T=C ∧ T\S=E) ∨ (S\T=E ∧ T\S=C)) →
  ConcaveOn ℝ (Set.Icc 0 1) (fun p : ℝ =>
    ∑ k ∈ U.powerset.image v, Real.negMulLog
      (∑ S ∈ U.powerset, if v S=k then ∏ i ∈ U, (if i ∈ S then 1-p else p) else 0))

/-- The residual question only concerns weight lists for which no ordered
partition into uniquely decodable, single-relation or collision-free blocks exists. -/
def H2 : Prop := ∀ (a : ℕ → ℕ), StrictMono a → a 0=2 → ∀ n : ℕ,
  let w : ℕ → ℕ := fun i => match i with | 0 => 1 | j+1 => a (j+1)-a j
  let v (S : Finset ℕ) := ∑ i ∈ S, w i
  let values (U : Finset ℕ) := U.powerset.image v
  let combine (L : List (Finset ℕ)) := L.foldr (· ∪ ·) ∅
  (¬ ∃ L : List (Finset ℕ), combine L=range (n+1) ∧
    (∀ U ∈ L, Set.InjOn v (↑U.powerset) ∨ ∃ C ⊆ U, ∃ E ⊆ U,
        C.Nonempty ∧ E.Nonempty ∧ Disjoint C E ∧ v C=v E ∧
          ∀ S ⊆ U, ∀ T ⊆ U, v S=v T →
            S=T ∨ (S\T=C ∧ T\S=E) ∨ (S\T=E ∧ T\S=C)) ∧
    ∀ (A B : List (Finset ℕ)) (U : Finset ℕ), L=A++U::B →
      Disjoint U (combine B) ∧
      Set.InjOn (fun t : ℕ × ℕ => t.1+t.2) (↑((values U) ×ˢ (values (combine B))))) →
  ConcaveOn ℝ (Set.Icc 0 1) (entropy a n)

theorem single_relation_blocks : H1 := simple_concave

theorem certified_profile (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ)
    (L : List (Finset ℕ)) (cover : blockUnion L = range (n+1)) (ok : certifiedBlocks (weight a) L) :
    ConcaveOn ℝ (Set.Icc 0 1) (entropy a n) := by
  rw [canonical a inc start n,←cover]
  exact blocks_concave single_relation_blocks _ _ ok

theorem residual_necessary (h : type_of% @OMA.S_mo_514729.main) : H2 :=
  fun a inc start n _ => h a inc start n

theorem main : H1 → H2 → type_of% @OMA.S_mo_514729.main := by
  intro base residual a inc start n
  by_cases cover : ∃ L : List (Finset ℕ), blockUnion L=range (n+1) ∧ certifiedBlocks (weight a) L
  · obtain ⟨L,e,h⟩ := cover
    rw [canonical a inc start n,←e]
    exact blocks_concave base _ _ h
  · exact residual a inc start n cover
end OMA.R_mo_514729_R3
