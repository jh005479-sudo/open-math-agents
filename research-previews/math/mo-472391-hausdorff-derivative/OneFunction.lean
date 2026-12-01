import Mathlib

/-!
A single real function distinguishes all fractional-dimensional Hausdorff
essential suprema of its derivative from the ordinary length essential supremum.
Related singular interpolation: Kossaczka and Zajíček, arXiv:2111.14519.
The mesh and grid proof extends the companion to MathOverflow 472391.
-/

open Set Filter Finset
open scoped Topology

namespace VariableDust

abbrev Address := ℕ → Fin 2

/-- Lengths of nested two-child Cantor intervals. -/
structure Scale where
  len : ℕ → ℝ
  start : len 0 = 1
  positive : ∀ n, 0 < len n
  gap : ∀ n, 2*len (n+1) < len n
  shrink : Tendsto len atTop (𝓝 0)

namespace Scale
variable (s : Scale)

def step (n : ℕ) := s.len n - s.len (n+1)
def term (a : Address) (n : ℕ) := if a n=0 then 0 else s.step n
noncomputable def tail (a : Address) (k : ℕ) : ℝ := ∑' i, s.term a (i+k)
noncomputable def point (a : Address) : ℝ := s.tail a 0

theorem step_pos (n : ℕ) : 0<s.step n := by
  unfold step
  linarith [s.gap n,s.positive (n+1)]

theorem bounds (a : Address) (n : ℕ) : 0 ≤ s.term a n ∧ s.term a n ≤ s.step n := by
  unfold term
  split <;> simp [(s.step_pos n).le]

theorem telescope (k m : ℕ) :
    ∑ i ∈ range m, s.step (i+k) = s.len k - s.len (m+k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    unfold step
    rw [show m+1+k=m+k+1 by omega]
    ring

theorem step_sum (k : ℕ) : HasSum (fun i => s.step (i+k)) (s.len k) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => (s.step_pos (i+k)).le) _).mpr
  simp_rw [s.telescope]
  simpa only [sub_zero,Function.comp_apply] using (tendsto_const_nhds (x:=s.len k)).sub
    (s.shrink.comp (tendsto_add_atTop_nat k))

theorem term_sum (a : Address) (k : ℕ) : Summable (fun i => s.term a (i+k)) :=
  Summable.of_nonneg_of_le (fun n => (s.bounds a (n+k)).1) (fun n => (s.bounds a (n+k)).2)
    (s.step_sum k).summable

theorem tail_mem (a : Address) (k : ℕ) : s.tail a k ∈ Icc 0 (s.len k) := by
  refine ⟨tsum_nonneg (fun n => (s.bounds a _).1),?_⟩
  exact ((s.term_sum a k).tsum_le_tsum (fun i => (s.bounds a _).2)
    (s.step_sum k).summable).trans_eq (s.step_sum k).tsum_eq

theorem point_prefix (a : Address) (n : ℕ) :
    s.point a = (∑ i∈range n, s.term a i) + s.tail a n := by
  have h : Summable (s.term a) := by simpa using s.term_sum a 0
  simpa [point,tail] using (h.sum_add_tsum_nat_add n).symm

theorem first_digit (a : Address) (k : ℕ) :
    s.tail a k = s.term a k + s.tail a (k+1) := by
  have h := ((s.term_sum a k).sum_add_tsum_nat_add 1).symm
  simpa [tail,add_assoc,add_comm,add_left_comm] using h

theorem prefix_eq (a b : Address) (n : ℕ) (same : ∀ i<n,a i=b i) :
    (∑ i∈range n,s.term a i) = ∑ i∈range n,s.term b i :=
  sum_congr rfl fun i hi => by simp [term,same i (mem_range.mp hi)]

theorem prefix_distance (a b : Address) (n : ℕ) (same : ∀ i<n,a i=b i) :
    |s.point a-s.point b| ≤ s.len n := by
  rw [s.point_prefix a n,s.point_prefix b n,s.prefix_eq a b n same,add_sub_add_left_eq_sub,abs_le]
  have ha := s.tail_mem a n
  have hb := s.tail_mem b n
  exact ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩

theorem ordered_gap (a b : Address) (n : ℕ) (same : ∀ i<n,a i=b i)
    (left : a n=0) (right : b n≠0) :
    s.len n-2*s.len (n+1) ≤ s.point b-s.point a := by
  rw [s.point_prefix a n,s.point_prefix b n,s.prefix_eq a b n same,add_sub_add_left_eq_sub,
    s.first_digit a n,s.first_digit b n]
  simp only [term,left,right,if_true,if_false,step,zero_add]
  have ha := s.tail_mem a (n+1)
  have hb := s.tail_mem b (n+1)
  linarith [ha.2,hb.1]

theorem continuous_point : Continuous s.point := by
  have hs : Summable s.step := by simpa using (s.step_sum 0).summable
  have h : ∀ n, Continuous (fun a : Address => s.term a n) := by
    intro n
    have c : Continuous (fun d : Fin 2 => if d=0 then (0:ℝ) else s.step n) := continuous_of_discreteTopology
    exact c.comp (continuous_apply n)
  change Continuous (fun a : Address => ∑' i,s.term a (i+0))
  simpa only [Nat.add_zero] using continuous_tsum h hs
    (fun n a => by simpa [Real.norm_eq_abs,abs_of_nonneg (s.bounds a n).1] using (s.bounds a n).2)

end Scale
end VariableDust


open Set Filter Finset MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace VariableDust.Scale
variable (s : VariableDust.Scale)

def dust : Set ℝ := range s.point
abbrev Prefix (n : ℕ) := Fin n → Fin 2

def extend {n : ℕ} (v : Prefix n) (i : ℕ) : Fin 2 :=
  if h : i<n then v ⟨i,h⟩ else 0

def startPt {n : ℕ} (v : Prefix n) := ∑ i∈Finset.range n,s.term (extend v) i

def cylinder (n : ℕ) (v : Prefix n) : Set ℝ := Icc (s.startPt v) (s.startPt v+s.len n)

theorem covered (n : ℕ) : s.dust ⊆ ⋃ v, s.cylinder n v := by
  rintro _ ⟨a,rfl⟩
  let v : Prefix n := fun i => a i.val
  refine mem_iUnion.mpr ⟨v,?_⟩
  have h : s.startPt v=∑ i∈Finset.range n,s.term a i := by
    apply s.prefix_eq
    intro i hi
    simp [extend,hi,v]
  have t := s.tail_mem a n
  unfold cylinder
  rw [h,s.point_prefix a n]
  exact ⟨by linarith [t.1],by linarith [t.2]⟩

theorem diam_cylinder (n : ℕ) (v : Prefix n) :
    ediam (s.cylinder n v) = ENNReal.ofReal (s.len n) := by
  simp [cylinder,Real.ediam_Icc]

theorem null_of_width {d : ℝ} (hd : 0≤d)
    (h : Tendsto (fun n : ℕ => (2^n : ℕ) • (s.len n)^d) atTop (𝓝 0)) :
    Measure.hausdorffMeasure d s.dust=0 := by
  have hr : Tendsto (fun n => ENNReal.ofReal (s.len n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp s.shrink
  have ht := Measure.hausdorffMeasure_le_liminf_sum d s.dust _ hr s.cylinder
    (.of_forall (fun n v => (s.diam_cylinder n v).le)) (.of_forall (s.covered))
  have hc (n : ℕ) : (∑ v : Prefix n,ediam (s.cylinder n v)^d) =
      ENNReal.ofReal ((2^n : ℕ) • (s.len n)^d) := by
    simp only [s.diam_cylinder,Prefix,Finset.sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
      ENNReal.ofReal_nsmul,ENNReal.ofReal_rpow_of_nonneg (s.positive n).le hd]
  simp_rw [hc] at ht
  have he : Tendsto (fun n : ℕ => ENNReal.ofReal ((2^n : ℕ) • (s.len n)^d)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  exact nonpos_iff_eq_zero.mp (he.liminf_eq ▸ ht)

end VariableDust.Scale


open Set Filter MeasureTheory
open scoped Topology
namespace VariableDust

noncomputable def longLen (n : ℕ) : ℝ := (1/2 : ℝ)^n / ((n:ℝ)+1)
noncomputable def shortLen (n : ℕ) : ℝ := (1/4 : ℝ)^(n*n)

theorem long_gap (n : ℕ) : longLen n-2*longLen (n+1) =
    (1/2:ℝ)^n / (((n:ℝ)+1)*((n:ℝ)+2)) := by
  simp only [longLen,pow_succ,Nat.cast_succ]
  field_simp
  ring

theorem short_succ (n : ℕ) : shortLen (n+1) ≤ shortLen n / 4 := by
  unfold shortLen
  rw [show (n+1)*(n+1) = n*n+(2*n+1) by ring,pow_add,pow_succ]
  have h := pow_le_one₀ (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)≤1) (n:=2*n)
  have h0 : 0≤(1/4:ℝ)^(n*n) := by positivity
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]

noncomputable def longScale : Scale where
  len := longLen
  start := by norm_num [longLen]
  positive n := by unfold longLen; positivity
  gap n := by
    have z : 0 < (1/2:ℝ)^n / (((n:ℝ)+1)*((n:ℝ)+2)) := by positivity
    linarith [long_gap n]
  shrink := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
    change Tendsto (fun n => longLen n) atTop (𝓝 0)
    simpa [longLen,div_eq_mul_inv,one_div] using h.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

noncomputable def shortScale : Scale where
  len := shortLen
  start := by norm_num [shortLen]
  positive n := by unfold shortLen; positivity
  gap n := by have p : 0<shortLen n := by unfold shortLen; positivity
              linarith [short_succ n]
  shrink := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)<1)
    have ge : ∀n:ℕ,n≤n*n := Nat.le_mul_self
    exact h.comp (tendsto_atTop_mono ge tendsto_id)

theorem long_length_null : Measure.hausdorffMeasure 1 longScale.dust=0 := by
  apply longScale.null_of_width (by norm_num)
  convert! (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) using 1
  funext n
  simp only [Real.rpow_one,nsmul_eq_mul,longScale,longLen,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_div_assoc,← mul_pow]
  norm_num

theorem short_null {d : ℝ} (hd : 0<d) : Measure.hausdorffMeasure d shortScale.dust=0 := by
  apply shortScale.null_of_width hd.le
  let a : ℝ := (1/4:ℝ)^d
  have hpos : 0≤a := Real.rpow_nonneg (by norm_num) _
  have hlt : a<1 := Real.rpow_lt_one (by norm_num) (by norm_num) hd
  have ha := tendsto_pow_atTop_nhds_zero_of_lt_one hpos hlt
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · exact .of_forall (fun n => by change 0≤(2^n : ℕ) • (shortLen n)^d; unfold shortLen; positivity)
  · filter_upwards [ha.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with n hn
    have h : 2*a^n ≤ (1/2:ℝ) := by linarith
    have h0 : 0 ≤ 2*a^n := by positivity
    have bound := pow_le_pow_left₀ h0 h n
    change (2^n : ℕ) • ((1/4:ℝ)^(n*n))^d ≤ _
    simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_pow_comm (by norm_num : (0:ℝ)≤1/4) d]
    simpa only [mul_pow,←pow_mul] using bound

end VariableDust

open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace VariableDust.Scale
variable (s : VariableDust.Scale)

theorem separation (a b : VariableDust.Address) (n : ℕ) (same : ∀ i<n,a i=b i)
    (hn : a n≠b n) : s.len n-2*s.len (n+1) ≤ |s.point a-s.point b| := by
  by_cases ha : a n=0
  · have hb : b n≠0 := by omega
    exact (s.ordered_gap a b n same ha hb).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · have hb : b n=0 := by omega
    exact (s.ordered_gap b a n (fun i hi => (same i hi).symm) hb ha).trans (le_abs_self _)

theorem injective_point : Function.Injective s.point := by
  classical
  intro a b eq
  by_contra ne
  have ex : ∃ n,a n≠b n := Function.ne_iff.mp ne
  let n := Nat.find ex
  have h := s.separation a b n (fun i hi => of_not_not (Nat.find_min ex hi)) (Nat.find_spec ex)
  rw [eq,sub_self,abs_zero] at h
  linarith [s.gap n]

noncomputable def decode (x : ℝ) := Real.ofDigits (Function.invFun s.point x)

theorem decode_point (a : VariableDust.Address) : s.decode (s.point a)=Real.ofDigits a := by
  rw [decode,Function.leftInverse_invFun s.injective_point a]

theorem decode_image : s.decode '' s.dust=Icc (0:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    rw [s.decode_point]
    exact ⟨Real.ofDigits_nonneg _,Real.ofDigits_le_one _⟩
  · intro hx
    obtain ⟨a,_,ha⟩ := Real.ofDigits_SurjOn (by decide : 1<2) hx
    exact ⟨s.point a,⟨a,rfl⟩,(s.decode_point a).trans ha⟩

private theorem holder_of_dist {A : Set ℝ} {f : ℝ → ℝ} {C r : ℝ≥0}
    (h : ∀ x ∈ A, ∀ y ∈ A, |f x-f y| ≤ C * |x-y|^(r:ℝ)) : HolderOnWith C r f A := by
  intro x hx y hy
  rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

theorem holder_decode {t C : ℝ≥0}
    (cap : ∀ n : ℕ, (1/2:ℝ)^n ≤ C*(s.len n-2*s.len (n+1))^(t:ℝ)) :
    HolderOnWith C t s.decode s.dust := by
  classical
  apply holder_of_dist
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  rw [s.decode_point,s.decode_point]
  by_cases eq : a=b
  · simp only [eq,sub_self,abs_zero]
    exact mul_nonneg C.2 (Real.rpow_nonneg (by norm_num) _)
  have ex : ∃ n,a n≠b n := Function.ne_iff.mp eq
  let n := Nat.find ex
  have same (i : ℕ) (hi : i<n) : a i=b i := of_not_not (Nat.find_min ex hi)
  have hi := Real.abs_ofDigits_sub_ofDigits_le same
  have lo := s.separation a b n same (Nat.find_spec ex)
  have sep : 0 ≤ s.len n-2*s.len (n+1) := by linarith [s.gap n]
  have hcompare : |Real.ofDigits a-Real.ofDigits b| ≤ C*|s.point a-s.point b|^(t:ℝ) := by
    calc
      _ ≤ (1/2:ℝ)^n := by simpa [one_div] using hi
      _ ≤ _ := (cap n).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow sep lo t.2) C.2)
  exact hcompare

theorem positive_of_holder {t C : ℝ≥0} (ht : 0<t)
    (holder : HolderOnWith C t s.decode s.dust) :
    Measure.hausdorffMeasure (t:ℝ) s.dust ≠ 0 := by
  intro hz
  have h := holder.hausdorffMeasure_image_le ht (d:=1) (by norm_num)
  rw [s.decode_image] at h
  norm_num [hausdorffMeasure_real,Real.volume_Icc,hz] at h

end VariableDust.Scale


open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace VariableDust

/-- Every subcritical Hausdorff measure detects the same compact set of zero length. -/
theorem long_holder_constant {t : ℝ} (ht : 0<t) (hlt : t<1) :
    ∃ C : ℝ≥0, ∀ n : ℕ, (1/2:ℝ)^n ≤ C*(longLen n-2*longLen (n+1))^t := by
  let a : ℝ := (1/2:ℝ)^(1-t)
  have a0 : 0≤a := Real.rpow_nonneg (by norm_num) _
  have a1 : a<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have ha : |a|<1 := by rwa [abs_of_nonneg a0]
  have z0 := tendsto_pow_atTop_nhds_zero_of_lt_one a0 a1
  have z1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 ha
  have z2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 ha
  have lim : Tendsto (fun n : ℕ => ((n:ℝ)+2)^2*a^n) atTop (𝓝 0) := by
    have h := (z2.add ((tendsto_const_nhds (x:=(4:ℝ))).mul z1)).add
      ((tendsto_const_nhds (x:=(4:ℝ))).mul z0)
    simp only [mul_zero,add_zero] at h
    apply h.congr
    intro n
    simp only [pow_one]
    ring
  obtain ⟨B,hB⟩ := lim.bddAbove_range
  let C : ℝ≥0 := ⟨max 0 B,le_max_left _ _⟩
  refine ⟨C,fun n => ?_⟩
  let D : ℝ := ((n:ℝ)+1)*((n:ℝ)+2)
  have d1 : 1≤D := by
    dsimp [D]
    have hn : 0≤(n:ℝ) := by positivity
    nlinarith [sq_nonneg (n:ℝ)]
  have d0 := zero_lt_one.trans_le d1
  have hd : D^t ≤ ((n:ℝ)+2)^2 := by
    calc
      _ ≤ D^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le d1 hlt.le
      _ ≤ _ := by rw [Real.rpow_one]; dsimp [D]; nlinarith
  have cap : a^n*D^t ≤ C := by
    calc
      _ ≤ ((n:ℝ)+2)^2*a^n := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd (pow_nonneg a0 n)
      _ ≤ B := hB (mem_range_self n)
      _ ≤ C := le_max_right _ _
  have vg : 0<longLen n-2*longLen (n+1) := sub_pos.mpr (longScale.gap n)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos vg t)).mp
  have he : (1/2:ℝ)^n / (longLen n-2*longLen (n+1))^t = a^n * D^t := by
    rw [long_gap,Real.div_rpow (by positivity) d0.le,← Real.rpow_pow_comm (by norm_num : (0:ℝ)≤1/2) t]
    dsimp only [a]
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<1/2) 1 t,Real.rpow_one]
    have identity (x y z : ℝ) (m : ℕ) : x^m/(y^m/z)=(x/y)^m*z := by
      rw [div_pow,div_div_eq_mul_div]
      ring
    exact identity (1/2) ((1/2)^t) (D^t) n
  rw [he]
  exact cap

theorem long_positive {t : ℝ} (ht : 0<t) (hlt : t<1) :
    Measure.hausdorffMeasure t longScale.dust ≠ 0 := by
  obtain ⟨C,hC⟩ := long_holder_constant ht hlt
  let q : ℝ≥0 := ⟨t,ht.le⟩
  exact longScale.positive_of_holder (t:=q) ht (longScale.holder_decode (t:=q) (C:=C) hC)

theorem long_infinite {t : ℝ} (ht : 0≤t) (hlt : t<1) :
    Measure.hausdorffMeasure t longScale.dust = ⊤ := by
  obtain ⟨u,hu,hu1⟩ := exists_between hlt
  exact (Measure.hausdorffMeasure_zero_or_top hu _).resolve_left (long_positive (lt_of_le_of_lt ht hu) hu1)

end VariableDust


open Set Real Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
namespace UniversalGradient
open VariableDust
abbrev Digits := VariableDust.Address

theorem point_mem (s : Scale) (a : Digits) : s.point a ∈ Icc (0:ℝ) 1 := by
  simpa only [Scale.point,s.start] using s.tail_mem a 0

theorem compact_points (s : Scale) : IsCompact s.dust := isCompact_range s.continuous_point

theorem point_endpoints (s : Scale) : (0:ℝ) ∈ s.dust ∧ (1:ℝ) ∈ s.dust := by
  constructor
  · exact ⟨fun _ => 0,by simp [Scale.point,Scale.tail,Scale.term]⟩
  · refine ⟨fun _ => 1,?_⟩
    simpa [Scale.point,Scale.tail,Scale.term,s.start] using (s.step_sum 0).tsum_eq

private theorem binary_order {a b : Digits} (n : ℕ) (same : ∀ i<n,a i=b i)
    (ha : a n=0) (hb : b n≠0) : Real.ofDigits a≤Real.ofDigits b := by
  have one : b n=1 := by omega
  have sameTerms : ∑ i∈Finset.range n, Real.ofDigitsTerm a i =
      ∑ i∈Finset.range n,Real.ofDigitsTerm b i :=
    Finset.sum_congr rfl fun i hi => by simp [Real.ofDigitsTerm,same i (Finset.mem_range.mp hi)]
  rw [Real.ofDigits_eq_sum_add_ofDigits a (n+1),Real.ofDigits_eq_sum_add_ofDigits b (n+1),
    Finset.sum_range_succ,Finset.sum_range_succ,sameTerms]
  simp only [Real.ofDigitsTerm,ha,one,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,
    zero_mul,one_mul,add_zero, Nat.cast_ofNat]
  have u := Real.ofDigits_le_one (fun i => a (i+(n+1)))
  have v := Real.ofDigits_nonneg (fun i => b (i+(n+1)))
  have h0 : 0≤((2:ℝ)^(n+1))⁻¹ := by positivity
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr u),mul_nonneg h0 v]

private theorem binary_mono (a b : Digits) (ha : shortScale.point a ≤ shortScale.point b) :
    Real.ofDigits a ≤ Real.ofDigits b := by
  classical
  by_cases he : a=b
  · simp [he]
  have ex := Function.ne_iff.mp he
  let n := Nat.find ex
  have ne : a n≠b n := Nat.find_spec ex
  have same (i : ℕ) (hi : i<n) : a i=b i := of_not_not (Nat.find_min ex hi)
  by_cases h0 : a n=0
  · exact binary_order n same h0 (by omega)
  · have hb : b n=0 := by omega
    have gap := shortScale.ordered_gap b a n (fun i hi => (same i hi).symm) hb h0
    linarith [shortScale.gap n]

private def below (x : ℝ) : Set ℝ := insert 0 {v | ∃ a : Digits, shortScale.point a ≤ x ∧ Real.ofDigits a=v}

private theorem below_bounded (x : ℝ) : ∀ y ∈ below x, y ≤ 1 := by
  rintro y (rfl | ⟨a,_,rfl⟩)
  · norm_num
  · exact Real.ofDigits_le_one _

noncomputable def staircase (x : ℝ) : ℝ := sSup (below x)

theorem staircase_mem (x : ℝ) : staircase x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_csSup ⟨1,below_bounded x⟩ (Set.mem_insert _ _),
   csSup_le (Set.insert_nonempty ..) (below_bounded x)⟩

theorem staircase_mono : Monotone staircase := by
  intro x y h
  apply csSup_le (Set.insert_nonempty ..)
  intro v hv
  apply le_csSup ⟨1,below_bounded y⟩
  rcases hv with rfl | ⟨a,ha,rfl⟩
  · exact Set.mem_insert ..
  · exact Or.inr ⟨a,ha.trans h,rfl⟩

theorem staircase_code (a : Digits) : staircase (shortScale.point a) = Real.ofDigits a := by
  apply le_antisymm (csSup_le (Set.insert_nonempty ..) ?_) (le_csSup ⟨1,below_bounded _⟩ (Or.inr ⟨a,le_rfl,rfl⟩))
  rintro v (rfl | ⟨z,h,rfl⟩)
  · exact Real.ofDigits_nonneg _
  · exact binary_mono z a h

theorem staircase_surj : Set.SurjOn staircase (shortScale.dust) (Set.Icc 0 1) := by
  intro y hy
  obtain ⟨a, _, ha⟩ := Real.ofDigits_SurjOn (by decide : 1<2) hy
  exact ⟨shortScale.point a, ⟨a,rfl⟩, (staircase_code a).trans ha⟩

theorem staircase_continuous : Continuous staircase := by
  let g (x : ℝ) : Set.Icc (0:ℝ) 1 := ⟨staircase x,staircase_mem x⟩
  have hm : Monotone g := fun _ _ h => staircase_mono h
  have hsur : Function.Surjective g := by
    intro ⟨t,ht⟩
    obtain ⟨x,_,hx⟩ := staircase_surj ht
    exact ⟨x, Subtype.ext hx⟩
  exact continuous_subtype_val.comp (hm.continuous_of_surjective hsur)

theorem staircase_locally_constant {x : ℝ} (hx : x ∉ shortScale.dust) :
    ∀ᶠ y in 𝓝 x, staircase y = staircase x := by
  have ho := (compact_points shortScale).isClosed.isOpen_compl
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp ho x hx
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  apply congrArg sSup
  ext v
  have hle (a : Digits) : shortScale.point a ≤ x ↔ shortScale.point a ≤ y := by
    have hn : shortScale.point a ∉ Metric.ball x ε := fun h => hB h ⟨a,rfl⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy hn
    constructor <;> intro h <;> by_contra! he <;> rw [abs_lt] at hy <;> rw [not_lt] at hn <;>
      rcases le_total (shortScale.point a) x with hax | hax <;> simp [abs_of_nonpos,abs_of_nonneg,sub_nonneg,hax] at hn <;> linarith
  simp only [below, Set.mem_insert_iff, Set.mem_ofPred_eq, hle]


theorem staircase_zero : staircase 0 = 0 := by
  obtain ⟨x, ⟨a,rfl⟩, hz⟩ := staircase_surj (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
  exact le_antisymm ((staircase_mono (point_mem shortScale a).1).trans hz.le) (staircase_mem 0).1

theorem staircase_one : staircase 1 = 1 := by
  obtain ⟨x, ⟨a,rfl⟩, hz⟩ := staircase_surj (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
  exact le_antisymm (staircase_mem 1).2 (hz.ge.trans (staircase_mono (point_mem shortScale a).2))


end UniversalGradient


open Set Filter MeasureTheory Metric Real Asymptotics VariableDust
open scoped Topology NNReal ENNReal
namespace UniversalGradient
theorem mesh_cell {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1) (j : ℕ) :
    let u (k : ℕ) := (2 / L + k)⁻¹
    0 < u (j+1) ∧ u (j+1) < u j ∧
    u j-u (j+1) ≤ (3/2 : ℝ) * (u (j+1))^2 := by
  dsimp
  push_cast
  have ha : 2 ≤ 2/L := (le_div_iff₀ hL).mpr (by linarith)
  have hb : 2 ≤ 2/L + (j : ℝ) := by
    have hj : 0 ≤ (j:ℝ) := by positivity
    linarith
  have hc : 0 < 2/L + (j : ℝ) := by linarith
  have hd : 0 < 2/L + ((j : ℝ)+1) := by linarith
  refine ⟨inv_pos.mpr hd, (inv_lt_inv₀ hd hc).mpr (by linarith), ?_⟩
  rw [show 2 / L + ((j:ℝ)+1) = (2/L+j)+1 by ring]
  generalize ha' : 2/L+(j:ℝ) = a at hb hc ⊢
  field_simp
  nlinarith

/-- Quadratic agreement with the identity gives derivative one, regardless of the
behavior of the function's derivative nearby. -/
theorem tangent {f : ℝ → ℝ} {z C : ℝ} (hz : f z = z)
    (herr : ∀ y : ℝ, |f y-y| ≤ C*|y-z|^2) : HasDerivAt f 1 z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : ℝ => f (z+h) - f z - h • (1:ℝ)) =O[𝓝 0] fun h => h^2 := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards with h
    simpa [hz, Real.norm_eq_abs, abs_pow, sub_sub, add_comm, add_left_comm, add_assoc] using herr (z+h)
  have hsmall := isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)
  simpa only [pow_one] using hO.trans_isLittleO hsmall


end UniversalGradient
open Set Real Filter Metric
open scoped Topology
namespace UniversalGradient

structure Gap (K : Set ℝ) where
  left : ℝ
  right : ℝ
  left_mem : left ∈ K
  right_mem : right ∈ K
  lt : left < right
  empty : ∀ z ∈ Set.Ioo left right, z ∉ K

namespace Gap
variable {K : Set ℝ}

theorem separation (g h : Gap K) : g=h ∨ g.right ≤ h.left ∨ h.right ≤ g.left := by
  by_cases h1 : g.right ≤ h.left
  · exact Or.inr (Or.inl h1)
  by_cases h2 : h.right ≤ g.left
  · exact Or.inr (Or.inr h2)
  left
  have hl : g.left = h.left := by
    by_contra he
    rcases lt_or_gt_of_ne he with hh | hh
    · exact g.empty h.left ⟨hh,lt_of_not_ge h1⟩ h.left_mem
    · exact h.empty g.left ⟨hh,lt_of_not_ge h2⟩ g.left_mem
  have hr : g.right = h.right := by
    by_contra he
    rcases lt_or_gt_of_ne he with hh | hh
    · exact h.empty g.right ⟨hl ▸ g.lt, hh⟩ g.right_mem
    · exact g.empty h.right ⟨hl.symm ▸ h.lt, hh⟩ h.right_mem
  cases g; cases h; congr

noncomputable instance : Countable (Gap K) := by
  let tag (g : Gap K) : ℚ := (exists_rat_btwn g.lt).choose
  have ht (g : Gap K) : g.left < (tag g : ℝ) ∧ (tag g : ℝ)<g.right := (exists_rat_btwn g.lt).choose_spec
  apply Function.Injective.countable (f:=tag)
  intro g h eq
  have hq := congrArg (fun r:ℚ => (r:ℝ)) eq
  rcases separation g h with he | he | he
  · exact he
  · linarith [ht g, ht h]
  · linarith [ht g, ht h]

theorem exists_at (K : Set ℝ) (hc : IsCompact K) (h0 : 0∈K) (h1 : 1∈K)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hn : x∉K) :
    ∃ g : Gap K, x ∈ Set.Ioo g.left g.right := by
  obtain ⟨a,ha⟩ := (hc.inter_right isClosed_Iic).exists_isGreatest
    (show (K ∩ Set.Iic x).Nonempty from ⟨0,h0,hx.1.le⟩)
  obtain ⟨b,hb⟩ := (hc.inter_right isClosed_Ici).exists_isLeast
    (show (K ∩ Set.Ici x).Nonempty from ⟨1,h1,hx.2.le⟩)
  have hl : a<x := lt_of_le_of_ne ha.1.2 (fun he => hn (he ▸ ha.1.1))
  have hr : x<b := lt_of_le_of_ne hb.1.2 (fun he => hn (he.symm ▸ hb.1.1))
  refine ⟨⟨a,b,ha.1.1,hb.1.1,hl.trans hr,?_⟩,hl,hr⟩
  intro y hy hyK
  rcases le_total y x with h | h
  · exact hy.1.not_ge (ha.2 ⟨hyK,h⟩)
  · exact hy.2.not_ge (hb.2 ⟨hyK,h⟩)

end Gap

noncomputable def width (L : ℝ) (j : ℕ) : ℝ := (2/L+j)⁻¹

private theorem width_cover {L y : ℝ} (hL : 0<L) (hy : 0<y) (hyL : y≤L/2) :
    ∃ j : ℕ, width L (j+1) ≤ y ∧ y ≤ width L j := by
  have hA : 2/L ≤ y⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hy]; field_simp; linarith
  let j := ⌊y⁻¹-2/L⌋₊
  have h1 : (j:ℝ) ≤ y⁻¹-2/L := Nat.floor_le (by linarith)
  have h2 : y⁻¹-2/L < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨j, ?_, ?_⟩
  · unfold width
    rw [inv_le_comm₀ (by positivity) hy]
    push_cast; linarith
  · unfold width
    rw [le_inv_comm₀ hy (by positivity)]
    linarith

abbrev Cell (K : Set ℝ) := Gap K × Bool × ℕ

noncomputable def leftEnd {K : Set ℝ} (i : Cell K) : ℝ :=
  if i.2.1 then i.1.right-width (i.1.right-i.1.left) i.2.2
  else i.1.left+width (i.1.right-i.1.left) (i.2.2+1)

noncomputable def rightEnd {K : Set ℝ} (i : Cell K) : ℝ :=
  if i.2.1 then i.1.right-width (i.1.right-i.1.left) (i.2.2+1)
  else i.1.left+width (i.1.right-i.1.left) i.2.2

theorem cell_cover {K : Set ℝ} (hc : IsCompact K) (h0 : 0∈K) (h1 : 1∈K)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hn : x∉K) :
    ∃ i : Cell K, x∈Set.Icc (leftEnd i) (rightEnd i) := by
  obtain ⟨g,hg⟩ := Gap.exists_at K hc h0 h1 hx hn
  have hL := sub_pos.mpr g.lt
  by_cases hm : x-g.left ≤ (g.right-g.left)/2
  · obtain ⟨j,hj,hj'⟩ := width_cover hL (sub_pos.mpr hg.1) hm
    refine ⟨(g,false,j),?_⟩
    simp only [leftEnd,rightEnd,Bool.false_eq_true,if_false,Set.mem_Icc]
    constructor <;> linarith
  · obtain ⟨j,hj,hj'⟩ := width_cover hL (sub_pos.mpr hg.2) (show g.right-x ≤ (g.right-g.left)/2 by linarith)
    refine ⟨(g,true,j),?_⟩
    simp only [leftEnd,rightEnd,if_true,Set.mem_Icc]
    constructor <;> linarith

end UniversalGradient

namespace UniversalGradient
structure Grid (ι : Type*) where
  lo : ι → ℝ
  hi : ι → ℝ
  lt : ∀ i, lo i < hi i
  sep : ∀ i j, i=j ∨ hi i ≤ lo j ∨ hi j ≤ lo i

namespace Grid
variable {ι : Type*} (g : Grid ι)

noncomputable def interp (i : ι) (x : ℝ) : ℝ :=
  g.lo i + (g.hi i-g.lo i)*staircase ((x-g.lo i)/(g.hi i-g.lo i))

theorem interp_left (i : ι) : g.interp i (g.lo i)=g.lo i := by simp [interp,staircase_zero]
theorem interp_right (i : ι) : g.interp i (g.hi i)=g.hi i := by
  simp [interp,sub_ne_zero.mpr (g.lt i).ne', staircase_one]

theorem interp_mono (i : ι) : Monotone (g.interp i) := by
  intro x y h
  unfold interp
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (staircase_mono (div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_nonneg.mpr (g.lt i).le)))
    (sub_nonneg.mpr (g.lt i).le))

theorem interp_mem (i : ι) {x : ℝ} (hx : x∈Set.Icc (g.lo i) (g.hi i)) :
    g.interp i x∈Set.Icc (g.lo i) (g.hi i) := by
  exact ⟨(g.interp_left i).ge.trans (g.interp_mono i hx.1),
         (g.interp_mono i hx.2).trans (g.interp_right i).le⟩

theorem interp_onto (i : ι) {y : ℝ} (hy : y∈Set.Icc (g.lo i) (g.hi i)) :
    ∃ x ∈ Set.Icc (g.lo i) (g.hi i), g.interp i x = y := by
  let L := g.hi i-g.lo i
  have hL : 0<L := sub_pos.mpr (g.lt i)
  have ht : (y-g.lo i)/L ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hy.1) hL.le,
     (div_le_one hL).mpr (sub_le_sub_right hy.2 _)⟩
  obtain ⟨z, ⟨a,rfl⟩,hz⟩ := staircase_surj ht
  obtain ⟨ha,hb⟩ := point_mem shortScale a
  refine ⟨g.lo i+L*shortScale.point a, ⟨by nlinarith,by dsimp [L] at *; nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hb)]⟩, ?_⟩
  unfold interp
  change g.lo i+L*staircase ((g.lo i+L*shortScale.point a-g.lo i)/L)=y
  rw [show (g.lo i+L*shortScale.point a-g.lo i)/L=shortScale.point a by field_simp; ring, hz]
  field_simp; ring

noncomputable def fill (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ i, x∈Set.Icc (g.lo i) (g.hi i) then g.interp h.choose x else x

theorem compatible (i j : ι) {x : ℝ} (hi : x∈Set.Icc (g.lo i) (g.hi i))
    (hj : x∈Set.Icc (g.lo j) (g.hi j)) : g.interp i x = g.interp j x := by
  rcases g.sep i j with h | h | h
  · subst j; rfl
  · have hx : x = g.hi i := le_antisymm hi.2 (h.trans hj.1)
    have hy : x = g.lo j := le_antisymm (hi.2.trans h) hj.1
    exact (hx ▸ g.interp_right i).trans (hy ▸ (g.interp_left j).symm)
  · have hx : x = g.lo i := le_antisymm (hj.2.trans h) hi.1
    have hy : x = g.hi j := le_antisymm hj.2 (h.trans hi.1)
    exact (hx ▸ g.interp_left i).trans (hy ▸ (g.interp_right j).symm)

theorem fill_on (i : ι) {x : ℝ} (hx : x∈Set.Icc (g.lo i) (g.hi i)) :
    g.fill x = g.interp i x := by
  classical
  have he : ∃ j, x∈Set.Icc (g.lo j) (g.hi j) := ⟨i,hx⟩
  rw [fill, dif_pos he]; exact g.compatible _ _ he.choose_spec hx

theorem fill_off {x : ℝ} (hx : ¬∃ i, x∈Set.Icc (g.lo i) (g.hi i)) :
    g.fill x = x := by classical exact dif_neg hx

theorem fill_mono : Monotone g.fill := by
  classical
  intro x y hxy
  by_cases hx : ∃ i, x∈Set.Icc (g.lo i) (g.hi i)
  · obtain ⟨i,hi⟩ := hx
    rw [g.fill_on i hi]
    have hI := g.interp_mem i hi
    by_cases hy : ∃ j, y∈Set.Icc (g.lo j) (g.hi j)
    · obtain ⟨j,hj⟩ := hy
      rw [g.fill_on j hj]
      have hJ := g.interp_mem j hj
      rcases g.sep i j with h | h | h
      · subst j; exact g.interp_mono i hxy
      · exact hI.2.trans (h.trans hJ.1)
      · have he : x=y := le_antisymm hxy (hj.2.trans (h.trans hi.1))
        subst y; exact (g.compatible i j hi hj).le
    · rw [g.fill_off hy]; exact hI.2.trans (le_of_not_ge (fun hn => hy ⟨i,hi.1.trans hxy,hn⟩))
  · rw [g.fill_off hx]
    by_cases hy : ∃ j, y∈Set.Icc (g.lo j) (g.hi j)
    · obtain ⟨j,hj⟩ := hy
      rw [g.fill_on j hj]
      exact (le_of_not_ge (fun hn => hx ⟨j,hn, hxy.trans hj.2⟩)).trans (g.interp_mem j hj).1
    · rw [g.fill_off hy]; exact hxy

theorem fill_surjective : Function.Surjective g.fill := by
  classical
  intro y
  by_cases h : ∃ i, y∈Set.Icc (g.lo i) (g.hi i)
  · obtain ⟨i,hi⟩ := h
    obtain ⟨x,hx,he⟩ := g.interp_onto i hi
    exact ⟨x,(g.fill_on i hx).trans he⟩
  · exact ⟨y,g.fill_off h⟩

theorem fill_continuous : Continuous g.fill := g.fill_mono.continuous_of_surjective g.fill_surjective
end Grid
end UniversalGradient

open Set Filter
namespace UniversalGradient

private theorem width_pos {L : ℝ} (hL : 0<L) (j : ℕ) : 0 < width L j := by
  unfold width; positivity

private theorem width_anti {L : ℝ} (hL : 0<L) : Antitone (width L) := by
  intro i j hij
  unfold width
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  gcongr

private theorem width_half {L : ℝ} (hL : 0<L) (i : ℕ) : width L i ≤ L/2 := by
  have h := width_anti hL (Nat.zero_le i)
  rwa [show width L 0=L/2 by simp [width]] at h

private theorem width_strict {L : ℝ} (hL : 0<L) (j : ℕ) : width L (j+1) < width L j := by
  unfold width
  apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
  push_cast
  linarith

private theorem cell_enclosure {K : Set ℝ} (i : Cell K) :
    i.1.left < leftEnd i ∧ leftEnd i < rightEnd i ∧ rightEnd i < i.1.right := by
  rcases i with ⟨g,b,j⟩
  have hL := sub_pos.mpr g.lt
  have h0 := width_pos hL (j+1)
  have h1 := width_strict hL j
  have h2 := width_half hL j
  cases b <;> simp only [leftEnd,rightEnd,if_true,if_false,Bool.false_eq_true] <;>
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem same_side {L : ℝ} (hL : 0<L) (i j : ℕ) :
    i=j ∨ width L j ≤ width L (i+1) ∨ width L i ≤ width L (j+1) := by
  rcases lt_trichotomy i j with h|h|h
  · exact Or.inr (Or.inl (width_anti hL h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (width_anti hL h))

private theorem cell_separation {K : Set ℝ} (i j : Cell K) :
    i=j ∨ rightEnd i ≤ leftEnd j ∨ rightEnd j ≤ leftEnd i := by
  have hI := cell_enclosure i
  have hJ := cell_enclosure j
  rcases i with ⟨g,b,m⟩
  rcases j with ⟨h,c,n⟩
  rcases g.separation h with hgh|hgh|hgh
  · subst h
    have hL := sub_pos.mpr g.lt
    have hm := width_half hL m
    have hn := width_half hL n
    cases b <;> cases c <;> simp only [leftEnd,rightEnd,if_true,if_false,Bool.false_eq_true]
    · rcases same_side hL m n with e|e|e
      · subst n; exact Or.inl rfl
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
    · rcases same_side hL m n with e|e|e
      · subst n; exact Or.inl rfl
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · exact Or.inr (Or.inl (hI.2.2.le.trans (hgh.trans hJ.1.le)))
  · exact Or.inr (Or.inr (hJ.2.2.le.trans (hgh.trans hI.1.le)))

noncomputable def dustGrid (K : Set ℝ) : Grid (Cell K) where
  lo := leftEnd
  hi := rightEnd
  lt i := (cell_enclosure i).2.1
  sep := cell_separation

theorem cell_disjoint {K : Set ℝ} {x : ℝ} (i : Cell K)
    (hx : x∈Set.Icc (leftEnd i) (rightEnd i)) : x∉K := by
  exact i.1.empty x ⟨(cell_enclosure i).1.trans_le hx.1,hx.2.trans_lt (cell_enclosure i).2.2⟩

theorem cell_error {K : Set ℝ} (hK : K ⊆ Set.Icc 0 1) (i : Cell K)
    {x z : ℝ} (hx : x∈Set.Icc (leftEnd i) (rightEnd i)) (hz : z∈K) :
    rightEnd i - leftEnd i ≤ (3/2 : ℝ) * |x-z|^2 := by
  rcases i with ⟨g,b,j⟩
  let L := g.right-g.left
  have hL : 0<L := sub_pos.mpr g.lt
  have hL' : L≤1 := by dsimp [L]; linarith [(hK g.left_mem).1,(hK g.right_mem).2]
  have hm := mesh_cell hL hL' j
  change 0 < width L (j+1) ∧ width L (j+1) < width L j ∧ _ at hm
  have hd := width_half hL j
  have hz' : z ≤ g.left ∨ g.right ≤ z := by
    by_contra! h
    exact g.empty z h hz
  have hh : width L (j+1) ≤ |x-z| := by
    rcases hx with ⟨hlo,hhi⟩
    dsimp [L] at *
    cases b <;> simp only [leftEnd,rightEnd,Bool.false_eq_true,if_false,if_true] at hlo hhi <;>
      rcases hz' with h|h <;> rcases le_total x z with he|he <;>
      first | (rw [abs_of_nonpos (sub_nonpos.mpr he)]; linarith [hm.2.1]) | (rw [abs_of_nonneg (sub_nonneg.mpr he)]; linarith [hm.2.1])
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.1.le hh 2) (show 0≤(3/2:ℝ) by norm_num))
  have hw : rightEnd (g,b,j)-leftEnd (g,b,j) = width L j-width L (j+1) := by
    cases b <;> simp [leftEnd,rightEnd,L]
  rw [hw]
  exact hm.2.2.trans h

end UniversalGradient


namespace UniversalGradient
namespace Grid
variable {ι : Type*} (g : Grid ι)

private noncomputable def chart (i : ι) (t : ℝ) : ℝ :=
  g.lo i + (g.hi i-g.lo i)*t

noncomputable def bad : Set ℝ := ⋃ i, g.chart i '' shortScale.dust

theorem bad_null [Countable ι] {t : ℝ} (ht : 0<t) : Measure.hausdorffMeasure t g.bad = 0 := by
  apply measure_iUnion_null_iff.mpr
  intro i
  let C : ℝ≥0 := ⟨g.hi i-g.lo i,(sub_pos.mpr (g.lt i)).le⟩
  have hL : LipschitzWith C (g.chart i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq,chart]
    change _ ≤ (g.hi i-g.lo i)*|x-y|
    rw [show g.lo i+(g.hi i-g.lo i)*x-(g.lo i+(g.hi i-g.lo i)*y)=(g.hi i-g.lo i)*(x-y) by ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr (g.lt i).le)]
  apply nonpos_iff_eq_zero.mp
  exact (hL.hausdorffMeasure_image_le (d:=t) ht.le _).trans (by rw [VariableDust.short_null ht, mul_zero])

private theorem chart_start (i : ι) : g.lo i∈g.bad := by
  apply Set.mem_iUnion.mpr
  exact ⟨i,0,(point_endpoints shortScale).1,by simp [chart]⟩

private theorem chart_end (i : ι) : g.hi i∈g.bad := by
  apply Set.mem_iUnion.mpr
  exact ⟨i,1,(point_endpoints shortScale).2,by simp [chart]⟩

theorem fill_flat {x : ℝ} (i : ι) (hx : x∈Set.Icc (g.lo i) (g.hi i)) (hE : x ∉ g.bad) :
    HasDerivAt g.fill 0 x := by
  have hL := sub_pos.mpr (g.lt i)
  let p (y : ℝ) := (y-g.lo i)/(g.hi i-g.lo i)
  have hp : Continuous p := (continuous_id.sub continuous_const).div_const _
  have hn : p x ∉ shortScale.dust := by
    intro h
    apply hE
    apply Set.mem_iUnion.mpr
    refine ⟨i,p x,h,?_⟩
    dsimp [chart,p]; field_simp; ring
  have hopen : x∈Set.Ioo (g.lo i) (g.hi i) :=
    ⟨lt_of_le_of_ne hx.1 (fun h => hE (h ▸ g.chart_start i)),
     lt_of_le_of_ne hx.2 (fun h => hE (h.symm ▸ g.chart_end i))⟩
  apply (hasDerivAt_const x (g.fill x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hopen, hp.continuousAt.eventually (staircase_locally_constant hn)] with y hy he
  rw [g.fill_on i ⟨hy.1.le,hy.2.le⟩,g.fill_on i hx]
  change g.lo i+(g.hi i-g.lo i)*staircase (p y) = g.lo i+(g.hi i-g.lo i)*staircase (p x)
  rw [he]

end Grid
end UniversalGradient

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace UniversalGradient

theorem fill_tangent {K : Set ℝ} (hK : K ⊆ Set.Icc 0 1) {z : ℝ} (hz : z∈K) :
    HasDerivAt (dustGrid K).fill 1 z := by
  let g := dustGrid K
  have hOff : ¬∃ i, z∈Set.Icc (g.lo i) (g.hi i) := by
    rintro ⟨i,hi⟩
    exact cell_disjoint i hi hz
  apply tangent (C:=3/2) (g.fill_off hOff)
  intro y
  by_cases hy : ∃ i, y∈Set.Icc (g.lo i) (g.hi i)
  · obtain ⟨i,hi⟩ := hy
    rw [g.fill_on i hi]
    have hv := g.interp_mem i hi
    have hh : |g.interp i y-y| ≤ g.hi i-g.lo i := by
      rw [abs_le]
      constructor <;> linarith [hv.1,hv.2,hi.1,hi.2]
    exact hh.trans (cell_error hK i hi hz)
  · rw [g.fill_off hy,sub_self,abs_zero]
    positivity

noncomputable def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp_local {x : ℝ} (hx : x∈Set.Ioo 0 1) :
    ∀ᶠ y in 𝓝 x, clamp y = y := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  simp [clamp,min_eq_right hy.2.le,max_eq_right hy.1.le]

theorem clamp_outside {x : ℝ} (hx : x<0 ∨ 1<x) :
    ∀ᶠ y in 𝓝 x, clamp y = clamp x := by
  rcases hx with h|h
  · filter_upwards [Iio_mem_nhds h] with y hy
    have hy' : y<0 := hy
    simp [clamp,min_eq_right (le_trans hy'.le zero_le_one),min_eq_right (le_trans h.le zero_le_one),
      max_eq_left hy'.le,max_eq_left h.le]
  · filter_upwards [Ioi_mem_nhds h] with y hy
    have hy' : 1<y := hy
    simp [clamp,min_eq_left h.le,min_eq_left hy'.le]

end UniversalGradient


open VariableDust Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace UniversalGradient

theorem prescribed_closed (K : Set ℝ) (compact : IsCompact K)
    (bounded : K⊆Icc 0 1) (ends : (0:ℝ)∈K ∧ (1:ℝ)∈K) :
    ∃ (f : ℝ → ℝ) (E : Set ℝ), Continuous f ∧ Monotone f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ, 0<t → Measure.hausdorffMeasure t E=0) ∧
      (∀ x ∈ K∩Ioo 0 1, HasDerivAt f 1 x) ∧
      (∀ x ∉ K∩Ioo 0 1, x∉E → HasDerivAt f 0 x) := by
  let g := dustGrid K
  let B : Set ℝ := {0,1}
  let E := g.bad ∪ B
  let f (x : ℝ) := g.fill (clamp x)
  have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have fixed (u : ℝ) (hu : u ∈ K) : g.fill u = u := by
    apply g.fill_off
    rintro ⟨i,hi⟩
    exact cell_disjoint i hi hu
  have ordered : Monotone f := g.fill_mono.comp (fun _ _ h => max_le_max_left 0 (min_le_min_left 1 h))
  have rangeBound (x : ℝ) : f x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(fixed 0 ends.1).ge.trans (g.fill_mono (le_max_left 0 _)),
     (g.fill_mono (max_le zero_le_one (min_le_left 1 x))).trans (fixed 1 ends.2).le⟩
  refine ⟨f,E,g.fill_continuous.comp hc,ordered,rangeBound,?_,?_,?_⟩
  · intro t ht
    let _ : NullSingletonClass (Measure.hausdorffMeasure t : Measure ℝ) :=
      Measure.nullSingletonClass_hausdorff ℝ ht
    have hfin : B.Finite := by simp [B]
    have hb : Measure.hausdorffMeasure t B=0 := hfin.countable.measure_zero _
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [g.bad_null ht,hb,zero_add]))
  · intro x hx
    apply (fill_tangent bounded hx.1).congr_of_eventuallyEq
    filter_upwards [clamp_local hx.2] with y hy
    simp [f,g,hy]
  · intro x hx he
    by_cases hu : x∈Ioo (0:ℝ) 1
    · have hn : x∉K := fun h => hx ⟨h,hu⟩
      obtain ⟨i,hi⟩ := cell_cover compact ends.1 ends.2 hu hn
      apply (g.fill_flat i hi (fun h => he (Or.inl h))).congr_of_eventuallyEq
      filter_upwards [clamp_local hu] with y hy
      simp [f,hy]
    · have h0 : x≠0 := fun h => he (Or.inr (Or.inl h))
      have h1 : x≠1 := fun h => he (Or.inr (Or.inr (Set.mem_singleton_iff.mpr h)))
      have hout : x<0 ∨ 1<x := by
        by_contra! hh
        exact hu ⟨lt_of_le_of_ne hh.1 h0.symm,lt_of_le_of_ne hh.2 h1⟩
      apply (hasDerivAt_const x (f x)).congr_of_eventuallyEq
      filter_upwards [clamp_outside hout] with y hy
      simp [f,hy]

theorem universal_witness :
    ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ eLpNorm (deriv f) ∞ volume=0 ∧
      ∀ t : ℝ, 0<t → t<1 →
      (∀ᵐ x ∂(Measure.hausdorffMeasure t : Measure ℝ), DifferentiableAt ℝ f x) ∧
        eLpNorm (deriv f) ∞ (Measure.hausdorffMeasure t)=1 := by
  classical
  let K := longScale.dust
  let A := K∩Ioo (0:ℝ) 1
  have bound : K ⊆ Icc 0 1 := by rintro _ ⟨a,rfl⟩; exact point_mem longScale a
  obtain ⟨f,E,hc,ordered,rangeBound,thin,slope,flat⟩ := prescribed_closed K (compact_points longScale) bound (point_endpoints longScale)
  have volumeK : volume K=0 := by simpa only [hausdorffMeasure_real] using long_length_null
  have volumeE : volume E=0 := by simpa only [hausdorffMeasure_real] using thin 1 (by norm_num)
  have hzero : deriv f =ᵐ[volume] 0 := by
    filter_upwards [compl_mem_ae_iff.mpr volumeK,compl_mem_ae_iff.mpr volumeE] with x hk he
    exact (flat x (fun h => hk h.1) he).deriv
  refine ⟨f,hc,ordered,rangeBound,(eLpNorm_congr_ae hzero).trans (by simp),?_⟩
  intro t ht ht1
  let μ : Measure ℝ := Measure.hausdorffMeasure t
  have aeE : Eᶜ∈ae μ := compl_mem_ae_iff.mpr (thin t ht)
  have muA : μ A ≠ 0 := by
    intro hz
    apply long_positive ht ht1
    let _ : NullSingletonClass μ := Measure.nullSingletonClass_hausdorff ℝ ht
    have hb : μ ({0,1}:Set ℝ)=0 := (by simp : ({0,1}:Set ℝ).Finite).countable.measure_zero _
    have sub : K⊆A∪{0,1} := by
      intro x hx
      obtain ⟨lo,hi⟩ := bound hx
      rcases lo.eq_or_lt with e|lt
      · exact Or.inr (Or.inl e.symm)
      rcases hi.eq_or_lt with e|gt
      · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr e))
      · exact Or.inl ⟨hx,lt,gt⟩
    change μ K=0
    exact nonpos_iff_eq_zero.mp <| (measure_mono sub).trans <| (measure_union_le _ _).trans (by rw [hz,hb,zero_add])
  constructor
  · filter_upwards [aeE] with x he
    by_cases h : x∈A
    · exact (slope x h).differentiableAt
    · exact (flat x h he).differentiableAt
  · have h : deriv f =ᵐ[μ] A.indicator (fun _ => (1:ℝ)) := by
      filter_upwards [aeE] with x he
      by_cases hx : x∈A
      · rw [indicator_of_mem hx]; exact (slope x hx).deriv
      · rw [indicator_of_notMem hx]; exact (flat x hx he).deriv
    rw [eLpNorm_congr_ae h,eLpNorm_exponent_top,eLpNormEssSup_indicator_const_eq A _ muA]
    simp

end UniversalGradient

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace UniversalGradient
abbrev Line := EuclideanSpace ℝ (Fin 1)

noncomputable def axis : Line ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x default‖=‖x‖
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_one,Real.sqrt_sq (norm_nonneg _)]
    rfl

theorem transfer_norm (f : ℝ → ℝ) (t : ℝ) :
    eLpNormEssSup (fderiv ℝ (f ∘ axis)) (Measure.hausdorffMeasure t) =
      eLpNorm (deriv f) ∞ (Measure.hausdorffMeasure t) := by
  let μ : Measure Line := Measure.hausdorffMeasure t
  have same (x : Line) : ‖fderiv ℝ (f ∘ axis) x‖ = ‖deriv f (axis x)‖ := by
    change ‖fderiv ℝ (f ∘ axis.toContinuousLinearEquiv) x‖=_
    rw [axis.toContinuousLinearEquiv.comp_right_fderiv]
    exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ axis).trans norm_deriv_eq_norm_fderiv.symm
  rw [←eLpNorm_exponent_top]
  calc
    _ = eLpNorm (deriv f ∘ axis) ∞ μ := eLpNorm_congr_norm_ae (.of_forall same)
    _ = eLpNorm (deriv f) ∞ (Measure.map axis μ) :=
      (axis.toHomeomorph.measurableEmbedding.eLpNorm_map_measure).symm
    _ = _ := by rw [show Measure.map axis μ = Measure.hausdorffMeasure t from axis.toIsometryEquiv.map_hausdorffMeasure t]

theorem transfer_differentiable (f : ℝ → ℝ) (t : ℝ)
    (h : ∀ᵐ z ∂(Measure.hausdorffMeasure t : Measure ℝ), DifferentiableAt ℝ f z) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure t : Measure Line), DifferentiableAt ℝ (f ∘ axis) x := by
  have he := (axis.toIsometryEquiv.measurePreserving_hausdorffMeasure t).quasiMeasurePreserving.ae h
  filter_upwards [he] with x hx
  exact hx.comp x axis.toContinuousLinearEquiv.differentiableAt

end UniversalGradient


open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace UniversalGradient

/-- One function on the one-dimensional Euclidean space of the registered
question, with the actual Fréchet operator norm and all real fractional exponents. -/
theorem simultaneous_frechet :
    ∃ F : Line → ℝ, Continuous F ∧
      eLpNormEssSup (fderiv ℝ F) (Measure.hausdorffMeasure 1)=0 ∧
      ∀ t : ℝ, 0<t → t<1 →
        (∀ᵐ x ∂(Measure.hausdorffMeasure t : Measure Line), DifferentiableAt ℝ F x) ∧
        eLpNormEssSup (fderiv ℝ F) (Measure.hausdorffMeasure t)=1 := by
  obtain ⟨f,hc,_,_,h1,hu⟩ := universal_witness
  refine ⟨f ∘ axis,hc.comp axis.continuous,(transfer_norm f 1).trans ?_,?_⟩
  · simpa only [hausdorffMeasure_real] using h1
  · intro t ht ht1
    obtain ⟨diff,norm⟩ := hu t ht ht1
    exact ⟨transfer_differentiable f t diff,(transfer_norm f t).trans norm⟩

end UniversalGradient


open Filter MeasureTheory
open scoped Topology ENNReal

namespace UniversalGradient
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Differentiability at one common point passes to a limit under convergence
of the local Lipschitz errors. The bound holds separately for every index. -/
theorem stable_at {f : ℕ → E → F} {g : E → F} {x : E} {c : ℕ → ℝ}
    (nn : ∀ n, 0 ≤ c n) (small : Tendsto c atTop (𝓝 0))
    (near : ∀ n, ∀ᶠ y in 𝓝 x,
      ‖(f n y - f n x) - (g y - g x)‖ ≤ c n * ‖y-x‖)
    (diff : ∀ n, DifferentiableAt ℝ (f n) x) :
    DifferentiableAt ℝ g x ∧ ∀ n, ‖fderiv ℝ (f n) x - fderiv ℝ g x‖ ≤ c n := by
  let D (n : ℕ) := fderiv ℝ (f n) x
  have derivD (n : ℕ) : HasFDerivAt (f n) (D n) x := (diff n).hasFDerivAt
  have pair (n m : ℕ) : ‖D n - D m‖ ≤ c n + c m := by
    apply ((derivD n).sub (derivD m)).le_of_lip' (add_nonneg (nn n) (nn m))
    filter_upwards [near n,near m] with y hn hm
    set u := (f n y - f n x) - (g y - g x)
    set v := (f m y - f m x) - (g y - g x)
    change ‖(f n y - f m y) - (f n x - f m x)‖ ≤ _
    rw [show (f n y - f m y) - (f n x - f m x) = u-v by dsimp [u,v]; abel, add_mul]
    exact (norm_sub_le u v).trans (add_le_add hn hm)
  have hc : CauchySeq D := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (small.eventually_lt_const (by linarith : 0 < ε/2))
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    linarith [pair i j,hN i hi,hN j hj]
  obtain ⟨A,lim⟩ := cauchySeq_tendsto_of_complete hc
  have error (n : ℕ) : ‖D n-A‖ ≤ c n := by
    have h := le_of_tendsto_of_tendsto' ((tendsto_const_nhds.sub lim).norm)
      (tendsto_const_nhds.add small) (pair n)
    simpa using h
  have hA : HasFDerivAt g A x := by
    apply HasFDerivAt.of_isLittleO
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨n,hn⟩ := (small.eventually_lt_const (by linarith : 0 < ε/3)).exists
    have lin := Asymptotics.isLittleO_iff.mp (derivD n).isLittleO (by linarith : 0 < ε/3)
    filter_upwards [near n,lin] with y hs hd
    let v := y-x
    let u := (f n y-f n x)-(g y-g x)
    let w := f n y-f n x-D n v
    have alg : g y - g x - A v = -u + w + (D n-A) v := by
      simp only [sub_apply]; dsimp [u,w]; abel
    change ‖g y-g x-A v‖ ≤ ε*‖v‖
    rw [alg]
    calc
      _ ≤ ‖-u+w‖+‖(D n-A) v‖ := norm_add_le _ _
      _ ≤ (‖u‖+‖w‖) + ‖D n-A‖*‖v‖ := by
        rw [← norm_neg u]
        exact add_le_add (norm_add_le _ _) ((D n-A).le_opNorm v)
      _ ≤ (c n*‖v‖+(ε/3)*‖v‖)+c n*‖v‖ := add_le_add (add_le_add hs hd)
        (mul_le_mul_of_nonneg_right (error n) (norm_nonneg _))
      _ ≤ _ := by
        rw [←add_mul,←add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  exact ⟨hA.differentiableAt,fun n => hA.fderiv ▸ error n⟩

/-- Any measure may be used for the common set of differentiability. -/
theorem stable_ae [MeasurableSpace E] (μ : Measure E) {f : ℕ → E → F} {g : E → F}
    {c : ℕ → ℝ} (nn : ∀ n, 0 ≤ c n) (small : Tendsto c atTop (𝓝 0))
    (near : ∀ᵐ x ∂μ, ∀ n, ∀ᶠ y in 𝓝 x,
      ‖(f n y - f n x) - (g y - g x)‖ ≤ c n * ‖y-x‖)
    (diff : ∀ n, ∀ᵐ x ∂μ, DifferentiableAt ℝ (f n) x) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ g x ∧ ∀ n, ‖fderiv ℝ (f n) x - fderiv ℝ g x‖ ≤ c n := by
  filter_upwards [near,ae_all_iff.mpr diff] with x hx hd
  exact stable_at nn small hx hd

/-- Uniform essential convergence of the actual Fréchet gradients under an
arbitrary measure follows from local control of the increment errors. -/
theorem stable_norm [MeasurableSpace E] (μ : Measure E) {f : ℕ → E → F} {g : E → F}
    {c : ℕ → ℝ} (nn : ∀ n, 0 ≤ c n) (small : Tendsto c atTop (𝓝 0))
    (near : ∀ᵐ x ∂μ, ∀ n, ∀ᶠ y in 𝓝 x,
      ‖(f n y - f n x) - (g y - g x)‖ ≤ c n * ‖y-x‖)
    (diff : ∀ n, ∀ᵐ x ∂μ, DifferentiableAt ℝ (f n) x) :
    (∀ᵐ x ∂μ, DifferentiableAt ℝ g x) ∧
    Tendsto (fun n => eLpNormEssSup (fun x => fderiv ℝ (f n) x - fderiv ℝ g x) μ)
      atTop (𝓝 0) := by
  have h := stable_ae μ nn small near diff
  refine ⟨h.mono (fun _ hx => hx.1),?_⟩
  have cap (n : ℕ) : eLpNormEssSup (fun x => fderiv ℝ (f n) x - fderiv ℝ g x) μ ≤
      ENNReal.ofReal (c n) := eLpNormEssSup_le_of_ae_bound (h.mono fun x hx => hx.2 n)
  have lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp small
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Function.comp_def,ENNReal.ofReal_zero] using lim)
    (fun _ => (bot_le : (0 : ℝ≥0∞) ≤ _)) cap

end UniversalGradient

