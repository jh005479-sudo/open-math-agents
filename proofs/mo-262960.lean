import OMAStatements.S_mo_262960

/-!
A sampled word stores a continuous solution at a finite grid of (warped) times.
Each of n independent unit-rate exponential clocks can ring once. The empirical
proportion of clocks that have rung tracks 1-exp(-t), uniformly almost surely.
The state advances along the word at that empirical proportion. Small disjoint
real tags recover the whole state from its observed real value.

The common starting state is assigned x₀. On its first jump it chooses a word with
probability equal to the quantized solution's grid law. In particular its rate to
(w, a specified singleton bit) is precisely the mass of w; the exit rate is n.
After entry each remaining bit flips at rate one. We obtain all finite-dimensional
probabilities of this chain explicitly on the coupling used for uniform convergence.

For geometric fractional noise with drift a*x and dispersion b*x, the grid samples
are x₀ exp(a*t+b*B(t)). Thus the word masses are finite Gaussian probabilities:
the centered vector of B samples has covariance
(t^(2H)+s^(2H)-|t-s|^(2H))/2. The proof verifies the deterministic smooth-driver
equation, its pointwise limit for approximating drivers, and the finite probability
formula. In general, quantized probabilities characterize the exact rates for a
selected solution but need not be easy to calculate. Zero dispersion and drift
2 sqrt(x) show why existence by itself does not identify a unique limit.
-/
noncomputable section
open Finset Real
namespace FractionalChain

/-- The bit starts false and jumps to true after one rate-one exponential waiting time. -/
def bitP (t : ℝ) : Bool → Bool → ℝ
  | false,false => exp (-t)
  | false,true => 1 - exp (-t)
  | true,false => 0
  | true,true => 1

def bitQ : Bool → Bool → ℝ
  | false,false => -1
  | false,true => 1
  | true,_ => 0

theorem bitP_nonneg {t : ℝ} (ht : 0 ≤ t) (a b : Bool) : 0 ≤ bitP t a b := by
  cases a <;> cases b <;> simp [bitP, sub_nonneg,ht,(exp_pos _).le]

theorem bit_sum (t : ℝ) (a : Bool) : (∑ b, bitP t a b) = 1 := by
  cases a <;> simp [Fintype.sum_bool,bitP]

theorem bit_zero (a b : Bool) : bitP 0 a b = if a=b then 1 else 0 := by
  cases a <;> cases b <;> simp [bitP]

theorem bit_add (t s : ℝ) (a b : Bool) :
    bitP (t+s) a b = ∑ c, bitP t a c * bitP s c b := by
  cases a <;> cases b <;> simp [Fintype.sum_bool,bitP,neg_add,exp_add] <;> ring

theorem bit_derivative (a b : Bool) : HasDerivAt (fun t => bitP t a b) (bitQ a b) 0 := by
  have h : HasDerivAt (fun t : ℝ => exp (-t)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).neg.exp)
  cases a <;> cases b
  · exact h
  · simpa [bitP,bitQ,Pi.sub_def] using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub h
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

abbrev Flags (n : ℕ) := Fin n → Bool

def trans {n : ℕ} (t : ℝ) (x y : Flags n) := ∏ i, bitP t (x i) (y i)

theorem trans_nonneg {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (x y : Flags n) : 0 ≤ trans t x y :=
  prod_nonneg fun i _ => bitP_nonneg ht _ _

theorem trans_sum {n : ℕ} (t : ℝ) (x : Flags n) : (∑ y, trans t x y) = 1 := by
  simpa only [trans,← Fintype.prod_sum,bit_sum,prod_const_one]

theorem trans_zero {n : ℕ} (x y : Flags n) : trans 0 x y = if x=y then 1 else 0 := by
  classical
  by_cases e : x=y
  · subst y; simp [trans,bit_zero]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    simp only [trans,bit_zero,e,if_false]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem trans_add {n : ℕ} (t s : ℝ) (x z : Flags n) :
    trans (t+s) x z = ∑ y, trans t x y * trans s y z := by
  simpa only [trans,bit_add t s,← prod_mul_distrib] using
    (Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i c => bitP t (x i) c * bitP s c (z i)))

/-- Each bit that is still false has a separate unit-rate jump. All other off-diagonal
entries vanish. Writing the Kronecker deltas as a product also covers the diagonal. -/
def rate {n : ℕ} (x y : Flags n) : ℝ :=
  ∑ i, (∏ j ∈ (univ.erase i), (if x j=y j then (1:ℝ) else 0)) * bitQ (x i) (y i)

theorem trans_derivative {n : ℕ} (x y : Flags n) :
    HasDerivAt (fun t => trans t x y) (rate x y) 0 := by
  simpa only [trans,rate,bit_zero,smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => bit_derivative (x i) (y i)))

end FractionalChain
end

noncomputable section
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped unitInterval Topology Function
namespace FractionalChain

def freq (u : ℕ → I) (n : ℕ) (x : ℝ) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i ∈ range n, if (u i:ℝ) ≤ x then 1 else 0

theorem freq_mono (u : ℕ → I) (n : ℕ) : Monotone (freq u n) := by
  intro x y h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i _
  split_ifs <;> first | linarith | simp_all

theorem law_at_level {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → I) (hU : ∀ i, HasLaw (U i) volume P) (hI : iIndepFun U P)
    (x : I) :
    ∀ᵐ ω ∂P, Tendsto (fun n => freq (fun i => U i ω) n x) atTop (𝓝 (x:ℝ)) := by
  let f : I → ℝ := (Iic x).indicator (fun _ => (1:ℝ))
  have hm : Measurable f := measurable_const.indicator measurableSet_Iic
  have ident (i : ℕ) := ((hU i).identDistrib (hU 0)).comp hm
  have hfi : Integrable f (volume : Measure I) := (integrable_const (1:ℝ)).indicator measurableSet_Iic
  have hi : Integrable (f ∘ U 0) P := by
    apply (integrable_map_measure hm.aestronglyMeasurable (hU 0).aemeasurable).mp
    rwa [(hU 0).map_eq]
  have hind : iIndepFun (fun i => f ∘ U i) P := hI.comp _ (fun _ => hm)
  have hl := strong_law_ae (fun i => f ∘ U i) hi (fun _ _ h => hind.indepFun h) ident
  have hv : (∫ ω, (f ∘ U 0) ω ∂P) = (x:ℝ) := by
    rw [(hU 0).integral_comp hm.aestronglyMeasurable]
    simp [f,integral_indicator measurableSet_Iic,Measure.real,ENNReal.toReal_ofReal x.2.1]
  rw [hv] at hl
  have eq (ω : Ω) (i : ℕ) : f (U i ω) = if (U i ω:ℝ) ≤ (x:ℝ) then 1 else 0 := by
    by_cases h : U i ω ≤ x
    · have e : (U i ω:ℝ) ≤ (x:ℝ) := h
      simp [f,h,e]
    · have e : ¬(U i ω:ℝ) ≤ (x:ℝ) := h
      simp [f,h,e]
  simpa only [freq,Function.comp_apply,eq,smul_eq_mul] using hl

theorem freq_uniform (u : ℕ → I)
    (hg : ∀ m k : ℕ, 0 < m → k ≤ m →
      Tendsto (fun n => freq u n ((k:ℝ)/m)) atTop (𝓝 ((k:ℝ)/m))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, |freq u n x - x| < ε := by
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (2/ε)
  have hmR : 0 < (m:ℝ) := lt_trans (by positivity : (0:ℝ)<2/ε) hm
  have hmN : 0 < m := by exact_mod_cast hmR
  have hmesh : 1/(m:ℝ) < ε/2 := by
    apply (div_lt_iff₀ hmR).2
    have hh := (div_lt_iff₀ hε).mp hm
    nlinarith
  have hgrid (k : Fin (m+1)) : ∀ᶠ n in atTop, |freq u n ((k.val:ℝ)/m)-(k.val:ℝ)/m| < ε/2 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (hg m k hmN (by omega)) (ε/2) (by positivity))
  filter_upwards [eventually_all.mpr hgrid] with n hn
  intro x hx
  by_cases hx1 : x=1
  · subst x
    have hh := hn (⟨m,by omega⟩ : Fin (m+1))
    simp [ne_of_gt hmR] at hh
    linarith
  let k := ⌊x*(m:ℝ)⌋₊
  have hfloor : (k:ℝ) ≤ x*m := Nat.floor_le (mul_nonneg hx.1 hmR.le)
  have hnext : x*(m:ℝ) < k+1 := Nat.lt_floor_add_one _
  have hkR : (k:ℝ) < m := lt_of_le_of_lt hfloor (by nlinarith [lt_of_le_of_ne hx.2 hx1])
  have hk : k < m := by exact_mod_cast hkR
  have hleft : (k:ℝ)/m ≤ x := (div_le_iff₀ hmR).mpr hfloor
  have hright : x ≤ ((k:ℝ)+1)/m := (le_div_iff₀ hmR).mpr hnext.le
  have hl := abs_lt.mp (hn (⟨k,by omega⟩ : Fin (m+1)))
  have hr := abs_lt.mp (hn (⟨k+1,by omega⟩ : Fin (m+1)))
  simp only [Nat.cast_add,Nat.cast_one,add_div] at hr hright
  have hlow := freq_mono u n hleft
  have hupp := freq_mono u n hright
  apply abs_lt.mpr
  constructor <;> linarith

theorem uniform_iid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → I) (hU : ∀ i, HasLaw (U i) volume P) (hI : iIndepFun U P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |freq (fun i => U i ω) n x - x| < ε := by
  have h (m k : ℕ) : ∀ᵐ ω ∂P, 0 < m → k ≤ m →
      Tendsto (fun n => freq (fun i => U i ω) n ((k:ℝ)/m)) atTop (𝓝 ((k:ℝ)/m)) := by
    by_cases he : 0 < m ∧ k ≤ m
    · have hm : 0<(m:ℝ) := by exact_mod_cast he.1
      have hk : (k:ℝ) ≤ m := by exact_mod_cast he.2
      let x : I := ⟨(k:ℝ)/m,by constructor; positivity; exact (div_le_one hm).mpr hk⟩
      exact (law_at_level P U hU hI x).mono fun _ hx _ _ => hx
    · exact Filter.Eventually.of_forall fun _ hp hk => (he ⟨hp,hk⟩).elim
  filter_upwards [ae_all_iff.mpr (fun m => ae_all_iff.mpr (h m))] with ω hω
  exact freq_uniform _ hω

end FractionalChain
end

noncomputable section
open Finset Set Filter
open scoped unitInterval Topology
namespace FractionalChain

/-- Integer grid levels between -n and n with spacing 1/n. -/
abbrev Letter (n : ℕ) := Set.Icc (-((n:ℤ)^2)) ((n:ℤ)^2)
abbrev Word (n : ℕ) := Fin (n+1) → Letter n

def quantize (n : ℕ) (a : ℝ) : Letter n :=
  ⟨max (-((n:ℤ)^2)) (min ((n:ℤ)^2) ⌊(n:ℝ)*a⌋),
    le_max_left _ _, max_le (by nlinarith [sq_nonneg (n:ℤ)]) (min_le_left _ _)⟩

def level (n : ℕ) (j : Fin (n+1)) : I :=
  ⟨(j.val:ℝ)/n,by
    constructor
    · positivity
    · by_cases h : n=0
      · simp [h]
      · have hj : j.val≤n := by omega
        exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr (by exact_mod_cast hj)⟩

def encodePath (n : ℕ) (f : C(I,ℝ)) : Word n := fun j => quantize n (f (level n j))

def count {n : ℕ} (x : Flags n) : Fin (n+1) :=
  ⟨(univ.filter (fun i => x i=true)).card,
    Nat.lt_succ_of_le (le_trans (card_le_card (filter_subset _ _)) (by simp))⟩

/-- An arbitrarily small displacement distinguishes all states even when their grid levels agree. -/
def marker {S : Type} [Fintype S] (s : S) : ℝ :=
  ((Fintype.equivFin S s).val:ℝ) / ((Fintype.card S:ℝ)+1)

theorem marker_bounds {S : Type} [Fintype S] (s : S) : 0 ≤ marker s ∧ marker s < 1 := by
  constructor
  · unfold marker; positivity
  · apply (div_lt_one (by positivity : (0:ℝ)<(Fintype.card S:ℝ)+1)).mpr
    have h := (Fintype.equivFin S s).isLt
    exact_mod_cast (by omega : (Fintype.equivFin S s).val < Fintype.card S+1)

theorem distinguish {S : Type} [Fintype S] (a : S → ℤ) :
    Function.Injective (fun s => (a s:ℝ) + marker s) := by
  intro s t eq
  have es : ⌊(a s:ℝ)+marker s⌋ = a s := Int.floor_eq_iff.mpr
    (by have h := marker_bounds s; constructor <;> linarith)
  have et : ⌊(a t:ℝ)+marker t⌋ = a t := Int.floor_eq_iff.mpr
    (by have h := marker_bounds t; constructor <;> linarith)
  have h : a s = a t := es.symm.trans ((congrArg Int.floor eq).trans et)
  change (a s:ℝ)+marker s=(a t:ℝ)+marker t at eq
  rw [h] at eq
  have he := add_left_cancel eq
  unfold marker at he
  have hc : (Fintype.card S:ℝ)+1 ≠ 0 := by positivity
  have e : (Fintype.equivFin S s).val = (Fintype.equivFin S t).val := by
    exact_mod_cast (div_left_inj' hc).mp he
  exact (Fintype.equivFin S).injective (Fin.ext e)

abbrev State (n : ℕ) := Word n × Flags n

def ordinate {n : ℕ} (s : State n) : ℤ := (s.1 (count s.2)).val

def realCode {n : ℕ} (s : State n) := ((ordinate s:ℝ) + marker s) / n

theorem realCode_inj {n : ℕ} (hn : 0<n) : Function.Injective (realCode (n := n)) := by
  intro s t h
  apply distinguish ordinate
  exact (div_left_inj' (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)).mp h

theorem unclipped {n : ℕ} {a : ℝ} (h : |a| ≤ (n:ℝ)) : (quantize n a).val = ⌊(n:ℝ)*a⌋ := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have hn : 0≤(n:ℝ) := by positivity
  have hl : (-((n:ℤ)^2):ℤ) ≤ ⌊(n:ℝ)*a⌋ := by
    apply Int.le_floor.mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left lo hn]
  have hh : ⌊(n:ℝ)*a⌋ ≤ ((n:ℤ)^2) := by
    apply Int.floor_le_iff.mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hi hn]
  simp [quantize,min_eq_right hh,max_eq_right hl]

theorem approx_code {n : ℕ} (hn : 0<n) (f : C(I,ℝ)) (x : Flags n)
    (h : |f (level n (count x))| ≤ (n:ℝ)) :
    |realCode (encodePath n f,x) - f (level n (count x))| ≤ 1/n := by
  let a := f (level n (count x))
  let s : State n := (encodePath n f,x)
  change |((ordinate s:ℝ)+marker s)/n-a| ≤ _
  have e : ordinate s = ⌊(n:ℝ)*a⌋ := unclipped h
  rw [e]
  have lo := Int.floor_le ((n:ℝ)*a)
  have hi := Int.lt_floor_add_one ((n:ℝ)*a)
  have hm := marker_bounds s
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    field_simp
    nlinarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]
    field_simp
    nlinarith

end FractionalChain
end

noncomputable section
open Real Finset Set Filter MeasureTheory ProbabilityTheory
open scoped unitInterval Topology
namespace FractionalChain

def elapsed (t : ℝ) := 1 - exp (-t)

def flags (u : ℕ → I) (n : ℕ) (t : ℝ) : Flags n :=
  fun i => decide ((u i:ℝ) ≤ elapsed t)

theorem level_eq_freq (u : ℕ → I) (n : ℕ) (t : ℝ) :
    ((level n (count (flags u n t)) : I) : ℝ) = freq u n (elapsed t) := by
  unfold freq
  rw [← Fin.sum_univ_eq_sum_range]
  simp [level,count,flags,div_eq_inv_mul]

def warped (T : ℝ) (X : C(ℝ,ℝ)) : C(I,ℝ) where
  toFun z := X (-log (max (exp (-T)) (1-(z:ℝ))))
  continuous_toFun := by
    apply X.continuous.comp
    apply Continuous.neg
    apply Continuous.log (by fun_prop)
    intro z
    exact ne_of_gt (lt_of_lt_of_le (exp_pos _) (le_max_left _ _))

theorem elapsed_mem {t : ℝ} (ht : 0≤t) : elapsed t ∈ Icc (0:ℝ) 1 := by
  constructor
  · simp [elapsed,sub_nonneg,ht]
  · have := exp_pos (-t); unfold elapsed; linarith

theorem warped_elapsed {t T : ℝ} (ht : t ∈ Icc 0 T) (X : C(ℝ,ℝ)) :
    warped T X ⟨elapsed t,elapsed_mem ht.1⟩ = X t := by
  have h := exp_le_exp.mpr (neg_le_neg ht.2)
  simp [warped,elapsed,max_eq_right h]

theorem path_approx (T : ℝ) (X : C(ℝ,ℝ)) (u : ℕ → I)
    (hu : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, |freq u n x-x| < e) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) T,
      |realCode (encodePath n (warped T X),flags u n t)-X t| < ε := by
  let f := warped T X
  intro ε hε
  obtain ⟨δ,hδ,hcont⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (max ‖f‖ (2/ε))
  filter_upwards [eventually_ge_atTop N, hu δ hδ] with n hn hfreq
  have hnR : max ‖f‖ (2/ε) < (n:ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hpR := lt_of_le_of_lt (le_max_right ‖f‖ (2/ε)) hnR
  have hnpos : 0 < (n:ℝ) := lt_trans (by positivity : (0:ℝ) < 2/ε) hpR
  have hs : 1/(n:ℝ) < ε/2 := by
    apply (div_lt_iff₀ hnpos).mpr
    have := (div_lt_iff₀ hε).mp hpR
    nlinarith
  intro t ht
  let z : I := ⟨elapsed t,elapsed_mem ht.1⟩
  let y := level n (count (flags u n t))
  have hy : dist y z < δ := by
    change |(y:ℝ)-(z:ℝ)| < δ
    simpa [y,z,level_eq_freq] using hfreq (elapsed t) (elapsed_mem ht.1)
  have hfy : |f y - f z| < ε/2 := hcont hy
  have hbound : |f y| ≤ (n:ℝ) := (f.norm_coe_le_norm y).trans (le_trans (le_max_left _ _) hnR.le)
  have hcode := approx_code (n := n) (by exact_mod_cast hnpos) f (flags u n t) hbound
  have hzx : f z = X t := warped_elapsed ht X
  change |realCode (encodePath n f,flags u n t)-X t| < ε
  calc _ ≤ |realCode (encodePath n f, flags u n t)-f y| + |f y-X t| := abs_sub_le .. 
       _ < ε := by rw [← hzx]; linarith

end FractionalChain
end

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped unitInterval Topology NNReal
namespace FractionalChain

abbrev Step := ℝ≥0 × Bool
def cut (s : ℝ≥0) : I := ⟨elapsed s,elapsed_mem s.2⟩

theorem cut_mono : Monotone cut := by
  intro s t h
  change 1 - exp (-(s:ℝ)) ≤ 1 - exp (-(t:ℝ))
  gcongr

/-- Event in the original uniform seed space for successive observations at the
indicated elapsed times after s. -/
def history (s : ℝ≥0) : List Step → Set I
  | [] => univ
  | (h,b)::xs => (if b then Iic (cut (s+h)) else Ioi (cut (s+h))) ∩ history (s+h) xs

def cylinder (a : Bool) : List Step → ℝ
  | [] => 1
  | (h,b)::xs => bitP h a b * cylinder b xs

theorem history_meas (s : ℝ≥0) (xs : List Step) : MeasurableSet (history s xs) := by
  induction xs generalizing s with
  | nil => exact MeasurableSet.univ
  | cons p xs ih => rcases p with ⟨h,b⟩; cases b <;> simp [history,(ih (s+h))]

theorem past_true {s : ℝ≥0} {u : I} (hu : u ≤ cut s) (xs : List Step) :
    u ∈ history s xs ↔ ∀ p ∈ xs, p.2=true := by
  induction xs generalizing s with
  | nil => simp [history]
  | cons hb xs ih =>
    rcases hb with ⟨h,b⟩
    have hh := hu.trans (cut_mono (show s ≤ s+h by simp))
    cases b <;> simp [history,hh,ih hh,not_lt_of_ge hh]

theorem true_cylinder (xs : List Step) : cylinder true xs = if (∀ p ∈ xs, p.2=true) then 1 else 0 := by
  induction xs with
  | nil => simp [cylinder]
  | cons hb xs ih =>
    rcases hb with ⟨h,b⟩
    cases b
    · have hn : ¬∀ p ∈ (h,false)::xs, p.2=true := fun H => Bool.false_ne_true (H _ List.mem_cons_self)
      rw [if_neg hn]; simp [cylinder,bitP]
    · have he : (∀ p ∈ (h,true)::xs, p.2=true) ↔ ∀ p ∈ xs, p.2=true := by
        constructor
        · exact fun H a ha => H a (List.mem_cons_of_mem _ ha)
        · intro H a ha
          rcases List.mem_cons.mp ha with rfl | hmem
          · rfl
          · exact H a hmem
      rw [if_congr he rfl rfl]
      simp only [cylinder,bitP,one_mul,ih]

theorem survival (s : ℝ≥0) (xs : List Step) :
    volume.real (Ioi (cut s) ∩ history s xs) = exp (-(s:ℝ)) * cylinder false xs := by
  induction xs generalizing s with
  | nil =>
    simp only [history,inter_univ,Measure.real,unitInterval.volume_Ioi,cylinder,mul_one]
    change (ENNReal.ofReal (1-(1-exp (-(s:ℝ))))).toReal = _
    simp [(exp_pos _).le]
  | cons hb xs ih =>
    rcases hb with ⟨h,b⟩
    have ht : cut s ≤ cut (s+h) := cut_mono (by simp)
    have hz : exp (-((s+h:ℝ≥0):ℝ)) = exp (-(s:ℝ))*exp (-(h:ℝ)) := by simp [exp_add,mul_comm]
    cases b
    · have e : Ioi (cut s) ∩ history s ((h,false)::xs) = Ioi (cut (s+h)) ∩ history (s+h) xs := by
        ext u
        simp only [history,Bool.false_eq_true,if_false,mem_inter_iff,mem_Ioi]
        exact ⟨fun hu => hu.2, fun hu => ⟨lt_of_le_of_lt ht hu.1,hu⟩⟩
      rw [e,ih,hz]
      simp [cylinder,bitP,mul_assoc]
    · by_cases all : ∀ p ∈ xs, p.2=true
      · have e : Ioi (cut s) ∩ history s ((h,true)::xs) = Ioc (cut s) (cut (s+h)) := by
          ext u
          simp only [history,ite_true,mem_inter_iff,mem_Iic,mem_Ioi,mem_Ioc]
          exact ⟨fun hu => ⟨hu.1,hu.2.1⟩,fun hu => ⟨hu.1,hu.2,(past_true hu.2 xs).mpr all⟩⟩
        rw [e,Measure.real,unitInterval.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
        simp only [cylinder,bitP,true_cylinder,if_pos all,mul_one]
        change (1-exp (-((s+h:ℝ≥0):ℝ)))-(1-exp (-(s:ℝ))) = _
        rw [hz]; ring
      · have e : Ioi (cut s) ∩ history s ((h,true)::xs) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro u hu
          exact all ((past_true hu.2.1 xs).mp hu.2.2)
        rw [e]
        simp only [cylinder,bitP,true_cylinder,if_neg all,mul_zero,measureReal_empty]

theorem one_clock (xs : List Step) : volume.real (history 0 xs) = cylinder false xs := by
  have h : ((Ioi (cut 0) ∩ history 0 xs) : Set I) =ᵐ[(volume : Measure I)] history 0 xs := by
    have hz : volume (Iic (cut 0)) = 0 := by simp [cut,elapsed]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with u hu
    change ((u ∈ Ioi (cut 0) ∧ u ∈ history 0 xs) = (u ∈ history 0 xs))
    simp [show cut 0 < u from lt_of_not_ge hu]
  rw [← measureReal_congr h]
  simpa using survival 0 xs

end FractionalChain
end

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal unitInterval Topology
namespace FractionalChain

def visit {Ω S : Type*} (Y : ℝ≥0 → Ω → S) (s : ℝ≥0) : List (ℝ≥0 × S) → Set Ω
  | [] => univ
  | (h,y)::xs => {ω | Y (s+h) ω=y} ∩ visit Y (s+h) xs

def weight {S : Type*} (P : ℝ≥0 → S → S → ℝ) (a : S) : List (ℝ≥0 × S) → ℝ
  | [] => 1
  | (h,b)::xs => P h a b * weight P b xs

def stepsAt {n} (i : Fin n) (xs : List (ℝ≥0 × Flags n)) : List Step :=
  xs.map (fun p => (p.1,p.2 i))

theorem flag_visits {Ω : Type*} (U : ℕ → Ω → I) (n : ℕ) (s : ℝ≥0) (xs : List (ℝ≥0 × Flags n)) :
    visit (fun t ω => flags (fun i => U i ω) n t) s xs =
      ⋂ i : Fin n, (U i) ⁻¹' history s (stepsAt i xs) := by
  ext ω
  simp only [mem_iInter,mem_preimage]
  induction xs generalizing s with
  | nil => simp [visit,history,stepsAt]
  | cons p xs ih =>
    rcases p with ⟨h,b⟩
    simp only [visit,stepsAt,List.map_cons,history,mem_inter_iff,mem_setOf_eq]
    rw [ih]
    have he (i : Fin n) : flags (fun j => U j ω) n (s+h) i = b i ↔
        U i ω ∈ (if b i then Iic (cut (s+h)) else Ioi (cut (s+h))) := by
      cases hbi : b i <;> simp [flags,cut,← Subtype.coe_lt_coe,← Subtype.coe_le_coe]
    constructor
    · rintro ⟨h1,h2⟩ i
      exact ⟨(he i).mp (congrFun h1 i),h2 i⟩
    · intro hA
      exact ⟨funext (fun i => (he i).mpr (hA i).1),fun i => (hA i).2⟩

theorem factor_weight {n : ℕ} (x : Flags n) (xs : List (ℝ≥0 × Flags n)) :
    weight (fun h => trans (n := n) h) x xs = ∏ i, cylinder (x i) (stepsAt i xs) := by
  induction xs generalizing x with
  | nil => simp [weight,cylinder,stepsAt]
  | cons p xs ih =>
    rcases p with ⟨h,b⟩
    simp [weight,trans,stepsAt,cylinder,ih,Finset.prod_mul_distrib]

theorem joint_clock {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → I) (hU : ∀ i, HasLaw (U i) volume P) (hi : iIndepFun U P)
    (n : ℕ) (xs : List (ℝ≥0 × Flags n)) :
    P.real (visit (fun t ω => flags (fun i => U i ω) n t) 0 xs) =
      weight (fun h => trans (n := n) h) (fun _ => false) xs := by
  let sets (i : Fin n) := history 0 (stepsAt i xs)
  have hI := hi.precomp (Fin.val_injective (n := n))
  have eq := hI.measure_inter_preimage_eq_mul Finset.univ (sets := sets)
    (fun i _ => history_meas _ _)
  rw [flag_visits,factor_weight]
  simp only [Finset.mem_univ,iInter_true,Finset.prod_const_one] at eq
  calc
    _ = ∏ i : Fin n, P.real ((U i) ⁻¹' sets i) := by
          simpa [Measure.real,Function.comp_def,sets,ENNReal.toReal_prod] using congrArg ENNReal.toReal eq
    _ = _ := by
          apply Finset.prod_congr rfl
          intro i _
          exact ((hU i).measureReal_eq (history_meas 0 (stepsAt i xs))).trans (one_clock _)

end FractionalChain
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace FractionalChain

/-- Even with zero noise, existence alone does not specify a solution law. -/
def drift (x : ℝ) := 2*Real.sqrt x

theorem ambiguous_drift :
    ∃ f g : ℝ → ℝ, f 0=0 ∧ g 0=0 ∧
      (∀ t, 0≤t → HasDerivAt f (drift (f t)) t) ∧
      (∀ t, 0≤t → HasDerivAt g (drift (g t)) t) ∧ f 1 ≠ g 1 := by
  refine ⟨fun _ => 0,fun t => t^2,rfl,by norm_num,?_,?_,by norm_num⟩
  · intro t _
    simpa [drift] using hasDerivAt_const t (0:ℝ)
  · intro t ht
    simpa [drift,Real.sqrt_sq ht] using (hasDerivAt_pow 2 t)

def pointLaw (x : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac x,inferInstance⟩

theorem pointLaw_injective : Function.Injective pointLaw := by
  intro x y h
  have e := congrArg (fun p : ProbabilityMeasure ℝ => (p:Measure ℝ) {x}) h
  by_contra hn
  have hy : y≠x := Ne.symm hn
  simp [pointLaw,Measure.dirac_apply', Pi.single_eq_of_ne hy] at e

theorem no_single_law_limit (ν : ℕ → ProbabilityMeasure ℝ) {a b : ℝ} (hab : a≠b) :
    ¬ (Tendsto ν atTop (𝓝 (pointLaw a)) ∧ Tendsto ν atTop (𝓝 (pointLaw b))) :=
  fun h => hab (pointLaw_injective (tendsto_nhds_unique h.1 h.2))

end FractionalChain
end

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped unitInterval Topology NNReal
namespace FractionalChain

def stateP {n : ℕ} (t : ℝ) (a b : State n) : ℝ :=
  if a.1 = b.1 then trans t a.2 b.2 else 0

def stateQ {n : ℕ} (a b : State n) : ℝ :=
  if a.1 = b.1 then rate a.2 b.2 else 0

theorem stateP_nonneg {n : ℕ} {t : ℝ} (ht : 0≤t) (a b : State n) : 0 ≤ stateP t a b := by
  unfold stateP
  split <;> first | exact trans_nonneg ht _ _ | exact le_rfl

theorem stateP_row {n : ℕ} (t : ℝ) (a : State n) :
    ∑ b, stateP t a b = 1 := by
  classical
  rw [Fintype.sum_prod_type]
  simp [stateP,Finset.sum_ite_irrel,trans_sum]

theorem stateP_deriv {n : ℕ} (a b : State n) :
    HasDerivAt (fun t => stateP t a b) (stateQ a b) 0 := by
  by_cases h : a.1=b.1
  · simpa [stateP,stateQ,h] using trans_derivative a.2 b.2
  · simpa [stateP,stateQ,h] using hasDerivAt_const (0:ℝ) (0:ℝ)

theorem stateP_semigroup {n : ℕ} (s t : ℝ) (a b : State n) :
    stateP (s+t) a b = ∑ c, stateP s a c * stateP t c b := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [stateP,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  split <;> simp_all [trans_add]

section
variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]

def pathWord (T : ℝ) (X : Ω → C(ℝ,ℝ)) (n : ℕ) (ω : Ω) : Word n :=
  encodePath n (warped T (X ω))

theorem pathWord_measurable (T : ℝ) (X : Ω → C(ℝ,ℝ)) (hm : ∀ t, Measurable fun ω => X ω t)
    (n : ℕ) : Measurable (pathWord T X n) := by
  apply measurable_pi_lambda
  intro i
  apply Measurable.subtype_mk
  exact measurable_const.max (measurable_const.min (Int.measurable_floor.comp
    (measurable_const.mul (hm _))))

def process (T : ℝ) (X : Ω → C(ℝ,ℝ)) (U : ℕ → V → I) (n : ℕ) (t : ℝ) (ω : Ω × V) : State n :=
  (pathWord T X n ω.1,flags (fun i => U i ω.2) n t)

/-- A cylinder with fixed word and arbitrary successive flags. Mixed words have empty intersection
because the first coordinate in 'process' is constant in time. -/
theorem process_cylinder (P : Measure Ω) (Q : Measure V) [IsProbabilityMeasure Q]
    (U : ℕ → V → I) (hU : ∀ i, HasLaw (U i) volume Q) (hi : iIndepFun U Q)
    (T : ℝ) (X : Ω → C(ℝ,ℝ)) (n : ℕ) (w : Word n) (xs : List (ℝ≥0 × Flags n)) :
    (P.prod Q).real ({ω | pathWord T X n ω=w} ×ˢ
      visit (fun t v => flags (fun i => U i v) n t) 0 xs) =
      P.real {ω | pathWord T X n ω=w} * weight (fun h => trans (n := n) h) (fun _ => false) xs := by
  rw [← joint_clock Q U hU hi]
  simp [Measure.real,ENNReal.toReal_mul]

theorem process_converges (P : Measure Ω) (Q : Measure V) [IsProbabilityMeasure Q]
    (U : ℕ → V → I) (hU : ∀ i, HasLaw (U i) volume Q) (hi : iIndepFun U Q)
    (T : ℝ) (X : Ω → C(ℝ,ℝ)) :
    ∀ᵐ ω ∂P.prod Q, ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) T,
      |realCode (process T X U n t ω) - X ω.1 t| < ε := by
  have hh := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).tendsto_ae
    (uniform_iid Q U hU hi)
  filter_upwards [hh] with ω hω
  exact path_approx T (X ω.1) _ hω

end
end FractionalChain
end

noncomputable section
open Finset Real
namespace FractionalChain

def untouched (n : ℕ) : Flags n := fun _ => false

def mixture {n : ℕ} (p : Word n → ℝ) (t : ℝ) (b : State n) :=
  p b.1 * trans t (untouched n) b.2

def waiting (n : ℕ) (t : ℝ) := trans t (untouched n) (untouched n)

theorem waiting_eq (n : ℕ) (t : ℝ) : waiting n t = exp (-t)^n := by
  simp [waiting,trans,untouched,bitP]

theorem waiting_add (n : ℕ) (s t : ℝ) :
    waiting n (s+t)=waiting n s * waiting n t := by simp [waiting_eq,exp_add,mul_pow,mul_comm]

theorem mix_next {n : ℕ} (p : Word n → ℝ) (s t : ℝ) (b : State n) :
    ∑ c, mixture p s c * stateP t c b = mixture p (s+t) b := by
  classical
  rw [Fintype.sum_prod_type]
  simp [stateP,mixture,mul_ite,Finset.sum_ite_irrel,trans_add,Finset.mul_sum,mul_assoc]

theorem mix_total {n : ℕ} (p : Word n → ℝ) (hp : ∑ w, p w = 1) (t : ℝ) :
    ∑ b, mixture p t b = 1 := by
  rw [Fintype.sum_prod_type]
  simpa [mixture,← Finset.mul_sum,trans_sum]

/-- A fresh state has the specified initial real value. Its first jump selects the
word with its actual path probability; the unobservable words before that jump
have been summed out. -/
def entry {n : ℕ} (p : Word n → ℝ) (t : ℝ) (b : State n) :=
  mixture p t b - waiting n t * mixture p 0 b

def entranceP {n : ℕ} (p : Word n → ℝ) (t : ℝ) : Option (State n) → Option (State n) → ℝ
  | none,none => waiting n t
  | none,some b => entry p t b
  | some _,none => 0
  | some a,some b => stateP t a b

theorem entry_eq {n : ℕ} (p : Word n → ℝ) (t : ℝ) (b : State n) :
    entry p t b = if b.2=untouched n then 0 else mixture p t b := by
  by_cases h : b.2=untouched n
  · simp [entry,mixture,h,waiting,trans_zero,mul_comm]
  · simp [entry,mixture,trans_zero,h,Ne.symm h]

theorem entry_conv {n : ℕ} (p : Word n → ℝ) (s t : ℝ) (b : State n) :
    waiting n s * entry p t b + ∑ c, entry p s c * stateP t c b = entry p (s+t) b := by
  simp only [entry,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,mix_next,zero_add,waiting_add]
  ring

theorem entranceP_add {n : ℕ} (p : Word n → ℝ) (s t : ℝ) (a b : Option (State n)) :
    entranceP p (s+t) a b = ∑ c, entranceP p s a c * entranceP p t c b := by
  cases a <;> cases b <;> simp [Fintype.sum_option,entranceP,waiting_add,entry_conv,stateP_semigroup]

theorem entranceP_row {n : ℕ} (p : Word n → ℝ) (hp : ∑ w, p w=1) (t : ℝ)
    (a : Option (State n)) : ∑ b, entranceP p t a b = 1 := by
  cases a <;> simp [Fintype.sum_option,entranceP,entry,sum_sub_distrib,← mul_sum,mix_total p hp,stateP_row]

theorem entranceP_nonneg {n : ℕ} (p : Word n → ℝ) (hp : ∀ w, 0≤p w)
    {t : ℝ} (ht : 0≤t) (a b : Option (State n)) : 0≤entranceP p t a b := by
  cases a <;> cases b
  · exact trans_nonneg ht _ _
  · simp only [entranceP,entry_eq]; split
    · exact le_rfl
    · exact mul_nonneg (hp _) (trans_nonneg ht _ _)
  · exact le_rfl
  · exact stateP_nonneg ht _ _

def entranceQ {n : ℕ} (p : Word n → ℝ) : Option (State n) → Option (State n) → ℝ
  | none,none => rate (untouched n) (untouched n)
  | none,some b => if b.2=untouched n then 0 else p b.1 * rate (untouched n) b.2
  | some _,none => 0
  | some a,some b => stateQ a b

theorem entranceP_deriv {n : ℕ} (p : Word n → ℝ) (a b : Option (State n)) :
    HasDerivAt (fun t => entranceP p t a b) (entranceQ p a b) 0 := by
  cases a <;> cases b
  · exact trans_derivative _ _
  · rename_i b
    by_cases h : b.2=untouched n
    · simpa [entranceP,entranceQ,entry_eq,h] using hasDerivAt_const (0:ℝ) (0:ℝ)
    · simpa [entranceP,entranceQ,entry_eq,h,mixture] using (trans_derivative (untouched n) b.2).const_mul (p b.1)
  · exact hasDerivAt_const _ _
  · exact stateP_deriv _ _

end FractionalChain
end

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped unitInterval NNReal Topology
namespace FractionalChain

abbrev Site (n : ℕ) := Option (State n)

def visible {n : ℕ} (w : Word n) (x : Flags n) : Site n :=
  if x=untouched n then none else some (w,x)

def projected {n : ℕ} : Site n → Flags n
  | none => untouched n
  | some b => b.2

def permits {n : ℕ} (w : Word n) : Site n → Prop
  | none => True
  | some b => w=b.1 ∧ b.2≠untouched n

instance {n : ℕ} (w : Word n) (a : Site n) : Decidable (permits w a) := by
  cases a <;> unfold permits <;> infer_instance

theorem visible_eq {n : ℕ} (w : Word n) (x : Flags n) (a : Site n) :
    visible w x = a ↔ permits w a ∧ x=projected a := by
  cases a <;> by_cases h : x=untouched n <;> simp_all [visible,permits,projected,Prod.ext_iff] <;> grind

theorem no_return {n : ℕ} (t : ℝ) {x : Flags n} (hx : x≠untouched n) :
    trans t x (untouched n)=0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  apply Finset.prod_eq_zero (mem_univ i)
  cases h : x i <;> simp_all [untouched,bitP]

def conditional {n : ℕ} (w : Word n) (x : Flags n) : List (ℝ≥0 × Site n) → ℝ
  | [] => 1
  | (h,a)::xs => if permits w a then trans h x (projected a) * conditional w (projected a) xs else 0

theorem active_weight {n : ℕ} (p : Word n → ℝ) (w : Word n) (xs : List (ℝ≥0 × Site n))
    (x : Flags n) (hx : x≠untouched n) :
    weight (fun t => entranceP p t) (some (w,x)) xs = conditional w x xs := by
  induction xs generalizing w x with
  | nil => rfl
  | cons hd xs ih =>
    rcases hd with ⟨h,_ | ⟨v,y⟩⟩
    · simp [weight,entranceP,conditional,permits,projected,no_return _ hx]
    · by_cases hw : w=v <;> by_cases hy : y=untouched n
      all_goals simp_all [weight,conditional,entranceP,stateP,permits,projected,no_return _ hx]

theorem idle_weight {n : ℕ} (p : Word n → ℝ) (hp : ∑ w, p w=1)
    (xs : List (ℝ≥0 × Site n)) :
    weight (fun t => entranceP p t) none xs = ∑ w, p w * conditional w (untouched n) xs := by
  induction xs with
  | nil => simpa [weight,conditional] using hp.symm
  | cons hd xs ih =>
    rcases hd with ⟨h,_ | ⟨v,y⟩⟩
    · simp only [weight,entranceP,conditional,permits,projected,if_true,ih,waiting,Finset.mul_sum]
      apply sum_congr rfl
      intro w _
      simp [mul_left_comm]
    · by_cases hy : y=untouched n
      · simp [weight,entranceP,entry_eq,conditional,permits,hy]
      · simp [weight,entranceP,entry_eq,conditional,permits,projected,hy,mixture,
          active_weight p v xs y hy,mul_ite,mul_assoc]

end FractionalChain
end

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped unitInterval NNReal Topology Function
namespace FractionalChain

def projectSteps {n : ℕ} (xs : List (ℝ≥0 × Site n)) : List (ℝ≥0 × Flags n) :=
  xs.map (fun a => (a.1,projected a.2))

theorem conditional_eq {n : ℕ} (w : Word n) (x : Flags n) (xs : List (ℝ≥0 × Site n)) :
    conditional w x xs = if ∀ p ∈ xs, permits w p.2 then
      weight (fun h => trans (n := n) h) x (projectSteps xs) else 0 := by
  induction xs generalizing x with
  | nil => simp [conditional,weight,projectSteps]
  | cons a xs ih =>
    rcases a with ⟨h,b⟩
    have hc : (∀ p ∈ (h,b)::xs, permits w p.2) ↔ permits w b ∧ ∀ p ∈ xs, permits w p.2 := by
      constructor
      · intro hh
        exact ⟨hh _ (.head _), fun a ha => hh _ (.tail _ ha)⟩
      · rintro ⟨hb,hr⟩ a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hb
        · exact hr a ha
    rw [if_congr hc rfl rfl]
    by_cases h1 : permits w b <;> by_cases h2 : ∀ p ∈ xs, permits w p.2
    all_goals simp [conditional,weight,projectSteps,ih,h1,h2] <;> split_ifs <;> grind

theorem visible_visits {n : ℕ} {V : Type*} (w : Word n) (Y : ℝ≥0 → V → Flags n)
    (s : ℝ≥0) (xs : List (ℝ≥0 × Site n)) :
    visit (fun t v => visible w (Y t v)) s xs =
      if ∀ p ∈ xs, permits w p.2 then visit Y s (projectSteps xs) else ∅ := by
  induction xs generalizing s with
  | nil => simp [visit,projectSteps]
  | cons a xs ih =>
    rcases a with ⟨h,b⟩
    ext v
    have hc : (∀ p ∈ (h,b)::xs, permits w p.2) ↔ permits w b ∧ ∀ p ∈ xs, permits w p.2 := by
      constructor
      · intro hh
        exact ⟨hh _ (.head _), fun a ha => hh _ (.tail _ ha)⟩
      · rintro ⟨hb,hr⟩ a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hb
        · exact hr a ha
    rw [if_congr hc rfl rfl]
    by_cases h1 : permits w b <;> by_cases h2 : ∀ p ∈ xs, permits w p.2
    all_goals simp [visit,projectSteps,visible_eq,ih,h1,h2] <;> tauto

section
variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
def clockFlags (U : ℕ → V → I) (n : ℕ) (t : ℝ≥0) (v : V) := flags (fun i => U i v) n t

theorem visit_measurable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (Y : ℝ≥0 → V → S) (hY : ∀ t, Measurable (Y t)) (s : ℝ≥0) (xs : List (ℝ≥0 × S)) :
    MeasurableSet (visit Y s xs) := by
  induction xs generalizing s with
  | nil => exact MeasurableSet.univ
  | cons a xs ih => exact ((hY _) (measurableSet_singleton a.2)).inter (ih _)

theorem clockFlags_meas (U : ℕ → V → I) (hm : ∀ i, Measurable (U i)) (n : ℕ) (t : ℝ≥0) :
    Measurable (clockFlags U n t) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_to_bool
  have he : (fun v => clockFlags U n t v i) ⁻¹' {true} = {v | (U i v : ℝ) ≤ elapsed t} := by
    ext v
    simp [clockFlags,flags]
  rw [he]
  exact measurableSet_le (measurable_subtype_coe.comp (hm i)) measurable_const

def measuredCylinder {n : ℕ} (W : Ω → Word n) (U : ℕ → V → I) (xs : List (ℝ≥0 × Site n))
    (w : Word n) : Set (Ω × V) :=
  (W ⁻¹' {w}) ×ˢ visit (fun t v => visible w (clockFlags U n t v)) 0 xs

theorem visit_at_word {n : ℕ} (W : Ω → Word n) (U : ℕ → V → I) (s : ℝ≥0)
    (xs : List (ℝ≥0 × Site n)) (z : Ω × V) :
    z ∈ visit (fun t (a : Ω × V) => visible (W a.1) (clockFlags U n t a.2)) s xs ↔
      z.2 ∈ visit (fun t v => visible (W z.1) (clockFlags U n t v)) s xs := by
  induction xs generalizing s with
  | nil => simp [visit]
  | cons hd xs ih => rcases hd with ⟨h,a⟩; simp [visit,ih]

def wordMass {n : ℕ} (P : Measure Ω) (W : Ω → Word n) (w : Word n) := P.real (W ⁻¹' {w})

theorem wordMass_sum {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → Word n)
    (hW : Measurable W) : ∑ w, wordMass P W w=1 := by
  simpa [wordMass] using sum_measureReal_preimage_singleton (μ := P) Finset.univ
    (fun y _ => hW (measurableSet_singleton y))

theorem observation_law {n : ℕ} (P : Measure Ω) (Q : Measure V)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : Ω → Word n) (hW : Measurable W)
    (U : ℕ → V → I) (hm : ∀ i, Measurable (U i)) (hU : ∀ i, HasLaw (U i) volume Q)
    (hi : iIndepFun U Q) (xs : List (ℝ≥0 × Site n)) :
    (P.prod Q).real (visit (fun t (a : Ω × V) => visible (W a.1) (clockFlags U n t a.2)) 0 xs) =
      weight (fun t => entranceP (wordMass P W) t) none xs := by
  classical
  let F := measuredCylinder W U xs
  have he : visit (fun t (a : Ω × V) => visible (W a.1) (clockFlags U n t a.2)) 0 xs = ⋃ w, F w := by
    ext z
    rw [visit_at_word,mem_iUnion]
    constructor
    · intro h
      exact ⟨W z.1,rfl,h⟩
    · rintro ⟨w,hw,h⟩
      change W z.1=w at hw
      simpa [hw] using h
  have hd : Pairwise (Disjoint on F) := by
    intro w v h
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact h (hz.1.symm.trans hz'.1)
  have hmF (w : Word n) : MeasurableSet (F w) := by
    apply (hW (measurableSet_singleton w)).prod
    rw [visible_visits]
    split
    · exact visit_measurable _ (clockFlags_meas U hm n) _ _
    · exact MeasurableSet.empty
  rw [he,measureReal_iUnion_fintype hd hmF,idle_weight _ (wordMass_sum P W hW)]
  apply sum_congr rfl
  intro w _
  change (P.prod Q).real ((W ⁻¹' {w}) ×ˢ _) = wordMass P W w * _
  rw [visible_visits,conditional_eq]
  split
  · rw [show (P.prod Q).real ((W ⁻¹' {w}) ×ˢ visit (clockFlags U n) 0 (projectSteps xs)) =
        wordMass P W w * Q.real (visit (clockFlags U n) 0 (projectSteps xs)) by
          simp [wordMass,Measure.real,ENNReal.toReal_mul]]
    apply congrArg (fun r => wordMass P W w * r)
    exact joint_clock Q U hU hi n (projectSteps xs)
  · simp
end
end FractionalChain
end

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped unitInterval Topology NNReal
namespace FractionalChain

def separate (n : ℕ) (x₀ z : ℝ) : ℝ := if z < x₀ then z else z+1/n

theorem separate_ne {n : ℕ} (hn : 0 < n) (x₀ z : ℝ) : separate n x₀ z ≠ x₀ := by
  have h : (0:ℝ)<1/n := by positivity
  unfold separate
  split <;> linarith

theorem separate_inj {n : ℕ} (hn : 0<n) (x₀ : ℝ) : Function.Injective (separate n x₀) := by
  have h : (0:ℝ)<1/n := by positivity
  intro x y e
  unfold separate at e
  split at e <;> split at e <;> linarith

def readSite {n : ℕ} (x₀ : ℝ) : Site n → ℝ
  | none => x₀
  | some s => separate n x₀ (realCode s)

theorem read_inj {n : ℕ} (hn : 0<n) (x₀ : ℝ) : Function.Injective (readSite (n := n) x₀) := by
  intro a b e
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact ((separate_ne hn x₀ _) e.symm).elim
  | some a =>
    cases b with
    | none => exact ((separate_ne hn x₀ _) e).elim
    | some b => exact congrArg some (realCode_inj hn (separate_inj hn x₀ e))

theorem time_zero {n : ℕ} {T : ℝ} (hT : 0≤T) (X : C(ℝ,ℝ)) :
    warped T X (level n (count (untouched n)))=X 0 := by
  have h : exp (-T) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  simp [warped,level,count,untouched,h,max_eq_right]

theorem visible_error {n : ℕ} (hn : 0<n) {T : ℝ} (hT : 0≤T) (X : C(ℝ,ℝ))
    (x : Flags n) (h : |X 0| ≤ (n:ℝ)) :
    |readSite (X 0) (visible (encodePath n (warped T X)) x) -
        realCode (encodePath n (warped T X),x)| ≤ 1/n := by
  by_cases hx : x=untouched n
  · subst x
    have hzero : visible (encodePath n (warped T X)) (untouched n)=none := if_pos rfl
    rw [hzero]
    change |X 0 - realCode (_,untouched n)| ≤ _
    rw [abs_sub_comm]
    simpa only [time_zero hT] using
      (approx_code hn (warped T X) (untouched n) (by simpa only [time_zero hT] using h))
  · simp only [visible,if_neg hx,readSite,separate]
    split <;> simp [abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/n)]

theorem visible_approx {T : ℝ} (hT : 0≤T) (X : C(ℝ,ℝ)) (u : ℕ → I)
    (hu : ∀ e : ℝ, 0<e → ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, |freq u n x-x| < e) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) T,
      |readSite (X 0) (visible (encodePath n (warped T X)) (flags u n t))-X t| < ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (max |X 0| (2/ε))
  filter_upwards [eventually_ge_atTop N,path_approx T X u hu (ε/2) (by positivity)] with n hn ha
  have hnR : max |X 0| (2/ε) < (n:ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hb := lt_of_le_of_lt (le_max_right _ _) hnR
  have hp : 0 < (n:ℝ) := lt_trans (by positivity : (0:ℝ)<2/ε) hb
  have hs : 1/(n:ℝ)<ε/2 := by
    apply (div_lt_iff₀ hp).mpr
    have := (div_lt_iff₀ hε).mp hb
    nlinarith
  intro t ht
  have hbound := visible_error (by exact_mod_cast hp) hT X (flags u n t)
    ((le_max_left _ _).trans hnR.le)
  exact (abs_sub_le _ _ _).trans_lt (by linarith [ha t ht])
end FractionalChain
end

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped unitInterval Topology
namespace FractionalChain

theorem elapsed_strictMono : StrictMono elapsed := by
  intro x y h
  change 1-exp (-x)<1-exp (-y)
  have := exp_lt_exp.mpr (neg_lt_neg h)
  linarith

theorem elapsed_cont : Continuous elapsed := by unfold elapsed; fun_prop

theorem flags_right (u : ℕ → I) (n : ℕ) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, flags u n s = flags u n t := by
  have he (i : Fin n) : ∀ᶠ s in 𝓝[≥] t, flags u n s i = flags u n t i := by
    by_cases h : (u i:ℝ) ≤ elapsed t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp [flags,h,h.trans (elapsed_strictMono.monotone (show t ≤ s from hs))]
    · have H := elapsed_cont.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge h))
      filter_upwards [H.filter_mono nhdsWithin_le_nhds] with s hs
      simp [flags,h,not_le.mpr hs]
  filter_upwards [eventually_all.mpr he] with s hs
  exact funext hs

theorem flags_left (u : ℕ → I) (n : ℕ) (t : ℝ) :
    ∃ x : Flags n, ∀ᶠ s in 𝓝[<] t, flags u n s=x := by
  let x : Flags n := fun i => decide ((u i : ℝ)<elapsed t)
  refine ⟨x,?_⟩
  have he (i : Fin n) : ∀ᶠ s in 𝓝[<] t, flags u n s i=x i := by
    by_cases h : (u i:ℝ) < elapsed t
    · have H := elapsed_cont.continuousAt.eventually (lt_mem_nhds h)
      filter_upwards [H.filter_mono nhdsWithin_le_nhds] with s hs
      simp [flags,x,h,hs.le]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hh := lt_of_lt_of_le (elapsed_strictMono (show s<t from hs)) (le_of_not_gt h)
      simp [flags,x,h,not_le.mpr hh]
  filter_upwards [eventually_all.mpr he] with s hs
  exact funext hs

theorem seeds_positive {V : Type*} [MeasurableSpace V] (Q : Measure V) (U : ℕ → V → I)
    (hU : ∀ i, HasLaw (U i) volume Q) : ∀ᵐ v ∂Q, ∀ i, (0:ℝ)<U i v := by
  apply ae_all_iff.mpr
  intro i
  have h : ∀ᵐ x ∂(volume : Measure I), x≠0 := by simp [ae_iff]
  have H := ((hU i).ae_iff (p := fun x => x≠0) (by fun_prop)).mpr h
  filter_upwards [H] with v hv
  exact lt_of_le_of_ne (U i v).2.1 (fun he => hv (Subtype.ext he.symm))

end FractionalChain
end

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped unitInterval Topology
namespace FractionalChain

/-- Geometric fractional model with drift a*x and noise coefficient b*x. Its deterministic
smooth-driver solutions give the polygonal (geometric) interpretation for a continuous driver. -/
def exponentialPath (a b x₀ : ℝ) (z : C(ℝ,ℝ)) : C(ℝ,ℝ) where
  toFun t := x₀ * exp (a*t+b*z t)
  continuous_toFun := by fun_prop

theorem smooth_model (a b x₀ : ℝ) (z : C(ℝ,ℝ)) {t dz : ℝ} (hz : HasDerivAt z dz t) :
    HasDerivAt (exponentialPath a b x₀ z)
      (a * exponentialPath a b x₀ z t + b * exponentialPath a b x₀ z t * dz) t := by
  have h := ((((hasDerivAt_id t).const_mul a).add (hz.const_mul b)).exp).const_mul x₀
  change HasDerivAt (fun t => x₀ * exp (a*t+b*z t)) _ t
  convert h using 1 <;> first | rfl | (dsimp [exponentialPath]; ring)

theorem continuous_model (a b x₀ : ℝ) (z : C(ℝ,ℝ)) (t : ℝ) (zₖ : ℕ → C(ℝ,ℝ))
    (h : Tendsto (fun k => zₖ k t) atTop (𝓝 (z t))) :
    Tendsto (fun k => exponentialPath a b x₀ (zₖ k) t) atTop (𝓝 (exponentialPath a b x₀ z t)) := by
  exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.add (tendsto_const_nhds.mul h)))

def gridTime (T : ℝ) (n : ℕ) (j : Fin (n+1)) := -log (max (exp (-T)) (1-(level n j:ℝ)))

def exponentialWord (a b x₀ T : ℝ) (n : ℕ) (v : Fin (n+1) → ℝ) : Word n :=
  fun j => quantize n (x₀ * exp (a*gridTime T n j+b*v j))

theorem exponentialWord_meas (a b x₀ T : ℝ) (n : ℕ) :
    Measurable (exponentialWord a b x₀ T n) := by
  apply measurable_pi_lambda
  intro j
  apply Measurable.subtype_mk
  apply measurable_const.max
  apply measurable_const.min
  apply Int.measurable_floor.comp
  fun_prop [exponentialWord]

/-- Every root rate is computable as a probability for the finite Gaussian vector
of driving samples. The set inside the integral involves only the drift, noise coefficient,
initial condition and grid times. -/
theorem driver_mass {V : Type*} [MeasurableSpace V] (Q : Measure V)
    (B : V → C(ℝ,ℝ)) (a b x₀ T : ℝ) (n : ℕ) (G : Measure (Fin (n+1) → ℝ))
    (hG : HasLaw (fun v j => B v (gridTime T n j)) G Q) (w : Word n) :
    wordMass Q (pathWord T (fun v => exponentialPath a b x₀ (B v)) n) w =
      G.real ((exponentialWord a b x₀ T n) ⁻¹' {w}) := by
  exact hG.measureReal_eq ((exponentialWord_meas a b x₀ T n) (measurableSet_singleton w))

end FractionalChain
end

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped unitInterval Topology NNReal
namespace FractionalChain

def readProcess {Ω V : Type*} (T : ℝ) (X : Ω → C(ℝ,ℝ)) (U : ℕ → V → I)
    (n : ℕ) (t : ℝ) (z : Ω × V) : Site n :=
  visible (pathWord T X n z.1) (flags (fun i => U i z.2) n t)

/-- A continuous process with a specified deterministic start is the almost sure uniform
limit on any prescribed compact time interval of finite-state, time-homogeneous CTMCs.
Each chain's states have distinct real values. -/
theorem approximation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ) (hT : 0≤T) (X : Ω → C(ℝ,ℝ)) (hm : ∀ t, Measurable fun ω => X ω t)
    (x₀ : ℝ) (h₀ : ∀ ω, X ω 0=x₀) :
    ∃ V : Type, ∃ _ : MeasurableSpace V, ∃ Q : Measure V, IsProbabilityMeasure Q ∧
      ∃ Y : (n : ℕ) → ℝ → Ω × V → Site n,
      (∀ n>0, Function.Injective (readSite (n := n) x₀)) ∧
      (∀ n (xs : List (ℝ≥0 × Site n)), (P.prod Q).real (visit (fun t => Y n t) 0 xs) =
        weight (fun h => entranceP (wordMass P (pathWord T X n)) h) none xs) ∧
      (∀ᵐ z ∂P.prod Q, ∀ n, Y n 0 z=none) ∧
      (∀ n t z, (∀ᶠ s in 𝓝[≥] t, Y n s z=Y n t z) ∧
        ∃ q, ∀ᶠ s in 𝓝[<] t, Y n s z=q) ∧
      (∀ᵐ z ∂P.prod Q, ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) T,
        |readSite x₀ (Y n t z)-X z.1 t| < ε) := by
  obtain ⟨V,m,Q,U,hU,hLaw,hi,hProb⟩ := exists_iid ℕ (volume : Measure I)
  refine ⟨V,m,Q,hProb,readProcess T X U,fun n hn => read_inj hn x₀,?_,?_,?_,?_⟩
  · intro n xs
    exact observation_law P Q _ (pathWord_measurable T X hm n) U hU hLaw hi xs
  · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).tendsto_ae
      (seeds_positive Q U hLaw)] with z hz
    intro n
    have he : flags (fun i => U i z.2) n 0 = untouched n := by
      funext i
      simp [flags,elapsed,untouched,not_le.mpr (hz i)]
    simp [readProcess,he,visible]
  · intro n t z
    constructor
    · filter_upwards [flags_right (fun i => U i z.2) n t] with s hs
      simp [readProcess,hs]
    · obtain ⟨x,hx⟩ := flags_left (fun i => U i z.2) n t
      exact ⟨_,hx.mono fun s hs => congrArg (visible (pathWord T X n z.1)) hs⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).tendsto_ae
      (uniform_iid Q U hLaw hi)] with z hz
    simpa only [h₀,readProcess,pathWord] using visible_approx hT (X z.1) (fun i => U i z.2) hz
end FractionalChain
end

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology unitInterval NNReal
namespace FractionalChain

theorem visit_public {Ω S : Type*} (Y : ℝ≥0 → Ω → S) (s : ℝ≥0) (xs : List (ℝ≥0 × S)) :
    OMA.S_mo_262960.visit Y s xs = visit Y s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => rcases a with ⟨h,b⟩; simp [OMA.S_mo_262960.visit,visit,ih]

theorem weight_public {S : Type*} (P : ℝ≥0 → S → S → ℝ) (a : S) (xs : List (ℝ≥0 × S)) :
    OMA.S_mo_262960.weight P a xs = weight P a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons hd xs ih => rcases hd with ⟨h,b⟩; simp [OMA.S_mo_262960.weight,weight,ih]

theorem canApproximate : OMA.S_mo_262960.CanApproximate := by
  intro Ω m P hP T hT X hm x₀ h₀
  obtain ⟨V,mV,Q,hQ,Y,hInj,hLaw,hStart,hCad,hConv⟩ := approximation P T hT X hm x₀ h₀
  let p (n : ℕ) := wordMass P (pathWord T X n)
  let A (n : ℕ) : OMA.S_mo_262960.Chain (Ω × V) :=
    {S := Site n, initial := none, value := readSite x₀, path := Y n,
     kernel := entranceP (p n), generator := entranceQ (p n)}
  refine ⟨V,mV,Q,hQ,A,hInj,?_,hStart,hCad,hConv⟩
  intro n
  refine ⟨rfl,?_,?_,?_,entranceP_deriv _,?_⟩
  · intro t ht
    exact entranceP_nonneg _ (fun _ => measureReal_nonneg) ht
  · intro t _
    exact entranceP_row _ (wordMass_sum P _ (pathWord_measurable T X hm n)) t
  · intro s t i j
    exact entranceP_add _ _ _ _ _
  · intro xs
    rw [visit_public,weight_public]
    exact hLaw n xs

end FractionalChain

open FractionalChain in
theorem OMA.solution : type_of% @OMA.S_mo_262960.main := by
  refine ⟨canApproximate,?_⟩
  obtain ⟨f,g,hf,hg,hf',hg',hne⟩ := ambiguous_drift
  exact ⟨drift,f,g,hf,hg,hf',hg',fun ν => no_single_law_limit ν hne⟩
end
