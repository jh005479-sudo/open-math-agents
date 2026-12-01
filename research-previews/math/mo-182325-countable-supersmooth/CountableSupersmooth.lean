import Mathlib

/-!
# Countable-exception supersmoothness

Joseph Van Name asked whether a smooth function on the line with countably many exceptional
points for each sequence of derivative multipliers must be a polynomial (MathOverflow 182325).
The first part proves the characterization and its compact uncountable witness in one dimension.
The second part proves the operator-norm characterization and a compact witness on any real Banach space.
The simultaneous nonvanishing result is due to Manfred Krüppel (2005), Theorem 7.
Pietro Majer supplied an example for the Lebesgue-null and meager variants formalized in
Left to Solve by @rynkatze. This companion addresses the distinct countable-exception question.

* Original question: https://mathoverflow.net/questions/182325
* Krüppel: https://www.math.uni-rostock.de/math/pub/romako/heft59/kru59.pdf
-/

open Set Filter Topology
open scoped ContDiff
open Set Filter Topology Polynomial
namespace CountableSupersmooth

/-- One coefficient sequence and a single compact uncountable set work
simultaneously for every derivative order. -/
theorem uniform_scaling (u : ℕ → ℝ → ℝ) (hu : ∀ n, Continuous (u n))
    (hunc : ¬({x | ∀ n, u n x ≠ 0} : Set ℝ).Countable) :
    ∃ (a : ℕ → ℝ) (K : Set ℝ), IsCompact K ∧ ¬K.Countable ∧
      ∀ x∈K, ∀ n, 1 ≤ |a n * u n x| := by
  let C : Set (ℝ × (ℕ → ℝ)) := ⋂ n : ℕ, {p | u n p.1 * p.2 n = 1}
  have hs : IsClosed C := isClosed_iInter fun n =>
    isClosed_eq (((hu n).comp continuous_fst).mul ((continuous_apply n).comp continuous_snd)) continuous_const
  have hC {p : ℝ × (ℕ → ℝ)} : p∈C ↔ ∀ n, u n p.1*p.2 n=1 := Set.mem_iInter
  have huc : ¬C.Countable := by
    intro h
    apply hunc
    apply (h.image Prod.fst).mono
    intro x hx
    exact ⟨(x,fun n => (u n x)⁻¹),hC.mpr (fun n => mul_inv_cancel₀ (hx n)),rfl⟩
  obtain ⟨e, he, hcont, hinj⟩ := hs.exists_nat_bool_injection_of_not_countable huc
  let F (b : ℕ → Bool) := (e b).1
  have hinjF : Function.Injective F := by
    intro b c h
    apply hinj
    apply Prod.ext h
    funext n
    have h1 := hC.mp (he (Set.mem_range_self b)) n
    have h2 := hC.mp (he (Set.mem_range_self c)) n
    change (e b).1 = (e c).1 at h
    rw [h] at h1
    exact mul_left_cancel₀ (fun hz => by rw [hz,zero_mul] at h1; exact zero_ne_one h1) (h1.trans h2.symm)
  let K := Set.range F
  have hf : Continuous F := continuous_fst.comp hcont
  have hK : ¬K.Countable := by
    intro hk
    have _ : Countable K := hk.to_subtype
    have _ : Countable (ℕ → Bool) := (hinjF.codRestrict (s:=K) (fun b => Set.mem_range_self b)).countable
    obtain ⟨v,hv⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n,hn⟩ := hv (fun j => !(v j j))
    have h := congrFun hn n
    change v n n = !(v n n) at h
    cases hval : v n n <;> simp [hval] at h
  have hm (n : ℕ) : ∃ b : ℕ → Bool, ∀ c : ℕ → Bool, |(e c).2 n| ≤ |(e b).2 n| := by
    have hc : Continuous (fun z : ℕ → Bool => |(e z).2 n|) :=
      (((continuous_apply n).comp (continuous_snd.comp hcont))).abs
    obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
    exact ⟨b,fun c => hb (Set.mem_univ c)⟩
  choose b hb using hm
  refine ⟨fun n => |(e (b n)).2 n|,K,isCompact_range hf,hK,?_⟩
  rintro _ ⟨c,rfl⟩ n
  have h1 := congrArg abs (hC.mp (he (Set.mem_range_self c)) n)
  rw [abs_mul,abs_one] at h1
  rw [abs_mul,abs_abs]
  change _ ≤ |(e (b n)).2 n| * |u n (e c).1|
  rw [←h1,mul_comm |u n (e c).1|]
  exact mul_le_mul_of_nonneg_right (hb n c) (abs_nonneg _)


def Condition (f : ℝ → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, {x | ¬ Tendsto (fun n => a n * iteratedDeriv n f x) atTop (𝓝 0)}.Countable

theorem countable_nonzeros {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : Condition f) :
    ({x | ∀ n : ℕ, iteratedDeriv n f x ≠ 0} : Set ℝ).Countable := by
  by_contra hn
  obtain ⟨a,K,_,hK,hbound⟩ := uniform_scaling (fun n => iteratedDeriv n f)
    (fun n => hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)) hn
  apply hK ((hs a).mono ?_)
  intro x hx hlim
  have h1 := ge_of_tendsto' ((continuous_abs.tendsto _).comp hlim) (hbound x hx)
  norm_num at h1

theorem polynomial_iterate (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun x => p.eval x) = fun x => (Polynomial.derivative^[n] p).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

theorem polynomial_condition (p : ℝ[X]) : Condition (fun x => p.eval x) := by
  intro a
  have h (x : ℝ) : Tendsto (fun n => a n * iteratedDeriv n (fun y => p.eval y) x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop p.natDegree] with n hn
    simp [polynomial_iterate,Polynomial.iterate_derivative_eq_zero hn]
  simp [h]

/-- Derive the characterization from the simultaneous nonzero-set theorem. -/
theorem polynomial_iff_of_nonzero_set {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hK : (¬∃ p : ℝ[X], f = fun x => p.eval x) →
      ¬({x | ∀ n : ℕ, iteratedDeriv n f x ≠ 0} : Set ℝ).Countable) :
    Condition f ↔ ∃ p : ℝ[X], f = fun x => p.eval x := by
  constructor
  · intro h
    by_contra hn
    exact hK hn (countable_nonzeros hf h)
  · rintro ⟨p,rfl⟩
    exact polynomial_condition p


def germ (f : ℝ → ℝ) (p : ℝ[X]) : Set ℝ :=
  {x | f =ᶠ[𝓝 x] fun y => p.eval y}

def bad (f : ℝ → ℝ) : Set ℝ := (⋃ p : ℝ[X], germ f p)ᶜ

theorem open_germ (f : ℝ → ℝ) (p : ℝ[X]) : IsOpen (germ f p) :=
  isOpen_setOfPred_eventually_nhds

theorem closed_bad (f : ℝ → ℝ) : IsClosed (bad f) :=
  (isOpen_iUnion (open_germ f)).isClosed_compl

theorem germ_unique {f : ℝ → ℝ} {p q : ℝ[X]} {x : ℝ}
    (hp : x∈germ f p) (hq : x∈germ f q) : p=q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply infinite_of_mem_nhds x
  exact hp.symm.trans hq

theorem germ_single {f : ℝ → ℝ} {s : Set ℝ} (hc : IsPreconnected s)
    (hs : s ⊆ (bad f)ᶜ) {x : ℝ} (hx : x∈s) :
    ∃ p : ℝ[X], s ⊆ germ f p := by
  have existsP {t : ℝ} (ht : t∈s) : ∃ q : ℝ[X], t∈germ f q := by
    have hh := hs ht
    simpa only [bad,compl_compl,Set.mem_iUnion] using hh
  obtain ⟨p,hp⟩ := existsP hx
  refine ⟨p,?_⟩
  let v := ⋃ q : {q : ℝ[X] // q≠p}, germ f q.val
  have hv : IsOpen v := isOpen_iUnion fun i => open_germ f i.val
  have hs' : s ⊆ germ f p ∪ v := by
    intro y hy
    obtain ⟨q,hq⟩ := existsP hy
    by_cases he : q=p
    · left; simpa [he] using hq
    · right; exact Set.mem_iUnion.mpr ⟨⟨q,he⟩,hq⟩
  intro y hy
  by_contra hn
  have hyv : y∈v := (hs' hy).resolve_left hn
  obtain ⟨w,hw,hwp,hwv⟩ := hc _ _ (open_germ f p) hv hs' ⟨x,hx,hp⟩ ⟨y,hy,hyv⟩
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hwv
  exact q.property (germ_unique hq hwp)

theorem bad_nonempty {f : ℝ → ℝ} (hf : ¬∃ p : ℝ[X], f = fun x => p.eval x) :
    (bad f).Nonempty := by
  by_contra! hn
  apply hf
  obtain ⟨p,hp⟩ := germ_single (f:=f) isPreconnected_univ (by simp [hn]) (Set.mem_univ (0:ℝ))
  exact ⟨p,funext fun x => (hp (Set.mem_univ x)).self_of_nhds⟩


theorem poly_jets_ext {p q : ℝ[X]} {z : ℝ}
    (h : ∀ n : ℕ, (Polynomial.derivative^[n] p).eval z = (Polynomial.derivative^[n] q).eval z) : p=q := by
  apply Polynomial.taylor_injective z
  ext n
  rw [Polynomial.taylor_coeff,Polynomial.taylor_coeff]
  have he := h n
  rw [←Polynomial.factorial_smul_hasseDeriv] at he
  simp only [LinearMap.smul_apply,Polynomial.eval_smul] at he
  simp only [nsmul_eq_mul] at he
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n) he

theorem germ_deriv_eq {f : ℝ → ℝ} {p : ℝ[X]} {z : ℝ} (hz : z∈germ f p) (n : ℕ) :
    iteratedDeriv n f z = (Polynomial.derivative^[n] p).eval z := by
  have he : iteratedDeriv n f =ᶠ[𝓝 z] iteratedDeriv n (fun x => p.eval x) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using (show f =ᶠ[𝓝 z] (fun y => p.eval y) from hz)
    | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv
  rw [polynomial_iterate] at he
  exact he.self_of_nhds

theorem closure_germ_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {p : ℝ[X]} {z : ℝ}
    (hz : z∈closure (germ f p)) (n : ℕ) :
    iteratedDeriv n f z = (Polynomial.derivative^[n] p).eval z := by
  have he : Set.EqOn (iteratedDeriv n f) (fun x => (Polynomial.derivative^[n] p).eval x) (germ f p) :=
    fun _ hx => germ_deriv_eq hx n
  exact he.closure (hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)) (Polynomial.continuous _) hz


theorem perfect_bad {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : Perfect (bad f) := by
  refine ⟨closed_bad f,?_⟩
  intro x hx
  rw [accPt_iff_frequently]
  by_contra hn
  have hi : ∀ᶠ y in 𝓝 x, ¬(y≠x ∧ y∈bad f) := not_frequently.mp hn
  obtain ⟨a,b,hab,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hi
  have hL : Set.Ioo a x ⊆ (bad f)ᶜ :=
    fun y hy h => hI ⟨hy.1,hy.2.trans hab.2⟩ ⟨hy.2.ne,h⟩
  have hR : Set.Ioo x b ⊆ (bad f)ᶜ :=
    fun y hy h => hI ⟨hab.1.trans hy.1,hy.2⟩ ⟨hy.1.ne',h⟩
  obtain ⟨l,hl⟩ := Set.nonempty_Ioo.mpr hab.1
  obtain ⟨r,hr⟩ := Set.nonempty_Ioo.mpr hab.2
  obtain ⟨p,hp⟩ := germ_single isPreconnected_Ioo hL hl
  obtain ⟨q,hq⟩ := germ_single isPreconnected_Ioo hR hr
  have hpl : x∈closure (germ f p) := closure_mono hp (by rw [closure_Ioo hab.1.ne]; exact ⟨hab.1.le,le_rfl⟩)
  have hqr : x∈closure (germ f q) := closure_mono hq (by rw [closure_Ioo hab.2.ne]; exact ⟨le_rfl,hab.2.le⟩)
  have hpq : p=q := poly_jets_ext fun n => (closure_germ_deriv hf hpl n).symm.trans (closure_germ_deriv hf hqr n)
  subst q
  apply hx
  apply Set.mem_iUnion.mpr
  refine ⟨p,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hab] with y hy
  rcases lt_trichotomy y x with h|h|h
  · exact (hp ⟨hy.1,h⟩).self_of_nhds
  · subst y; simpa using closure_germ_deriv hf hpl 0
  · exact (hq ⟨h,hy.2⟩).self_of_nhds


/-- Vanishing of a fixed derivative on an interval gives an actual polynomial
germ, including the center of the interval. -/
theorem germ_of_zero_on {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b z : ℝ}
    (hz : z∈Set.Ioo a b) (n : ℕ) (hn : ∀ y∈Set.Ioo a b, iteratedDeriv n f y=0) :
    z∉bad f := by
  simp only [bad,Set.mem_compl_iff,not_not]
  apply Set.mem_iUnion.mpr
  cases n with
  | zero =>
    refine ⟨0,?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    simpa using hn y hy
  | succ n =>
    let p : ℝ[X] := ∑ k ∈ Finset.range (n+1),
      C ((k.factorial:ℝ)⁻¹ * iteratedDeriv k f z) * (X-C z)^k
    refine ⟨p,?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    by_cases hz' : z=y
    · subst y
      simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,sub_self]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [zero_pow hk]
      · simp
    obtain ⟨w,hw,ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hz'
      ((hf.of_le (show (↑(n+1):ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffOn)
    have hw' : w∈Set.Ioo a b :=
      (ordConnected_Ioo.uIcc_subset hz hy) (Set.uIoo_subset_uIcc_self hw)
    rw [hn w hw',zero_mul,zero_div,sub_eq_zero] at ht
    rw [ht,taylor_within_apply]
    simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hz')
      (hf.of_le (show (k:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt Set.left_mem_uIcc]
    ring


theorem higher_vanish {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {I : Set ℝ} (ho : IsOpen I)
    (n : ℕ) (hn : ∀ z∈I∩bad f, iteratedDeriv n f z = 0) :
    ∀ k : ℕ, ∀ z∈I∩bad f, iteratedDeriv (n+k) f z = 0 := by
  intro k
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    intro z hz
    have hu := ((perfect_bad hf).acc.open_inter ho z hz).uniqueDiffWithinAt (𝕜:=ℝ)
    have hd := (hf.differentiable_iteratedDeriv (n+k) (WithTop.coe_lt_coe.mpr (WithTop.natCast_lt_top _))).differentiableAt (x:=z)
    rw [Nat.add_succ,iteratedDeriv_succ,←hd.derivWithin hu]
    have he : (I∩bad f).EqOn (iteratedDeriv (n+k) f) (fun _ => 0) := fun x hx => ih x hx
    rw [derivWithin_congr he (ih z hz)]
    simp

private theorem touch {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {s : Set ℝ} (hc : IsPreconnected s)
    (hs : s ⊆ (bad f)ᶜ) {y z : ℝ} (hy : y∈s) (hz : z∈closure s) {n : ℕ}
    (hj : ∀ k : ℕ, iteratedDeriv (n+k) f z=0) : iteratedDeriv n f y=0 := by
  obtain ⟨p,hp⟩ := germ_single hc hs hy
  have hpz := closure_mono hp hz
  have he : Polynomial.derivative^[n] p = 0 := by
    apply poly_jets_ext (z:=z)
    intro k
    have ht := (closure_germ_deriv hf hpz (n+k)).symm.trans (hj k)
    rw [Nat.add_comm n k,Function.iterate_add_apply] at ht
    simpa using ht
  rw [germ_deriv_eq (hp hy) n,he,Polynomial.eval_zero]

theorem cannot_vanish_on_bad {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b z : ℝ}
    (hz : z∈Set.Ioo a b ∩ bad f) (n : ℕ) :
    ∃ y∈Set.Ioo a b∩bad f, iteratedDeriv n f y ≠ 0 := by
  by_contra! hn
  let I := Set.Ioo a b
  let B := bad f
  have hJ := higher_vanish hf isOpen_Ioo n hn
  apply germ_of_zero_on hf hz.1 n _ hz.2
  intro y hy
  by_cases hB : y∈B
  · exact hn y ⟨hy,hB⟩
  rcases lt_or_gt_of_ne (show z ≠ y from fun eq => hB (eq ▸ hz.2)) with h|h
  · obtain ⟨w,hw⟩ := (isCompact_Icc.inter_right (closed_bad f)).exists_isGreatest
      (show (Set.Icc z y ∩ B).Nonempty from ⟨z,⟨le_rfl,h.le⟩,hz.2⟩)
    have hwy : w<y := lt_of_le_of_ne hw.1.1.2 (fun e => hB (e ▸ hw.1.2))
    have hwI : w∈I∩B := ⟨⟨hz.1.1.trans_le hw.1.1.1,hwy.trans hy.2⟩,hw.1.2⟩
    have hgood : Set.Ioc w y ⊆ (bad f)ᶜ := by
      intro t ht htB
      exact ht.1.not_ge (hw.2 ⟨⟨hw.1.1.1.trans ht.1.le,ht.2⟩,htB⟩)
    apply touch hf isPreconnected_Ioc hgood (Set.right_mem_Ioc.mpr hwy)
      (closure_mono Set.Ioo_subset_Ioc_self (by rw [closure_Ioo hwy.ne]; exact ⟨le_rfl,hwy.le⟩))
    exact fun k => hJ k w hwI
  · obtain ⟨w,hw⟩ := (isCompact_Icc.inter_right (closed_bad f)).exists_isLeast
      (show (Set.Icc y z ∩ B).Nonempty from ⟨z,⟨h.le,le_rfl⟩,hz.2⟩)
    have hyw : y<w := lt_of_le_of_ne hw.1.1.1 (fun e => hB (e.symm ▸ hw.1.2))
    have hwI : w∈I∩B := ⟨⟨hy.1.trans hyw,hw.1.1.2.trans_lt hz.1.2⟩,hw.1.2⟩
    have hgood : Set.Ico y w ⊆ (bad f)ᶜ := by
      intro t ht htB
      exact ht.2.not_ge (hw.2 ⟨⟨ht.1,ht.2.le.trans hw.1.1.2⟩,htB⟩)
    apply touch hf isPreconnected_Ico hgood (Set.left_mem_Ico.mpr hyw)
      (closure_mono Set.Ioo_subset_Ico_self (by rw [closure_Ioo hyw.ne]; exact ⟨hyw.le,le_rfl⟩))
    exact fun k => hJ k w hwI


/-- The real-line form of Krüppel's nonzero-derivatives theorem (2005). -/
theorem kruppel {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hpoly : ¬∃ p : ℝ[X], f = fun x => p.eval x) :
    ¬({x | ∀ n : ℕ, iteratedDeriv n f x ≠ 0} : Set ℝ).Countable := by
  let B := bad f
  let E := {x | ∀ n : ℕ, iteratedDeriv n f x ≠ 0}
  have hx := bad_nonempty hpoly
  let _ : Nonempty B := hx.to_subtype
  let _ : CompleteSpace B := (closed_bad f).isComplete.completeSpace_coe
  intro hcount
  let _ : Countable E := hcount.to_subtype
  let S : ℕ ⊕ E → Set B
    | .inl n => {x | iteratedDeriv n f x.val ≠ 0}
    | .inr w => {x | x.val ≠ w.val}
  have ho : ∀ i, IsOpen (S i) := by
    rintro (n|w)
    · exact isOpen_ne_fun ((hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)).comp continuous_subtype_val) continuous_const
    · exact isOpen_ne_fun continuous_subtype_val continuous_const
  have hd : ∀ i, Dense (S i) := by
    rintro (n|w)
    · rw [Metric.dense_iff]
      intro x ε hε
      have hI : x.val ∈ Set.Ioo (x.val-ε) (x.val+ε) := ⟨by linarith,by linarith⟩
      obtain ⟨y,hy,hne⟩ := cannot_vanish_on_bad hf ⟨hI,x.property⟩ n
      refine ⟨⟨y,hy.2⟩,?_,hne⟩
      change dist y x.val < ε
      rw [Real.dist_eq,abs_lt]
      exact ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩
    · rw [Metric.dense_iff]
      intro x ε hε
      by_cases he : x.val=w.val
      · obtain ⟨y,hy,hne⟩ := preperfect_iff_nhds.mp (perfect_bad hf).acc x.val x.property
          (Metric.ball x.val ε) (Metric.ball_mem_nhds x.val hε)
        exact ⟨⟨y,hy.2⟩,hy.1,by change y ≠ w.val; rwa [←he]⟩
      · exact ⟨x,Metric.mem_ball_self hε,he⟩
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  have he : x.val∈E := fun n => Set.mem_iInter.mp hx (Sum.inl n)
  exact Set.mem_iInter.mp hx (Sum.inr ⟨x.val,he⟩) rfl


/-- Van Name's countable-exception variant in one variable. -/
theorem countable_supersmooth_iff_polynomial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Condition f ↔ ∃ p : ℝ[X], f = fun x => p.eval x :=
  polynomial_iff_of_nonzero_set hf (kruppel hf)

/-- A single multiplier sequence works on a whole compact uncountable set,
where every rescaled derivative has absolute value at least one. -/
theorem compact_witness_of_nonpolynomial {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hpoly : ¬∃ p : ℝ[X], f = fun x => p.eval x) :
    ∃ (a : ℕ → ℝ) (K : Set ℝ), IsCompact K ∧ ¬K.Countable ∧
      ∀ x∈K, ∀ n, 1 ≤ |a n*iteratedDeriv n f x| :=
  uniform_scaling (fun n => iteratedDeriv n f) (fun n => hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)) (kruppel hf hpoly)

end CountableSupersmooth

/-! ## Real Banach spaces -/

open scoped ContDiff
open Set Filter Topology Polynomial
namespace CountableSupersmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exceptional set can depend on the chosen sequence of scalars. -/
def OperatorCondition (f : E → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, {x | ¬ Tendsto (fun n => |a n| * ‖iteratedFDeriv ℝ n f x‖) atTop (𝓝 0)}.Countable

theorem line_iterate {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) (t : ℝ) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ => f (s • v)) t =
      iteratedFDeriv ℝ n f (t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  change iteratedDeriv n (f ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hf t (WithTop.coe_le_coe.mpr le_top)]
  simp [L,ContinuousMultilinearMap.compContinuousLinearMap_apply]

theorem polynomial_lines {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : OperatorCondition f) (v : E) :
    ∃ p : ℝ[X], (fun t : ℝ => f (t • v)) = fun t => p.eval t := by
  by_cases hv : v=0
  · subst v
    exact ⟨Polynomial.C (f 0),by simp⟩
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hsm : ContDiff ℝ ∞ (fun t : ℝ => f (t • v)) := hf.comp L.contDiff
  apply (countable_supersmooth_iff_polynomial hsm).mp
  intro a
  let b (n : ℕ) := |a n| * ‖v‖^n
  apply ((hs b).preimage (smul_left_injective ℝ hv)).mono
  intro t hbad
  by_contra hout
  apply hbad
  have hlim : Tendsto (fun n => |b n| * ‖iteratedFDeriv ℝ n f (t • v)‖) atTop (𝓝 0) :=
    by simpa using hout
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro n
  have hop := (iteratedFDeriv ℝ n f (t • v)).le_opNorm (fun _ => v)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hop
  have hb : 0 ≤ b n := mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) _)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hb,line_iterate hf]
  calc
    _ ≤ |a n| * (‖iteratedFDeriv ℝ n f (t • v)‖ * ‖v‖ ^ n) :=
      mul_le_mul_of_nonneg_left hop (abs_nonneg _)
    _ = _ := by dsimp [b]; ring

noncomputable def diagonal (f : E → ℝ) (n : ℕ) (v : E) : ℝ :=
  iteratedFDeriv ℝ n f 0 (fun _ => v)

theorem diagonal_analytic (f : E → ℝ) (n : ℕ) : AnalyticOnNhd ℝ (diagonal f n) univ := by
  intro v _
  exact (iteratedFDeriv ℝ n f 0).analyticAt.comp (analyticAt_pi_iff.mpr (fun _ => analyticAt_id))

theorem line_coeff {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {v : E} {p : ℝ[X]}
    (hp : (fun t : ℝ => f (t • v)) = fun t => p.eval t) (n : ℕ) :
    diagonal f n v = (n.factorial : ℝ) * p.coeff n := by
  have h := line_iterate hf v 0 n
  rw [hp,polynomial_iterate] at h
  simpa [diagonal,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative,Nat.descFactorial_self,nsmul_eq_mul] using h.symm

theorem uniform_line_degree [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hlines : ∀ v : E, ∃ p : ℝ[X], (fun t : ℝ => f (t • v)) = fun t => p.eval t) :
    ∃ N : ℕ, ∀ n>N, ∀ v, diagonal f n v=0 := by
  let S (N : ℕ) : Set E := ⋂ n : ℕ, ⋂ (_ : N < n), {v | diagonal f n v = 0}
  have hc (N : ℕ) : IsClosed (S N) := isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_eq (continuousOn_univ.mp (diagonal_analytic f n).continuousOn) continuous_const
  have hU : ⋃ N, S N = univ := by
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨p,hp⟩ := hlines v
    refine mem_iUnion.mpr ⟨p.natDegree, mem_iInter.mpr (fun n => mem_iInter.mpr (fun hn => ?_))⟩
    change diagonal f n v = 0
    rw [line_coeff hf hp,Polynomial.coeff_eq_zero_of_natDegree_lt hn,mul_zero]
  obtain ⟨N,z,hz⟩ := nonempty_interior_of_iUnion_of_closed hc hU
  refine ⟨N, fun n hn => ?_⟩
  have hloc : diagonal f n =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hz] with v hv
    exact mem_iInter.mp (mem_iInter.mp hv n) hn
  have hglob := (diagonal_analytic f n).eq_of_eventuallyEq (fun _ _ => analyticAt_const) hloc
  exact fun v => congrFun hglob v

/-- One finite Taylor polynomial centered at zero represents the function on the entire space. -/
theorem finite_taylor [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hlines : ∀ v : E, ∃ p : ℝ[X], (fun t : ℝ => f (t • v)) = fun t => p.eval t) :
    ∃ N : ℕ, ∀ v : E,
      f v = ∑ n ∈ Finset.range (N+1), diagonal f n v / n.factorial := by
  obtain ⟨N,hN⟩ := uniform_line_degree hf hlines
  refine ⟨N,fun v => ?_⟩
  obtain ⟨p,hp⟩ := hlines v
  have hdeg : p.natDegree ≤ N := by
    by_contra! h
    have e := line_coeff hf hp p.natDegree
    have hz := hN p.natDegree h v
    have hp0 : p≠0 := by intro he; simp [he] at h
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (by simpa only [Polynomial.coeff_natDegree] using (Polynomial.leadingCoeff_ne_zero.mpr hp0))) (e.symm.trans hz)
  have he := congrFun hp 1
  simp only [one_smul] at he
  rw [he,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  apply Finset.sum_congr rfl
  intro n _
  rw [line_coeff hf hp,one_pow,mul_one,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- A finite formal series about the origin converges to the function on the whole space. -/
def GlobalPolynomial (f : E → ℝ) : Prop :=
  ∃ (p : FormalMultilinearSeries ℝ E ℝ) (N : ℕ), HasFiniteFPowerSeriesOnBall f p 0 N ⊤

theorem global_polynomial_of_lines [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hlines : ∀ v : E, ∃ p : ℝ[X], (fun t : ℝ => f (t • v)) = fun t => p.eval t) :
    GlobalPolynomial f := by
  obtain ⟨N,h⟩ := finite_taylor hf hlines
  let p : FormalMultilinearSeries ℝ E ℝ := fun n =>
    if n≤N then (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 else 0
  refine ⟨p,N+1,HasFiniteFPowerSeriesOnBall.mk' ?_ (by simp) ?_⟩
  · intro n hn
    simp [p,show ¬n≤N by omega]
  · intro y _
    rw [zero_add,h y]
    apply Finset.sum_congr rfl
    intro n hn
    have le : n≤N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    simp [p,le,diagonal,div_eq_inv_mul]

theorem condition_of_global_polynomial {f : E → ℝ} (hp : GlobalPolynomial f) : OperatorCondition f := by
  obtain ⟨p,N,hp⟩ := hp
  intro a
  have hall (x : E) : Tendsto (fun n => |a n| * ‖iteratedFDeriv ℝ n f x‖) atTop (𝓝 0) := by
    have hshift := hp.changeOrigin (y:=x) (by simp)
    rw [zero_add] at hshift
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hd : iteratedFDeriv ℝ n f x = 0 := by
      ext v
      rw [hshift.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace v,hshift.finite n hn]
      simp
    simp [hd]
  simp [hall]

/-- Countable-exception supersmoothness characterizes global continuous polynomials
on every real Banach space, including all finite-dimensional real normed spaces. -/
theorem operator_condition_iff_global_polynomial [CompleteSpace E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) : OperatorCondition f ↔ GlobalPolynomial f :=
  ⟨fun hs => global_polynomial_of_lines hf (polynomial_lines hf hs), condition_of_global_polynomial⟩

/-- For a smooth nonpolynomial on a real Banach space, a single sequence keeps the operator
norms bounded below on a compact uncountable subset of one line through the origin. -/
theorem compact_operator_witness [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hpoly : ¬ GlobalPolynomial f) :
    ∃ (v : E) (a : ℕ → ℝ) (K : Set E), IsCompact K ∧ ¬ K.Countable ∧
      K ⊆ Set.range (fun t : ℝ => t • v) ∧
      ∀ x∈K, ∀ n, 1 ≤ |a n| * ‖iteratedFDeriv ℝ n f x‖ := by
  have h := mt (global_polynomial_of_lines hf) hpoly
  push Not at h
  obtain ⟨v,hv⟩ := h
  have hv0 : v≠0 := by
    intro he
    subst v
    exact hv (Polynomial.C (f 0)) (by simp)
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hsm : ContDiff ℝ ∞ (fun t : ℝ => f (t • v)) := hf.comp L.contDiff
  obtain ⟨a,T,hT,hunc,hbound⟩ := compact_witness_of_nonpolynomial hsm (by simpa using hv)
  refine ⟨v,fun n => |a n| * ‖v‖^n,L '' T,hT.image L.continuous,?_,?_,?_⟩
  · intro hc
    have hi : Function.Injective L := smul_left_injective ℝ hv0
    exact hunc ((hc.preimage hi).mono (Set.subset_preimage_image L T))
  · rintro _ ⟨t,_,rfl⟩
    exact ⟨t,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩ n
    have hb := hbound t ht n
    rw [abs_mul,line_iterate hf] at hb
    have hop := (iteratedFDeriv ℝ n f (t • v)).le_opNorm (fun _ => v)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hop
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) _))]
    calc
      1 ≤ |a n| * |iteratedFDeriv ℝ n f (t • v) (fun _ => v)| := hb
      _ ≤ |a n| * (‖iteratedFDeriv ℝ n f (t • v)‖ * ‖v‖^n) :=
        mul_le_mul_of_nonneg_left hop (abs_nonneg _)
      _ = _ := by change _ = _ * ‖iteratedFDeriv ℝ n f (t • v)‖; ring

end CountableSupersmooth
