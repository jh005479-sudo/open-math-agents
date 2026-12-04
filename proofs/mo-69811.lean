import OMAStatements.S_mo_69811

/-!
Choose with equal probability either the positive or the negative unit square,
and sample uniformly there. Observe the absolute value of the first coordinate
until time one, the signed first coordinate until time two, and then the second
coordinate. The forecast jumps from an equal mixture of the positive and negative
uniform laws to one of these laws. A countable sequence of times approaching one
forces that jump for every version of the regular conditional probabilities.
-/

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_69811
open scoped ENNReal Topology
noncomputable section
namespace ConditionalJump


def posLaw : Measure ℝ := volume.restrict (Ioo 0 1)
def negLaw : Measure ℝ := posLaw.map (- ·)
def middle : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (posLaw + negLaw)
def model : Measure (ℝ × ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • (posLaw.prod posLaw + negLaw.prod negLaw)

def observe (t : ℝ) (w : ℝ × ℝ) : ℝ :=
  if t < 1 then |w.1| else if t < 2 then w.1 else w.2

def later : Kernel ℝ ℝ :=
  Kernel.piecewise measurableSet_Ioi (Kernel.const ℝ posLaw) (Kernel.const ℝ negLaw)
  (s := Ioi 0)

instance pos_prob : IsProbabilityMeasure posLaw := by
  constructor
  simp [posLaw, Real.volume_Ioo]
instance neg_prob : IsProbabilityMeasure negLaw :=
  Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
instance middle_prob : IsProbabilityMeasure middle := by
  constructor
  simp [middle, ENNReal.mul_inv_cancel, ← two_mul]
instance model_prob : IsProbabilityMeasure model := by
  constructor
  simp [model, ENNReal.mul_inv_cancel, ← two_mul]

instance later_markov : IsMarkovKernel later := by unfold later; infer_instance

theorem pos_pos : ∀ᵐ x ∂posLaw, 0 < x :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ h => h.1

theorem neg_neg : ∀ᵐ x ∂negLaw, x < 0 := by
  apply (ae_map_iff measurable_neg.aemeasurable (by measurability)).2
  filter_upwards [pos_pos] with x hx
  simpa

theorem pos_ac : posLaw ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self

theorem neg_ac : negLaw ≪ volume := by
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  exact pos_ac.map measurable_neg

theorem abs_pos : posLaw.map abs = posLaw := by
  refine Eq.trans ?_ (Measure.map_id (μ := posLaw))
  apply Measure.map_congr
  filter_upwards [pos_pos] with x hx using abs_of_pos hx

theorem abs_neg : negLaw.map abs = posLaw := by
  rw [negLaw,Measure.map_map continuous_abs.measurable measurable_neg]
  simpa [Function.comp_def] using abs_pos

theorem early_joint :
    model.map (fun w => (|w.1|,w.2)) = posLaw.prod middle := by
  let f : ℝ × ℝ → ℝ × ℝ := Prod.map abs id
  have hm : Measurable f := continuous_abs.measurable.prodMap measurable_id
  change model.map f = _
  have h (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      (μ.prod μ).map f = (μ.map abs).prod μ := by
    simpa [f] using (Measure.map_prod_map μ μ continuous_abs.measurable measurable_id).symm
  simp only [model, middle, Measure.map_smul, Measure.map_add _ _ hm, h, abs_neg, abs_pos,
    Measure.prod_smul_right, Measure.prod_add]

theorem late_joint : middle ⊗ₘ later = model := by
  have hp : later =ᵐ[posLaw] Kernel.const ℝ posLaw := by
    filter_upwards [pos_pos] with x hx
    simp [later, Kernel.piecewise_apply, hx]
  have hn : later =ᵐ[negLaw] Kernel.const ℝ negLaw := by
    filter_upwards [neg_neg] with x hx
    simp [later, Kernel.piecewise_apply, not_lt_of_gt hx]
  rw [middle, Measure.compProd_smul_left, Measure.compProd_add_left,
    Measure.compProd_congr hp, Measure.compProd_congr hn]
  simp [model, Measure.compProd_const]

theorem late_marginal : model.map Prod.fst = middle := by
  simp [model,middle,Measure.map_add _ _ measurable_fst,Measure.map_smul]

theorem early_marginal : model.map (fun w => |w.1|) = posLaw := by
  change model.map (abs ∘ Prod.fst) = _
  rw [← Measure.map_map continuous_abs.measurable measurable_fst, late_marginal]
  simp only [middle, Measure.map_smul, Measure.map_add _ _ continuous_abs.measurable, abs_pos, abs_neg]
  rw [← two_smul ℕ posLaw, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
  norm_num [ENNReal.inv_mul_cancel]


def earlyK : Markov := ⟨Kernel.const ℝ middle, inferInstance⟩
def lateK : Markov := ⟨later, inferInstance⟩
def forecasts (t : ℝ) : Markov := if t < 1 then earlyK else lateK

theorem middle_ac : middle ≪ volume := by
  intro s hs
  simp [middle, pos_ac hs, neg_ac hs]

theorem forecasts_ac (t x : ℝ) : (forecasts t).1 x ≪ volume := by
  by_cases h : t < 1
  · simpa [forecasts,h,earlyK] using middle_ac
  · simp only [forecasts,h,if_false,lateK,later,Kernel.piecewise_apply]
    split <;> simp [pos_ac,neg_ac]

theorem obs_early {t : ℝ} (h : t < 1) : observe t = (fun w => |w.1|) := by
  funext w; simp [observe,h]
theorem obs_late {t : ℝ} (h : ¬t < 1) (ht : t < 2) : observe t = Prod.fst := by
  funext w; simp [observe,h,ht]

theorem forecasts_regular : Regular model observe forecasts := by
  intro t ht
  by_cases h : t < 1
  · simpa [obs_early h,observe,h,forecasts,earlyK,early_marginal,Measure.compProd_const] using early_joint
  · simpa [obs_late h ht.2,observe,h,ht.2,forecasts,lateK,late_marginal] using late_joint.symm

theorem measurable_observe (t : ℝ) : Measurable (observe t) := by
  unfold observe
  split_ifs <;> fun_prop

theorem history_encodes (t s : ℝ) (ht : t < 2) (hs : s ≤ t) :
    ∃ g : ℝ → ℝ, Measurable g ∧ observe s = g ∘ observe t := by
  by_cases h : t < 1
  · exact ⟨id,measurable_id,by ext w; simp [observe,h,lt_of_le_of_lt hs h]⟩
  · by_cases k : s < 1
    · exact ⟨abs,continuous_abs.measurable,by ext w; simp [observe,h,k,ht]⟩
    · exact ⟨id,measurable_id,by ext w; simp [observe,h,k,ht,lt_of_le_of_lt hs ht]⟩

theorem separate_laws : middle ≠ posLaw ∧ middle ≠ negLaw := by
  have hp : posLaw (Ioi 0) = 1 := by
    calc _ = posLaw univ := measure_congr (pos_pos.mono (fun x hx => by apply propext; change (0 < x) ↔ True; simp [hx]))
         _ = 1 := measure_univ
  have hn : negLaw (Ioi 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (neg_neg.mono (fun x hx => not_lt_of_gt hx))
  have hm : middle (Ioi 0) = (2:ℝ≥0∞)⁻¹ := by simp [middle,hp,hn]
  constructor
  · intro he
    rw [he,hp] at hm
    have hr := congrArg ENNReal.toReal hm
    norm_num at hr
  · intro he
    rw [he,hn] at hm
    have hr := congrArg ENNReal.toReal hm
    norm_num at hr

def seqTime (n : ℕ) : ℝ := n / ((n : ℝ) + 1)
theorem seq_nonneg (n : ℕ) : 0 ≤ seqTime n := by unfold seqTime; positivity
theorem seq_lt (n : ℕ) : seqTime n < 1 := by
  unfold seqTime
  rw [div_lt_one (by positivity)]
  linarith
theorem seq_lim : Tendsto seqTime atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1

theorem forced (K : ℝ → Markov) (hK : Regular model observe K) (t : ℝ) (ht : t ∈ Ico (0:ℝ) 2) :
    (K t).1 =ᵐ[model.map (observe t)] (forecasts t).1 := by
  letI := (K t).2
  letI := (forecasts t).2
  exact Kernel.ae_eq_of_compProd_eq ((hK t ht).symm.trans (forecasts_regular t ht))

theorem discontinuous (f : ℝ → ProbabilityMeasure ℝ) (a : Measure ℝ) [IsProbabilityMeasure a]
    (ha : ∀ n, (f (seqTime n) : Measure ℝ) = a) (hb : (f 1 : Measure ℝ) ≠ a) :
    ¬ ContinuousAt f 1 := by
  intro hc
  have hconst : ∀ n, f (seqTime n) = (⟨a,inferInstance⟩ : ProbabilityMeasure ℝ) :=
    fun n => Subtype.ext (ha n)
  have hlim := hc.tendsto.comp seq_lim
  let b : ProbabilityMeasure ℝ := ⟨a,inferInstance⟩
  have he : f 1 = b := by
    apply tendsto_nhds_unique hlim
    change Tendsto (fun n => f (seqTime n)) atTop (𝓝 b)
    simpa only [hconst] using (tendsto_const_nhds (x := b) (f := (atTop : Filter ℕ)))
  exact hb (congrArg (fun v : ProbabilityMeasure ℝ => (v : Measure ℝ)) he)

theorem jump_fixed (K : ℝ → Markov) (hK : Regular model observe K) :
    ∀ᵐ x ∂posLaw, ¬ ContinuousAt (fun t => lawValue (K t) x) 1 := by
  have he (n : ℕ) : ∀ᵐ x ∂posLaw, (K (seqTime n)).1 x = middle := by
    have h := forced K hK _ ⟨seq_nonneg n,lt_trans (seq_lt n) (by norm_num)⟩
    simpa [obs_early (seq_lt n),forecasts,observe,seq_lt,earlyK,early_marginal,Filter.EventuallyEq] using h
  have h₁ := forced K hK 1 (by constructor <;> norm_num)
  have hlate : ∀ᵐ x ∂middle, (K 1).1 x = later x := by
    simpa [obs_late (t := 1) (by norm_num) (by norm_num),forecasts,lateK,observe,late_marginal,Filter.EventuallyEq] using h₁
  have hl := (ae_add_measure_iff.mp ((Measure.ae_ennreal_smul_measure_iff (by simp [ENNReal.inv_eq_zero] : (2:ℝ≥0∞)⁻¹ ≠ 0)).mp hlate)).1
  filter_upwards [ae_all_iff.mpr he,hl,pos_pos] with x hseq hnow hx
  apply discontinuous (fun t => lawValue (K t) x) middle hseq
  change (K 1).1 x ≠ middle
  simpa [hnow,later,Kernel.piecewise_apply,hx] using separate_laws.1.symm

theorem jump_path (K : ℝ → Markov) (hK : Regular model observe K) :
    ∀ᵐ w ∂model, ¬ ContinuousAt (fun t => lawValue (K t) (observe t w)) 1 := by
  have he (n : ℕ) : ∀ᵐ w ∂model, (K (seqTime n)).1 (observe (seqTime n) w) = middle := by
    have h := ae_of_ae_map (measurable_observe _).aemeasurable
      (forced K hK _ ⟨seq_nonneg n,lt_trans (seq_lt n) (by norm_num)⟩)
    simpa [forecasts,seq_lt,earlyK] using h
  have hl := ae_of_ae_map (measurable_observe _).aemeasurable (forced K hK 1 (by constructor <;> norm_num))
  filter_upwards [ae_all_iff.mpr he,hl] with w hs hh
  apply discontinuous (fun t => lawValue (K t) (observe t w)) middle hs
  change (K 1).1 (observe 1 w) ≠ middle
  rw [hh]
  simp only [forecasts,lt_irrefl,if_false,lateK,later,Kernel.piecewise_apply]
  split <;> simp [separate_laws.1.symm,separate_laws.2.symm]



theorem paths (w : ℝ × ℝ) (t : ℝ) :
    ContinuousWithinAt (fun s => observe s w) (Ici t) t ∧
    ∃ l, Tendsto (fun s => observe s w) (𝓝[<] t) (𝓝 l) := by
  constructor
  · apply tendsto_const_nhds.congr'
    have ge : ∀ᶠ s in 𝓝[≥] t, t ≤ s := self_mem_nhdsWithin
    by_cases h : t < 1
    · filter_upwards [(eventually_lt_nhds h).filter_mono (nhdsWithin_le_nhds (s := Ici t))] with s hs
      simp [observe,h,hs]
    · by_cases h₂ : t < 2
      · filter_upwards [ge,(eventually_lt_nhds h₂).filter_mono (nhdsWithin_le_nhds (s := Ici t))] with s hts hs
        simp [observe,h,h₂,hs,not_lt.mpr ((not_lt.mp h).trans hts)]
      · filter_upwards [ge] with s hs
        simp [observe,h,h₂,not_lt.mpr ((not_lt.mp h).trans hs),not_lt.mpr ((not_lt.mp h₂).trans hs)]
  · have lt : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    by_cases h : t ≤ 1
    · refine ⟨|w.1|,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [lt] with s hs using (by simp [observe,lt_of_lt_of_le hs h])
    · by_cases h₂ : t ≤ 2
      · refine ⟨w.1,tendsto_const_nhds.congr' ?_⟩
        filter_upwards [lt,(eventually_gt_nhds (lt_of_not_ge h)).filter_mono (nhdsWithin_le_nhds (s := Iio t))]
          with s hs h₁ using (by simp [observe,not_lt_of_gt h₁,lt_of_lt_of_le hs h₂])
      · refine ⟨w.2,tendsto_const_nhds.congr' ?_⟩
        filter_upwards [(eventually_gt_nhds (lt_of_not_ge h₂)).filter_mono (nhdsWithin_le_nhds (s := Iio t))]
          with s hs using (by simp [observe,not_lt_of_gt hs,show ¬s < 1 by linarith])

theorem right_stable (t : ℝ) (ht : t < 2) :
    ∃ r > t, ∀ s ∈ Icc t r, observe s = observe t := by
  by_cases h : t < 1
  · refine ⟨(t+1)/2,by linarith,?_⟩
    intro s hs
    have h₁ := hs.2
    rw [obs_early h, obs_early (t := s) (by linarith)]
  · refine ⟨(t+2)/2,by linarith,?_⟩
    intro s hs
    have h₁ := hs.2
    rw [obs_late h ht,obs_late (t := s) (not_lt.mpr ((not_lt.mp h).trans hs.1)) (by linarith)]

theorem terminal_ac : model.map (observe 2) ≪ volume := by
  have h : observe 2 = Prod.snd := by funext w; norm_num [observe]
  rw [h]
  simpa [model,middle,Measure.map_add _ _ measurable_snd,Measure.map_smul] using middle_ac

theorem marginal_ac (t : ℝ) (ht : t < 2) : model.map (observe t) ≪ volume := by
  by_cases h : t < 1
  · rw [obs_early h,early_marginal]; exact pos_ac
  · rw [obs_late h ht,late_marginal]; exact middle_ac


end ConditionalJump

open ConditionalJump in
theorem OMA.solution : type_of% @OMA.S_mo_69811.main := by
  refine ⟨model,observe,model_prob,measurable_observe,paths,?_,right_stable,
    terminal_ac,marginal_ac,?_,⟨forecasts,forecasts_regular,fun t _ x => forecasts_ac t x⟩,?_⟩
  · intro t ht s hs
    exact history_encodes t s ht hs
  · rw [obs_early (t := 0) (by norm_num), early_marginal]; rfl
  · intro K hK
    exact ⟨jump_fixed K hK,jump_path K hK⟩
