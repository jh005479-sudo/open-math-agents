import Mathlib

/-!
# The limit of the constants for iterated harmonic sums

Source: https://mathoverflow.net/questions/511021
Credit: @darylmartis

The question asks whether the constants obtained by subtracting the
corresponding iterated logarithm tend to one as the depth increases.
The existential quantifier below also expresses existence of the defining
limit at each positive depth. The value of `C 0` plays no role.

Julian Ibarz's earlier registered proof (#141584) gives the bound
0 ≤ 1−C r ≤ 1/(r+1), establishing the originally requested limit.
https://github.com/lefttosolve2/open-math-agents/pull/141584

The all-orders tail, adjacent-column logarithmic constants, diagonal growth,
and sharper leading correction below strengthen the registered question.
The source question is by Butterfly. Nolord conjectured the depth limit.
Conrad proved the first exact column and a diagonal bound in the related question
https://mathoverflow.net/a/509777.

The fixed-depth iterated harmonic sums and their asymptotics appear in
J. Marshall Ash, Michael Ash, Rafael Ash, and Ángel Plaza, "Iterated
harmonic numbers", https://arxiv.org/abs/2303.02832, Theorems 1 and 2.
-/

namespace OMA.S_mo_511021

open Filter
open scoped Topology

/-- The triangular sequence in the question, indexed starting at zero. -/
noncomputable def M : ℕ → ℕ → ℝ
  | 0, n => (n : ℝ) + 1
  | r + 1, n => M r n * ∑ p ∈ Finset.range (n + 1), (M r p)⁻¹

noncomputable def partialSum (r N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (M r n)⁻¹

noncomputable def iterLog : ℕ → ℝ → ℝ
  | 0, x => x
  | r + 1, x => Real.log (iterLog r x)


private theorem firstColumn (r : ℕ) : M r 0=1 := by
  induction r with
  | zero => simp [M]
  | succ r ih => simp [M,ih]

private theorem positive (r n : ℕ) : 0<M r n := by
  induction r generalizing n with
  | zero => simp [M];positivity
  | succ r ih =>
    rw [M]
    apply mul_pos (ih n) (Finset.sum_pos' (fun i _ => (inv_pos.mpr (ih i)).le) ?_)
    exact ⟨0,Finset.mem_range.mpr (by omega),inv_pos.mpr (ih 0)⟩

private theorem partialStep (r n : ℕ) : partialSum r (n+1)=partialSum r n+(M r n)⁻¹ := Finset.sum_range_succ ..

private theorem partialOneLe (r n : ℕ) : 1≤partialSum r (n+1) := by
  have h := Finset.single_le_sum (f:=fun i => (M r i)⁻¹) (fun i _ => (inv_pos.mpr (positive r i)).le)
    (show 0∈Finset.range (n+1) from Finset.mem_range.mpr (by omega))
  simpa only [firstColumn,inv_one,partialSum] using h

private theorem denominatorBound (r n : ℕ) : (n:ℝ)+2+r≤M r (n+1) := by
  induction r with
  | zero => simp [M];linarith
  | succ r ih =>
    change _ ≤ M r (n+1)*partialSum r (n+1+1)
    rw [partialStep,mul_add,mul_inv_cancel₀ (positive _ _).ne',Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_left (partialOneLe r n) (positive r (n+1)).le
    linarith

private noncomputable def a (r n : ℕ) : ℝ := (M r (n+1))⁻¹
private noncomputable def h (x : ℝ) := -Real.log (1-x)-x
private noncomputable def defect (r n : ℕ) := h (a r n)
private noncomputable def constants : ℕ → ℝ
  | 0 => Real.eulerMascheroniConstant
  | r+1 => 1-∑' n,defect (r+1) n

private theorem a_pos (r n : ℕ) : 0<a r n := inv_pos.mpr (positive _ _)

private theorem a_bound (r n : ℕ) : a r n≤1/((n:ℝ)+2+r) := by
  rw [one_div]
  exact (inv_le_inv₀ (positive _ _) (by positivity)).mpr (denominatorBound r n)

private theorem a_half (r n : ℕ) : a r n≤1/2 := (a_bound r n).trans (by
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) r])

private theorem h_bounds {x : ℝ} (_hx : 0≤x) (hh : x≤1/2) : 0≤h x ∧ h x≤2*x^2 := by
  have ht : 0<1-x := by linarith
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hi
  have eq : (1-x)⁻¹-1-x=x^2/(1-x) := by field_simp;ring
  have rat : x^2/(1-x)≤2*x^2 := (div_le_iff₀ ht).mpr (by nlinarith [mul_nonneg (sq_nonneg x) (show 0≤1/2-x by linarith)])
  unfold h
  constructor
  · linarith [Real.log_le_sub_one_of_pos ht]
  · linarith

private theorem defect_nonneg (r n : ℕ) : 0≤defect r n := (h_bounds (a_pos r n).le (a_half r n)).1

private theorem majorant (r n : ℕ) : ‖defect r n‖≤2*(1/((n:ℝ)+1)^2) := by
  rw [Real.norm_of_nonneg (defect_nonneg r n)]
  have b : a r n≤1/((n:ℝ)+1) := (a_bound r n).trans (one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) r]))
  calc defect r n ≤ 2*(a r n)^2 := (h_bounds (a_pos r n).le (a_half r n)).2
    _ ≤ 2*(1/((n:ℝ)+1))^2 := by gcongr; exact (a_pos r n).le
    _ = _ := by rw [div_pow,one_pow]

private theorem sumMaj : Summable (fun n : ℕ => 2*(1/((n:ℝ)+1)^2)) := by
  have h := hasSum_zeta_two.summable.comp_injective (i:=Nat.succ) Nat.succ_injective
  simpa [Function.comp_def,Nat.cast_succ] using h.mul_left 2

private theorem sumDefect (r : ℕ) : Summable (defect r) := Summable.of_norm_bounded sumMaj (majorant r)

private theorem a_vanish (n : ℕ) : Tendsto (fun r => a r n) atTop (𝓝 0) := by
  have hi : Tendsto (fun r : ℕ => (n:ℝ)+2+r) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  apply squeeze_zero (fun r => (a_pos r n).le) (fun r => a_bound r n)
  simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hi

private theorem exact_defect (r n : ℕ) :
   partialSum (r+1) (n+1) - Real.log (partialSum r (n+1)) =
     1-∑ k ∈ Finset.range n, defect (r+1) k := by
  induction n with
  | zero => simp [partialSum,firstColumn]
  | succ n ih =>
    have s0 : 0<partialSum r (n+1) := lt_of_lt_of_le zero_lt_one (partialOneLe r n)
    have s1 : 0<partialSum r (n+1+1) := lt_of_lt_of_le zero_lt_one (partialOneLe r (n+1))
    have av : a (r+1) n= (M r (n+1))⁻¹ / partialSum r (n+1+1) := by
      simp [a,M,partialSum,div_eq_mul_inv,mul_comm]
    have ratio : 1-a (r+1) n=partialSum r (n+1)/partialSum r (n+1+1) := by
      rw [av]
      field_simp
      exact sub_eq_iff_eq_add.mpr (by rw [partialStep];ring)
    have dh : defect (r+1) n=Real.log (partialSum r (n+1+1))-Real.log (partialSum r (n+1))-a (r+1) n := by
      rw [defect,h,ratio,Real.log_div s0.ne' s1.ne'];ring
    rw [Finset.sum_range_succ,partialStep (r+1) (n+1)]
    change partialSum (r+1) (n+1)+a (r+1) n-Real.log (partialSum r (n+1+1)) = _
    linarith

private theorem iterLog_grows (r : ℕ) : Tendsto (fun n : ℕ => iterLog r n) atTop atTop := by
  induction r with
  | zero => exact tendsto_natCast_atTop_atTop
  | succ r ih => exact Real.tendsto_log_atTop.comp ih

private theorem log_transfer {f g : ℕ → ℝ} {c : ℝ} (pf : ∀ᶠ n in atTop,0<f n)
    (diff : Tendsto (fun n => f n-g n) atTop (𝓝 c)) (gg : Tendsto g atTop atTop) :
    Tendsto (fun n => Real.log (f n)-Real.log (g n)) atTop (𝓝 0) := by
  have pg := gg.eventually_gt_atTop 0
  have q := (diff.div_atTop gg).add_const (1:ℝ)
  have qr : Tendsto (fun n=>f n/g n) atTop (𝓝 1) := by
    apply (show Tendsto (fun n => (f n-g n)/g n+1) atTop (𝓝 1) by simpa using q).congr'
    filter_upwards [pg] with n hn
    field_simp
    ring
  have loglim : Tendsto (fun n => Real.log (f n/g n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp qr
  apply loglim.congr'
  filter_upwards [pf,pg] with n hn hg
  exact Real.log_div hn.ne' hg.ne'

private theorem partial_limit (r : ℕ) :
    Tendsto (fun N : ℕ => partialSum r N - iterLog (r+1) N) atTop (𝓝 (constants r)) := by
  induction r with
  | zero =>
    simpa [partialSum,M,constants,iterLog,harmonic,Nat.cast_add,Nat.cast_one] using Real.tendsto_harmonic_sub_log
  | succ r ih =>
    have rawshift : Tendsto (fun n : ℕ => partialSum (r+1) (n+1)-Real.log (partialSum r (n+1))) atTop (𝓝 (constants (r+1))) := by
      simp_rw [exact_defect]
      exact tendsto_const_nhds.sub (sumDefect (r+1)).hasSum.tendsto_sum_nat
    have raw : Tendsto (fun n : ℕ => partialSum (r+1) n-Real.log (partialSum r n)) atTop (𝓝 (constants (r+1))) :=
      (tendsto_add_atTop_iff_nat 1).mp rawshift
    have pf : ∀ᶠ n : ℕ in atTop,0<partialSum r n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      exact zero_lt_one.trans_le (partialOneLe r m)
    have mix := raw.add (log_transfer pf ih (iterLog_grows (r+1)))
    simpa only [add_zero,sub_add_sub_cancel,iterLog] using mix

private noncomputable def Q (r n : ℕ) : ℝ := M r (n+1)/M r n

private theorem Qpos (r n : ℕ) : 0<Q r n := div_pos (positive _ _) (positive _ _)

private theorem Qstep (r n : ℕ) : Q (r+1) n=Q r n+(M (r+1) n)⁻¹ := by
  have h0 := (positive r n).ne'
  have h1 := (positive r (n+1)).ne'
  have hp := (zero_lt_one.trans_le (partialOneLe r n)).ne'
  change (M r (n+1)*partialSum r (n+1+1))/(M r n*partialSum r (n+1))=
    M r (n+1)/M r n+(M r n*partialSum r (n+1))⁻¹
  rw [partialStep]
  field_simp

private theorem Qzero (r : ℕ) : Q r 0=(r:ℝ)+2 := by
  induction r with
  | zero => norm_num [Q,M]
  | succ r ih => rw [Qstep,firstColumn,inv_one,ih,Nat.cast_succ];ring

private theorem exchange (r n : ℕ) : defect (r+1) n =
    Real.log (Q (r+1) n)-Real.log (Q r n)-(M (r+1) (n+1))⁻¹ := by
  have p := (positive (r+1) (n+1)).ne'
  have q := (positive (r+1) n).ne'
  have s := (Qpos r n).ne'
  have t := (Qpos (r+1) n).ne'
  have product : (M (r+1) (n+1))⁻¹*Q (r+1) n=(M (r+1) n)⁻¹ := by
    unfold Q
    field_simp
  have ratio : 1-a (r+1) n=Q r n/Q (r+1) n := by
    apply (eq_div_iff t).mpr
    rw [sub_mul,one_mul]
    change Q (r+1) n-(M (r+1) (n+1))⁻¹*Q (r+1) n=_
    rw [product,Qstep]
    ring
  rw [defect,h,ratio,Real.log_div s t]
  change -(_-_)-(M (r+1) (n+1))⁻¹=_
  ring

private theorem dual_identity (r n : ℕ) :
    Q r (n+1)-Real.log (Q r n)=Q 0 (n+1)-Real.log (Q 0 n)-
        ∑ j ∈ Finset.range r,defect (j+1) n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,Qstep r (n+1)]
    linarith [exchange r n]

private theorem sumDual (n : ℕ) : Summable (fun j => defect (j+1) n) := by
  apply Summable.of_norm_bounded sumMaj
  intro j
  rw [Real.norm_of_nonneg (defect_nonneg _ _)]
  have b : a (j+1) n≤1/((j:ℝ)+1) := (a_bound _ _).trans
    (one_div_le_one_div_of_le (by positivity) (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]))
  calc defect (j+1) n ≤ 2*(a (j+1) n)^2 := (h_bounds (a_pos _ _).le (a_half _ _)).2
    _ ≤ 2*(1/((j:ℝ)+1))^2 := by gcongr; exact (a_pos _ _).le
    _ = _ := by rw [div_pow,one_pow]

private theorem dual_limit (n : ℕ) : Tendsto (fun r => Q r (n+1)-Real.log (Q r n)) atTop
    (𝓝 (Q 0 (n+1)-Real.log (Q 0 n)-∑' j,defect (j+1) n)) := by
  exact (tendsto_const_nhds.sub (sumDual n).hasSum.tendsto_sum_nat).congr (fun r => (dual_identity r n).symm)

private theorem Qgrows (n : ℕ) : Tendsto (fun r => Q r n) atTop atTop := by
  induction n with
  | zero =>
    simp_rw [Qzero]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  | succ n ih =>
    have q := (dual_limit n).add_atTop (Real.tendsto_log_atTop.comp ih)
    simpa [Function.comp_def] using q

private theorem partial_mono (r : ℕ) : Monotone (partialSum r) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [partialStep]
  exact le_add_of_nonneg_right (inv_pos.mpr (positive r n)).le

private theorem column_mono (r : ℕ) : Monotone (M r) := by
  induction r with
  | zero => intro a b hab;simpa [M] using (Nat.cast_le.mpr hab : (a:ℝ)≤b)
  | succ r ih =>
    intro a b hab
    change M r a*partialSum r (a+1)≤M r b*partialSum r (b+1)
    exact mul_le_mul (ih hab) (partial_mono r (by omega)) (zero_le_one.trans (partialOneLe r a)) (positive r b).le

private theorem rel_bound (r m n : ℕ) (hm : m≤n) :
    M r m/M r n≤((m:ℝ)+1)/((n:ℝ)+1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    apply le_trans _ ih
    change M r m*partialSum r (m+1)/(M r n*partialSum r (n+1))≤M r m/M r n
    rw [mul_div_mul_comm]
    have sm : partialSum r (m+1)/partialSum r (n+1)≤1 :=
      (div_le_one (zero_lt_one.trans_le (partialOneLe r n))).mpr (partial_mono r (by omega))
    exact mul_le_of_le_one_right (div_pos (positive _ _) (positive _ _)).le sm

private theorem rel_vanish {m n : ℕ} (hm : m<n) :
    Tendsto (fun r => M r m/M r n) atTop (𝓝 0) := by
  have b : ∀ r, M r m/M r n≤(Q r m)⁻¹ := by
    intro r
    rw [Q,inv_div]
    exact div_le_div_of_nonneg_left (positive _ _).le (positive _ _) (column_mono r (by omega))
  apply squeeze_zero (fun r => (div_pos (positive _ _) (positive _ _)).le) b
  simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp (Qgrows m)

private theorem h_quadratic {x : ℝ} (hx : 0≤x) (hh : x≤1/2) :
    |h x-x^2/2|≤2*x^3 := by
  have hs := Real.abs_log_sub_add_sum_range_le (x:=x) (by rw [abs_of_nonneg hx];linarith) 2
  norm_num [Finset.sum_range_succ,abs_of_nonneg hx] at hs
  have eq : h x-x^2/2=-(x+x^2/2+Real.log (1-x)) := by unfold h;ring
  rw [eq,abs_neg]
  apply hs.trans
  apply (div_le_iff₀ (by linarith : 0<1-x)).mpr
  nlinarith [mul_nonneg (pow_nonneg hx 3) (show 0≤1/2-x by linarith)]

private theorem normalized_defect (n : ℕ) : Tendsto (fun r => defect r n/(a r n)^2) atTop (𝓝 (1/2)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun r => show ‖defect r n/(a r n)^2-1/2‖≤2*a r n by
    have p := a_pos r n
    have eq : defect r n/(a r n)^2-1/2=(h (a r n)-(a r n)^2/2)/(a r n)^2 := by
      unfold defect
      field_simp
    rw [eq,Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos p)]
    apply (div_le_iff₀ (sq_pos_of_pos p)).mpr
    calc |h (a r n)-(a r n)^2/2| ≤ 2*(a r n)^3 := h_quadratic p.le (a_half _ _)
      _ = _ := by ring)
  simpa using (a_vanish n).const_mul 2

private noncomputable def tailTerm (r m j : ℕ) := (M r (m+1))^2*defect r (j+m)

private theorem tail_factor (r m j : ℕ) : tailTerm r m j =
    (M r (m+1)/M r (j+m+1))^2*(defect r (j+m)/(a r (j+m))^2) := by
  unfold tailTerm a
  field_simp [(positive r (j+m+1)).ne']

private theorem tail_pointwise (m j : ℕ) : Tendsto (fun r => tailTerm r m j) atTop
    (𝓝 (if j=0 then 1/2 else 0)) := by
  simp_rw [tail_factor]
  by_cases hj : j=0
  · subst j
    simpa [(positive _ _).ne'] using normalized_defect m
  · have e : m+1<j+m+1 := by omega
    simpa [hj] using ((rel_vanish e).pow 2).mul (normalized_defect (j+m))

private theorem tail_majorant (m r j : ℕ) :
    ‖tailTerm r m j‖≤((m:ℝ)+2)^2*(2*(1/((j:ℝ)+1)^2)) := by
  have mp := positive r (m+1)
  have np := positive r (j+m+1)
  have b : M r (m+1)/M r (j+m+1)≤((m:ℝ)+2)/((j:ℝ)+1) := by
    have b0 := rel_bound r (m+1) (j+m+1) (by omega)
    push_cast at b0
    calc M r (m+1)/M r (j+m+1)≤((m:ℝ)+2)/(j+m+1+1) := by convert b0 using 1; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have d := (h_bounds (a_pos r (j+m)).le (a_half r (j+m))).2
  change h (a r (j+m)) ≤ _ at d
  change ‖(M r (m+1))^2*defect r (j+m)‖≤_
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (defect_nonneg _ _))]
  calc (M r (m+1))^2*defect r (j+m)≤(M r (m+1))^2*(2*(a r (j+m))^2) := mul_le_mul_of_nonneg_left d (sq_nonneg _)
    _ = 2*(M r (m+1)/M r (j+m+1))^2 := by rw [a,div_eq_mul_inv];ring
    _ ≤ 2*(((m:ℝ)+2)/((j:ℝ)+1))^2 := by gcongr
    _ = _ := by rw [div_pow];ring

private theorem tail_limit (m : ℕ) : Tendsto (fun r => (M r (m+1))^2 *
      (1-constants r-∑ j ∈ Finset.range m,defect r j)) atTop (𝓝 (1/2)) := by
  have D := tendsto_tsum_of_dominated_convergence (sumMaj.mul_left (((m:ℝ)+2)^2))
    (fun j => tail_pointwise m j) (.of_forall fun r j => tail_majorant m r j)
  have lim : Tendsto (fun r => ∑' j,tailTerm r m j) atTop (𝓝 (1/2)) := by simpa using D
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with r hr
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  simp only [tailTerm,tsum_mul_left,constants]
  have eq := (sumDefect (s+1)).sum_add_tsum_nat_add m
  congr 1
  linarith

private theorem column_log_limit (n : ℕ) : ∃ c : ℝ, Tendsto (fun r : ℕ =>
    Q r n - iterLog n r) atTop (𝓝 c) := by
  induction n with
  | zero => exact ⟨2,by simp [Qzero,iterLog]⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    have hlog := log_transfer (.of_forall fun r => Qpos r n) hc (iterLog_grows n)
    exact ⟨_,by simpa only [iterLog,sub_add_sub_cancel,add_zero] using (dual_limit n).add hlog⟩

/-- After any fixed number of exact small-column terms are subtracted, the next
column alone determines the leading error. The constants are the actual
fixed-depth limits from the registered question. -/
theorem all_orders : ∃ C : ℕ → ℝ,
    (∀ r : ℕ, Tendsto (fun N : ℕ => partialSum r N-iterLog (r+1) N) atTop (𝓝 (C r))) ∧
    ∀ m : ℕ, Tendsto (fun r : ℕ => (M r (m+1))^2 * (1-C r-
        ∑ j ∈ Finset.range m, (-Real.log (1-(M r (j+1))⁻¹)-(M r (j+1))⁻¹))) atTop (𝓝 (1/2)) :=
  ⟨constants,partial_limit,tail_limit⟩

/-- Every adjacent-column ratio differs from the corresponding iterated
logarithm of the depth by a convergent, finite constant. -/
theorem column_log_constants (n : ℕ) : ∃ c : ℝ, Tendsto (fun r : ℕ =>
    M r (n+1)/M r n-iterLog n r) atTop (𝓝 c) := column_log_limit n

private theorem product_ratios (r m : ℕ) : (∏ i ∈ Finset.range m,Q r i)=M r m := by
  induction m with
  | zero => simp [firstColumn]
  | succ m ih => rw [Finset.prod_range_succ,ih,Q];field_simp [(positive r m).ne']

private theorem single_ratio_limit (n : ℕ) : Tendsto (fun r : ℕ => Q r n/iterLog n r) atTop (𝓝 1) := by
  obtain ⟨_,hc⟩ := column_log_limit n
  have gg := iterLog_grows n
  have hq := (hc.div_atTop gg).add_const (1:ℝ)
  apply (show Tendsto (fun r : ℕ => (Q r n-iterLog n r)/iterLog n r+1) atTop (𝓝 1) by simpa using hq).congr'
  filter_upwards [gg.eventually_gt_atTop 0] with r hr
  field_simp
  ring

/-- The leading equivalent of a fixed column is a product of iterated logarithms. -/
theorem column_asymptotic (m : ℕ) : Tendsto (fun r : ℕ =>
    M r m/(∏ i ∈ Finset.range m,iterLog i r)) atTop (𝓝 1) := by
  have p := tendsto_finsetProd (Finset.range m) (fun i _ => single_ratio_limit i)
  simpa only [Finset.prod_const_one,Finset.prod_div_distrib,product_ratios] using p

/-- On the diagonal the growth exceeds (r+1) times every fixed column. -/
theorem diagonal_growth (m : ℕ) : Tendsto (fun r : ℕ => M r r/(((r:ℝ)+1)*M r m)) atTop atTop := by
  have big : Tendsto (fun r => Q r m/((m:ℝ)+2)) atTop atTop :=
    Tendsto.atTop_div_const (by positivity) (Qgrows m)
  apply tendsto_atTop_mono' _ _ big
  filter_upwards [eventually_ge_atTop (m+1)] with r hr
  have h := (div_le_div_iff₀ (positive r r) (by positivity : 0<(r:ℝ)+1)).mp (rel_bound r (m+1) r hr)
  push_cast at h
  change M r (m+1)/M r m/((m:ℝ)+2)≤_
  rw [div_div,div_le_div_iff₀ (mul_pos (positive r m) (by positivity)) (mul_pos (by positivity) (positive r m))]
  calc M r (m+1)*(((r:ℝ)+1)*M r m) = (M r (m+1)*((r:ℝ)+1))*M r m := by ring
    _ ≤ ((m:ℝ)+1+1)*M r r*M r m := mul_le_mul_of_nonneg_right h (positive _ _).le
    _ = _ := by ring

/-- Explicit leading coefficient for the error of the source constants. -/
theorem first_correction : ∃ C : ℕ → ℝ,
    (∀ r : ℕ, Tendsto (fun N : ℕ => partialSum r N-iterLog (r+1) N) atTop (𝓝 (C r))) ∧
    Tendsto (fun r : ℕ => ((r:ℝ)+2)^2*(1-C r)) atTop (𝓝 (1/2)) := by
  refine ⟨constants,partial_limit,?_⟩
  have eq (r : ℕ) : M r 1=(r:ℝ)+2 := by simpa [Q,firstColumn] using Qzero r
  simpa only [zero_add,Finset.range_zero,Finset.sum_empty,sub_zero,eq] using tail_limit 0

end OMA.S_mo_511021
