import OMAStatements.S_mo_263236

/-!
# Dyadic cancellation in elementary harmonic sums

The question asks whether only finitely many of the elementary symmetric sums H(n,k) of 1, 1/2, ..., 1/n have odd reduced denominator. For every dyadic scale s, put D = floor(n/2^s), A = floor(D/2), and B = D−A. For A ≤ k ≤ D the least possible 2-adic order of the sum is −sk−v₂(D!). The Lean proof shows that H(n,k) has exactly this order if and only if binom(B,k−A) is odd. When the binomial is even there is at least one extra factor of two in the scaled numerator. In particular k=D always attains the formula. If B is one less than a power of two, the formula holds simultaneously throughout the interval. For example, n=10 and k=4 give −7 although three terms, rather than a single term, attain the lowest order.

The proof normalizes each factor of the generating product independently. Modulo two, indices with v₂(j)>s must be chosen, those with v₂(j)<s must be omitted, and the remaining indices may be chosen freely. Counting those subsets gives the leading binomial. This also yields an exact integer divisibility test at every scale. The remaining condition asks for a uniform bound on n−k among the pairs surviving all parity tests and the exact divisibility test. Every fixed-width strip contains only finitely many exceptional pairs. Global finiteness remains open.

The original question and its k=2 partial answer are at https://mathoverflow.net/questions/263236 . Leonetti–Sanna studied fixed-k valuation bounds (https://iris.polito.it/handle/11583/2722650), and Qiu–Hong studied exact valuations in special rows (https://arxiv.org/abs/1812.04539). The registered statement is due to @Dugongue. @marcusbuffett split off the boundary cases in #29097. @ordinarybob had already proved the factorial divisibility test and a sharper explicit cutoff for fixed upper diagonals in #145922. Those facts are included for assembly and carry no claim of priority here. The contribution of this reduction is the verified arbitrary-scale cancellation criterion and its use in the residual problem.
-/

namespace OMA.HarmonicRows
open Finset OMA.S_mo_263236

private def row (n : ℕ) := Icc 1 n
private def numerator (n k : ℕ) := ∑ S ∈ (row n).powersetCard k, ∏ j ∈ (row n) \ S, j
private def elementary (n r : ℕ) := ∑ S ∈ (row n).powersetCard r, ∏ j ∈ S, j

theorem row_card (n : ℕ) : (row n).card=n := by simp [row]

theorem row_prod (n : ℕ) : ∏ j ∈ row n, j=n.factorial := by
  have e : row n=Ico 1 (n+1) := by ext x;simp [row]
  rw [e,Finset.prod_Ico_id_eq_factorial]

theorem factorial_identity (n k : ℕ) : (n.factorial:ℚ)*H n k=numerator n k := by
  unfold H numerator
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro S h
  have sub := (mem_powersetCard.mp h).1
  have eq : (∏ j ∈ row n \ S, (j:ℚ))*(∏ j ∈ S, (j:ℚ))=n.factorial := by
    rw [←row_prod n,Nat.cast_prod]
    exact Finset.prod_sdiff sub
  have nonzero : (∏ j ∈ S, (j:ℚ))≠0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    have hj' := (mem_Icc.mp (sub hj)).1
    exact_mod_cast (show j≠0 by omega)
  rw [show (∏ j ∈ S, (1/(j:ℚ)))=(∏ j ∈ S, (j:ℚ))⁻¹ by simp [one_div,Finset.prod_inv_distrib],←eq]
  field_simp

theorem complement_eq (n k : ℕ) (hk : k ≤ n) : numerator n k=elementary n (n-k) := by
  unfold numerator elementary
  apply Finset.sum_bij' (fun S _ => row n \ S) (fun S _ => row n \ S)
  · intro S h
    obtain ⟨sub,card⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset sub,row_card,card]⟩
  · intro S h
    obtain ⟨sub,card⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset sub,row_card,card];omega⟩
  · intro S h
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · intro S h
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · intro S h;rfl

theorem elementary_pos {n r : ℕ} (hr : r ≤ n) : 0<elementary n r := by
  unfold elementary
  apply Finset.sum_pos'
  · intro i _;omega
  · obtain ⟨S,hs⟩ := (powersetCard_nonempty.mpr (by rwa [row_card] : r ≤ (row n).card))
    refine ⟨S,hs,Finset.prod_pos ?_⟩
    intro j hj
    exact (Finset.mem_Icc.mp ((mem_powersetCard.mp hs).1 hj)).1

theorem elementary_cap (n r : ℕ) : elementary n r≤n.choose r*n^r := by
  unfold elementary
  calc _ ≤ ∑ S ∈ (row n).powersetCard r, n^r := by
         apply Finset.sum_le_sum
         intro S h
         have sub := (mem_powersetCard.mp h).1
         calc (∏ j ∈ S, j) ≤ ∏ _j ∈ S, n := by
                apply Finset.prod_le_prod';intro j hj;exact (Finset.mem_Icc.mp (sub hj)).2
              _ = n^r := by simp [(mem_powersetCard.mp h).2]
       _ = _ := by simp [card_powersetCard,row_card]

end OMA.HarmonicRows

namespace OMA.HarmonicRows
open Finset OMA.S_mo_263236

theorem valuation {n k : ℕ} (hk : k ≤ n) (p : ℕ) [Fact p.Prime] :
    padicValRat p (H n k)=(padicValNat p (elementary n (n-k)):ℤ)-padicValNat p n.factorial := by
  have id := factorial_identity n k
  rw [complement_eq n k hk] at id
  have den : (n.factorial:ℚ)≠0 := by positivity
  have pos := elementary_pos (show n-k≤n by omega)
  have num : (elementary n (n-k):ℚ)≠0 := by exact_mod_cast pos.ne'
  have eq : H n k=(elementary n (n-k):ℚ)/n.factorial := (eq_div_iff den).mpr (by rwa [mul_comm])
  rw [eq,padicValRat.div num den]
  simp

theorem integral_iff {n k : ℕ} (hk : k ≤ n) (p : ℕ) [Fact p.Prime] :
    0 ≤ padicValRat p (H n k) ↔ p^(padicValNat p n.factorial) ∣ elementary n (n-k) := by
  have pos := elementary_pos (show n-k≤n by omega)
  rw [valuation hk,padicValNat_dvd_iff_le pos.ne']
  omega

theorem size_obstruction {n k : ℕ} (hk : k ≤ n) (p : ℕ) [Fact p.Prime]
    (integ : 0 ≤ padicValRat p (H n k)) :
    p^(padicValNat p n.factorial) ≤ n.choose (n-k)*n^(n-k) := by
  have dv := (integral_iff hk p).mp integ
  exact (Nat.le_of_dvd (elementary_pos (Nat.sub_le _ _)) dv).trans (elementary_cap n (n-k))

theorem half_factorial (n : ℕ) : n/2 ≤ padicValNat 2 n.factorial := by
  rw [padicValNat_factorial (b:=Nat.log 2 n+2) (by omega)]
  have h : (1:ℕ)∈Ico 1 (Nat.log 2 n+2) := by simp
  simpa using (Finset.single_le_sum (f:=fun j => n/2^j) (fun _ _ => Nat.zero_le _) h)

theorem strip_obstruction {n k : ℕ} (hk : k ≤ n) (good : 0 ≤ padicValRat 2 (H n k)) :
    2^(n/2) ≤ n^(2*(n-k)) := by
  calc 2^(n/2) ≤ (2:ℕ)^padicValNat 2 n.factorial := Nat.pow_le_pow_right (by decide) (half_factorial n)
       _ ≤ _ := size_obstruction hk 2 good
       _ ≤ n^(n-k)*n^(n-k) := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
       _ = _ := by rw [←pow_add];congr 1;omega

end OMA.HarmonicRows

namespace OMA.HarmonicRows
open Finset Filter OMA.S_mo_263236
open scoped Topology

theorem exponential_gap (b : ℕ) : ∃ N : ℕ, ∀ n ≥ N, n^b < 2^(n/2) := by
  have tends := tendsto_pow_const_div_const_pow_of_one_lt b (by norm_num : (1:ℝ)<2)
  have pos : (0:ℝ)<1/3^b := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp (tends.eventually_lt_const pos)
  refine ⟨2*(M+1),?_⟩
  intro n hn
  let j := n/2
  have ju : M≤j := by dsimp [j];omega
  have size : n≤3*j := by dsimp [j];omega
  have div := hM j ju
  have a := (div_lt_iff₀ (by positivity : (0:ℝ)<2^j)).mp div
  have A : (3*j)^b < (2:ℕ)^j := by
    rw [mul_pow]
    have bnd : ((j:ℝ)^b)*(3:ℝ)^b < (2:ℝ)^j := by
      calc _ < (1/3^b*2^j)*(3:ℝ)^b := mul_lt_mul_of_pos_right a (by positivity)
           _ = _ := by field_simp
    rw [mul_comm]
    exact_mod_cast bnd
  exact (Nat.pow_le_pow_left size b).trans_lt A

/-- All diagonals of bounded distance from the factorial end are eventually excluded, uniformly. -/
theorem finite_strips (R : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ n, n-k ≤ R →
    padicValRat 2 (H n k)<0 := by
  obtain ⟨N,gap⟩ := exponential_gap (2*R)
  refine ⟨N+1,?_⟩
  intro n hn k hk small
  by_contra! integral
  have bound := strip_obstruction hk integral
  have larger := Nat.pow_le_pow_right (by omega : 0<n) (by omega : 2*(n-k) ≤ 2*R)
  exact (not_lt_of_ge (bound.trans larger)) (gap n (by omega))

end OMA.HarmonicRows

namespace OMA.HarmonicRows
open Finset OMA.S_mo_263236

private def odds (n : ℕ) := (row n).filter (fun j => j%2=1)

theorem odds_card (n : ℕ) : (odds n).card=(n+1)/2 := by
  induction n with
  | zero => simp [odds,row]
  | succ n ih =>
    have eq : row (n+1)=insert (n+1) (row n) := by
      ext x;simp [row];omega
    have fresh : n+1∉row n := by simp [row]
    unfold odds at ih ⊢
    rw [eq,filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp [fresh]),ih];omega
    · rw [ih];omega

theorem elementary_parity (n r : ℕ) :
    (elementary n r:ZMod 2)=(((n+1)/2).choose r:ℕ) := by
  let A := (row n).powersetCard r
  have term (S : Finset ℕ) (hS : S∈A) :
      (∏ j ∈ S, (j:ZMod 2)) = if S ⊆ odds n then 1 else 0 := by
    by_cases h : S ⊆ odds n
    · rw [if_pos h]
      apply Finset.prod_eq_one
      intro j hj
      have odd := (Finset.mem_filter.mp (h hj)).2
      exact (ZMod.natCast_eq_natCast_iff j 1 2).mpr (by simpa [Nat.ModEq] using odd)
    · rw [if_neg h]
      obtain ⟨j,hj,bad⟩ := Finset.not_subset.mp h
      have mem := (Finset.mem_powersetCard.mp hS).1 hj
      have even : j%2=0 := by
        have : ¬j%2=1 := fun eq => bad (mem_filter.mpr ⟨mem,eq⟩)
        omega
      exact Finset.prod_eq_zero hj ((ZMod.natCast_eq_zero_iff j 2).mpr (Nat.dvd_of_mod_eq_zero even))
  have filt : A.filter (fun S => S ⊆ odds n)=(odds n).powersetCard r := by
    ext S
    simp only [mem_filter,mem_powersetCard,A]
    constructor
    · rintro ⟨⟨_,c⟩,m⟩;exact ⟨m,c⟩
    · rintro ⟨m,c⟩;exact ⟨⟨m.trans (Finset.filter_subset _ _),c⟩,m⟩
  unfold elementary
  push_cast
  change (∑ S ∈ A, ∏ j ∈ S, (j:ZMod 2))=_
  rw [Finset.sum_congr rfl term,Finset.sum_boole,filt,card_powersetCard,odds_card]

end OMA.HarmonicRows

namespace OMA.HarmonicRows
open OMA.S_mo_263236

theorem factorial_height (n : ℕ) : padicValNat 2 n.factorial = n - ((2:ℕ).digits n).sum := by
  simpa using sub_one_mul_padicValNat_factorial (p:=2) n

theorem distance_bound {n k : ℕ} (hk : k ≤ n) (good : 0 ≤ padicValRat 2 (H n k)) :
    n - ((2:ℕ).digits n).sum ≤ (Nat.log 2 n + 1) * (2*(n-k)) := by
  have a := size_obstruction hk 2 good
  have b := Nat.mul_le_mul_right (n^(n-k)) (Nat.choose_le_pow n (n-k))
  have c : n^(n-k)*n^(n-k)=n^(2*(n-k)) := by rw [←pow_add]; congr 1; omega
  have d := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le (2*(n-k))
  rw [←pow_mul] at d
  rw [←factorial_height]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((a.trans b).trans (c ▸ d))

theorem valuation_of_odd_choose {n k : ℕ} (hk : k ≤ n)
    (h : ((n+1)/2).choose (n-k) % 2 = 1) :
    padicValRat 2 (H n k) = -(padicValNat 2 n.factorial : ℤ) := by
  have m := elementary_parity n (n-k)
  have z : ¬ 2 ∣ elementary n (n-k) := by
    intro dvd
    have e := (ZMod.natCast_eq_zero_iff (elementary n (n-k)) 2).mpr dvd
    rw [m] at e
    have v := (ZMod.natCast_eq_zero_iff (((n+1)/2).choose (n-k)) 2).mp e
    have := Nat.mod_eq_zero_of_dvd v
    omega
  rw [valuation hk, padicValNat.eq_zero_of_not_dvd z]
  simp

theorem mersenne_choose (h r : ℕ) (hr : r < 2^h) : (2^h-1).choose r % 2 = 1 := by
  induction h generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this]
  | succ h ih =>
    have pos : 0 < 2^h := by positivity
    rw [pow_succ] at hr ⊢
    have pass := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2)
      (n:=2^h*2-1) (k:=r)
    have odd : (2^h*2-1)%2=1 := by omega
    have half : (2^h*2-1)/2=2^h-1 := by omega
    have digit : (1:ℕ).choose (r%2) = 1 := by
      rcases (show r%2=0 ∨ r%2=1 by omega) with e | e <;> simp [e]
    rw [odd,half,digit,one_mul] at pass
    unfold Nat.ModEq at pass
    rw [pass]
    exact ih (r/2) (by omega)

/-- All positions in the indicated half of either row have the full factorial denominator at 2. -/
theorem mersenne_half_rows {n k h : ℕ} (hk : k ≤ n) (hn : (n+1)/2 = 2^h-1)
    (hr : n-k < 2^h) :
    padicValRat 2 (H n k) = -(padicValNat 2 n.factorial : ℤ) := by
  apply valuation_of_odd_choose hk
  rw [hn]
  exact mersenne_choose h (n-k) hr

end OMA.HarmonicRows

namespace OMA.HarmonicRows
open Finset OMA.S_mo_263236

private def cut (s j : ℕ) := min s (padicValNat 2 j)
private def lowFactor (s j : ℕ) := j / 2^(cut s j)
private def highFactor (s j : ℕ) := 2^(s - cut s j)
private def commonExponent (n s : ℕ) := ∑ j ∈ row n, cut s j
private def scaledEntry (n k s : ℕ) := ∑ S ∈ (row n).powersetCard k,
  (∏ j ∈ row n \ S, lowFactor s j) * ∏ j ∈ S, highFactor s j

theorem cut_divides (s j : ℕ) (hj : j ≠ 0) : 2^cut s j ∣ j :=
  (padicValNat_dvd_iff_le hj).mpr (min_le_right _ _)

theorem scaled_matrix (n k s : ℕ) :
    2^(commonExponent n s) * scaledEntry n k s = 2^(s*k) * numerator n k := by
  unfold scaledEntry numerator
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro S hS
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hS
  have d : 2^(commonExponent n s) = (∏ j ∈ row n \ S, 2^(cut s j)) * ∏ j ∈ S, 2^(cut s j) := by
    rw [prod_sdiff sub, prod_pow_eq_pow_sum]
    rfl
  have a : (∏ j ∈ row n \ S, 2^(cut s j))*(∏ j ∈ row n \ S, lowFactor s j) =
      ∏ j ∈ row n \ S, j := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    have pos := (mem_Icc.mp (mem_sdiff.mp hj).1).1
    exact Nat.mul_div_cancel' (cut_divides s j (by omega))
  have b : (∏ j ∈ S, 2^(cut s j))*(∏ j ∈ S, highFactor s j) = 2^(s*k) := by
    rw [←prod_mul_distrib]
    calc _ = ∏ _j ∈ S, (2:ℕ)^s := by
              apply prod_congr rfl
              intro j _
              rw [highFactor, ←pow_add]
              congr 1
              have := min_le_left s (padicValNat 2 j)
              unfold cut
              omega
         _ = _ := by simp [card,←pow_mul]
  rw [d,←b,←a]
  ring

theorem low_mod_two {s j : ℕ} (hj : j ≠ 0) :
    (lowFactor s j : ZMod 2) = if padicValNat 2 j ≤ s then 1 else 0 := by
  have dvd := cut_divides s j hj
  have nonzero : lowFactor s j ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) dvd) (by positivity)).ne'
  have v : padicValNat 2 (lowFactor s j) = padicValNat 2 j - cut s j :=
    padicValNat.div_pow dvd
  split_ifs with h
  · have nondvd : ¬2 ∣ lowFactor s j := by
      intro dv
      have := one_le_padicValNat_of_dvd nonzero dv
      simp [cut,min_eq_right h] at v
      omega
    exact (ZMod.natCast_eq_natCast_iff (lowFactor s j) 1 2).mpr (by
      change lowFactor s j % 2 = 1
      by_contra hn
      exact nondvd (Nat.dvd_of_mod_eq_zero (by omega)))
  · apply (ZMod.natCast_eq_zero_iff _ _).mpr
    apply dvd_of_one_le_padicValNat
    rw [v,cut,min_eq_left (by omega)]
    omega

theorem high_mod_two (s j : ℕ) :
    (highFactor s j : ZMod 2) = if s ≤ padicValNat 2 j then 1 else 0 := by
  unfold highFactor cut
  split_ifs with h
  · simp [min_eq_left h]
  · have e : s - min s (padicValNat 2 j) ≠ 0 := by omega
    push_cast
    simp [e,show (2:ZMod 2)=0 by decide]

end OMA.HarmonicRows

namespace OMA.HarmonicRows
open Finset OMA.S_mo_263236

private def layer (n s : ℕ) := (row n).filter (fun j => s ≤ padicValNat 2 j)

theorem layer_count (n s : ℕ) : (layer n s).card = n/2^s := by
  rw [←Nat.card_multiples']
  congr 1
  ext j
  simp only [layer,row,mem_filter,mem_Icc,mem_range]
  by_cases hj : j = 0
  · simp [hj]
  · rw [padicValNat_dvd_iff_le hj]
    omega

theorem scaled_parity {n k s : ℕ} (hkn : n/2^(s+1) ≤ k) :
    (scaledEntry n k s : ZMod 2) =
      ((n/2^s - n/2^(s+1)).choose (k - n/2^(s+1)) : ℕ) := by
  let rows := (row n).powersetCard k
  let top := layer n (s+1)
  let available := layer n s
  have nested : top ⊆ available := by
    intro j hj
    obtain ⟨mem,v⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem,by omega⟩
  have inside (S : Finset ℕ) (hS : S ∈ rows) :
      (∏ j ∈ row n \ S, (lowFactor s j : ZMod 2)) * (∏ j ∈ S, (highFactor s j : ZMod 2))
        = if top ⊆ S ∧ S ⊆ available then 1 else 0 := by
    have sub := (mem_powersetCard.mp hS).1
    by_cases h : top ⊆ S ∧ S ⊆ available
    · rw [if_pos h]
      have l : (∏ j ∈ row n \ S, (lowFactor s j : ZMod 2)) = 1 := by
        apply prod_eq_one
        intro j hj
        have ⟨inrow, out⟩ := mem_sdiff.mp hj
        have pos := (mem_Icc.mp inrow).1
        have weak : padicValNat 2 j ≤ s := by
          by_contra! lt
          exact out (h.1 (mem_filter.mpr ⟨inrow,lt⟩))
        rw [low_mod_two (by omega),if_pos weak]
      rw [l,one_mul]
      apply prod_eq_one
      intro j hj
      rw [high_mod_two,if_pos (mem_filter.mp (h.2 hj)).2]
    · rw [if_neg h]
      by_cases ht : top ⊆ S
      · obtain ⟨j,mem,bad⟩ := Finset.not_subset.mp (show ¬ S ⊆ available from fun m => h ⟨ht,m⟩)
        have small : ¬s ≤ padicValNat 2 j := fun v => bad (mem_filter.mpr ⟨sub mem,v⟩)
        rw [prod_eq_zero mem (by rw [high_mod_two,if_neg small]),mul_zero]
      · obtain ⟨j,mem,bad⟩ := Finset.not_subset.mp ht
        have ⟨inrow,v⟩ := mem_filter.mp mem
        have pos := (mem_Icc.mp inrow).1
        have high : ¬padicValNat 2 j ≤ s := by omega
        rw [prod_eq_zero (mem_sdiff.mpr ⟨inrow,bad⟩) (by rw [low_mod_two (by omega),if_neg high]),zero_mul]
  have filt : rows.filter (fun S => top ⊆ S ∧ S ⊆ available) =
      (available.powersetCard k).filter (fun S => top ⊆ S) := by
    ext S
    simp only [rows,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,c⟩,hm,ha⟩;exact ⟨⟨ha,c⟩,hm⟩
    · rintro ⟨⟨ha,c⟩,hm⟩;exact ⟨⟨ha.trans (filter_subset _ _),c⟩,hm,ha⟩
  unfold scaledEntry
  push_cast
  rw [sum_congr rfl inside,Finset.sum_boole,filt,
    card_filter_powersetCard_subset top available k nested (by simpa [top,layer_count] using hkn)]
  simp only [top,available,layer_count]

end OMA.HarmonicRows

namespace OMA.HarmonicRows
open Finset OMA.S_mo_263236

theorem common_step (n s : ℕ) : commonExponent n (s+1) =
    commonExponent n s + n/2^(s+1) := by
  have split (j : ℕ) : cut (s+1) j = cut s j + (if s+1 ≤ padicValNat 2 j then 1 else 0) := by
    unfold cut
    split_ifs <;> omega
  unfold commonExponent
  simp_rw [split]
  rw [sum_add_distrib,sum_boole,←layer_count n (s+1)]
  rfl

theorem factorial_step (m : ℕ) :
    padicValNat 2 m.factorial = m/2 + padicValNat 2 (m/2).factorial := by
  rw [←padicValNat_mul_div_factorial (p:=2) m,padicValNat_factorial_mul,add_comm]

theorem common_complement (n s : ℕ) :
    commonExponent n s + padicValNat 2 (n/2^s).factorial = padicValNat 2 n.factorial := by
  induction s with
  | zero => simp [commonExponent,cut]
  | succ s ih =>
    have e := factorial_step (n/2^s)
    rw [Nat.div_div_eq_div_mul,←pow_succ] at e
    rw [common_step,←ih]
    omega

theorem scaled_pos {n k : ℕ} (hk : k ≤ n) (s : ℕ) : 0 < scaledEntry n k s := by
  have cleared := scaled_matrix n k s
  rw [complement_eq n k hk] at cleared
  have pos := elementary_pos (Nat.sub_le n k)
  by_contra! h
  have e : scaledEntry n k s = 0 := by omega
  rw [e,mul_zero] at cleared
  have : 0 < 2^(s*k)*elementary n (n-k) := by positivity
  omega

theorem scaled_valuation {n k : ℕ} (hk : k ≤ n) (s : ℕ) :
    padicValRat 2 (H n k) = (padicValNat 2 (scaledEntry n k s) : ℤ) -
      (s*k : ℕ) - padicValNat 2 (n/2^s).factorial := by
  have cleared := scaled_matrix n k s
  rw [complement_eq n k hk] at cleared
  have pos := elementary_pos (Nat.sub_le n k)
  have pos' := scaled_pos hk s
  have eq := congrArg (padicValNat 2) cleared
  rw [padicValNat.mul (by positivity) pos'.ne',padicValNat.mul (by positivity) pos.ne',
    padicValNat.prime_pow,padicValNat.prime_pow] at eq
  have C := common_complement n s
  rw [valuation hk]
  omega

theorem exact_layer {n k s : ℕ} (hk : k ≤ n) (lower : n/2^(s+1) ≤ k)
    (odd : (n/2^s - n/2^(s+1)).choose (k-n/2^(s+1)) % 2 = 1) :
    padicValRat 2 (H n k) = -(s*k : ℕ) - (padicValNat 2 (n/2^s).factorial : ℤ) := by
  have notdvd : ¬2 ∣ scaledEntry n k s := by
    intro dv
    have z := (ZMod.natCast_eq_zero_iff (scaledEntry n k s) 2).mpr dv
    rw [scaled_parity lower] at z
    have i := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp z)
    omega
  rw [scaled_valuation hk s,padicValNat.eq_zero_of_not_dvd notdvd]
  simp

theorem dyadic_end_point (n s : ℕ) :
    padicValRat 2 (H n (n/2^s)) =
      -(s*(n/2^s) : ℕ) - (padicValNat 2 (n/2^s).factorial : ℤ) := by
  have D : n/2^(s+1) ≤ n/2^s := by
    rw [pow_succ, ←Nat.div_div_eq_div_mul]
    exact Nat.div_le_self _ _
  apply exact_layer (Nat.div_le_self _ _) D
  simp

end OMA.HarmonicRows

namespace OMA.HarmonicRows
open OMA.S_mo_263236

/-- A layer with 2^h-1 tied indices has no cancellation anywhere in its interval. -/
theorem band_with_odd_coefficients {n k s h : ℕ}
    (length : n/2^s - n/2^(s+1) = 2^h-1)
    (lower : n/2^(s+1) ≤ k) (upper : k ≤ n/2^s) :
    padicValRat 2 (H n k) = -(s*k : ℕ) - (padicValNat 2 (n/2^s).factorial : ℤ) := by
  apply exact_layer (upper.trans (Nat.div_le_self _ _)) lower
  rw [length]
  apply mersenne_choose
  have p : 0 < 2^h := by positivity
  omega

/-- The scaled numerator is divisible by exactly the residual power of two needed for integrality. -/
theorem scaled_divisibility {n k : ℕ} (hk : k ≤ n) (s : ℕ) :
    0 ≤ padicValRat 2 (H n k) ↔ 2^(s*k + padicValNat 2 (n/2^s).factorial) ∣ scaledEntry n k s := by
  rw [scaled_valuation hk s,padicValNat_dvd_iff_le (scaled_pos hk s).ne']
  omega

/-- When the leading binomial is odd the valuation has its minimum possible value; if it
is even at least one factor of two cancels. -/
theorem cancellation_iff {n k s : ℕ} (hk : k ≤ n) (lower : n/2^(s+1) ≤ k) :
    (-(s*k : ℕ) - (padicValNat 2 (n/2^s).factorial : ℤ) < padicValRat 2 (H n k)) ↔
      (n/2^s - n/2^(s+1)).choose (k-n/2^(s+1)) % 2 = 0 := by
  rw [scaled_valuation hk s]
  have eq := scaled_parity (n:=n) (k:=k) (s:=s) lower
  have V : 2 ∣ scaledEntry n k s ↔ (n/2^s - n/2^(s+1)).choose (k-n/2^(s+1)) % 2 = 0 := by
    rw [←ZMod.natCast_eq_zero_iff,eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  rw [←V]
  have test := padicValNat_dvd_iff_le (p:=2) (n:=1) (scaled_pos hk s).ne'
  rw [pow_one] at test
  omega

end OMA.HarmonicRows

namespace OMA.R_mo_263236_R2
open Finset OMA.S_mo_263236 OMA.HarmonicRows

/-- An odd number of lowest-order summands excludes a pair at every dyadic scale. -/
def H1 : Prop := ∀ n k s : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n → n/2^(s+1) ≤ k →
  (n/2^s - n/2^(s+1)).choose (k-n/2^(s+1)) % 2 = 1 → padicValRat 2 (H n k) < 0

/-- The open bound on the distance of the arithmetically surviving pairs from the top edge. -/
def H2 : Prop := ∃ R : ℕ, ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n →
  (∀ s : ℕ, n/2^(s+1) ≤ k → (n/2^s - n/2^(s+1)).choose (k-n/2^(s+1)) % 2 = 0) →
  (2^(n - ((2:ℕ).digits n).sum) ∣ ∑ S ∈ (Icc 1 n).powersetCard (n-k), ∏ i ∈ S, i) →
  n-k ≤ R

theorem parity_exclusion : H1 := by
  intro n k s hn pos hk lower odd
  rw [exact_layer hk lower odd]
  by_cases h : s=0
  · subst s
    have b := half_factorial n
    simp
    omega
  · have : 0 < s*k := Nat.mul_pos (by omega) pos
    omega

theorem bound_necessary (finite : type_of% @OMA.S_mo_263236.main) : H2 := by
  obtain ⟨R,hR⟩ := (finite.image (fun x : ℕ×ℕ => x.1-x.2)).bddAbove
  refine ⟨R,?_⟩
  intro n k hn pos hk _ div
  apply hR
  refine ⟨(n,k),⟨pos,hk,?_⟩,rfl⟩
  apply (integral_iff hk 2).mpr
  rwa [factorial_height]

theorem main : H1 → H2 → type_of% @OMA.S_mo_263236.main := by
  rintro first ⟨R,bound⟩
  obtain ⟨N,strip⟩ := finite_strips R
  apply ((Set.finite_Iic (N+1)).prod (Set.finite_Iic (N+1))).subset
  rintro ⟨n,k⟩ ⟨pos,hk,integral⟩
  change 1 ≤ k at pos
  change k ≤ n at hk
  change 0 ≤ padicValRat 2 (H n k) at integral
  suffices h : n ≤ N+1 from ⟨h,hk.trans h⟩
  by_contra! large
  have hn : 2 ≤ n := by omega
  have even : ∀ s : ℕ, n/2^(s+1) ≤ k →
      (n/2^s - n/2^(s+1)).choose (k-n/2^(s+1)) % 2 = 0 := by
    intro s lo
    by_contra! fail
    have bad := first n k s hn pos hk lo (by omega)
    omega
  have divides := (integral_iff hk 2).mp integral
  rw [factorial_height] at divides
  exact (not_lt_of_ge integral) (strip n (by omega) k hk (bound n k hn pos hk even divides))

end OMA.R_mo_263236_R2
