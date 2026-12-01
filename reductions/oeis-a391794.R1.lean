import OMAStatements.S_oeis_a391794
import Mathlib

/-!
# The largest-index parity of cubic partitions and OEIS A391794

Write b(n) for the number of partitions of n into ordinary parts of every positive size and a second, distinguishable color of even parts. Define b(-1)=0. The even partial-sum limit defining a(n) in A391794 satisfies, for each fixed J>0,

    2a(n) = b(n)-b(n-1) + O_J(exp(pi sqrt(n)) n^(-J)).

In particular the two conjectures in the entry follow, with logarithmic constant log(pi/32). The analytic estimates below are a written proof. The Lean reduction accompanying it identifies the exact finite coefficients and checks the implication from the two remaining analytic estimates.

## Which partitions are counted

Disallow the ordinary part of size one. Give an ordinary part of size j+1 and a colored part of size 2j the index j, for each j>=1. Let U_k be the product in the entry. It counts partitions with maximum index at most k. Assign the empty partition maximum zero and set U_{-1}=0. The coefficient of U_k-U_{k-1} counts partitions of maximum exactly k. An even alternating partial sum equals U_0 plus the sum of U_{2j}-U_{2j-1} over 1<=j<=M. Thus a(n) counts partitions with even maximum. The unrestricted product T in this class is (1-q)B, where B is the generating function of b. In each degree n only finitely many maxima occur. Consequently D=2A-T counts partitions with sign (-1) to the power of their maximum. All the following rearrangements are absolutely convergent for |q|<1, since the unsigned majorant is T(|q|).

## A circle bound for the signed count

Fix an integer K>=1, put r=exp(-t), 0<t<=1, and q=r exp(i theta), -pi<=theta<=pi. We prove

    |D(q)| <= C_K t^K B(r) + O_K(t^(-4K)).

For |theta|<=pi/(4K), list the parts of each partition in descending order of index, resolving ties by putting ordinary parts before colored parts. Fix its word of m colors. Write j_i for the ith index. For i<m let e_i be one when the word switches from colored to ordinary, and zero otherwise. Put g_i=j_i-j_{i+1}-e_i and g_m=j_m-1. This gives a bijection with m independent nonnegative integers. The weight is w_0+sum s_i g_i, where w_0 is the weight with all gaps zero and s_i is the sum of the first i slopes, ordinary slope one and colored slope two. The maximum equals j_1^0+sum g_i. The signed generating function for the word is therefore a signed monomial q^{w_0} times the product of (1+q^{s_i})^{-1}. Its unsigned value at r replaces those factors by (1-r^{s_i})^{-1}. Each ratio in modulus is at most one. For i<=K it is at most 2Kt, since s_i<=2K, Re(q^{s_i})>=0, and 1-r^{s_i}<=s_i t. The sum for m>=K is bounded by (2Kt)^K T(r). There are fewer than 2^K words of length less than K. Each unsigned word contributes O_K(t^{-K}), using 1-r^{s_i}>=1-r. This also covers the empty partition.

For pi/(4K)<=|theta|<=pi restrict first to partitions of maximum index at least 2K+1. Any of the ordinary parts of sizes 2 through 2K+1 can be added or removed without affecting the maximum. Therefore this sector factors into the unrestricted geometric series for those 2K ordinary sizes and a signed remainder. The absolute value of the latter at q is bounded by its unsigned value at r. Compare each geometric factor to its unsigned value. For each disjoint pair of consecutive sizes h,h+1 at least one has |1-exp(i l theta)| >= |1-exp(i theta)|/2, by the triangle inequality applied to their two unit phases. The latter lower bound is uniformly positive on this arc. For t sufficiently small (depending only on K), the corresponding |1-q^l| is bounded away from zero. The factor ratio (1-r^l)/|1-q^l| is then O_K(t). All other ratios are at most one. The large-maximum sector is bounded by O_K(t^K T(r)). The complementary sector has only 4K possible part types and its unsigned generating function is O_K(t^{-4K}). These estimates prove the stated uniform bound.

Expanding the logarithm gives log B(exp(-t)) as the sum, over h>=1, of [1/(exp(ht)-1)+1/(exp(2ht)-1)]/h. The inequality exp(x)-1>=x and the Basel sum give log B(exp(-t))<=pi^2/(4t). By Cauchy's coefficient bound, choosing t=pi/(2 sqrt(n)) gives an error O_K(n^{-K/2} exp(pi sqrt(n))) plus O_K(n^{2K} exp(pi sqrt(n)/2)). The second term is smaller than the first for large n. Taking K as large as desired proves the discrepancy theorem.

## The two asymptotic formulas

The corrected cubic partition formula and the expansion of its leading Bessel term give

    log b(n) = pi sqrt(n) - (5/4) log n - log 8 + c/sqrt(n) + O(1/n)

for a fixed c. See Lukas Mauth, Exact formula for cubic partitions, Corollary 3.3 and its proof, together with the 2025 correction (especially items 20–21). Subtract the formula at n and n-1. The result is pi/(2 sqrt(n))+O(1/n). Exponentiating yields b(n)-b(n-1)=b(n)(pi/(2 sqrt(n))+O(1/n)). Because b(n) is asymptotic to exp(pi sqrt(n))/(8 n^{5/4}), the discrepancy theorem with K=6 makes its error O(b(n)/n). Thus

    a(n) = (pi/4) b(n)/sqrt(n) (1+O(n^{-1/2}))
         = (pi/32) exp(pi sqrt(n)) n^{-7/4} (1+O(n^{-1/2})).

The factors are eventually positive. Taking logarithms of the last formula proves the stated error and constant.

Sources: https://oeis.org/A391794 ; https://doi.org/10.1007/s11139-024-00871-0 ; https://doi.org/10.1007/s11139-025-01060-3 .
-/

namespace A391794

open PowerSeries

private noncomputable def geom (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if m ∣ n then 1 else 0

private noncomputable def u (k : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range k, (geom (j+2) * geom (2*j+2))

private noncomputable def cubic (k : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range k, (geom (j+1) * geom (2*j+2))

private noncomputable def partialSum (m : ℕ) : PowerSeries ℤ :=
  ∑ k ∈ Finset.range (2*m+1), (-1 : PowerSeries ℤ)^k * u k

private noncomputable def evenCount (n : ℕ) : ℤ := coeff n (partialSum n)
private noncomputable def totalCubic (n : ℕ) : ℤ := coeff n (cubic n)
private noncomputable def total (n : ℕ) : ℤ := coeff n (u n)

theorem geom_step (m : ℕ) (hm : 0 < m) :
    geom m = 1 + geom m * X ^ m := by
  ext n
  rw [map_add, coeff_one, coeff_mul_X_pow']
  simp only [geom, coeff_mk]
  by_cases hn : n = 0
  · subst n
    simp [Nat.not_le_of_gt hm]
  · by_cases h : m ≤ n
    · simp [hn, h, Nat.dvd_sub_iff_left h (dvd_refl m)]
    · have hd : ¬ m ∣ n := fun hd => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
      simp [hn, h, hd]

theorem invisible (f : PowerSeries ℤ) {n m : ℕ} (h : n < m) :
    coeff n (f * geom m) = coeff n f := by
  rw [geom_step m (by omega), mul_add, mul_one, ← mul_assoc, map_add, coeff_mul_X_pow']
  simp [show ¬ m ≤ n by omega]

theorem u_succ (k : ℕ) : u (k+1) = u k * (geom (k+2) * geom (2*k+2)) := by
  simp [u, Finset.prod_range_succ]

theorem cubic_succ (k : ℕ) : cubic (k+1) = cubic k * (geom (k+1) * geom (2*k+2)) := by
  simp [cubic, Finset.prod_range_succ]

theorem u_stable {n k : ℕ} (h : n ≤ k+1) :
    coeff n (u (k+1)) = coeff n (u k) := by
  rw [u_succ, ← mul_assoc, invisible _ (by omega), invisible _ (by omega)]

theorem cubic_stable {n k : ℕ} (h : n ≤ k) :
    coeff n (cubic (k+1)) = coeff n (cubic k) := by
  rw [cubic_succ, ← mul_assoc, invisible _ (by omega), invisible _ (by omega)]

theorem partial_succ (m : ℕ) :
    partialSum (m+1) = partialSum m + (u (2*m+2) - u (2*m+1)) := by
  unfold partialSum
  rw [show 2 * (m+1)+1 = (2*m+1+1)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [pow_succ, pow_mul]
  ring

theorem partial_stable {n k : ℕ} (h : n ≤ 2*k+2) :
    coeff n (partialSum (k+1)) = coeff n (partialSum k) := by
  rw [partial_succ, map_add, map_sub, u_stable (k := 2*k+1) (by omega)]
  ring

theorem stable_from {n k : ℕ} (h : n ≤ k) : coeff n (partialSum k) = evenCount n := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [partial_stable (by omega), ih]

theorem identifies_even (a : ℕ → ℤ)
    (h : ∀ n, ∃ m₀, ∀ m ≥ m₀, coeff n (partialSum m) = a n) : a = evenCount := by
  funext n
  obtain ⟨m, hm⟩ := h n
  exact (hm (max n m) (le_max_right _ _)).symm.trans (stable_from (le_max_left _ _))

theorem cubic_boundary (k : ℕ) : cubic k * geom (k+1) = geom 1 * u k := by
  induction k with
  | zero => simp [cubic,u]
  | succ k ih =>
    rw [cubic_succ,u_succ,← mul_assoc (geom 1),← ih]
    ring

theorem geom_one_cancel : geom 1 * (1-X) = 1 := by
  have h := geom_step 1 (by decide)
  rw [pow_one] at h
  rw [mul_sub,mul_one]
  linear_combination h

theorem total_difference (n : ℕ) : total (n+1) = totalCubic (n+1) - totalCubic n := by
  have h := congrArg (fun f : PowerSeries ℤ => coeff (n+1) (f * (1-X))) (cubic_boundary (n+1))
  rw [show geom 1 * u (n+1) * (1-X) = u (n+1) * (geom 1 * (1-X)) by ring,
    geom_one_cancel, mul_one, mul_sub, mul_one, map_sub, coeff_succ_mul_X,
    invisible _ (by omega), invisible _ (by omega), cubic_stable (n := n) (k := n) le_rfl] at h
  exact h.symm

private noncomputable def signedMax (k : ℕ) : PowerSeries ℤ :=
  1 + ∑ j ∈ Finset.range k, (-1 : PowerSeries ℤ)^(j+1) * (u (j+1)-u j)

private noncomputable def imbalance (n : ℕ) : ℤ := coeff n (signedMax (2*n))

theorem signed_maximum (m : ℕ) : signedMax (2*m) = 2*partialSum m - u (2*m) := by
  induction m with
  | zero => norm_num [signedMax,partialSum,u]
  | succ m ih =>
    have h : signedMax (2*(m+1)) = signedMax (2*m) -
        (u (2*m+1)-u (2*m)) + (u (2*m+2)-u (2*m+1)) := by
      unfold signedMax
      rw [show 2*(m+1) = 2*m+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [pow_succ, pow_mul]
      ring
    rw [h, ih, partial_succ, show 2*(m+1) = 2*m+2 by omega]
    ring

theorem u_stable_from {n k : ℕ} (h : n ≤ k) : coeff n (u k) = total n := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [u_stable (by omega), ih]

theorem imbalance_identity (n : ℕ) : imbalance n = 2*evenCount n-total n := by
  unfold imbalance evenCount
  rw [signed_maximum, two_mul, map_sub, map_add, u_stable_from (by omega)]
  ring

end A391794

namespace A391794
open PowerSeries

theorem geom_nonneg (m n : ℕ) : 0 ≤ coeff n (geom m) := by
  simp only [geom, coeff_mk]
  split <;> decide

theorem product_nonneg {p q : PowerSeries ℤ} (hp : ∀ n, 0 ≤ coeff n p) (hq : ∀ n, 0 ≤ coeff n q)
    (n : ℕ) : 0 ≤ coeff n (p*q) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (hq _)

theorem u_nonneg (k n : ℕ) : 0 ≤ coeff n (u k) := by
  induction k generalizing n with
  | zero => simp [u, coeff_one]; split <;> decide
  | succ k ih =>
    rw [u_succ]
    exact product_nonneg ih (product_nonneg (geom_nonneg _) (geom_nonneg _)) n

theorem geom_dominates {p : PowerSeries ℤ} (hp : ∀ n, 0 ≤ coeff n p)
    (m n : ℕ) (hm : 0 < m) : coeff n p ≤ coeff n (p*geom m) := by
  have h := product_nonneg hp (geom_nonneg m)
  rw [geom_step m hm, mul_add, mul_one, ← mul_assoc, map_add, coeff_mul_X_pow']
  split <;> linarith [h (n-m)]

theorem maximum_layer_nonnegative (k n : ℕ) : coeff n (u k) ≤ coeff n (u (k+1)) := by
  rw [u_succ, ← mul_assoc]
  exact (geom_dominates (u_nonneg k) (k+2) n (by omega)).trans
    (geom_dominates (product_nonneg (u_nonneg k) (geom_nonneg _)) _ n (by omega))

theorem partial_bounds (m n : ℕ) :
    0 ≤ coeff n (partialSum m) ∧ coeff n (partialSum m) ≤ coeff n (u (2*m)) := by
  induction m with
  | zero => simp [partialSum,u,coeff_one]; split <;> decide
  | succ m ih =>
    rw [partial_succ,map_add,map_sub,show 2*(m+1)=2*m+2 by omega]
    have h := maximum_layer_nonnegative (2*m) n
    have h' := maximum_layer_nonnegative (2*m+1) n
    change coeff n (u (2*m+1)) ≤ coeff n (u (2*m+2)) at h'
    constructor <;> omega

theorem count_bounds (n : ℕ) : 0 ≤ evenCount n ∧ evenCount n ≤ total n := by
  have h := partial_bounds n n
  rw [u_stable_from (by omega)] at h
  exact h
end A391794

namespace A391794

/-- Increasing the i-th free gap raises the first i indices by one. -/
theorem gap_weights {m : ℕ} (s g : Fin m → ℕ) :
    (∑ i, s i * ∑ j : Fin m, if i ≤ j then g j else 0) =
      ∑ j, (∑ i : Fin m, if i ≤ j then s i else 0) * g j := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    by_cases h : i ≤ j <;> simp [h]

/-- For any word in the two colors, each of its first k slopes lies between one and two. -/
theorem slope_range (s : ℕ → ℕ) (hs : ∀ i, s i = 1 ∨ s i = 2) (k : ℕ) :
    k ≤ ∑ i ∈ Finset.range k, s i ∧ (∑ i ∈ Finset.range k, s i) ≤ 2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases hs k with h|h <;> omega

theorem signed_factor_le_one (z : ℂ) (hz : ‖z‖ < 1) :
    (1-‖z‖)/‖1+z‖ ≤ 1 := by
  have h := norm_sub_norm_le (1:ℂ) (-z)
  simp only [norm_one,norm_neg,sub_neg_eq_add] at h
  have hp : 0 < ‖1+z‖ := by linarith
  exact (div_le_iff₀ hp).mpr (by linarith)

theorem major_factor (z : ℂ) (hz : ‖z‖ ≤ 1) (h : 0 ≤ z.re) :
    (1-‖z‖)/‖1+z‖ ≤ 1-‖z‖ := by
  have h₀ := Complex.re_le_norm (1+z)
  simp only [Complex.add_re,Complex.one_re] at h₀
  apply (div_le_iff₀ (by linarith : 0 < ‖1+z‖)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ ‖1+z‖-1 by linarith)]

theorem consecutive_phase (z : ℂ) (hz : ‖z‖ = 1) (h : ℕ) :
    ‖1-z‖/2 ≤ max ‖1-z^h‖ ‖1-z^(h+1)‖ := by
  have e : z^h - z^(h+1) = z^h * (1-z) := by rw [pow_succ]; ring
  have h₀ := dist_triangle (z^h) (1:ℂ) (z^(h+1))
  simp only [dist_eq_norm] at h₀
  rw [e, norm_mul, norm_pow, hz, one_pow, one_mul, norm_sub_rev (z^h)] at h₀
  linarith [le_max_left ‖1-z^h‖ ‖1-z^(h+1)‖,le_max_right ‖1-z^h‖ ‖1-z^(h+1)‖]

theorem radial_loss (t : ℝ) (s : ℕ) : 1-Real.exp (-(s:ℝ)*t) ≤ s*t := by
  linarith [Real.add_one_le_exp (-(s:ℝ)*t)]
end A391794

namespace A391794
open Real Filter Asymptotics
open scoped Topology

private noncomputable def cubicScale (n : ℕ) : ℝ :=
  exp (π * √(n:ℝ) - 5/4 * log n) / 8

private noncomputable def scale (n : ℕ) : ℝ := π/4 * cubicScale n / √(n:ℝ)
private noncomputable def rate (n : ℕ) : ℝ := (n:ℝ)^(-(1/2:ℝ))

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale cubicScale
  positivity

theorem scale_log {n : ℕ} (hn : 0 < n) :
    log (scale n) = π * √(n:ℝ) - 7/4*log n + log (π/32) := by
  have e : scale n = (π/32) * exp (π * √(n:ℝ) - 5/4 * log n) / √(n:ℝ) := by
    unfold scale cubicScale
    ring
  rw [e, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_sqrt (by positivity)]
  ring

theorem rate_zero : Tendsto rate atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop

theorem local_log_bound {x : ℝ} (h : 1/2 ≤ x) : |log x| ≤ 2*|x-1| := by
  have hx : 0 < x := by linarith
  have hi := one_sub_inv_le_log_of_pos hx
  have hu := log_le_sub_one_of_pos hx
  rw [abs_le]
  constructor
  · apply le_trans _ hi
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_eq_one_div, div_le_iff₀ hx]
    have h1 := neg_abs_le (x-1)
    have hp := mul_nonneg (abs_nonneg (x-1)) (show 0 ≤ 2*x-1 by linarith)
    nlinarith
  · linarith [le_abs_self (x-1),abs_nonneg (x-1)]

theorem transfer_profile (a b : ℕ → ℝ)
    (hb : b ~[atTop] cubicScale)
    {K : ℝ} (hk : ∀ᶠ n in atTop, |a n / scale n - 1| ≤ K*rate n) :
    ((fun n => log (a n) - (π*√(n:ℝ)-7/4*log n+log (π/32))) =O[atTop] rate) ∧
    (a ~[atTop] fun n => π/4 * b n / √(n:ℝ)) := by
  have bound : Tendsto (fun n => K*rate n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul rate_zero
  have rat : Tendsto (fun n => a n / scale n) atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
    · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
    · simpa only [Real.norm_eq_abs] using hk
  constructor
  · apply isBigO_iff.mpr
    refine ⟨2*K, ?_⟩
    filter_upwards [hk, rat.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)),
      eventually_ge_atTop 1] with n hn hh hp
    have hs := scale_pos (n := n) (by omega)
    have ha : 0 < a n := by
      by_contra! ha
      linarith [div_nonpos_of_nonpos_of_nonneg ha hs.le]
    have hlog := local_log_bound hh.le
    rw [log_div ha.ne' hs.ne', scale_log (by omega)] at hlog
    have hr : 0 ≤ rate n := by unfold rate; positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg hr]
    linarith
  · have he : a ~[atTop] scale := isEquivalent_of_tendsto_one rat
    have hc : (fun _ : ℕ => π/4) ~[atTop] (fun _ : ℕ => π/4) := IsEquivalent.refl
    have hs : (fun n : ℕ => √(n:ℝ)) ~[atTop] (fun n : ℕ => √(n:ℝ)) := IsEquivalent.refl
    exact he.trans ((hc.mul hb.symm).div hs)
end A391794

namespace OMA.R_oeis_a391794_R1

open A391794 Real Filter Asymptotics
open scoped Topology

/-- Cubic partition asymptotics and the leading asymptotic of their first difference. -/
def H1 : Prop :=
  ((fun n => (totalCubic n : ℝ)) ~[atTop] cubicScale) ∧
  ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
    |((totalCubic n : ℝ) - (totalCubic (n-1) : ℝ))/scale n - 2| ≤ K*rate n

/-- A bound for the signed contributions from successive maximum indices. -/
def H2 : Prop :=
  ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, |(imbalance n : ℝ)/scale n| ≤ K*rate n

/-- The input estimates determine the logarithmic constant explicitly. -/
theorem explicit_constant (h₁ : H1) (h₂ : H2) :
    ((fun n : ℕ => log (evenCount n) - (π * √(n:ℝ) - 7/4*log n + log (π/32))) =O[atTop] rate) ∧
    ((fun n : ℕ => (evenCount n : ℝ)) ~[atTop] fun n : ℕ => π/4*(totalCubic n : ℝ)/√(n:ℝ)) := by
  obtain ⟨hb,K,hK⟩ := h₁
  obtain ⟨J,hJ⟩ := h₂
  apply transfer_profile _ _ hb (K := (J+K)/2)
  filter_upwards [hK,hJ,eventually_ge_atTop 1] with n hn hj hp
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.add_one_sub_one] at hn
  have ed : (imbalance (n+1) : ℝ) = 2*(evenCount (n+1):ℝ) -
      ((totalCubic (n+1) : ℝ)-(totalCubic n : ℝ)) := by
    exact_mod_cast (imbalance_identity (n+1)).trans (by rw [total_difference])
  rw [ed, sub_div, mul_div_assoc] at hj
  rw [abs_le] at hn hj ⊢
  constructor <;> linarith [hn.1,hn.2,hj.1,hj.2]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391794.main := by
  intro h₁ h₂ G a b ha hb
  have ea := identifies_even a ha
  have eb : b = totalCubic := funext hb
  subst a
  subst b
  exact ⟨⟨log (π/32), (explicit_constant h₁ h₂).1⟩,(explicit_constant h₁ h₂).2⟩
end OMA.R_oeis_a391794_R1
