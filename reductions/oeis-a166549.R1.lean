import OMAStatements.S_oeis_a166549
import Mathlib

/-!
# Halving counts, residues and dyadic Collatz blocks

Starting with an odd number whose ordinary Collatz trajectory reaches one, can one recover the number of halving operations from just the starting number and the number of tripling operations? This Lean file proves the proposed ceiling formula for every positive terminating start with at most 1,228 tripling operations. It also checks a stronger residue bound for all 1,024 positive starting values through 1,024, by replaying their trajectories using integer arithmetic inside the kernel.

For any terminating first-arrival path the file proves the exact product identity, its equivalence to the ceiling condition, and the bound that at most two fifths of its ordinary operations can be odd operations. It proves both rational and exponential bounds from the sum of the reciprocals of the odd inputs. For the shortcut Collatz map it proves dyadic transport, a two-sided endpoint window, exclusion of endpoints divisible by three, and a bound of 2·3^s on the number of complete dyadic blocks with s+1 odd inputs in a path with distinct states. The bound sums over all dyadic shells, including blocks of different lengths. Every first entrance into a lower interval occurs at the end of a complete shortcut step, and the ordinary and shortcut reciprocal sums are proved equal there.

Two estimates remain as explicit hypotheses. The first is the finite height record of at most 2,456 ordinary operations for terminating inputs through 28,019,077,177,231,758,495. The second bounds the reciprocal sum by one fifth along a simple shortcut path staying above that cutoff. They concern disjoint parts of the trajectory. Appendix 1 of the Nikzad, Frinkle and Bagherzadeh preprint gives the stronger high-path bound 9/50; its equation (34) records the finite height input as assumed numerical data. Neither estimate is assumed in the unconditional results above. This is a partial formalization of earlier mathematics. [Nikzad, Frinkle and Bagherzadeh, Lemmas 2.14 and 2.20, Theorem 2.23 and Appendix 1](https://hexagonmath.org/2611.00033v1) · [A166549, Barbera’s conjecture](https://oeis.org/A166549).
-/

namespace OMA.CollatzResidue
open OMA.S_oeis_a166549
open Finset
private def weight (v : ℕ) : ℚ := if v % 2 = 0 then 1 else (3*(v:ℚ)+1)/(3*v)
private def product (m k : ℕ) : ℚ := ∏ i ∈ range k, weight (collatz^[i] m)
private def firstHit (m k : ℕ) : Prop := collatz^[k] m = 1 ∧ ∀ i < k, collatz^[i] m ≠ 1
theorem collatz_pos {m : ℕ} (hm : 0 < m) : 0 < collatz m := by
  unfold collatz
  split <;> omega
theorem iterate_pos {m : ℕ} (hm : 0 < m) (k : ℕ) : 0 < collatz^[k] m := by
  induction k with
  | zero => exact hm
  | succ k ih => simpa only [Function.iterate_succ_apply'] using collatz_pos ih
theorem one_le_weight {m : ℕ} (hm : 0 < m) : 1 ≤ weight m := by
  unfold weight
  split
  · rfl
  · have hp : 0 < (3 : ℚ) * m := by positivity
    exact (le_div_iff₀ hp).2 (by linarith)
theorem one_le_product {m : ℕ} (hm : 0 < m) (k : ℕ) : 1 ≤ product m k :=
  Finset.one_le_prod (fun i _ => one_le_weight (iterate_pos hm i))
theorem halvings_succ (m k : ℕ) : halvings m (k+1) = halvings m k + if collatz^[k] m % 2 = 0 then 1 else 0 := by
  simp only [halvings, List.range_succ, List.filter_append, List.length_append]
  split <;> rename_i h <;> simp [h]
theorem triplings_succ (m k : ℕ) : triplings m (k+1) = triplings m k + if collatz^[k] m % 2 = 1 then 1 else 0 := by
  simp only [triplings, List.range_succ, List.filter_append, List.length_append]
  split <;> rename_i h <;> simp [h]
theorem counts_sum (m k : ℕ) : halvings m k + triplings m k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [halvings_succ,triplings_succ]
    split <;> split <;> omega
theorem exact_product {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (2:ℚ)^halvings m k * (collatz^[k] m : ℕ) =
      (m:ℚ) * 3^triplings m k * product m k := by
  induction k with
  | zero => simp [halvings,triplings,product]
  | succ k ih =>
    let v := collatz^[k] m
    have hv : 0 < v := iterate_pos hm k
    rw [halvings_succ,triplings_succ,Function.iterate_succ_apply',product,Finset.prod_range_succ]
    change (2:ℚ)^(halvings m k + if v % 2 = 0 then 1 else 0) * (collatz v : ℕ) =
      (m:ℚ)*3^(triplings m k + if v % 2 = 1 then 1 else 0) * (product m k * weight v)
    by_cases he : v%2=0
    · have ho : v%2≠1 := by omega
      have e : collatz v * 2 = v := by simp [collatz,he]; omega
      have eq : (collatz v:ℚ)*2 = v := by exact_mod_cast e
      simp [he,weight,pow_succ]
      calc
        _ = (2:ℚ)^halvings m k * v := by rw [← eq]; ring
        _ = _ := ih
    · have ho : v%2=1 := by omega
      have e : (collatz v:ℚ) = 3*v+1 := by simp [collatz,he]
      have w : (3*(v:ℚ)) * weight v = 3*v+1 := by
        unfold weight
        simp only [he,if_false]
        field_simp
      simp [ho,pow_succ]
      calc
        _ = (2:ℚ)^halvings m k * ((3*v) * weight v) := by rw [w,e]
        _ = (2:ℚ)^halvings m k * v * (3*weight v) := by ring
        _ = _ := by rw [ih]; ring
theorem product_add (m a b : ℕ) : product m (a+b) = product m a * product (collatz^[a] m) b := by
  unfold product
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.add_comm a i, Function.iterate_add_apply]
theorem firstHit_unique {m k j : ℕ} (hk : firstHit m k) (hj : firstHit m j) : k=j := by
  obtain h|h|h := lt_trichotomy k j
  · exact False.elim (hj.2 _ h hk.1)
  · exact h
  · exact False.elim (hk.2 _ h hj.1)
theorem firstHit_suffix {m a b : ℕ} (h : firstHit m (a+b)) : firstHit (collatz^[a] m) b := by
  constructor
  · rw [← Function.iterate_add_apply,Nat.add_comm]
    exact h.1
  · intro i hi
    rw [← Function.iterate_add_apply]
    exact h.2 _ (by omega)
theorem firstHit_log_iff {m k : ℕ} (hm : 0 < m) (h : firstHit m k) :
    halvings m k = Nat.clog 2 (m*3^triplings m k) ↔ product m k < 2 := by
  let hcnt := halvings m k
  let n := m*3^triplings m k
  have hn : 0 < n := Nat.mul_pos hm (by positivity)
  have eq : (2:ℚ)^hcnt = (n:ℚ) * product m k := by
    simpa [hcnt,n,h.1] using exact_product hm k
  have l : n ≤ 2^hcnt := by
    have h' := one_le_product hm k
    have hn' : (0:ℚ) < n := by exact_mod_cast hn
    have : (n:ℚ) ≤ (2:ℚ)^hcnt := by rw [eq]; nlinarith
    exact_mod_cast this
  have base : Nat.clog 2 n ≤ hcnt := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 l
  change hcnt = Nat.clog 2 n ↔ _
  have cmp : product m k < 2 ↔ 2^hcnt < 2*n := by
    have hn' : (0:ℚ) < n := by exact_mod_cast hn
    rw [← mul_lt_mul_iff_right₀ hn',← eq]
    norm_cast
    <;> omega
  rw [cmp]
  cases hh : hcnt with
  | zero => simp_all; omega
  | succ j =>
    rw [pow_succ]
    have u : j < Nat.clog 2 n ↔ 2^j < n := Nat.lt_clog_iff_pow_lt (by decide)
    omega
end OMA.CollatzResidue

namespace OMA.CollatzResidue
open OMA.S_oeis_a166549
open Finset
private def reciprocal (v : ℕ) : ℚ := if v%2=0 then 0 else (v:ℚ)⁻¹
private def mass (m k : ℕ) : ℚ := ∑ i ∈ range k, reciprocal (collatz^[i] m)
theorem reciprocal_nonneg (v : ℕ) : 0 ≤ reciprocal v := by
  unfold reciprocal
  split <;> positivity
theorem mass_nonneg (m k : ℕ) : 0 ≤ mass m k :=
  Finset.sum_nonneg fun _ _ => reciprocal_nonneg _
theorem mass_add (m a b : ℕ) : mass m (a+b) = mass m a + mass (collatz^[a] m) b := by
  unfold mass
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm a i,Function.iterate_add_apply]
theorem weight_eq_reciprocal {v : ℕ} (hv : 0 < v) : weight v = 1 + reciprocal v / 3 := by
  unfold weight reciprocal
  split
  · simp
  · field_simp

/-- A purely rational multiplicative estimate. Each new factor spends its reciprocal budget. -/
theorem product_mass {m : ℕ} (hm : 0 < m) (k : ℕ) : product m k * (3 - mass m k) ≤ 3 := by
  induction k with
  | zero => simp [product,mass]
  | succ k ih =>
    have pr : product m k ≥ 0 := le_trans (by norm_num) (one_le_product hm k)
    have sm := mass_nonneg m k
    let x := reciprocal (collatz^[k] m)
    have hx : 0 ≤ x := reciprocal_nonneg _
    have inc : (1+x/3)*(3-(mass m k+x)) ≤ 3-mass m k := by
      nlinarith [mul_nonneg hx sm, sq_nonneg x]
    calc
      _ = product m k * ((1+x/3)*(3-(mass m k+x))) := by
        simp [product,mass,Finset.prod_range_succ,Finset.sum_range_succ,
          weight_eq_reciprocal (iterate_pos hm k),x,mul_assoc]
      _ ≤ product m k * (3-mass m k) := mul_le_mul_of_nonneg_left inc pr
      _ ≤ 3 := ih
theorem product_le_three_halves {m k : ℕ} (hm : 0 < m) (h : mass m k ≤ 1) :
    product m k ≤ 3/2 := by
  have hp := one_le_product hm k
  have hi := product_mass hm k
  nlinarith [mul_nonneg (show 0 ≤ product m k by linarith) (sub_nonneg.2 h)]

theorem mass_le_count {m k B : ℕ} (hB : 0 < B)
    (above : ∀ i < k, (collatz^[i] m) % 2 = 1 → B ≤ collatz^[i] m) :
    mass m k ≤ (triplings m k : ℚ) / B := by
  induction k with
  | zero => simp [mass,triplings]
  | succ k ih =>
    have prev := ih (fun i hi => above i (by omega))
    have step : mass m (k+1) = mass m k + reciprocal (collatz^[k] m) :=
      Finset.sum_range_succ _ _
    rw [step,triplings_succ]
    by_cases h : (collatz^[k] m)%2=1
    · have he : (collatz^[k] m)%2 ≠ 0 := by omega
      have hv := above k (by omega) h
      have hBr : (0:ℚ) < B := by exact_mod_cast hB
      have hvr : (B:ℚ) ≤ (collatz^[k] m : ℕ) := by exact_mod_cast hv
      have hr : reciprocal (collatz^[k] m) ≤ 1/(B:ℚ) := by
        simp [reciprocal,he,one_div]
        exact inv_anti₀ hBr hvr
      simp only [h,if_true,Nat.cast_add,Nat.cast_one,add_div]
      exact add_le_add prev hr
    · have he : (collatz^[k] m)%2 = 0 := by omega
      simpa [h,he,reciprocal] using prev
theorem high_mass_le_one {m k B : ℕ} (hB : 0 < B)
    (above : ∀ i < k, (collatz^[i] m)%2 = 1 → B ≤ collatz^[i] m)
    (few : triplings m k ≤ B) : mass m k ≤ 1 := by
  apply (mass_le_count hB above).trans
  apply (div_le_iff₀ (by exact_mod_cast hB : (0:ℚ) < B)).2
  simpa using (show (triplings m k : ℚ) ≤ B by exact_mod_cast few)

theorem product_le_exp {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (product m k : ℝ) ≤ Real.exp ((mass m k : ℝ)/3) := by
  induction k with
  | zero => simp [product,mass]
  | succ k ih =>
    let v := collatz^[k] m
    have mult : product m (k+1) = product m k * weight v := Finset.prod_range_succ _ _
    have add : mass m (k+1) = mass m k + reciprocal v := Finset.sum_range_succ _ _
    rw [mult,add,weight_eq_reciprocal (iterate_pos hm k)]
    push_cast
    rw [add_div,Real.exp_add]
    have lower : 0 ≤ (1:ℝ) + (reciprocal v : ℝ)/3 := by
      have : (0:ℝ) ≤ (reciprocal v:ℝ) := by exact_mod_cast reciprocal_nonneg v
      linarith
    exact mul_le_mul ih (by simpa only [add_comm] using Real.add_one_le_exp ((reciprocal v:ℝ)/3))
      lower (Real.exp_nonneg _)

theorem product_lt_three_halves {m k : ℕ} (hm : 0 < m) (hb : mass m k ≤ 6/5) :
    product m k < 3/2 := by
  have hm' : (mass m k:ℝ) ≤ 6/5 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hb
  have hExp : Real.exp (2/5) < 3/2 := by
    have e : Real.exp 1 < 11/4 := Real.exp_one_lt_d9.trans (by norm_num)
    have sq : (Real.exp 1)^2 < (11/4:ℝ)^2 := by gcongr
    have id : Real.exp (2/5)^5 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
      norm_num
    by_contra! h
    have hh : (3/2:ℝ)^5 ≤ Real.exp (2/5)^5 := by gcongr
    rw [id] at hh
    norm_num at sq hh
    linarith
  have final := (product_le_exp hm k).trans_lt ((Real.exp_le_exp.mpr (show (mass m k:ℝ)/3 ≤ 2/5 by linarith)).trans_lt hExp)
  apply (Rat.cast_lt (K:=ℝ)).mp
  simpa only [Rat.cast_div,Rat.cast_ofNat] using final

/-- At least three halvings are required for every two odd steps on a path that ends at one. -/
theorem tripling_fraction {m k : ℕ} (hm : 0 < m) (h : firstHit m k) :
    5*triplings m k ≤ 2*k := by
  have id := exact_product hm k
  rw [h.1] at id
  simp only [Nat.cast_one,mul_one] at id
  have nn : (1:ℚ) ≤ m := by exact_mod_cast hm
  have pw : 0 < (3:ℚ)^triplings m k := by positivity
  have large : (3:ℚ)^triplings m k ≤ (2:ℚ)^halvings m k := by
    rw [id]
    calc
      _ ≤ (m:ℚ)*3^triplings m k := le_mul_of_one_le_left pw.le nn
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_product hm k)
  have nat : (3:ℕ)^triplings m k ≤ 2^halvings m k := by exact_mod_cast large
  have cmp : 2^(3*triplings m k) ≤ 2^(2*halvings m k) := calc
    _ = (8:ℕ)^triplings m k := by rw [pow_mul]; norm_num
    _ ≤ (9:ℕ)^triplings m k := Nat.pow_le_pow_left (by decide) _
    _ = (3^triplings m k)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    _ ≤ (2^halvings m k)^2 := Nat.pow_le_pow_left nat _
    _ = _ := by rw [←pow_mul,Nat.mul_comm]
  have cnt := counts_sum m k
  have ar := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cmp
  omega
end OMA.CollatzResidue

namespace OMA.CollatzBlocks
/-- Shortcut map, with the mandatory halving following an odd operation included. -/
private def step (x : ℕ) : ℕ := if x%2=0 then x/2 else (3*x+1)/2
private def oddCount (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => x%2 + oddCount (step x) k
theorem step_pos {x : ℕ} (hx : 0 < x) : 0 < step x := by
  unfold step
  split <;> omega
theorem walk_pos {x : ℕ} (hx : 0 < x) (k : ℕ) : 0 < step^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih => simpa only [Function.iterate_succ_apply'] using step_pos ih
theorem step_twice_add (x d : ℕ) :
    step (2*d+x) = (if x%2=0 then d else 3*d) + step x := by
  unfold step
  split <;> split <;> omega

theorem transport (x c k : ℕ) :
    step^[k] (2^k*c+x) = 3^(oddCount x k)*c + step^[k] x := by
  induction k generalizing x c with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,pow_succ]
    rw [show 2^k*2*c+x = 2*(2^k*c)+x by ring,step_twice_add]
    by_cases h : x%2=0
    · simp [h,oddCount,ih]
    · have ho : x%2=1 := by omega
      simp only [h,if_false]
      rw [show 3*(2^k*c) = 2^k*(3*c) by ring,ih]
      simp [oddCount,ho,pow_add]
      ring

theorem remainder_bound {x c : ℕ} (k : ℕ) (h : x < 2^k*c) :
    step^[k] x < 3^(oddCount x k)*c := by
  induction k generalizing x c with
  | zero => simpa [oddCount] using h
  | succ k ih =>
    rw [pow_succ,show 2^k*2*c=2*(2^k*c) by ring] at h
    rw [Function.iterate_succ_apply]
    by_cases he : x%2=0
    · have hs : step x < 2^k*c := by simp [step,he]; omega
      simpa [oddCount,he] using ih hs
    · have ho : x%2=1 := by omega
      have hs : step x < 2^k*(3*c) := by
        rw [show 2^k*(3*c) = 3*(2^k*c) by ring]
        simp [step,he]
        omega
      have hh := ih hs
      simpa [oddCount,ho,pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

theorem shifted_count (x c k : ℕ) : oddCount (2^k*c+x) k = oddCount x k := by
  induction k generalizing x c with
  | zero => rfl
  | succ k ih =>
    rw [oddCount,oddCount,pow_succ,show 2^k*2*c+x = 2*(2^k*c)+x by ring,step_twice_add]
    have hp : (2*(2^k*c)+x)%2 = x%2 := by omega
    rw [hp]
    by_cases he : x%2=0
    · simp [he,ih]
    · simp only [he,if_false]
      rw [show 3*(2^k*c)=2^k*(3*c) by ring,ih]

/-- The endpoint of the canonical block lies in an interval determined by its odd input count. -/
theorem canonical_window {x j : ℕ} (lo : 2^j < x) (hi : x < 2^(j+1)) :
    3^(oddCount x j) < step^[j] x ∧ step^[j] x < 2*3^(oddCount x j) := by
  let r := x-2^j
  have hr : 0 < r := by dsimp [r]; omega
  have hr' : r < 2^j := by rw [pow_succ] at hi; dsimp [r]; omega
  have he : x = 2^j*1+r := by dsimp [r]; omega
  have en := transport r 1 j
  have ec := shifted_count r 1 j
  rw [← he] at en ec
  have ub := remainder_bound (c:=1) j (by simpa using hr')
  have lb := walk_pos hr j
  rw [ec,en]
  omega

theorem oddCount_add (x a b : ℕ) :
    oddCount x (a+b) = oddCount x a + oddCount (step^[a] x) b := by
  induction a generalizing x with
  | zero => simp [oddCount]
  | succ a ih =>
    rw [Nat.succ_add,oddCount,oddCount,Function.iterate_succ_apply,ih]
    omega
theorem oddCount_pos {x k : ℕ} (hx : x%2=1) (hk : 0 < k) : 0 < oddCount x k := by
  cases k with
  | zero => omega
  | succ k => simp [oddCount,hx]
theorem coprime_three_step (x : ℕ) (h : x%3 ≠ 0) : (step x)%3 ≠ 0 := by
  unfold step
  split <;> omega
theorem endpoint_not_multiple_three {x j : ℕ} (hx : x%2=1) (hj : 0 < j) :
    (step^[j] x)%3 ≠ 0 := by
  induction j with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : k=0
    · simp [h,step,hx]
      omega
    · exact coprime_three_step _ (ih (by omega))

/-- Two nested blocks with the same last index and distinct odd starts have different counts. -/
theorem same_end_count_strict {x i j a b : ℕ} (hi : i < j) (ho : (step^[i] x)%2=1)
    (he : i+a=j+b) :
    oddCount (step^[j] x) b < oddCount (step^[i] x) a := by
  have ha : a=(j-i)+b := by omega
  rw [ha,oddCount_add,← Function.iterate_add_apply,show j-i+i=j by omega]
  have hp := oddCount_pos (k:=j-i) ho (by omega)
  omega
end OMA.CollatzBlocks

namespace OMA.CollatzResidue
open OMA.S_oeis_a166549
/-- Carry two integer budgets along the actual path. First arrival must meet the strict bound. -/
private def arrivesBelow : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,m,a,b => m == 1 && decide (b < a)
  | f+1,m,a,b => if m=1 then decide (b < a) else
      if m%2=0 then arrivesBelow f (m/2) a (2*b)
      else arrivesBelow f (3*m+1) (3*a) b

theorem next_hit_cert {m k : ℕ} (h : firstHit m (k+1)) : firstHit (collatz m) k := by
  have h' : firstHit m (1+k) := by simpa only [Nat.add_comm 1 k] using h
  simpa only [Function.iterate_one] using firstHit_suffix h'

theorem arrivesBelow_sound {fuel m a b k : ℕ} (hm : 0 < m) (hk : firstHit m k)
    (ok : arrivesBelow fuel m a b = true) :
    (b:ℚ) * m * product m k < a := by
  induction fuel generalizing m a b k with
  | zero =>
    simp [arrivesBelow] at ok
    obtain ⟨rfl,lt⟩ := ok
    obtain rfl := firstHit_unique hk (show firstHit 1 0 by simp [firstHit])
    simpa [product] using (show (b:ℚ) < a by exact_mod_cast lt)
  | succ f ih =>
    by_cases one : m=1
    · subst m
      obtain rfl := firstHit_unique hk (show firstHit 1 0 by simp [firstHit])
      simp [arrivesBelow] at ok
      simpa [product] using (show (b:ℚ) < a by exact_mod_cast ok)
    · cases k with
      | zero => exact False.elim (one hk.1)
      | succ k =>
        rw [Nat.add_comm k 1,product_add]
        simp only [Function.iterate_one,show product m 1 = weight m by simp [product]]
        have nh := next_hit_cert hk
        by_cases he : m%2=0
        · simp [arrivesBelow,one,he] at ok
          have ce : collatz m = m/2 := by simp [collatz,he]
          rw [← ce] at ok
          have hi := ih (collatz_pos hm) nh ok
          have e : collatz m * 2 = m := by rw [ce]; omega
          have eq : (collatz m:ℚ)*2 = m := by exact_mod_cast e
          push_cast at hi
          simp [weight,he]
          rw [← eq]
          linarith
        · simp [arrivesBelow,one,he] at ok
          have ce : collatz m = 3*m+1 := by simp [collatz,he]
          rw [← ce] at ok
          have hi := ih (collatz_pos hm) nh ok
          have eq : (collatz m:ℚ) = 3*m+1 := by exact_mod_cast ce
          have w : (3*(m:ℚ)) * weight m = 3*m+1 := by simp [weight,he]; field_simp
          push_cast at hi
          rw [eq] at hi
          nlinarith only [hi,congrArg (fun r : ℚ => r * b * product (collatz m) k) w]

private def checkSmall (j : ℕ) : Bool := arrivesBelow 270 (j+1) (4*(j+1)) 3
private def Checked (a b : ℕ) : Prop := ∀ i < b, checkSmall (a+i) = true
private theorem from_range {a b : ℕ}
    (w : (List.range b).all (fun i => checkSmall (a+i)) = true) : Checked a b :=
  fun i hi => List.all_eq_true.mp w i (List.mem_range.mpr hi)
private theorem union_checked {a n m : ℕ} (x : Checked a n) (y : Checked (a+n) m) :
    Checked a (n+m) := by
  intro i hi
  by_cases h : i < n
  · exact x i h
  · have e := y (i-n) (by omega)
    simpa only [show a+n+(i-n)=a+i by omega] using e
set_option maxRecDepth 6000 in
private theorem block0 : Checked 0 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block32 : Checked 32 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block64 : Checked 64 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block96 : Checked 96 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block128 : Checked 128 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block160 : Checked 160 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block192 : Checked 192 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block224 : Checked 224 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block256 : Checked 256 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block288 : Checked 288 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block320 : Checked 320 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block352 : Checked 352 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block384 : Checked 384 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block416 : Checked 416 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block448 : Checked 448 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block480 : Checked 480 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block512 : Checked 512 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block544 : Checked 544 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block576 : Checked 576 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block608 : Checked 608 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block640 : Checked 640 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block672 : Checked 672 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block704 : Checked 704 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block736 : Checked 736 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block768 : Checked 768 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block800 : Checked 800 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block832 : Checked 832 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block864 : Checked 864 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block896 : Checked 896 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block928 : Checked 928 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block960 : Checked 960 32 := from_range (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem block992 : Checked 992 32 := from_range (by decide +kernel)
private theorem checked_all : Checked 0 1024 :=
  (union_checked (union_checked (union_checked (union_checked (union_checked block0 block32) (union_checked block64 block96)) (union_checked (union_checked block128 block160) (union_checked block192 block224))) (union_checked (union_checked (union_checked block256 block288) (union_checked block320 block352)) (union_checked (union_checked block384 block416) (union_checked block448 block480)))) (union_checked (union_checked (union_checked (union_checked block512 block544) (union_checked block576 block608)) (union_checked (union_checked block640 block672) (union_checked block704 block736))) (union_checked (union_checked (union_checked block768 block800) (union_checked block832 block864)) (union_checked (union_checked block896 block928) (union_checked block960 block992)))))
theorem small_tail {m k : ℕ} (hm : 0 < m) (hB : m ≤ 1024) (hk : firstHit m k) :
    product m k < 4/3 := by
  have ok := checked_all (m-1) (by omega)
  simp only [Nat.zero_add,checkSmall,Nat.sub_add_cancel hm] at ok
  have h := arrivesBelow_sound hm hk ok
  push_cast at h
  have pos : (0:ℚ) < m := by exact_mod_cast hm
  nlinarith
end OMA.CollatzResidue

namespace OMA.CollatzBlocks
open OMA.S_oeis_a166549 OMA.CollatzResidue

private def fullLength (m k : ℕ) := k + oddCount m k
private def shortcutMass (m : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => reciprocal m + shortcutMass (step m) k

theorem one_block (m : ℕ) : collatz^[1+m%2] m = step m := by
  by_cases h : m%2=0
  · simp [h,collatz,step]
  · have ho : m%2=1 := by omega
    have he : (3*m+1)%2=0 := by omega
    rw [ho]
    change collatz (collatz m) = step m
    simp [collatz,step,h,he]
theorem one_block_mass (m : ℕ) : mass m (1+m%2) = reciprocal m := by
  by_cases h : m%2=0
  · simp [h,mass]
  · have ho : m%2=1 := by omega
    have he : (3*m+1)%2=0 := by omega
    rw [ho]
    simp [mass,Finset.sum_range_succ,reciprocal,collatz,h,he]

theorem blocks_to_ordinary (m k : ℕ) : collatz^[fullLength m k] m = step^[k] m ∧
    mass m (fullLength m k) = shortcutMass m k := by
  induction k generalizing m with
  | zero => simp [fullLength,oddCount,mass,shortcutMass]
  | succ k ih =>
    have eq : fullLength m (k+1) = 1+m%2 + fullLength (step m) k := by
      simp only [fullLength,oddCount]; omega
    obtain ⟨walk,sm⟩ := ih (step m)
    rw [eq,mass_add,one_block_mass,one_block,sm,Function.iterate_succ_apply]
    constructor
    · rw [Nat.add_comm (1+m%2),Function.iterate_add_apply,one_block]
      exact walk
    · rfl

theorem length_strict (m : ℕ) : StrictMono (fullLength m) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simpa only [fullLength,oddCount_add] using
    (show i + oddCount m i < (i+1) + (oddCount m i + oddCount (step^[i] m) 1) by omega)

/-- A path stops on a complete shortcut block at its first entrance into a lower interval. -/
theorem first_entry_is_block {m k R : ℕ} (enter : collatz^[k] m ≤ R)
    (outside : ∀ i < k, R < collatz^[i] m) : ∃ j, fullLength m j = k := by
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    by_cases hk : k=0
    · exact ⟨0,by simp [fullLength,oddCount,hk]⟩
    have hm : R < m := outside 0 (by omega)
    let n := 1+m%2
    have hn : n ≤ k := by
      dsimp [n]
      by_contra hf
      have e : k=1 := by omega
      have odd : m%2=1 := by omega
      have hne : m%2 ≠ 0 := by omega
      rw [e,Function.iterate_one] at enter
      simp [collatz,hne] at enter
      omega
    have hstep : collatz^[n] m = step m := one_block m
    have en : collatz^[k-n] (step m) ≤ R := by
      rw [← hstep,← Function.iterate_add_apply,show k-n+n=k by omega]
      exact enter
    have out : ∀ i < k-n, R < collatz^[i] (step m) := by
      intro i hi
      rw [← hstep,← Function.iterate_add_apply]
      exact outside _ (by omega)
    obtain ⟨j,hj⟩ := ih (k-n) (by dsimp [n]; omega) en out
    refine ⟨j+1,?_⟩
    dsimp [fullLength] at hj ⊢
    rw [oddCount]
    dsimp [n] at hj hn
    omega
end OMA.CollatzBlocks

namespace OMA.CollatzBlocks
open Finset
/-- Odd starting indices for which the full dyadic block ends strictly before the path endpoint. -/
private def blockRow (m N s : ℕ) := (range N).filter fun t =>
  let x := step^[t] m
  1 < x ∧ x%2=1 ∧ t + Nat.log 2 x < N ∧ oddCount x (Nat.log 2 x) = s
private def endTime (m t : ℕ) := t + Nat.log 2 (step^[t] m)

theorem shell_strict {x : ℕ} (hx : 1 < x) (ho : x%2=1) :
    0 < Nat.log 2 x ∧ 2^(Nat.log 2 x) < x ∧ x < 2^(Nat.log 2 x+1) := by
  have lower := Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have jpos : 0 < Nat.log 2 x := by
    by_contra! h
    have hz : Nat.log 2 x=0 := by omega
    simp [hz] at upper
    omega
  refine ⟨jpos,lt_of_le_of_ne lower ?_,upper⟩
  intro eq
  have d : 2 ∣ x := eq ▸ dvd_pow_self _ (by omega)
  omega

theorem row_end_injective (m N s : ℕ) :
    Set.InjOn (endTime m) (blockRow m N s : Set ℕ) := by
  have diff : ∀ {i j}, i ∈ blockRow m N s → j ∈ blockRow m N s → i < j → endTime m i ≠ endTime m j := by
    intro i j hi hj hij eq
    have xi := (mem_filter.mp hi).2
    have xj := (mem_filter.mp hj).2
    have h := same_end_count_strict hij xi.2.1 eq
    rw [xi.2.2.2,xj.2.2.2] at h
    omega
  intro i hi j hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (diff hi hj h eq)
  · exact h
  · exact False.elim (diff hj hi h eq.symm)

theorem row_endpoint_window {m N t s : ℕ} (ht : t ∈ blockRow m N s) :
    3^s < step^[endTime m t] m ∧ step^[endTime m t] m < 2*3^s ∧
    (step^[endTime m t] m)%3 ≠ 0 := by
  let x := step^[t] m
  obtain ⟨hx,ho,_,hs⟩ := (mem_filter.mp ht).2
  obtain ⟨hj,hl,hu⟩ := shell_strict hx ho
  obtain ⟨l,u⟩ := canonical_window hl hu
  rw [hs] at l u
  rw [endTime,Nat.add_comm t,Function.iterate_add_apply]
  exact ⟨l,u,endpoint_not_multiple_three ho hj⟩

/-- For a simple path the total number over all dyadic shells with exactly s+1 odd steps
is at most twice three to the power s. The terminal values use the two nonzero residues mod 3. -/
theorem row_capacity {m N : ℕ} (simple : Set.InjOn (fun i => step^[i] m) (Set.Iio N)) (s : ℕ) :
    (blockRow m N (s+1)).card ≤ 2*3^s := by
  let q := 3^s
  let val := fun t => step^[endTime m t] m
  let encode := fun u : ℕ => 2*((u-3*q)/3) + if u%3=1 then 0 else 1
  have bound : ∀ t ∈ blockRow m N (s+1), 3*q < val t ∧ val t < 6*q ∧ val t%3 ≠ 0 := by
    intro t ht
    obtain ⟨l,u,h⟩ := row_endpoint_window ht
    change 3^s*3 < val t at l
    change val t < 2*(3^s*3) at u
    change 3*3^s < val t ∧ val t < 6*3^s ∧ _
    exact ⟨by omega,by omega,h⟩
  have inject : Set.InjOn (fun t => encode (val t)) (blockRow m N (s+1) : Set ℕ) := by
    intro i hi j hj he
    obtain ⟨li,ui,ri⟩ := bound i hi
    obtain ⟨lj,uj,rj⟩ := bound j hj
    have same : val i = val j := by
      dsimp only [encode] at he
      split at he <;> split at he <;> omega
    apply row_end_injective m N (s+1) hi hj
    exact simple ((mem_filter.mp hi).2.2.2.1) ((mem_filter.mp hj).2.2.2.1) same
  have maps : Set.MapsTo (fun t => encode (val t)) (blockRow m N (s+1)) (range (2*q)) := by
    intro t ht
    obtain ⟨l,u,r⟩ := bound t ht
    apply mem_range.mpr
    dsimp [encode]
    split <;> omega
  simpa only [card_range] using card_le_card_of_injOn _ maps inject
end OMA.CollatzBlocks

namespace OMA.CollatzResidue
open OMA.S_oeis_a166549

theorem split_at_threshold {m k R : ℕ} (hR : 1 ≤ R) (h : firstHit m k) :
    ∃ a b, k=a+b ∧ collatz^[a] m ≤ R ∧ ∀ i < a, R < collatz^[i] m := by
  have hits : ∃ i : ℕ, collatz^[i] m ≤ R := ⟨k,h.1 ▸ hR⟩
  let a := Nat.find hits
  have ha : a ≤ k := Nat.find_min' hits (h.1 ▸ hR)
  refine ⟨a,k-a,by omega,Nat.find_spec hits,fun i hi => ?_⟩
  exact Nat.lt_of_not_ge (Nat.find_min hits hi)

theorem firstHit_injOn {m k : ℕ} (h : firstHit m k) :
    Set.InjOn (fun i => collatz^[i] m) (Set.Iio k) := by
  have different : ∀ i j, i < j → j < k → collatz^[i] m ≠ collatz^[j] m := by
    intro i j hij hj eq
    have e := congrArg (collatz^[k-j]) eq
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
        show k-j+j=k by omega,h.1] at e
    exact h.2 _ (by omega) e
  intro i hi j hj eq
  by_contra hne
  rcases lt_or_gt_of_ne hne with a|a
  · exact different i j a hj eq
  · exact different j i a hi eq.symm

theorem triplings_mono (m : ℕ) : Monotone (triplings m) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [triplings_succ]
  omega

theorem small_terminal_segment {m a b : ℕ} (hm : 0 < m) (h : firstHit m (a+b))
    (small : collatz^[a] m ≤ 1024) (budget : mass m a ≤ 6/5) :
    product m (a+b) < 2 := by
  have hL := (product_lt_three_halves hm budget).le
  have hR := small_tail (iterate_pos hm a) small (firstHit_suffix h)
  rw [product_add]
  calc
    _ ≤ (3/2:ℚ)*product (collatz^[a] m) b :=
      mul_le_mul_of_nonneg_right hL (le_trans (by norm_num) (one_le_product (iterate_pos hm a) b))
    _ < (3/2:ℚ)*(4/3) := mul_lt_mul_of_pos_left hR (by norm_num)
    _ = 2 := by norm_num

/-- Unconditionally covers all terminating starts with at most 1228 tripling operations. -/
theorem few_triplings {m k : ℕ} (hm : 0 < m) (h : firstHit m k) (few : triplings m k ≤ 1228) :
    halvings m k = Nat.clog 2 (m*3^triplings m k) := by
  obtain ⟨a,b,rfl,small,above⟩ := split_at_threshold (by decide : 1 ≤ 1024) h
  apply (firstHit_log_iff hm h).2 (small_terminal_segment hm h small ?_)
  have q := mass_le_count (by decide : 0 < 1024) (fun i hi _ => (above i hi).le)
  have count := (triplings_mono m (show a ≤ a+b by omega)).trans few
  have real : (triplings m a : ℚ) ≤ 1228 := by exact_mod_cast count
  linarith

end OMA.CollatzResidue
namespace OMA.R_oeis_a166549_R1
open OMA.S_oeis_a166549 OMA.CollatzResidue OMA.CollatzBlocks
/-- Finite height-record input, with height in ordinary Collatz operations. -/
def H1 : Prop := ∀ y k : ℕ, 0 < y → y ≤ 28019077177231758495 → firstHit y k → k ≤ 2456
/-- Reciprocal-sum estimate on the part of a simple finite path above the height-record range. -/
def H2 : Prop := ∀ m j : ℕ, (∀ i < j, 28019077177231758495 < step^[i] m) →
  Set.InjOn (fun i => step^[i] m) (Set.Iio j) → shortcutMass m j ≤ 1/5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a166549.main := by
  intro height high n K hn endpos first
  let m := 2*n-1
  have hm : 0 < m := by dsimp [m]; omega
  have hit : firstHit m K := ⟨endpos,first⟩
  apply (firstHit_log_iff hm hit).2
  obtain ⟨a,b,hK,entrance,above⟩ := split_at_threshold (by decide : 1 ≤ 28019077177231758495) hit
  subst K
  obtain ⟨j,hj⟩ := first_entry_is_block entrance above
  have highInputs : ∀ i < j, 28019077177231758495 < step^[i] m := by
    intro i hi
    rw [← (blocks_to_ordinary m i).1]
    exact above _ (hj ▸ length_strict m hi)
  have simple : Set.InjOn (fun i => step^[i] m) (Set.Iio j) := by
    intro i hi l hl eq
    apply (length_strict m).injective
    apply firstHit_injOn hit
    · change fullLength m i < a+b
      have lt := length_strict m hi
      omega
    · change fullLength m l < a+b
      have lt := length_strict m hl
      omega
    · simpa only [(blocks_to_ordinary m i).1,(blocks_to_ordinary m l).1] using eq
  have headMass : mass m a ≤ 1/5 := by
    rw [← hj,(blocks_to_ordinary m j).2]
    exact high m j highInputs simple
  let y := collatz^[a] m
  have yPos : 0 < y := iterate_pos hm a
  have suffix : firstHit y b := firstHit_suffix hit
  have maxLen := height y b yPos entrance suffix
  obtain ⟨c,d,hb,small,midAbove⟩ := split_at_threshold (by decide : 1 ≤ 1024) suffix
  subst b
  have mc := mass_le_count (by decide : 0 < 1024) (fun i hi _ => (midAbove i hi).le)
  have count := tripling_fraction yPos suffix
  have mon := triplings_mono y (show c ≤ c+d by omega)
  have midCount : triplings y c ≤ 982 := by omega
  have midMass : mass y c ≤ (982:ℚ)/1024 := by
    exact mc.trans (by exact_mod_cast (div_le_div_of_nonneg_right
      (show (triplings y c:ℚ) ≤ 982 by exact_mod_cast midCount) (by norm_num : (0:ℚ) ≤ 1024)))
  have pre : mass m (c+a) ≤ 6/5 := by
    rw [Nat.add_comm c a,mass_add]
    change mass m a + mass y c ≤ 6/5
    linarith
  have total : a+(c+d)=c+a+d := by omega
  rw [total] at hit ⊢
  apply small_terminal_segment hm hit _ pre
  simpa only [Function.iterate_add_apply] using small
end OMA.R_oeis_a166549_R1
