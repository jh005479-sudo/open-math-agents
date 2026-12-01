import OMAStatements.S_oeis_a389117
import Mathlib

/-!
# Counting square products of three factorials

For which positive integers c are there indices 1 ≤ a < b < c such that a! b! c! is a square? For witnesses whose two largest indices are consecutive or differ by two, this Lean file proves the full asymptotic C sqrt(X) for the count of distinct endpoints through X. C is exactly the registered sum over distinct squarefree parts of factorials (about 3.709751). The proof includes the square class 1.

For adjacent largest indices it gives an exact finite sum and proves convergence to the constant. A central-binomial argument shows that any squarefree part of m! is at least 2^(floor(m/6)) for m ≥ 1024. For a gap of two the endpoints from each square class give solutions of one Pell equation. The first coordinate of the k-th power of a fundamental positive Pell solution is at least 2^k. Combining this with the class count gives at most 2100*(floor(log₂ X)+1)^2 endpoints with a gap-two witness, for X ≥ 1. Both conclusions are unconditional.

Two formal estimates remain for gaps of at least three. Split the witnesses according to whether the fifth power of the squarefree part of a! is at most X^(c-b), or larger. In each case it suffices to show that the number of endpoints is little-o of sqrt(X). The proof also shows that (b,c] contains no primes, that b exceeds floor(c/2), and that every prime dividing the squarefree part of a! restricts c modulo that prime to one of 0 through c-b-1. Fedir Yudin's preprint already supplies the necessary estimate in ordinary mathematics: Theorem 3.1 bounds even the larger nonconsecutive set by O_epsilon(X^(2/5+epsilon)). Equation (3.4) gives the inclusive constant used here; the smaller constant of Theorem 1.1 omits squares. The formal contribution is an unconditional proof for gaps one and two and a reduction of the full statement to the remaining estimate. Credit for the mathematical result belongs to the cited authors. [Yudin, Theorem 3.1 and equation (3.4)](https://arxiv.org/html/2610.01899v1) · [OEIS A389117 and its references to Erdős–Graham and Tao](https://oeis.org/A389117).
-/

namespace OMA.FactorialSquareClasses

/-- Every square dividing a central binomial coefficient has all its prime factors
at most the square root of the upper argument. Keep track of the size as well. -/
theorem square_divisor_bound {n q : ℕ} (hn : 0 < n) (dq : q^2 ∣ n.centralBinom) :
    q^2 ≤ (2*n)^((2*n).sqrt) := by
  have B := n.centralBinom_pos
  have hq : q ≠ 0 := by rintro rfl; simp_all
  have h2 := pow_ne_zero 2 hq
  have fact := (Nat.factorization_le_iff_dvd h2 B.ne').mpr dq
  have card : (q^2).primeFactors.card ≤ (2*n).sqrt := by
    have sub : (q^2).primeFactors ⊆ Finset.Icc 1 (2*n).sqrt := by
      intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      have mem := Nat.dvd_of_mem_primeFactors hp
      have pos := prime.factorization_pos_of_dvd h2 mem
      refine Finset.mem_Icc.mpr ⟨prime.one_lt.le,?_⟩
      by_contra! large
      have one : n.centralBinom.factorization p ≤ 1 :=
        Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp large)
      have le := fact p
      simp only [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul] at pos le
      omega
    exact (Finset.card_le_card sub).trans (by simp)
  calc
    q^2 = ∏ p ∈ (q^2).primeFactors, p^((q^2).factorization p) :=
      Nat.prod_primeFactors_pow_factorization h2
    _ ≤ ∏ _p ∈ (q^2).primeFactors, (2*n) := by
      apply Finset.prod_le_prod'
      intro p hp
      exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (fact p)).trans
        (Nat.pow_factorization_choose_le (by omega : 0 < 2*n))
    _ ≤ (2*n)^((2*n).sqrt) := by
      rw [Finset.prod_const]
      exact Nat.pow_le_pow_right (by omega) card

/-- Cancellations involving even valuations cannot hide a prime occurring once. -/
theorem divisor_of_square_classes {t s d a b : ℕ} (ht : Squarefree t)
    (hs : 0 < s) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (eq : d*t*a^2 = s*b^2) : t ∣ d*s := by
  apply (Nat.factorization_le_iff_dvd ht.ne_zero (Nat.mul_ne_zero hd.ne' hs.ne')).mp
  intro p
  have e := congrArg (fun u : ℕ => u.factorization p) eq
  have one := ht.natFactorization_le_one p
  simp only [Nat.factorization_mul (Nat.mul_ne_zero hd.ne' ht.ne_zero) (pow_ne_zero 2 ha.ne'),
    Nat.factorization_mul hd.ne' ht.ne_zero,Nat.factorization_mul hs.ne' (pow_ne_zero 2 hb.ne'),
    Nat.factorization_mul hd.ne' hs.ne',Nat.factorization_pow,Finsupp.smul_apply,
    Finsupp.add_apply,nsmul_eq_mul] at e ⊢
  omega

theorem factorial_core_bound {n s d b : ℕ} (hn : 512 ≤ n) (hd : 0 < d)
    (hb : 0 < b) (hs : 0 < s) (eq : d*(2*n).factorial = s*b^2) :
    4^(2*n/3) < d*s := by
  obtain ⟨t,q,ht,hq,split,sq⟩ := Nat.sq_mul_squarefree_of_pos n.centralBinom_pos
  have divides : q^2 ∣ n.centralBinom := ⟨t,split.symm⟩
  have bound := square_divisor_bound (by omega : 0 < n) divides
  have cent : n.centralBinom*n.factorial^2 = (2*n).factorial := by
    simpa [Nat.centralBinom_eq_two_mul_choose,two_mul,pow_two,Nat.mul_assoc] using
      (Nat.add_choose_mul_factorial_mul_factorial n n)
  have eq' : d*t*(q*n.factorial)^2 = s*b^2 := by
    rw [← eq,← cent,← split]
    ring
  have td := Nat.le_of_dvd (Nat.mul_pos hd hs)
    (divisor_of_square_classes sq hs hd (Nat.mul_pos hq n.factorial_pos) hb eq')
  have lower := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have upper := bertrand_main_inequality hn
  have mid : n*((2*n)^(2*n).sqrt)*4^(2*n/3) < n*(q^2*t) := by
    simpa [split] using upper.trans_lt lower
  have pos : 0 < n*((2*n)^(2*n).sqrt) := by positivity
  have endbound : n*(q^2*t) ≤ n*((2*n)^(2*n).sqrt)*(d*s) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left n bound) td
  exact (Nat.mul_lt_mul_left pos).mp (mid.trans_le endbound)

end OMA.FactorialSquareClasses

namespace OMA.FactorialSquareClasses
open OMA.S_oeis_a389117 Classical

/-- A nonzero natural number has a unique squarefree part. -/
theorem same_core {s t i j : ℕ} (hs : Squarefree s) (ht : Squarefree t)
    (hi : 0 < i) (hj : 0 < j) (e : s*i^2 = t*j^2) : s=t := by
  apply Nat.eq_of_factorization_eq hs.ne_zero ht.ne_zero
  intro p
  have ee := congrArg (fun z : ℕ => z.factorization p) e
  have a := hs.natFactorization_le_one p
  have b := ht.natFactorization_le_one p
  simp only [Nat.factorization_mul hs.ne_zero (pow_ne_zero 2 hi.ne'),
    Nat.factorization_mul ht.ne_zero (pow_ne_zero 2 hj.ne'), Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul] at ee
  omega

theorem select_class {v : ℕ} (hv : 0 < v) :
    ∃ s : ℕ, Squarefree s ∧ ∃ j : ℕ, 0 < j ∧ v=s*j^2 := by
  obtain ⟨s,j,hs,hj,e,h⟩ := Nat.sq_mul_squarefree_of_pos hv
  exact ⟨s,h,j,hj,by rw [← e,mul_comm]⟩

theorem same_core_of_product_square {s t i j a : ℕ} (hs : Squarefree s) (ht : Squarefree t)
    (hi : 0 < i) (hj : 0 < j) (ha : 0 < a) (eq : IsSquare (s*i^2*(t*j^2)*a^2)) : s=t := by
  obtain ⟨b,eq⟩ := eq
  have hb : 0 < b := by
    by_contra! z
    have : 0 < s*i^2*(t*j^2)*a^2 := by
      have := Nat.pos_of_ne_zero hs.ne_zero
      have := Nat.pos_of_ne_zero ht.ne_zero
      positivity
    rw [eq,show b=0 by omega] at this
    omega
  apply Nat.eq_of_factorization_eq hs.ne_zero ht.ne_zero
  intro p
  have ee := congrArg (fun z : ℕ => z.factorization p) eq
  have l := hs.natFactorization_le_one p
  have r := ht.natFactorization_le_one p
  have si := Nat.mul_ne_zero hs.ne_zero (pow_ne_zero 2 hi.ne')
  have tj := Nat.mul_ne_zero ht.ne_zero (pow_ne_zero 2 hj.ne')
  simp only [Nat.factorization_mul (Nat.mul_ne_zero si tj) (pow_ne_zero 2 ha.ne'),
    Nat.factorization_mul si tj,Nat.factorization_mul hs.ne_zero (pow_ne_zero 2 hi.ne'),
    Nat.factorization_mul ht.ne_zero (pow_ne_zero 2 hj.ne'),Nat.factorization_mul hb.ne' hb.ne',
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul] at ee
  omega

/-- The smallest index realizing the squarefree factorial part s. -/
private noncomputable def firstIndex (s : squarefreeFactorialParts) : ℕ :=
  Nat.find s.property.2

theorem firstIndex_spec (s : squarefreeFactorialParts) :
    1 ≤ firstIndex s ∧ ∃ k : ℕ, (firstIndex s).factorial = s.val*k^2 :=
  Nat.find_spec s.property.2

theorem index_le (s : squarefreeFactorialParts) (n : ℕ) (hn : 1 ≤ n)
    (e : ∃ k : ℕ, n.factorial = s.val*k^2) : firstIndex s ≤ n :=
  Nat.find_min' s.property.2 ⟨hn,e⟩

theorem index_injective : Function.Injective firstIndex := by
  intro s t h
  obtain ⟨_,i,hi⟩ := firstIndex_spec s
  obtain ⟨_,j,hj⟩ := firstIndex_spec t
  have pi : i ≠ 0 := by rintro rfl; exact (Nat.factorial_ne_zero _) (by simpa using hi)
  have pj : j ≠ 0 := by rintro rfl; exact (Nat.factorial_ne_zero _) (by simpa using hj)
  apply Subtype.ext
  apply same_core s.property.1 t.property.1 (Nat.pos_of_ne_zero pi) (Nat.pos_of_ne_zero pj)
  rw [← hi,← hj,h]

private def adjacent (c : ℕ) : Prop := ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ c=b+1 ∧
  IsSquare (a.factorial*b.factorial*c.factorial)

theorem adjacent_iff (c : ℕ) : adjacent c ↔ ∃ s : squarefreeFactorialParts,
    firstIndex s+2 ≤ c ∧ ∃ j : ℕ, c=s.val*j^2 := by
  constructor
  · rintro ⟨a,b,ha,hab,rfl,sq⟩
    obtain ⟨s,hs,i,hi,ei⟩ := select_class a.factorial_pos
    obtain ⟨t,ht,j,hj,ej⟩ := select_class (Nat.succ_pos b)
    have shape : a.factorial*b.factorial*(b+1).factorial =
        s*i^2*(t*j^2)*b.factorial^2 := by
      rw [Nat.factorial_succ,← ei,← ej]
      simp only [Nat.succ_eq_add_one]
      ring
    rw [shape] at sq
    have h := same_core_of_product_square hs ht hi hj b.factorial_pos sq
    subst t
    let z : squarefreeFactorialParts := ⟨s,hs,a,ha,i,ei⟩
    exact ⟨z,by have := index_le z a ha ⟨i,ei⟩; omega,j,ej⟩
  · rintro ⟨s,le,j,eq⟩
    obtain ⟨ha,i,ei⟩ := firstIndex_spec s
    rcases c with _|b
    · omega
    refine ⟨firstIndex s,b,ha,by omega,rfl,s.val*i*j*b.factorial,?_⟩
    rw [Nat.factorial_succ,ei,eq]
    ring

end OMA.FactorialSquareClasses

namespace OMA.FactorialSquareClasses
open OMA.S_oeis_a389117 Filter Classical

theorem linear_dominated {j : ℕ} (hj : 6 ≤ j) : 6*j+5 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [Nat.pow_succ]; omega

theorem growth {m s b : ℕ} (hm : 1024 ≤ m) (e : m.factorial=s*b^2) :
    2^(m/6) ≤ s := by
  have hs : 0 < s := by
    have := m.factorial_pos
    by_contra! z
    exact (Nat.factorial_ne_zero _) (by simpa [Nat.eq_zero_of_le_zero z] using e)
  have hb : 0 < b := by
    by_contra! z
    exact (Nat.factorial_ne_zero _) (by simpa [Nat.eq_zero_of_le_zero z] using e)
  let n := m/2
  let j := m/6
  have hn : 512 ≤ n := by dsimp [n]; omega
  have hj : 6 ≤ j := by dsimp [j]; omega
  have hpow : 4^j ≤ 4^(2*n/3) := Nat.pow_le_pow_right (by decide) (by dsimp [j,n]; omega)
  have mform : m = 2*n ∨ m=2*n+1 := by dsimp [n]; omega
  rcases mform with e₀|e₁
  · have e' : 1*(2*n).factorial=s*b^2 := by simpa only [one_mul,← e₀] using e
    have h := factorial_core_bound hn (by decide : 0 < 1) hb hs e'
    rw [one_mul] at h
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j).trans (hpow.trans h.le)
  · have e' : (2*n+1)*(2*n).factorial=s*b^2 := by
      calc (2*n+1)*(2*n).factorial = (2*n+1).factorial := (Nat.factorial_succ _).symm
           _ = s*b^2 := e₁ ▸ e
    have h := factorial_core_bound hn (by omega : 0 < 2*n+1) hb hs e'
    have md : 2*n+1 ≤ 2^j := by
      apply le_trans _ (linear_dominated hj)
      dsimp [n,j]; omega
    have pos : 0 < 2^j := pow_pos (by decide) _
    have step : 2^j * 2^j ≤ 2^j*s := calc
      2^j*2^j = 4^j := by rw [← Nat.mul_pow]
      _ ≤ 4^(2*n/3) := hpow
      _ ≤ (2*n+1)*s := h.le
      _ ≤ 2^j*s := Nat.mul_le_mul_right _ md
    exact Nat.le_of_mul_le_mul_left step pos

theorem quartic_dominated {j : ℕ} (hj : 128 ≤ j) : (6*j+5)^4 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have ratio : (6*(j+1)+5)*8 ≤ (6*j+5)*9 := by omega
    have powers := Nat.pow_le_pow_left ratio 4
    rw [Nat.mul_pow,Nat.mul_pow] at powers
    rw [Nat.pow_succ 2 j]
    norm_num at powers
    omega

private noncomputable def factorialCore (n : ℕ) := Classical.choose (select_class n.factorial_pos)

theorem core_spec (n : ℕ) : Squarefree (factorialCore n) ∧
    ∃ j : ℕ, 0 < j ∧ n.factorial=factorialCore n*j^2 :=
  Classical.choose_spec (select_class n.factorial_pos)

theorem weights_summable : Summable (fun s : squarefreeFactorialParts => 1/Real.sqrt (s : ℝ)) := by
  have total : Summable (fun n : ℕ => 1/Real.sqrt (factorialCore n : ℝ)) := by
    refine Summable.of_norm_bounded_eventually_nat
      (g := fun n : ℕ => (1 : ℝ)/(n:ℝ)^2)
      (Real.summable_one_div_nat_pow.mpr (by decide)) ?_
    filter_upwards [eventually_ge_atTop 1024] with n hn
    obtain ⟨j,_,e⟩ := (core_spec n).2
    have q := quartic_dominated (show 128 ≤ n/6 by omega)
    have power := growth hn e
    have bound : n^4 ≤ factorialCore n :=
      (Nat.pow_le_pow_left (by omega : n ≤ 6*(n/6)+5) 4).trans (q.trans power)
    have r : (n:ℝ)^2 ≤ Real.sqrt (factorialCore n : ℝ) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).2
      rw [← pow_mul]
      exact_mod_cast bound
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) r
  have aid (s : squarefreeFactorialParts) : factorialCore (firstIndex s) = s.val := by
    obtain ⟨i,hi,ei⟩ := (core_spec (firstIndex s)).2
    obtain ⟨_,j,ej⟩ := firstIndex_spec s
    have pj : j ≠ 0 := by rintro rfl; exact (Nat.factorial_ne_zero _) (by simpa using ej)
    exact same_core (core_spec _).1 s.property.1 hi (Nat.pos_of_ne_zero pj) (ei.symm.trans ej)
  have h := total.comp_injective index_injective
  change Summable (fun s : squarefreeFactorialParts => 1/Real.sqrt (factorialCore (firstIndex s) : ℝ)) at h
  simpa only [aid] using h

end OMA.FactorialSquareClasses

namespace OMA.FactorialSquareClasses
open OMA.S_oeis_a389117 Classical

private noncomputable def height (s : squarefreeFactorialParts) (x : ℕ) : ℕ :=
  ⌊Real.sqrt (x : ℝ) / Real.sqrt (s : ℝ)⌋₊

theorem part_pos (s : squarefreeFactorialParts) : 0 < s.val :=
  Nat.pos_of_ne_zero s.property.1.ne_zero

theorem height_iff (s : squarefreeFactorialParts) (j x : ℕ) :
    j ≤ height s x ↔ s.val*j^2 ≤ x := by
  have ps : 0 < (s : ℝ) := by exact_mod_cast part_pos s
  rw [height,Nat.le_floor_iff (by positivity),le_div_iff₀ (Real.sqrt_pos.2 ps),
    Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt ps.le,mul_comm]
  exact_mod_cast Iff.rfl

private noncomputable def jobs (s : squarefreeFactorialParts) (x : ℕ) :=
  Finset.Ioc (height s (firstIndex s+1)) (height s x)

private noncomputable def classSet (s : squarefreeFactorialParts) (x : ℕ) :=
  (jobs s x).image (fun j => s.val*j^2)

theorem in_class (s : squarefreeFactorialParts) (c x : ℕ) : c ∈ classSet s x ↔
    firstIndex s+2 ≤ c ∧ c ≤ x ∧ ∃ j : ℕ, c=s.val*j^2 := by
  simp only [classSet,jobs,Finset.mem_image,Finset.mem_Ioc]
  constructor
  · rintro ⟨j,⟨lo,hi⟩,rfl⟩
    have e := mt (height_iff s j (firstIndex s+1)).mpr (Nat.not_le_of_lt lo)
    exact ⟨by omega,(height_iff s j x).mp hi,j,rfl⟩
  · rintro ⟨lo,hi,j,rfl⟩
    have e := mt (height_iff s j (firstIndex s+1)).mp (by omega)
    exact ⟨j,⟨by omega,(height_iff s j x).mpr hi⟩,rfl⟩

theorem card_class (s : squarefreeFactorialParts) (x : ℕ) :
    (classSet s x).card = height s x-height s (firstIndex s+1) := by
  have inj : Function.Injective (fun j : ℕ => s.val*j^2) := by
    intro j k e
    have h := Nat.eq_of_mul_eq_mul_left (part_pos s) e
    nlinarith only [h, sq_nonneg ((j:ℤ)-k)]
  rw [classSet,Finset.card_image_of_injective _ inj,jobs,Nat.card_Ioc]

private noncomputable def active (x : ℕ) : Finset squarefreeFactorialParts :=
  (Finset.range (x+1)).subtype (· ∈ squarefreeFactorialParts)

private noncomputable def adjacentSet (x : ℕ) := (Finset.Icc 1 x).filter adjacent

theorem active_of_member {s : squarefreeFactorialParts} {x c : ℕ} (hc : c ∈ classSet s x) :
    s ∈ active x := by
  obtain ⟨low,high,j,rfl⟩ := (in_class s c x).mp hc
  have jpos : 0 < j := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at low
  have p : 1 ≤ j^2 := Nat.pow_pos jpos
  have le := (Nat.mul_le_mul_left s.val p).trans high
  simpa [active,Finset.mem_subtype] using le

theorem disjoint_classes (x : ℕ) {s t : squarefreeFactorialParts} (ne : s ≠ t) :
    Disjoint (classSet s x) (classSet t x) := by
  apply Finset.disjoint_left.mpr
  intro c hc ht
  obtain ⟨lo,_,i,ei⟩ := (in_class s c x).mp hc
  obtain ⟨_,_,j,ej⟩ := (in_class t c x).mp ht
  have pi : 0 < i := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ei; omega
  have pj : 0 < j := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ej; omega
  exact ne (Subtype.ext (same_core s.property.1 t.property.1 pi pj (ei.symm.trans ej)))

theorem decompose (x : ℕ) : adjacentSet x = (active x).biUnion (fun s => classSet s x) := by
  ext c
  simp only [adjacentSet,Finset.mem_filter,Finset.mem_Icc,adjacent_iff,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨_,high⟩,s,h,rep⟩
    have e := (in_class s c x).mpr ⟨h,high,rep⟩
    exact ⟨s,active_of_member e,e⟩
  · rintro ⟨s,_,hs⟩
    obtain ⟨low,high,rep⟩ := (in_class s c x).mp hs
    exact ⟨⟨by omega,high⟩,s,low,rep⟩

theorem count_adjacent (x : ℕ) : (adjacentSet x).card =
    ∑ s ∈ active x, (height s x-height s (firstIndex s+1)) := by
  rw [decompose,Finset.card_biUnion (fun _ _ _ _ h => disjoint_classes x h)]
  simp only [card_class]

end OMA.FactorialSquareClasses

namespace OMA.FactorialSquareClasses
open OMA.S_oeis_a389117 Classical Filter Topology

private noncomputable def contribution (x : ℕ) (s : squarefreeFactorialParts) : ℝ :=
  ((classSet s x).card : ℝ) / Real.sqrt (x : ℝ)

theorem contribution_bounds (x : ℕ) (hx : 0 < x) (s : squarefreeFactorialParts) :
    1/Real.sqrt (s : ℝ) - ((height s (firstIndex s+1) : ℝ)+1)/Real.sqrt (x : ℝ) ≤
      contribution x s ∧ contribution x s ≤ 1/Real.sqrt (s : ℝ) := by
  have xpos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hx)
  have sp := Real.sqrt_pos.2 (show 0 < (s : ℝ) by exact_mod_cast part_pos s)
  have f : (height s x : ℝ) ≤ Real.sqrt x/Real.sqrt (s:ℝ) := Nat.floor_le (by positivity)
  have g : Real.sqrt x/Real.sqrt (s:ℝ) < (height s x:ℝ)+1 := Nat.lt_floor_add_one _
  have c := card_class s x
  have a : (classSet s x).card ≤ height s x := c ▸ Nat.sub_le _ _
  have b : height s x ≤ (classSet s x).card+height s (firstIndex s+1) := by omega
  have a' : ((classSet s x).card : ℝ) ≤ (height s x : ℝ) := by exact_mod_cast a
  have b' : (height s x : ℝ) ≤ ((classSet s x).card : ℝ)+(height s (firstIndex s+1) : ℝ) := by exact_mod_cast b
  unfold contribution
  constructor
  · apply (le_div_iff₀ xpos).2
    rw [sub_mul,div_mul_cancel₀ _ xpos.ne']
    rw [one_div_mul_eq_div]
    linarith
  · apply (div_le_iff₀ xpos).2
    rw [one_div_mul_eq_div]
    exact a'.trans f

theorem sqrt_grows : Tendsto (fun x : ℕ => Real.sqrt (x : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem class_limit (s : squarefreeFactorialParts) :
    Tendsto (fun x => contribution x s) atTop (𝓝 (1/Real.sqrt (s:ℝ))) := by
  have z : Tendsto (fun x : ℕ => ((height s (firstIndex s+1) : ℝ)+1)/Real.sqrt (x:ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop sqrt_grows
  have l := (tendsto_const_nhds (x := 1/Real.sqrt (s:ℝ)) (f := atTop (α := ℕ))).sub z
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using l)
    tendsto_const_nhds ((eventually_gt_atTop 0).mono (fun x h => (contribution_bounds x h s).1))
    ((eventually_gt_atTop 0).mono (fun x h => (contribution_bounds x h s).2))

theorem contribution_sum (x : ℕ) : (∑' s, contribution x s) =
    ((adjacentSet x).card : ℝ)/Real.sqrt (x : ℝ) := by
  rw [tsum_eq_sum (s := active x) (fun s h => ?_),count_adjacent]
  · simp only [contribution,card_class,Nat.cast_sum,Finset.sum_div]
  · have emp : classSet s x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun c e => h (active_of_member e))
    simp [contribution,emp]

theorem adjacent_limit : Tendsto (fun x : ℕ => ((adjacentSet x).card : ℝ)/Real.sqrt (x : ℝ))
    atTop (𝓝 C) := by
  have h := tendsto_tsum_of_dominated_convergence weights_summable class_limit
    ((eventually_gt_atTop 0).mono (fun x hx s => show ‖contribution x s‖ ≤ 1/Real.sqrt (s : ℝ) by
      rw [Real.norm_of_nonneg (show 0 ≤ contribution x s by unfold contribution; positivity)]
      exact (contribution_bounds x hx s).2))
  simpa only [contribution_sum,C] using h

end OMA.FactorialSquareClasses

namespace OMA.FactorialSquareClasses
open OMA.S_oeis_a389117 Classical Pell

/-- A fixed square class behind a gap of two is controlled by positive units
in a single Pell equation. -/
private noncomputable def pellClass (s x : ℕ) :=
  (Finset.Icc 2 x).filter (fun c => ∃ j : ℕ, (c-1)*c = s*j^2)

theorem unit_growth {d : ℤ} {a : Pell.Solution₁ d} (fund : Pell.IsFundamental a) (k : ℕ) :
    (2 : ℤ)^k ≤ (a^k).x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ypos : 0 ≤ (a^k).y := by
      cases k with
      | zero => simp
      | succ j => exact (Pell.Solution₁.y_pow_succ_pos fund.x_pos fund.2.1 j).le
    rw [pow_succ a,Pell.Solution₁.x_mul,pow_succ]
    have h2 : (2 : ℤ) ≤ a.x := fund.1
    have mul := mul_le_mul ih h2 (by norm_num) (Pell.Solution₁.x_pow_pos fund.x_pos k).le
    have tail := mul_nonneg fund.d_pos.le (mul_nonneg ypos fund.2.1.le)
    linarith

theorem pell_row {s x c : ℕ} (hc : c ∈ pellClass s x) :
    ∃ v : Pell.Solution₁ (s:ℤ), v.x=2*(c:ℤ)-1 ∧ 1 < v.x ∧ 0 ≤ v.y := by
  obtain ⟨h,⟨j,e⟩⟩ := Finset.mem_filter.mp hc
  have lo := (Finset.mem_Icc.mp h).1
  have e' : ((c:ℤ)-1)*c = (s:ℤ)*(j:ℤ)^2 := by
    have u : ((c-1:ℕ):ℤ)*c=(s:ℤ)*(j:ℤ)^2 := by exact_mod_cast e
    simpa only [Nat.cast_sub (by omega : 1 ≤ c),Nat.cast_one] using u
  have pe : (2*(c:ℤ)-1)^2-(s:ℤ)*(2*(j:ℤ))^2=1 := by nlinarith [e']
  refine ⟨Pell.Solution₁.mk _ _ pe,rfl,?_,?_⟩
  · change 1 < 2*(c:ℤ)-1
    omega
  · change 0 ≤ 2*(j:ℤ)
    positivity

theorem pell_count (s x : ℕ) : (pellClass s x).card ≤ Nat.log 2 (2*x)+1 := by
  rcases Finset.eq_empty_or_nonempty (pellClass s x) with e|⟨c,hc⟩
  · simp [e]
  obtain ⟨v,_,hv,_⟩ := pell_row hc
  obtain ⟨a,fund⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hv) (Pell.Solution₁.d_nonsquare_of_one_lt_x hv)
  have sub : pellClass s x ⊆ (Finset.range (Nat.log 2 (2*x)+1)).image
        (fun k : ℕ => ((a^k).x.toNat+1)/2) := by
    intro z hz
    obtain ⟨w,eq,hw,hy⟩ := pell_row hz
    obtain ⟨k,rfl⟩ := fund.eq_pow_of_nonneg (by omega : 0 < w.x) hy
    obtain ⟨lo,cap⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
    have g := unit_growth fund k
    have p : 2^k ≤ 2*x := by
      exact_mod_cast (show (2:ℤ)^k ≤ 2*(x:ℤ) by omega)
    have hlog := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : 2*x ≠ 0)).mpr p
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),by omega⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

private def gapTwo (c : ℕ) : Prop := ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ c=b+2 ∧
    IsSquare (a.factorial*b.factorial*c.factorial)

theorem gap_two_has_class {c x : ℕ} (hx : c ≤ x) (h : gapTwo c) :
    ∃ s : squarefreeFactorialParts, c ∈ pellClass s.val x ∧ s.val ≤ x^2 := by
  obtain ⟨a,b,ha,hab,rfl,hsq⟩ := h
  obtain ⟨s,hs,i,hi,ei⟩ := select_class a.factorial_pos
  obtain ⟨t,ht,j,hj,ej⟩ := select_class (Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos (b+1)))
  change (b+1)*(b+2)=t*j^2 at ej
  have shape : a.factorial*b.factorial*(b+2).factorial =
        s*i^2*(t*j^2)*b.factorial^2 := by
    rw [← ei,← ej,Nat.factorial_succ (b+1),Nat.factorial_succ b]; ring
  rw [shape] at hsq
  have eq := same_core_of_product_square hs ht hi hj b.factorial_pos hsq
  subst t
  refine ⟨⟨s,hs,a,ha,i,ei⟩,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hx⟩,j,?_⟩,?_⟩
  · simpa using ej
  · have small := Nat.mul_le_mul_left s (show 1 ≤ j^2 from Nat.pow_pos hj)
    have prod := Nat.mul_le_mul (show b+1 ≤ x by omega) hx
    rw [pow_two]
    simpa only [Nat.mul_one,← ej] using small.trans (ej ▸ prod)

end OMA.FactorialSquareClasses

namespace OMA.FactorialSquareClasses
open OMA.S_oeis_a389117 Classical Filter Topology Asymptotics

private noncomputable def gapTwoSet (x : ℕ) := (Finset.Icc 1 x).filter gapTwo

theorem index_cap {s : squarefreeFactorialParts} {x : ℕ} (h : s ∈ active x) :
    firstIndex s < 1024+6*(Nat.log 2 x+1) := by
  have val : s.val ≤ x := by simpa [active] using h
  by_cases large : 1024 ≤ firstIndex s
  · obtain ⟨_,j,e⟩ := firstIndex_spec s
    have g := growth large e
    have xp : x ≠ 0 := (lt_of_lt_of_le (part_pos s) val).ne'
    have t := (Nat.le_log_iff_pow_le (by decide : 1 < 2) xp).mpr (g.trans val)
    omega
  · omega

theorem active_card (x : ℕ) : (active x).card ≤ 1024+6*(Nat.log 2 x+1) := by
  have h := Finset.card_le_card_of_injOn (s := active x)
    (t := Finset.range (1024+6*(Nat.log 2 x+1))) firstIndex
    (fun _ hs => Finset.mem_range.mpr (index_cap hs)) index_injective.injOn
  simpa using h

theorem gap_two_bound (x : ℕ) :
    (gapTwoSet x).card ≤ (1024+6*(Nat.log 2 (x^2)+1))*(Nat.log 2 (2*x)+1) := by
  have covered : gapTwoSet x ⊆ (active (x^2)).biUnion (fun s => pellClass s.val x) := by
    intro c h
    obtain ⟨range,valid⟩ := Finset.mem_filter.mp h
    obtain ⟨s,h1,h2⟩ := gap_two_has_class (Finset.mem_Icc.mp range).2 valid
    exact Finset.mem_biUnion.mpr ⟨s,by simpa [active] using h2,h1⟩
  calc
    _ ≤ _ := Finset.card_le_card covered
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ active (x^2), (Nat.log 2 (2*x)+1) :=
      Finset.sum_le_sum (fun s _ => pell_count s.val x)
    _ = _ := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right (Nat.log 2 (2*x)+1) (active_card (x^2))

theorem gap_two_log_bound {x : ℕ} (hx : 0 < x) :
    (gapTwoSet x).card ≤ 2100*(Nat.log 2 x+1)^2 := by
  have imp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have sq : x^2 < 2^(2*(Nat.log 2 x+1)) := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_lt_pow_left imp (by decide)
  have ell := Nat.log_lt_of_lt_pow (pow_ne_zero 2 hx.ne') sq
  have dbl : Nat.log 2 (2*x) = Nat.log 2 x+1 := by
    rw [Nat.mul_comm 2 x,Nat.log_mul_base (by decide) hx.ne']
  apply (gap_two_bound x).trans
  rw [dbl]
  have first : 1024+6*(Nat.log 2 (x^2)+1) ≤ 1050*(Nat.log 2 x+1) := by omega
  have last : Nat.log 2 x+1+1 ≤ 2*(Nat.log 2 x+1) := by omega
  exact (Nat.mul_le_mul first last).trans (by ring_nf; rfl)

theorem gap_two_limit : Tendsto (fun x : ℕ => ((gapTwoSet x).card:ℝ)/Real.sqrt x)
    atTop (𝓝 0) := by
  have ln := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have small := (isLittleO_log_rpow_rpow_atTop (s := (1/2:ℝ)) 2 (by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have small' : (fun x : ℕ => Real.log (x:ℝ)^2) =o[atTop] fun x => Real.sqrt (x:ℝ) := by
    simpa only [Function.comp_def,Real.rpow_two,Real.sqrt_eq_rpow] using small
  apply IsLittleO.tendsto_div_nhds_zero
  apply IsBigO.trans_isLittleO _ small'
  apply IsBigO.of_bound (2100*(1/Real.log 2+1)^2)
  filter_upwards [eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
      with x hx hl
  change 1 ≤ Real.log (x:ℝ) at hl
  have p := Real.natLog_le_logb x 2
  simp only [Real.logb,Nat.cast_ofNat] at p
  have q : (Nat.log 2 x:ℝ)+1 ≤ (1/Real.log 2+1)*Real.log x := by
    rw [add_mul,one_mul,one_div_mul_eq_div]
    linarith
  have cap : ((gapTwoSet x).card:ℝ) ≤ 2100*((Nat.log 2 x:ℝ)+1)^2 := by
    exact_mod_cast gap_two_log_bound hx
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  apply cap.trans
  calc
    _ ≤ 2100*((1/Real.log 2+1)*Real.log x)^2 := by gcongr
    _ = _ := by ring

end OMA.FactorialSquareClasses

namespace OMA.FactorialSquareClasses
open OMA.S_oeis_a389117 Classical

theorem prime_tail_excluded {a b c p : ℕ} (hab : a < b)
    (eq : IsSquare (a.factorial*b.factorial*c.factorial))
    (hp : p.Prime) (pb : b < p) (pc : p ≤ c) (half : c < 2*p) : False := by
  obtain ⟨r,e⟩ := eq
  have pr : r ≠ 0 := by
    rintro rfl
    have := Nat.mul_pos (Nat.mul_pos a.factorial_pos b.factorial_pos) c.factorial_pos
    rw [e] at this
    omega
  have cpos : c ≠ 0 := by omega
  have pbig := hp.two_le
  have cp : c < p^2 := by nlinarith [Nat.mul_le_mul_right p pbig]
  have f : c.factorial.factorization p = 1 := by
    rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow cpos cp)]
    simp only [show Finset.Ico (1:ℕ) 2 = {1} by decide,Finset.sum_singleton,pow_one]
    exact (Nat.div_eq_iff hp.pos).mpr ⟨by simpa using pc,by simp only [one_mul]; omega⟩
  have van {z : ℕ} (lt : z < p) : z.factorial.factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun h => (Nat.not_le_of_lt lt) ((hp.dvd_factorial).mp h)
  have val := congrArg (fun u : ℕ => u.factorization p) e
  simp only [Nat.factorization_mul (Nat.mul_ne_zero a.factorial_ne_zero b.factorial_ne_zero)
    c.factorial_ne_zero,Nat.factorization_mul a.factorial_ne_zero b.factorial_ne_zero,
    Nat.factorization_mul pr pr,Finsupp.add_apply,van (hab.trans pb),van pb,f] at val
  omega

theorem prime_free_block {a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (bc : b < c)
    (eq : IsSquare (a.factorial*b.factorial*c.factorial)) :
    c/2 < b ∧ ∀ p : ℕ, b < p → p ≤ c → ¬ p.Prime := by
  obtain ⟨p,hp,high,low⟩ := Nat.exists_prime_lt_and_le_two_mul (c/2) (by omega)
  have h : c/2 < b := by
    by_contra! bad
    exact prime_tail_excluded hab eq hp (by omega) (by omega) (by omega)
  exact ⟨h,fun p pb pc prime => prime_tail_excluded hab eq prime pb pc (by omega)⟩

theorem block_form {a b c : ℕ} (bc : b < c)
    (sq : IsSquare (a.factorial*b.factorial*c.factorial)) :
    ∃ j : ℕ, 0 < j ∧ c.descFactorial (c-b) = factorialCore a*j^2 := by
  let l := c-b
  have lh : l ≤ c := Nat.sub_le _ _
  have cb : c-l=b := by dsimp [l]; omega
  have prod : b.factorial*c.descFactorial l = c.factorial := by
    simpa only [cb] using (Nat.factorial_mul_descFactorial lh)
  have dpos : 0 < c.descFactorial l := by
    have := c.factorial_pos
    by_contra! z
    rw [← prod,show c.descFactorial l=0 by omega,Nat.mul_zero] at this
    omega
  obtain ⟨i,hi,ei⟩ := (core_spec a).2
  obtain ⟨t,ht,j,hj,ej⟩ := select_class dpos
  have sh : a.factorial*b.factorial*c.factorial = factorialCore a*i^2*(t*j^2)*b.factorial^2 := by
    rw [← prod,← ei,← ej]; ring
  rw [sh] at sq
  have eq := same_core_of_product_square (core_spec a).1 ht hi hj b.factorial_pos sq
  exact ⟨j,hj,eq ▸ ej⟩

theorem prime_residues {a b c p : ℕ} (bc : b < c)
    (sq : IsSquare (a.factorial*b.factorial*c.factorial)) (prime : p.Prime)
    (divides : p ∣ factorialCore a) : ∃ i < c-b, c ≡ i [MOD p] := by
  obtain ⟨j,_,ej⟩ := block_form bc sq
  have h : p ∣ c.descFactorial (c-b) := ej ▸ dvd_mul_of_dvd_left divides _
  rw [Nat.descFactorial_eq_prod_range] at h
  obtain ⟨i,hi,hd⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
  have il := Finset.mem_range.mp hi
  exact ⟨i,il,((Nat.modEq_iff_dvd' (by omega : i ≤ c)).mpr hd).symm⟩

theorem small_first_index {a b c : ℕ} (bc : b < c)
    (sq : IsSquare (a.factorial*b.factorial*c.factorial)) :
    a < 1024+6*((c-b)*(Nat.log 2 c+1)+1) := by
  by_cases ha : 1024 ≤ a
  · let l := c-b
    obtain ⟨j,hj,ej⟩ := block_form bc sq
    obtain ⟨i,_,ei⟩ := (core_spec a).2
    have less := Nat.mul_le_mul_left (factorialCore a) (show 1 ≤ j^2 from Nat.pow_pos hj)
    rw [Nat.mul_one,← ej] at less
    have h := (growth ha ei).trans (less.trans (Nat.descFactorial_le_pow _ _))
    have up := Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
    have pos : l ≠ 0 := by dsimp [l]; omega
    have step := Nat.pow_lt_pow_left up pos
    rw [← Nat.pow_mul] at step
    have ex := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h.trans_lt step)
    rw [Nat.mul_comm] at ex
    dsimp [l] at ex
    omega
  · omega

end OMA.FactorialSquareClasses

namespace OMA.FactorialSquareClasses
open OMA.S_oeis_a389117 Classical Filter Topology Asymptotics

private def blockWitness (a b c : ℕ) : Prop := 1 ≤ a ∧ a < b ∧ b+3 ≤ c ∧
    c/2 < b ∧ (∀ p : ℕ, b < p → p ≤ c → ¬ p.Prime) ∧
    a < 1024+6*((c-b)*(Nat.log 2 c+1)+1) ∧
    (∀ p : ℕ, p.Prime → p ∣ factorialCore a → ∃ i < c-b, c ≡ i [MOD p]) ∧
    IsSquare (a.factorial*b.factorial*c.factorial)

private noncomputable def longSet (x : ℕ) := (Finset.Icc 1 x).filter (fun c => ∃ a b, blockWitness a b c)

private noncomputable def caseSet (small : Bool) (x : ℕ) := (Finset.Icc 1 x).filter
  (fun c => ∃ a b, blockWitness a b c ∧
    (if small then (factorialCore a)^5 ≤ x^(c-b) else x^(c-b) < (factorialCore a)^5))

theorem long_cases (x : ℕ) : longSet x ⊆ caseSet true x ∪ caseSet false x := by
  intro c hc
  obtain ⟨mem,a,b,h⟩ := Finset.mem_filter.mp hc
  by_cases cut : (factorialCore a)^5 ≤ x^(c-b)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,a,b,h,cut⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,a,b,h,Nat.lt_of_not_ge cut⟩)

theorem long_sparse
    (small : Tendsto (fun x : ℕ => ((caseSet true x).card:ℝ)/Real.sqrt x) atTop (𝓝 0))
    (large : Tendsto (fun x : ℕ => ((caseSet false x).card:ℝ)/Real.sqrt x) atTop (𝓝 0)) :
    Tendsto (fun x : ℕ => ((longSet x).card:ℝ)/Real.sqrt x) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0:ℝ)) tendsto_const_nhds
    (h := fun x : ℕ => (((caseSet true x).card:ℝ)+(caseSet false x).card)/Real.sqrt x)
    (by simpa only [add_div,add_zero] using small.add large) (fun _ => by positivity)
  intro x
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr ((Finset.card_le_card (long_cases x)).trans (Finset.card_union_le _ _))

theorem adjacent_in_full {x : ℕ} : adjacentSet x ⊆ (Finset.Icc 1 x).filter IsA388851 := by
  intro c hc
  obtain ⟨mem,⟨a,b,ha,hab,rfl,e⟩⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨mem,a,b,ha,hab,by omega,e⟩

theorem covered (x : ℕ) : (Finset.Icc 1 x).filter IsA388851 ⊆
    (adjacentSet x ∪ gapTwoSet x) ∪ longSet x := by
  intro c hc
  obtain ⟨mem,⟨a,b,ha,hab,hbc,e⟩⟩ := Finset.mem_filter.mp hc
  by_cases h1 : c=b+1
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,a,b,ha,hab,h1,e⟩))
  by_cases h2 : c=b+2
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,a,b,ha,hab,h2,e⟩))
  obtain ⟨half,primes⟩ := prime_free_block ha hab hbc e
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨mem,a,b,ha,hab,by omega,half,primes,small_first_index hbc e,fun _ => prime_residues hbc e,e⟩)

theorem short_block_limit :
    Tendsto (fun x : ℕ => ((adjacentSet x ∪ gapTwoSet x).card:ℝ)/Real.sqrt x) atTop (𝓝 C) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le adjacent_limit
    (h := fun x : ℕ => (((adjacentSet x).card : ℝ)+(gapTwoSet x).card)/Real.sqrt x)
    (by simpa only [add_div,add_zero] using adjacent_limit.add gap_two_limit)
  · intro x
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_union_left
      (s₁:=adjacentSet x) (s₂:=gapTwoSet x)))) (Real.sqrt_nonneg _)
  · intro x
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (Finset.card_union_le _ _)

theorem constant_at_least_one : 1 ≤ C := by
  let one : squarefreeFactorialParts := ⟨1,squarefree_one,1,by decide,1,by decide⟩
  have e := weights_summable.le_tsum one (fun _ _ => by positivity)
  simpa [one,C] using e

theorem full_limit (rare : Tendsto (fun x : ℕ => ((longSet x).card:ℝ)/Real.sqrt x)
    atTop (𝓝 0)) : Tendsto (fun x : ℕ => (count x:ℝ)/Real.sqrt x) atTop (𝓝 C) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le adjacent_limit
    (h := fun x : ℕ => (((adjacentSet x ∪ gapTwoSet x).card:ℝ)+(longSet x).card)/Real.sqrt x)
    (by simpa only [add_div,add_zero] using short_block_limit.add rare)
  · intro x
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (adjacent_in_full (x:=x))))
      (Real.sqrt_nonneg _)
  · intro x
    have h := (Finset.card_le_card (covered x)).trans (Finset.card_union_le _ _)
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr h

end OMA.FactorialSquareClasses

namespace OMA.R_oeis_a389117_R1
open OMA.FactorialSquareClasses OMA.S_oeis_a389117 Filter Topology Asymptotics

/-- The remaining estimate follows in ordinary mathematics from Theorem 3.1
of Fedir Yudin, Square products of factorials and a conjecture of Erdős and
Graham (2026), which bounds all nonconsecutive witnesses by O(X^(2/5+ε)).
Only gaps at least three are required here. -/
def H1 : Prop := Tendsto (fun x : ℕ => ((caseSet true x).card:ℝ)/Real.sqrt x) atTop (𝓝 0)

/-- Large squarefree part, the second (sieve) case in Yudin’s proof. -/
def H2 : Prop := Tendsto (fun x : ℕ => ((caseSet false x).card:ℝ)/Real.sqrt x) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389117.main := by
  intro small large
  have rare := long_sparse small large
  have cp : C ≠ 0 := (lt_of_lt_of_le zero_lt_one constant_at_least_one).ne'
  have h := (full_limit rare).div_const C
  apply isEquivalent_of_tendsto_one
  change Tendsto (fun x : ℕ => (count x:ℝ)/(C*Real.sqrt x)) atTop (𝓝 1)
  simpa only [div_div,div_self cp,mul_comm C] using h

end OMA.R_oeis_a389117_R1
