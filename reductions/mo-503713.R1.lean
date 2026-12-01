import OMAStatements.S_mo_503713
import Mathlib

/-!
# Finite anchored searches for odd pretzel parameters

Yury Belousov asks for odd integer solutions of a system of elementary symmetric equations that arises from pretzel knots with trivial Alexander polynomial. The catalog asks whether a solution exists for each n>2. This reduction proves a finite decision procedure after fixing any one coordinate and gives lower bounds for every coordinate. Existence for n>2 remains open.

For an anchor a=xᵢ the product of all other 2n half-sums (a+xⱼ)/2 equals Dⁿ, where D=(a²−1)/4. Thus every other coordinate belongs to the finite list 2d−a for signed divisors d of Dⁿ. If distinct nonzero coordinates satisfy all the unscaled anchor identities, polynomial interpolation recovers every requested elementary symmetric equation. Lean proves both directions of an executable Boolean test for fixed (n,a). Trying successively larger odd positive least anchors therefore enumerates the solutions up to permutation and simultaneous change of sign. The finite search is complete for each anchor even when the other coordinates are unrestricted.

The half-sums are distinct nonzero integers, so their absolute product is at least (n!)². The exponential-series inequality implies n² ≤ exp(1)²D and 2n<3|a|. In particular only finitely many ranks as well as finitely many tuples can contain a given coordinate. No solution of rank n≥2 can contain 3 or −3. The proof also derives pairwise coprimality and distinct absolute values.

For n=3 every coordinate must have absolute value at least 29. For every candidate least absolute coordinate from 5 through 27 the Lean kernel checks explicit color classes of possible partners. Two partners in the same class cannot both occur, by testing products of two half-sums at their three anchors. At most five classes cover all candidates, whereas a putative solution needs six partners. No upper bound is placed on the six partners. The proof of the certificate checker, completeness of factored divisor enumeration and every coloring are included in this file.

H1 is the proved interpolation step. H2 asks for a successful finite divisor search at some positive least coordinate, above the proved dimension bound and the seven-coordinate obstruction. The file proves that H2 is necessary for the catalog statement, and uses H1 and H2 to derive that statement.

The odd polynomial identity is in the original discussion by Belousov and Fedor Petrov. Belousov's published solver fixes four coordinates in rank three and uses pairwise coprimality. The original MathOverflow answer gives an infinite Pell family at n=2. Those are prior results. See https://mathoverflow.net/questions/503713, https://github.com/YuryBelousov/slice-pretzels and https://doi.org/10.1017/S0004972726101439.
-/

namespace OMA.Pretzel
open Polynomial Finset OMA.S_mo_503713

private def equations {n : ℕ} (x : Fin (2*n+1) → ℤ) : Prop :=
  ∀ k, 1≤k → k≤n → esymm x (2*k)=(-1)^k*(n.choose k:ℤ)

private noncomputable def plus {m : ℕ} (x : Fin m → ℤ) : ℤ[X] := ∏ i, (X+C (x i))
private noncomputable def model (n : ℕ) : ℤ[X] := X*(X^2-1)^n
private noncomputable def tracePoly {m : ℕ} (x : Fin m → ℤ) : ℤ[X] := plus x+plus (-x)

theorem plus_coeff {m d : ℕ} (x : Fin m → ℤ) (hd : d ≤ m) :
    (plus x).coeff d=esymm x (m-d) := by
  simpa only [plus,esymm,card_univ,Fintype.card_fin] using univ.prod_X_add_C_coeff x (by simpa using hd : d≤univ.card)

theorem esymm_negate {m : ℕ} (x : Fin m → ℤ) (k : ℕ) :
    esymm (-x) k=(-1)^k*esymm x k := by
  unfold esymm
  rw [mul_sum]
  apply sum_congr rfl
  intro s hs
  simp only [Pi.neg_apply,prod_neg, (mem_powersetCard.mp hs).2]

theorem trace_coeff {m d : ℕ} (x : Fin m → ℤ) (hd : d ≤ m) :
    (tracePoly x).coeff d=(1+(-1:ℤ)^(m-d))*esymm x (m-d) := by
  rw [tracePoly,coeff_add,plus_coeff x hd,plus_coeff (-x) hd,esymm_negate];ring

theorem plus_degree {m : ℕ} (x : Fin m → ℤ) : (plus x).natDegree ≤ m := by
  unfold plus
  calc
    _ ≤ ∑ i, ((X+C (x i)):ℤ[X]).natDegree := natDegree_prod_le _ _
    _ = ∑ _i : Fin m, 1 := sum_congr rfl (fun i _ => natDegree_X_add_C (x i))
    _ = m := by simp


theorem model_shape (n : ℕ) :
    model n=X*expand ℤ 2 ((X+C (-1:ℤ))^n) := by simp [model,sub_eq_add_neg]

theorem model_even (n j : ℕ) : (model n).coeff (2*j)=0 := by
  rw [model_shape]
  cases j with
  | zero => simp
  | succ j =>
    rw [show 2*(j+1)=(2*j+1)+1 by omega,coeff_X_mul,coeff_expand (by decide)]
    exact if_neg (by omega)

theorem model_odd (n j : ℕ) : (model n).coeff (2*j+1)=(-1)^ (n-j)*(n.choose j:ℤ) := by
  rw [model_shape,coeff_X_mul,coeff_expand_mul' (by decide),coeff_X_add_C_pow]

theorem esymm_zero {m : ℕ} (x : Fin m → ℤ) : esymm x 0=1 := by simp [esymm]

theorem polynomial_iff {n : ℕ} (x : Fin (2*n+1) → ℤ) :
    equations x ↔ tracePoly x=model n+model n := by
  constructor
  · intro h
    apply Polynomial.ext
    intro d
    rw [coeff_add]
    by_cases bounds : d≤2*n+1
    · rw [trace_coeff x bounds]
      rcases Nat.even_or_odd' d with ⟨j,e|e⟩
      · subst d
        rw [model_even,show 2*n+1-2*j=2*(n-j)+1 by omega,pow_succ,pow_mul]
        norm_num
      · subst d
        have le : j≤n := by omega
        have eq : esymm x (2*(n-j))=(-1)^(n-j)*(n.choose (n-j):ℤ) := by
          by_cases same : j=n
          · subst j;simp [esymm_zero]
          · exact h _ (by omega) (by omega)
        rw [show 2*n+1-(2*j+1)=2*(n-j) by omega,pow_mul,eq,model_odd,Nat.choose_symm le]
        norm_num
        ring
    · have a := plus_degree x
      have b := plus_degree (-x)
      rw [tracePoly,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (plus x).natDegree<d),
        coeff_eq_zero_of_natDegree_lt (by omega : (plus (-x)).natDegree<d)]
      rcases Nat.even_or_odd' d with ⟨j,e|e⟩
      · subst d;rw [model_even]
      · subst d;rw [model_odd,Nat.choose_eq_zero_of_lt (by omega)];simp
  · intro h k _ hk
    have c := congrArg (fun p : ℤ[X] => p.coeff (2*(n-k)+1)) h
    rw [trace_coeff x (by omega),show 2*n+1-(2*(n-k)+1)=2*k by omega,coeff_add,model_odd,
      show n-(n-k)=k by omega,Nat.choose_symm hk,pow_mul] at c
    norm_num at c
    linarith
end OMA.Pretzel

namespace OMA.Pretzel
open Polynomial Finset

private def pairProduct {m : ℕ} (x : Fin m → ℤ) (i : Fin m) : ℤ :=
  ∏ j ∈ univ.erase i, (x i+x j)

theorem trace_at_coord {m : ℕ} (x : Fin m → ℤ) (i : Fin m) :
    (tracePoly x).eval (x i)=(x i+x i)*pairProduct x i := by
  have minus : ∏ j, (x i-x j)=0 := prod_eq_zero (mem_univ i) (by simp)
  unfold tracePoly plus pairProduct
  simp only [eval_add,eval_prod,eval_X,eval_C,Pi.neg_apply,←sub_eq_add_neg,minus,add_zero]
  exact (mul_prod_erase univ (fun j => x i+x j) (mem_univ i)).symm

theorem model_at (n : ℕ) (a : ℤ) : (model n).eval a=a*(a^2-1)^n := by simp [model]

theorem anchor_necessary {n : ℕ} {x : Fin (2*n+1) → ℤ} (h : equations x) (i : Fin (2*n+1))
    (nz : x i ≠ 0) : pairProduct x i=(x i^2-1)^n := by
  have eq := congrArg (fun f : ℤ[X] => f.eval (x i)) ((polynomial_iff x).mp h)
  change (tracePoly x).eval (x i)=(model n+model n).eval (x i) at eq
  rw [trace_at_coord,eval_add,model_at] at eq
  apply mul_left_cancel₀ (show x i+x i≠0 by omega)
  linarith only [eq]

theorem trace_at_zero {n : ℕ} (x : Fin (2*n+1) → ℤ) : (tracePoly x).eval 0=0 := by
  simp only [tracePoly,plus,eval_add,eval_prod,eval_X,eval_C,zero_add,Pi.neg_apply,prod_neg,
    card_univ,Fintype.card_fin,pow_succ,pow_mul]
  norm_num

theorem model_degree (n : ℕ) : (model n).natDegree≤2*n+1 := by
  have b : ((X:ℤ[X])^2-1).natDegree ≤ 2 :=
    (natDegree_sub_le ..).trans (by simp)
  have e := natDegree_pow_le (p:=(X:ℤ[X])^2-1) (n:=n)
  have m := natDegree_mul_le (p:=X) (q:=((X:ℤ[X])^2-1)^n)
  rw [natDegree_X] at m
  have c := Nat.mul_le_mul_left n b
  change (X*((X:ℤ[X])^2-1)^n).natDegree≤2*n+1
  omega

theorem anchor_sufficient {n : ℕ} {x : Fin (2*n+1) → ℤ}
    (inj : Function.Injective x) (nz : ∀ i,x i≠0)
    (h : ∀ i,pairProduct x i=(x i^2-1)^n) : equations x := by
  apply (polynomial_iff x).mpr
  let S := univ.image x
  have notzero : 0∉S := by
    intro hm
    obtain ⟨i,_,hi⟩ := mem_image.mp hm
    exact nz i hi
  have count : S.card=2*n+1 := by
    rw [show S=univ.image x from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (insert 0 S)
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · simp [trace_at_zero,model_at]
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [trace_at_coord,eval_add,model_at,h];ring
  · rw [card_insert_of_notMem notzero,count]
    have h₁ : (tracePoly x).natDegree≤2*n+1 :=
      (natDegree_add_le ..).trans (max_le (plus_degree x) (plus_degree (-x)))
    have h₂ := (natDegree_add_le (p:=model n) (q:=model n)).trans (max_le (model_degree n) (model_degree n))
    omega
end OMA.Pretzel

namespace OMA.Pretzel
open Finset

private def halfSum (a b : ℤ) : ℤ := (a+b)/2
private def quarter (a : ℤ) : ℤ := (a^2-1)/4

theorem odd_nonzero {a : ℤ} (h : Odd a) : a≠0 := by
  obtain ⟨k,hk⟩ := h
  omega

theorem double_half {a b : ℤ} (ha : Odd a) (hb : Odd b) : 2*halfSum a b=a+b := by
  obtain ⟨k,h⟩ := ha
  obtain ⟨j,g⟩ := hb
  unfold halfSum;omega

theorem four_quarter {a : ℤ} (ha : Odd a) : 4*quarter a=a^2-1 := by
  obtain ⟨k,h⟩ := ha
  have e : a^2-1=4*(k*(k+1)) := by rw [h];ring
  simp [quarter,e]

theorem normalized_anchor {n : ℕ} {x : Fin (2*n+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j))
    (i : Fin (2*n+1)) :
    (∏ j ∈ univ.erase i, halfSum (x i) (x j))=(quarter (x i))^n := by
  have nz := (odd_nonzero (odd i))
  have raw := anchor_necessary h i nz
  have count : (univ.erase i).card=2*n := by simp
  have prod : (2:ℤ)^(2*n)*(∏ j ∈ univ.erase i, halfSum (x i) (x j))=pairProduct x i := by
    have scale : (2:ℤ)^(2*n)=∏ _j ∈ univ.erase i,(2:ℤ) := by rw [prod_const,count]
    rw [scale,←prod_mul_distrib]
    exact prod_congr rfl (fun j _ => double_half (odd i) (odd j))
  rw [←prod,←four_quarter (odd i),mul_pow] at raw
  have e : (2:ℤ)^(2*n)=4^n := by rw [pow_mul];norm_num
  rw [e] at raw
  exact mul_left_cancel₀ (by positivity : (4:ℤ)^n≠0) raw

theorem no_minus_one {n : ℕ} (hn : 0<n) {x : Fin (2*n+1) → ℤ} (h : equations x)
    (one : ∀ j,x j≠1) (i : Fin (2*n+1)) : x i≠-1 := by
  intro e
  have raw := anchor_necessary h i (by omega)
  have zero : pairProduct x i=0 := by simpa [e,zero_pow hn.ne'] using raw
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp zero
  exact one j (by omega)

theorem quarter_pos {a : ℤ} (odd : Odd a) (p : a≠1) (m : a≠-1) : 0<quarter a := by
  have z := odd_nonzero odd
  have eq := four_quarter odd
  have pos : 1<a^2 := by
    rcases le_or_gt 0 a with g|g
    · have : 2≤a := by omega
      nlinarith [sq_nonneg (a-2)]
    · have : a≤-2 := by omega
      nlinarith [sq_nonneg (a+2)]
  omega

theorem half_divides {n : ℕ} {x : Fin (2*n+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j))
    {i j : Fin (2*n+1)} (ne : j≠i) : halfSum (x i) (x j) ∣ quarter (x i)^n := by
  rw [←normalized_anchor h odd i]
  exact dvd_prod_of_mem _ (mem_erase.mpr ⟨ne,mem_univ _⟩)

theorem coords_coprime {n : ℕ} {x : Fin (2*n+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j))
    {i j : Fin (2*n+1)} (ne : j≠i) : IsCoprime (x i) (x j) := by
  have sumdiv : x i+x j∣(x i^2-1)^n := by
    rw [←anchor_necessary h i (odd_nonzero (odd i))]
    exact dvd_prod_of_mem _ (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have base : IsCoprime (x i) (x i^2-1) := ⟨x i,-1,by ring⟩
  have co := (base.pow_right (n:=n)).of_isCoprime_of_dvd_right sumdiv
  exact IsCoprime.of_mul_add_right_right (z:=1) (by simpa using co)

theorem coords_injective {n : ℕ} (hn : 0<n) {x : Fin (2*n+1) → ℤ} (h : equations x)
    (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) : Function.Injective x := by
  intro i j eq
  by_contra diff
  have cp := coords_coprime h odd (Ne.symm diff)
  have unit : IsUnit (x i) := cp.isUnit_of_dvd (eq ▸ dvd_rfl)
  exact (Int.isUnit_iff.mp unit).elim (one i) (no_minus_one hn h one i)

theorem distinct_magnitudes {n : ℕ} (hn : 0<n) {x : Fin (2*n+1) → ℤ} (h : equations x)
    (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) : Function.Injective (fun i => (x i).natAbs) := by
  intro i j he
  by_contra diff
  rcases Int.natAbs_eq_natAbs_iff.mp he with eq|opp
  · exact diff (coords_injective hn h odd one eq)
  · have dv := half_divides h odd (Ne.symm diff)
    have z : halfSum (x i) (x j)=0 := by simp [halfSum,opp]
    rw [z,zero_dvd_iff] at dv
    exact (pow_ne_zero n (quarter_pos (odd i) (one i) (no_minus_one hn h one i)).ne') dv
end OMA.Pretzel

namespace OMA.Pretzel
open Finset

/-- The anchor and all coordinates obtainable from a signed divisor of its normalized product. -/
private def pool (n : ℕ) (a : ℤ) : Finset ℤ :=
  insert a (((quarter a^n).divisors).image (fun d => 2*d-a))

theorem mem_pool {n : ℕ} (hn : 0<n) {x : Fin (2*n+1) → ℤ}
    (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) (i j : Fin (2*n+1)) :
    x j ∈ pool n (x i) := by
  by_cases eq : j=i
  · subst j; exact mem_insert_self ..
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨halfSum (x i) (x j),Int.mem_divisors.mpr ⟨half_divides h odd eq,?_⟩,?_⟩
  · exact pow_ne_zero _ (quarter_pos (odd i) (one i) (no_minus_one hn h one i)).ne'
  · have e := double_half (odd i) (odd j); omega

private def test {n : ℕ} (a : ℤ) (v : Fin (2*n+1) → ↥(pool n a)) : Prop :=
  (∃ i,(v i:ℤ)=a) ∧ Function.Injective v ∧ (∀ i,Odd (v i:ℤ) ∧ (v i:ℤ)≠1) ∧
  ∀ i,pairProduct (fun j => (v j:ℤ)) i=((v i:ℤ)^2-1)^n

private instance {n : ℕ} (a : ℤ) (v : Fin (2*n+1) → ↥(pool n a)) : Decidable (test a v) := by
  unfold test
  infer_instance

private def existsAt (n : ℕ) (a : ℤ) : Bool :=
  decide (∃ v : Fin (2*n+1) → ↥(pool n a), test a v)

theorem existsAt_iff {n : ℕ} (hn : 0<n) (a : ℤ) :
    existsAt n a=true ↔ ∃ x : Fin (2*n+1) → ℤ, (∃ i,x i=a) ∧ (∀ i,Odd (x i)) ∧
    (∀ i,x i≠1) ∧ equations x := by
  unfold existsAt
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨v,mark,inj,odd,anchors⟩
    let x := fun i => (v i:ℤ)
    refine ⟨x,mark,fun j => (odd j).1,fun j => (odd j).2,anchor_sufficient ?_ (fun j => odd_nonzero (odd j).1) anchors⟩
    intro i j e; exact inj (Subtype.ext e)
  · rintro ⟨x,⟨i,rfl⟩,odd,one,eq⟩
    let v : Fin (2*n+1) → ↥(pool n (x i)) := fun j => ⟨x j,mem_pool hn eq odd one i j⟩
    refine ⟨v,⟨i,rfl⟩,?_,fun j => ⟨odd j,one j⟩,fun j => anchor_necessary eq j (odd_nonzero (odd j))⟩
    intro j k e; exact coords_injective hn eq odd one (congrArg Subtype.val e)

theorem equations_neg {n : ℕ} {x : Fin (2*n+1) → ℤ} (h : equations x) : equations (-x) := by
  intro k lo hi;rw [esymm_negate,h k lo hi,pow_mul];norm_num

theorem positive_anchor {n : ℕ} (hn : 0<n) {x : Fin (2*n+1) → ℤ}
    (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) (i : Fin (2*n+1)) :
    ∃ a : ℤ, 1<a ∧ existsAt n a=true := by
  have n0 := odd_nonzero (odd i)
  have np := one i
  have nm := no_minus_one hn h one i
  by_cases pos : 1<x i
  · exact ⟨x i,pos,(existsAt_iff hn _).mpr ⟨x,⟨i,rfl⟩,odd,one,h⟩⟩
  · refine ⟨-x i,by omega,(existsAt_iff hn _).mpr ⟨-x,⟨i,rfl⟩,fun j => (odd j).neg,?_,equations_neg h⟩⟩
    intro j;change -(x j) ≠ 1
    have := no_minus_one hn h one j;omega
end OMA.Pretzel

namespace OMA.Pretzel
open Finset

theorem large_member {k : ℕ} {s : Finset ℤ} (nz : 0∉s) (cnt : 2*k<s.card) :
    ∃ z∈s,k+1≤z.natAbs := by
  by_contra! none
  have sub : s⊆(Icc (-(k:ℤ)) (k:ℤ)).erase 0 := by
    intro z hz
    have lo := none z hz
    have bound : |z|≤(k:ℤ) := by rw [←Int.natCast_natAbs];exact_mod_cast (show z.natAbs≤k by omega)
    exact mem_erase.mpr ⟨fun eq => nz (eq ▸ hz),mem_Icc.mpr (abs_le.mp bound)⟩
  have co := card_le_card sub
  rw [card_erase_of_mem (mem_Icc.mpr (by constructor <;> omega)),Int.card_Icc] at co
  omega

theorem factorial_pair_bound {n : ℕ} (s : Finset ℤ) (nz : 0∉s) (cnt : s.card=2*n) :
    n.factorial^2 ≤ ∏ z∈s,z.natAbs := by
  induction n generalizing s with
  | zero => simp_all
  | succ n ih =>
    obtain ⟨a,ha,al⟩ := large_member nz (show 2*n<s.card by omega)
    have ca := card_erase_of_mem ha
    have za : 0∉s.erase a := fun h => nz (mem_of_mem_erase h)
    obtain ⟨b,hb,bl⟩ := large_member za (show 2*n<(s.erase a).card by omega)
    have cb := card_erase_of_mem hb
    have ind := ih ((s.erase a).erase b) (fun h => za (mem_of_mem_erase h)) (by omega)
    have prod := Nat.mul_le_mul (Nat.mul_le_mul al bl) ind
    rw [←mul_prod_erase s (fun z : ℤ => z.natAbs) ha,←mul_prod_erase (s.erase a) (fun z : ℤ => z.natAbs) hb]
    rw [Nat.factorial_succ];nlinarith only [prod]

theorem halves_spec {n : ℕ} (hn : 0<n) {x : Fin (2*n+1) → ℤ}
    (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) (i : Fin (2*n+1)) :
    ∃ s : Finset ℤ, 0∉s ∧ s.card=2*n ∧ (∏ z∈s,z.natAbs)=(quarter (x i)).natAbs^n ∧
    ∀ z∈s, ∃ j, z=halfSum (x i) (x j) := by
  let f := fun j => halfSum (x i) (x j)
  let t := univ.erase i
  have inj : Function.Injective f := by
    intro j k eq
    have j' := double_half (odd i) (odd j)
    have k' := double_half (odd i) (odd k)
    exact coords_injective hn h odd one (by change halfSum (x i) (x j)=halfSum (x i) (x k) at eq;omega)
  have nz : 0∉t.image f := by
    rintro hp
    obtain ⟨j,hj,eq⟩ := mem_image.mp hp
    have dv := half_divides h odd (mem_erase.mp hj).1
    change (f j ∣ (quarter (x i))^n) at dv
    rw [eq,zero_dvd_iff] at dv
    exact (pow_ne_zero n (quarter_pos (odd i) (one i) (no_minus_one hn h one i)).ne') dv
  have cnt : (t.image f).card=2*n := by rw [card_image_of_injective _ inj];simp [t]
  refine ⟨t.image f,nz,cnt,?_,?_⟩
  · rw [prod_image (fun j _ k _ e => inj e)]
    have p : (∏ j ∈ t,f j) = (quarter (x i))^n := normalized_anchor h odd i
    have map : (∏ j ∈ t,f j).natAbs=∏ j ∈ t,(f j).natAbs := map_prod Int.natAbsHom f t
    rw [←map,p,Int.natAbs_pow]
  · intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact ⟨j,rfl⟩

theorem factorial_obstruction {n : ℕ} (hn : 0<n) {x : Fin (2*n+1) → ℤ}
    (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) (i : Fin (2*n+1)) :
    n.factorial^2 ≤ (quarter (x i)).natAbs^n := by
  obtain ⟨s,nz,cnt,prod,_⟩ := halves_spec hn h odd one i
  exact (factorial_pair_bound s nz cnt).trans_eq prod
end OMA.Pretzel

namespace OMA.Pretzel
open Finset

theorem dimension_bound {n : ℕ} (hn : 0<n) {D : ℕ} (h : n.factorial^2≤D^n) :
    (n:ℝ)^2 ≤ (Real.exp 1)^2*D := by
  have facpos : (0:ℝ)<n.factorial := by exact_mod_cast n.factorial_pos
  have p := (div_le_iff₀ facpos).mp (Real.pow_div_factorial_le_exp (n:ℝ) (show (0:ℝ)≤n by positivity) n)
  have ex : Real.exp (n:ℝ)=(Real.exp 1)^n := by simpa using Real.exp_nat_mul 1 n
  rw [ex] at p
  have hR : (n.factorial:ℝ)^2≤(D:ℝ)^n := by exact_mod_cast h
  have e2 : ((n:ℝ)^2)^n≤((Real.exp 1)^2*(D:ℝ))^n := by
    calc
      _ = ((n:ℝ)^n)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ ((Real.exp 1)^n * n.factorial)^2 := pow_le_pow_left₀ (by positivity) p 2
      _ = ((Real.exp 1)^2)^n*(n.factorial:ℝ)^2 := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm n 2]
      _ ≤ _ := by rw [mul_pow];exact mul_le_mul_of_nonneg_left hR (by positivity)
  by_contra! less
  exact (not_lt_of_ge e2) (pow_lt_pow_left₀ less (by positivity) hn.ne')

theorem coordinate_size {n : ℕ} (hn : 0<n) {x : Fin (2*n+1) → ℤ}
    (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) (i : Fin (2*n+1)) :
    2*n < 3*(x i).natAbs := by
  have d := dimension_bound hn (factorial_obstruction hn h odd one i)
  have qp := quarter_pos (odd i) (one i) (no_minus_one hn h one i)
  have castQ : ((quarter (x i)).natAbs:ℝ)=(quarter (x i):ℝ) := by
    rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,abs_of_pos qp]
  rw [castQ] at d
  have U := four_quarter (odd i)
  have Q : 4*(quarter (x i):ℝ)=(x i:ℝ)^2-1 := by exact_mod_cast U
  have e : (Real.exp 1)^2 < 9 := by nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  have q : (0:ℝ)<quarter (x i) := by exact_mod_cast qp
  have nd := d.trans_lt (mul_lt_mul_of_pos_right e q)
  have ab : ((x i).natAbs:ℝ)^2=(x i:ℝ)^2 := by
    rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,sq_abs]
  by_contra! bad
  have mag : (3:ℝ)*(x i).natAbs≤2*n := by exact_mod_cast bad
  nlinarith [sq_le_sq' (by linarith [show (0:ℝ)≤(x i).natAbs by positivity] : -(2*(n:ℝ))≤3*(x i).natAbs) mag]

theorem three_impossible {n : ℕ} (hn : 2≤n) {x : Fin (2*n+1) → ℤ}
    (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) (i : Fin (2*n+1)) :
    x i≠3 := by
  intro eq
  obtain ⟨s,nz,cnt,prod,mem⟩ := halves_spec (by omega : 0<n) h odd one i
  have p : quarter (x i)=2 := by rw [eq];decide
  rw [p] at prod
  have no1 : 1∉s := by
    intro hx;obtain ⟨j,e⟩ := mem _ hx
    have a := double_half (odd i) (odd j)
    have bad := no_minus_one (by omega : 0<n) h one j
    omega
  let t := s.erase (-1)
  have al : ∀ z∈t,2≤z.natAbs := by
    intro z hz
    obtain ⟨nm,hs⟩ := mem_erase.mp hz
    have n0 : z≠0 := fun e => nz (e ▸ hs)
    have n1 : z≠1 := fun e => no1 (e ▸ hs)
    omega
  have mul := Finset.prod_le_prod' al
  rw [prod_const] at mul
  have ps : (∏ z∈t,z.natAbs) = ∏ z∈s,z.natAbs := by
    by_cases present : -1∈s
    · rw [←mul_prod_erase s (fun z : ℤ => z.natAbs) present];simp [t]
    · simp [t,erase_eq_of_notMem present]
  rw [ps,prod] at mul
  have tc : n<t.card := by
    have c := Finset.pred_card_le_card_erase (s:=s) (a:=(-1:ℤ))
    change n<(s.erase (-1)).card
    omega
  exact (not_lt_of_ge mul) (Nat.pow_lt_pow_right (by decide : 1<2) tc)
end OMA.Pretzel

namespace OMA.Pretzel
open Finset

theorem two_factors {n : ℕ} {x : Fin (2*n+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j))
    {i j k : Fin (2*n+1)} (ji : j≠i) (ki : k≠i) (kj : k≠j) :
    halfSum (x i) (x j)*halfSum (x i) (x k) ∣ quarter (x i)^n := by
  let s := univ.erase i
  let f := fun j => halfSum (x i) (x j)
  have js : j∈s := mem_erase.mpr ⟨ji,mem_univ _⟩
  have ks : k∈s.erase j := mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,mem_univ _⟩⟩
  rw [←normalized_anchor h odd]
  change f j * f k ∣ ∏ t∈s,f t
  rw [←mul_prod_erase s f js,←mul_prod_erase (s.erase j) f ks]
  exact ⟨∏ t∈(s.erase j).erase k,f t,by ring⟩

private def adjacent (n : ℕ) (a x y : ℤ) : Bool :=
  let u := halfSum a x
  let v := halfSum a y
  let w := halfSum x y
  decide (x.natAbs≠y.natAbs ∧ u*v ∣ quarter a^n ∧ u*w ∣ quarter x^n ∧ v*w ∣ quarter y^n)

theorem adjacent_necessary {n : ℕ} (hn : 0<n) {x : Fin (2*n+1) → ℤ}
    (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    {i j k : Fin (2*n+1)} (ji : j≠i) (ki : k≠i) (kj : k≠j) : adjacent n (x i) (x j) (x k)=true := by
  have comm (a b : ℤ) : halfSum a b=halfSum b a := by simp [halfSum,add_comm]
  apply decide_eq_true
  refine ⟨fun e => kj ((distinct_magnitudes hn h odd one e).symm),two_factors h odd ji ki kj,?_,?_⟩
  · rw [comm (x i) (x j)];exact two_factors h odd ji.symm kj ki
  · rw [comm (x i) (x k),comm (x j) (x k)];exact two_factors h odd ki.symm kj.symm ji

/-- Enumerate positive divisors using a given factorization; repeated primes are permitted. -/
private def divisorList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e)::fs => (List.range (e+1)).flatMap (fun k => (divisorList fs).map (p^k*·))

theorem divisorList_complete {fs : List (ℕ×ℕ)} (prime : ∀ t∈fs,t.1.Prime) {d : ℕ}
    (dv : d∣(fs.map (fun t => t.1^t.2)).prod) : d∈divisorList fs := by
  induction fs generalizing d with
  | nil => simp_all [divisorList]
  | cons f fs ih =>
    obtain ⟨p,e⟩ := f
    simp only [List.map_cons,List.prod_cons] at dv
    obtain ⟨u,v,hu,hv,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dv
    obtain ⟨k,hk,ek⟩ := (Nat.dvd_prime_pow (prime (p,e) (by simp))).mp hu
    subst d;subst u
    exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨v,ih (fun t ht => prime t (by simp [ht])) hv,rfl⟩⟩

private def options (a : ℤ) (fs : List (ℕ×ℕ)) : List ℤ :=
  ((divisorList fs).flatMap (fun (d:ℕ) => [2*(d:ℤ)-a,-2*(d:ℤ)-a])).filter (fun y => a.natAbs<y.natAbs)

theorem options_complete {n : ℕ} (hn : 0<n) {x : Fin (2*n+1) → ℤ}
    (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) {i j : Fin (2*n+1)}
    (ji : j≠i) (minim : (x i).natAbs≤(x j).natAbs) {fs : List (ℕ×ℕ)} (prime : ∀ t∈fs,t.1.Prime)
    (factors : (fs.map (fun t => t.1^t.2)).prod=(quarter (x i)^n).natAbs) : x j∈options (x i) fs := by
  let u := halfSum (x i) (x j)
  have dv : u.natAbs∣(fs.map (fun t => t.1^t.2)).prod := by rw [factors,Int.natAbs_dvd_natAbs];exact half_divides h odd ji
  have h2 := double_half (odd i) (odd j)
  change 2*u=x i+x j at h2
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨u.natAbs,divisorList_complete prime dv,?_⟩,decide_eq_true (lt_of_le_of_ne minim ?_)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  · exact fun eq => ji (distinct_magnitudes hn h odd one eq.symm)

private def colorCheck (n : ℕ) (a : ℤ) (fs : List (ℕ×ℕ)) (cs : List (List ℤ)) : Bool :=
  (options a fs).all (fun v => cs.any (fun g => g.contains v)) &&
  cs.all (fun g => g.all (fun v => g.all (fun w => !(adjacent n a v w))))

theorem color_obstruction {n : ℕ} (hn : 0<n) {x : Fin (2*n+1) → ℤ}
    (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) (i : Fin (2*n+1))
    (minim : ∀ j,(x i).natAbs≤(x j).natAbs) {fs : List (ℕ×ℕ)} (prime : ∀ t∈fs,t.1.Prime)
    (factors : (fs.map (fun t => t.1^t.2)).prod=(quarter (x i)^n).natAbs)
    {cs : List (List ℤ)} (hc : colorCheck n (x i) fs cs=true) : 2*n≤cs.length := by
  obtain ⟨cover,ok⟩ := Bool.and_eq_true_iff.mp hc
  let T := univ.erase i
  have covers (j : ↥T) : ∃ g∈cs,x j.val∈g := by
    have opt := options_complete hn h odd one (mem_erase.mp j.property).1 (minim _) prime factors
    simpa using (List.all_eq_true.mp cover _ opt)
  choose col hc hm using covers
  have bound : (univ : Finset ↥T).card≤cs.toFinset.card := by
    apply card_le_card_of_injOn col (fun j _ => List.mem_toFinset.mpr (hc j))
    intro j _ k _ eq
    by_contra neq
    have no := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok _ (hc j)) _ (hm j)) _ (eq ▸ hm k)
    have yes := adjacent_necessary hn h odd one (mem_erase.mp j.property).1 (mem_erase.mp k.property).1 (fun e => neq (Subtype.ext e.symm))
    simp [yes] at no
  have ct : (univ : Finset ↥T).card=2*n := by simp [T]
  rw [ct] at bound
  exact bound.trans (List.toFinset_card_le _)
end OMA.Pretzel

namespace OMA.Pretzel
private def groups5 : List (List ℤ) := [
    [-437,-221,-149,-113,-77,-59,-53,-21,-17,-13,-9,11,31,43,67,103,139,211,427],
    [-7,7,49],
    [-41,-11,19],
    [-29,-23,13]]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem no_min_5 {x : Fin (2*3+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    (i : Fin (2*3+1)) (minim : ∀ j,(x i).natAbs≤(x j).natAbs) : x i ≠ 5 := by
  intro eq
  have checked : colorCheck 3 5 [(2,3),(3,3)] groups5=true := by decide +kernel
  have impossible := color_obstruction (n:=3) (by decide) h odd one i minim (fs:=[(2,3),(3,3)])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro t ht; rcases ht with rfl|rfl <;> decide)
    (by rw [eq];decide) (cs:=groups5) (by rwa [eq])
  have short : groups5.length<2*3 := by decide
  omega

private def groups7 : List (List ℤ) := [
    [-3463,-1735,-1159,-871,-583,-439,-391,-295,-223,-199,-151,-135,-103,-55,-25,-13,29,47,57,65,89,101,121,137,185,209,281,377,425,569,857,1145,1721,3449],
    [-115,-79,-39,11,17,25,41],
    [-61,-23,-19,-15,-9],
    [-71,-43,-31,-11],
    [9]]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem no_min_7 {x : Fin (2*3+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    (i : Fin (2*3+1)) (minim : ∀ j,(x i).natAbs≤(x j).natAbs) : x i ≠ 7 := by
  intro eq
  have checked : colorCheck 3 7 [(2,6),(3,3)] groups7=true := by decide +kernel
  have impossible := color_obstruction (n:=3) (by decide) h odd one i minim (fs:=[(2,6),(3,3)])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro t ht; rcases ht with rfl|rfl <;> decide)
    (by rw [eq];decide) (cs:=groups7) (by rwa [eq])
  have short : groups7.length<2*3 := by decide
  omega

private def groups9 : List (List ℤ) := [
    [-16009,-8009,-4009,-3209,-2009,-1609,-1009,-809,-649,-509,-409,-329,-259,-209,-137,-59,-41,-17,-11,91,119,151,241,391,491,631,791,991,1591,1991,3191,3991,7991,15991],
    [-169,-109,-73,-49,-29,-19,191,311],
    [-25,-13,23,71],
    [-89,11,31,55],
    [41]]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem no_min_9 {x : Fin (2*3+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    (i : Fin (2*3+1)) (minim : ∀ j,(x i).natAbs≤(x j).natAbs) : x i ≠ 9 := by
  intro eq
  have checked : colorCheck 3 9 [(2,6),(5,3)] groups9=true := by decide +kernel
  have impossible := color_obstruction (n:=3) (by decide) h odd one i minim (fs:=[(2,6),(5,3)])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro t ht; rcases ht with rfl|rfl <;> decide)
    (by rw [eq];decide) (cs:=groups9) (by rwa [eq])
  have short : groups9.length<2*3 := by decide
  omega

private def groups11 : List (List ℤ) := [
    [-54011,-27011,-18011,-13511,-10811,-9011,-6761,-6011,-5411,-4511,-3611,-3011,-2711,-2261,-2171,-2011,-1811,-1511,-1361,-1211,-1091,-1011,-911,-761,-731,-611,-551,-511,-461,-443,-411,-371,-311,-281,-261,-251,-227,-191,-155,-119,-101,-91,-83,-65,-61,-59,-51,-41,-27,-21,-17,-13,37,69,79,97,109,133,169,205,229,239,259,289,349,389,421,439,489,529,589,709,739,889,1069,1189,1339,1489,1789,1989,2149,2239,2689,2989,3589,4489,5389,5989,6739,8989,10789,13489,17989,26989,53989],
    [-211,-111,-71,-47,-35,-31,-23,-15,189,989],
    [-131,-29,-19,13,29,43,61,139],
    [-161,39,49,89],
    [19,25]]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem no_min_11 {x : Fin (2*3+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    (i : Fin (2*3+1)) (minim : ∀ j,(x i).natAbs≤(x j).natAbs) : x i ≠ 11 := by
  intro eq
  have checked : colorCheck 3 11 [(2,3),(3,3),(5,3)] groups11=true := by decide +kernel
  have impossible := color_obstruction (n:=3) (by decide) h odd one i minim (fs:=[(2,3),(3,3),(5,3)])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro t ht; rcases ht with rfl|rfl|rfl <;> decide)
    (by rw [eq];decide) (cs:=groups11) (by rwa [eq])
  have short : groups11.length<2*3 := by decide
  omega

private def groups13 : List (List ℤ) := [
    [-148189,-74101,-49405,-37057,-24709,-21181,-18535,-16477,-12361,-10597,-8245,-7069,-6187,-5501,-5305,-4129,-3541,-3037,-2757,-2659,-2365,-2071,-1525,-1385,-1189,-1021,-895,-797,-699,-601,-517,-445,-405,-349,-307,-265,-157,-125,-121,-111,-85,-67,-61,-55,-37,-31,-29,-27,-21,-15,35,85,99,131,183,203,323,419,491,575,673,743,771,869,995,1163,1359,1499,1751,2045,2339,2633,2731,3011,3515,4103,5279,5475,6161,7043,8219,10571,12335,16451,18509,21155,24683,37031,49379,74075,148163],
    [-1777,-769,-391,-229,-181,-139,-97,-49,-41,-25,-17,41,59,95,155,239,365,379],
    [-209,-19,43,71,281],
    [-69,23,29,113],
    [15]]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem no_min_13 {x : Fin (2*3+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    (i : Fin (2*3+1)) (minim : ∀ j,(x i).natAbs≤(x j).natAbs) : x i ≠ 13 := by
  intro eq
  have checked : colorCheck 3 13 [(2,3),(3,3),(7,3)] groups13=true := by decide +kernel
  have impossible := color_obstruction (n:=3) (by decide) h odd one i minim (fs:=[(2,3),(3,3),(7,3)])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro t ht; rcases ht with rfl|rfl|rfl <;> decide)
    (by rw [eq];decide) (cs:=groups13) (by rwa [eq])
  have short : groups13.length<2*3 := by decide
  omega

private def groups15 : List (List ℤ) := [
    [-351247,-175631,-87823,-50191,-43919,-25103,-21967,-12559,-10991,-7183,-6287,-5503,-3599,-3151,-2759,-1807,-1583,-1387,-1039,-799,-701,-527,-463,-407,-239,-143,-113,-29,-23,-17,181,241,377,433,497,671,769,1009,1357,1553,1777,3121,3569,5473,6257,7153,10961,12529,21937,25073,43889,50161,87793,175601,351217],
    [-911,-271,-127,-71,-47,-43,-31,209,2729],
    [-211,-79,-19,41,113,881],
    [17,49,83,97]]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem no_min_15 {x : Fin (2*3+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    (i : Fin (2*3+1)) (minim : ∀ j,(x i).natAbs≤(x j).natAbs) : x i ≠ 15 := by
  intro eq
  have checked : colorCheck 3 15 [(2,9),(7,3)] groups15=true := by decide +kernel
  have impossible := color_obstruction (n:=3) (by decide) h odd one i minim (fs:=[(2,9),(7,3)])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro t ht; rcases ht with rfl|rfl <;> decide)
    (by rw [eq];decide) (cs:=groups15) (by rwa [eq])
  have short : groups15.length<2*3 := by decide
  omega

private def groups17 : List (List ℤ) := [
    [-746513,-373265,-248849,-186641,-124433,-93329,-82961,-62225,-46673,-41489,-31121,-27665,-23345,-20753,-15569,-13841,-11681,-10385,-9233,-7793,-6929,-5849,-5201,-4625,-3905,-3473,-3089,-2933,-2609,-2321,-1961,-1745,-1553,-1475,-1313,-1169,-1041,-785,-665,-593,-449,-401,-273,-233,-179,-145,-113,-65,-49,-33,-29,-25,-19,111,271,367,415,469,495,631,751,847,955,1007,1279,1441,1711,1927,2287,2575,2899,3055,3439,3871,4591,5815,6895,7759,9199,10351,11647,13807,15535,20719,23311,27631,31087,41455,46639,62191,82927,93295,124399,186607,248815,373231,746479],
    [-989,-881,-529,-503,-341,-161,-81,-71,-53,-35,-23,175,307,559,1135,1519,5167],
    [-305,-209,-89,31,37,47,55,127,145],
    [-125,-41,-21,79,199,239],
    [19,91]]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem no_min_17 {x : Fin (2*3+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    (i : Fin (2*3+1)) (minim : ∀ j,(x i).natAbs≤(x j).natAbs) : x i ≠ 17 := by
  intro eq
  have checked : colorCheck 3 17 [(2,9),(3,6)] groups17=true := by decide +kernel
  have impossible := color_obstruction (n:=3) (by decide) h odd one i minim (fs:=[(2,9),(3,6)])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro t ht; rcases ht with rfl|rfl <;> decide)
    (by rw [eq];decide) (cs:=groups17) (by rwa [eq])
  have short : groups17.length<2*3 := by decide
  omega

private def groups19 : List (List ℤ) := [
    [-1458019,-729019,-486019,-364519,-291619,-243019,-182269,-162019,-145819,-121519,-97219,-81019,-72919,-60769,-58339,-54019,-48619,-40519,-36469,-32419,-29179,-27019,-24319,-20269,-19459,-18019,-16219,-14599,-13519,-12169,-11683,-10819,-9739,-9019,-8119,-7309,-6769,-6499,-6019,-5851,-5419,-4879,-4519,-4069,-3907,-3619,-3259,-3019,-2935,-2719,-2449,-2269,-2179,-2019,-1963,-1819,-1639,-1477,-1369,-1315,-1219,-1099,-1019,-991,-919,-829,-739,-667,-619,-519,-505,-451,-419,-379,-319,-259,-235,-163,-127,-99,-67,-35,29,35,41,53,61,81,89,101,125,143,161,197,221,251,305,381,413,431,521,581,629,701,731,791,953,981,1061,1181,1277,1439,1481,1601,1781,1925,1981,2141,2231,2411,2681,2897,2981,3221,3581,3869,4031,4481,4841,5381,5813,5981,6461,6731,7271,8081,8981,9701,10781,11645,12131,13481,14561,16181,17981,19421,20231,24281,26981,29141,32381,36431,40481,48581,53981,58301,60731,72881,80981,97181,121481,145781,161981,182231,242981,291581,364481,485981,728981,1457981],
    [-1519,-769,-559,-469,-289,-269,-219,-199,-181,-139,21,31,71,131,231,341,467,481,881,1331],
    [-343,-119,-91,-79,-69,-55,-39,-31,-27,-23,281],
    [-169,-109,-73,-59,-49,-43,-37,-29,-25],
    [-21,181]]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem no_min_19 {x : Fin (2*3+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    (i : Fin (2*3+1)) (minim : ∀ j,(x i).natAbs≤(x j).natAbs) : x i ≠ 19 := by
  intro eq
  have checked : colorCheck 3 19 [(2,3),(3,6),(5,3)] groups19=true := by decide +kernel
  have impossible := color_obstruction (n:=3) (by decide) h odd one i minim (fs:=[(2,3),(3,6),(5,3)])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro t ht; rcases ht with rfl|rfl|rfl <;> decide)
    (by rw [eq];decide) (cs:=groups19) (by rwa [eq])
  have short : groups19.length<2*3 := by decide
  omega

private def groups21 : List (List ℤ) := [
    [-2662021,-1331021,-665521,-532421,-332771,-266221,-242021,-133121,-121021,-106501,-66571,-60521,-53261,-48421,-30271,-26641,-24221,-22021,-21317,-13331,-12121,-11021,-10669,-9701,-6071,-5521,-5345,-4861,-4421,-2771,-2683,-2441,-2221,-2021,-1957,-1121,-1021,-989,-901,-521,-421,-271,-263,-221,-197,-101,-71,-37,-29,-23,59,79,155,179,229,379,529,859,947,979,1915,1979,2179,2641,2729,4379,4819,5303,5479,6029,9659,10627,10979,12079,13289,21275,21979,24179,26599,30229,48379,53219,60479,66529,106459,120979,133079,241979,266179,332729,532379,665479,1330979,2661979],
    [-1231,-505,-241,-121,-65,-61,-41,-25,199,463,479,1079,2399],
    [-461,-131,-43,-31,89,419,1189],
    [-571,-109,23,29,67,221]]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem no_min_21 {x : Fin (2*3+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    (i : Fin (2*3+1)) (minim : ∀ j,(x i).natAbs≤(x j).natAbs) : x i ≠ 21 := by
  intro eq
  have checked : colorCheck 3 21 [(2,3),(5,3),(11,3)] groups21=true := by decide +kernel
  have impossible := color_obstruction (n:=3) (by decide) h odd one i minim (fs:=[(2,3),(5,3),(11,3)])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro t ht; rcases ht with rfl|rfl|rfl <;> decide)
    (by rw [eq];decide) (cs:=groups21) (by rwa [eq])
  have short : groups21.length<2*3 := by decide
  omega

private def groups23 : List (List ℤ) := [
    [-4599959,-2299991,-1533335,-1150007,-766679,-575015,-511127,-418199,-383351,-287519,-255575,-209111,-191687,-170391,-143771,-139415,-127799,-104567,-95855,-85207,-71897,-69719,-63911,-52295,-47939,-46487,-42615,-38039,-34871,-31967,-26159,-23981,-23255,-21319,-19031,-17447,-15995,-15511,-13091,-12695,-11639,-10671,-9527,-8735,-8009,-7767,-6557,-6359,-5831,-5347,-4775,-4379,-4247,-3895,-3479,-3191,-2927,-2685,-2399,-2201,-2135,-1959,-1751,-1607,-1475,-1431,-1211,-1175,-1079,-887,-815,-727,-617,-507,-455,-407,-375,-239,-215,-199,-151,-119,-95,-89,-87,-67,-59,-45,-39,-29,-25,105,121,153,193,241,265,361,409,461,681,703,769,841,945,1033,1129,1165,1385,1561,1705,1913,2089,2155,2353,2639,2881,3145,3433,3849,4201,4333,4729,5301,5785,6313,6511,7721,7963,8689,9481,10625,11593,12649,13045,15465,15949,17401,18985,21273,23209,23935,26113,31921,34825,37993,42569,46441,47893,52249,63865,69673,71851,85161,95809,104521,127753,139369,143725,170345,191641,209065,255529,287473,383305,418153,511081,574969,766633,1149961,1533289,2299945,4599913],
    [-991,-749,-599,-551,-419,-287,-265,-221,-167,-131,-27,43,49,65,85,109,175,329,373,553,571,1429],
    [-311,-111,-77,-55,-47,-41,-31,41,73,169,219,505],
    [-155,-71,-35,25,31]]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem no_min_23 {x : Fin (2*3+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    (i : Fin (2*3+1)) (minim : ∀ j,(x i).natAbs≤(x j).natAbs) : x i ≠ 23 := by
  intro eq
  have checked : colorCheck 3 23 [(2,6),(3,3),(11,3)] groups23=true := by decide +kernel
  have impossible := color_obstruction (n:=3) (by decide) h odd one i minim (fs:=[(2,6),(3,3),(11,3)])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro t ht; rcases ht with rfl|rfl|rfl <;> decide)
    (by rw [eq];decide) (cs:=groups23) (by rwa [eq])
  have short : groups23.length<2*3 := by decide
  omega

private def groups25 : List (List ℤ) := [
    [-7592857,-3796441,-2530969,-1898233,-1265497,-949129,-843673,-632761,-584089,-474577,-421849,-316393,-292057,-281241,-237301,-210937,-194713,-158209,-146041,-140633,-118663,-105481,-97369,-79117,-73033,-70329,-64921,-52753,-48697,-44953,-39571,-36529,-35177,-32473,-26389,-24361,-22489,-21657,-18277,-17601,-16249,-15001,-13207,-12193,-11257,-10841,-9151,-8813,-8137,-7513,-6109,-5641,-5433,-5017,-4419,-4081,-3481,-3067,-2833,-2729,-2521,-2053,-1897,-1753,-1689,-1273,-1177,-1039,-889,-857,-727,-701,-493,-457,-441,-409,-363,-313,-259,-241,-217,-153,-133,-121,-103,-89,-77,-73,-51,-31,29,83,103,209,263,313,359,407,651,677,807,839,1127,1223,1379,1639,1703,1847,2003,2471,2679,2783,3017,3431,3719,4369,4967,5383,5591,6059,7463,8087,8763,9101,10791,11207,12143,14951,16199,17551,18227,21607,22439,24311,26339,32423,35127,36479,39521,44903,48647,52703,64871,70279,72983,79067,97319,105431,118613,140583,145991,158159,194663,210887,237251,281191,292007,316343,421799,474527,584039,632711,843623,949079,1265447,1898183,2530919,3796391,7592807],
    [-3769,-1429,-1377,-961,-601,-181,-129,-97,-57,-41,-33,-27,39,71,191,287,443,551,599,911,1327,4031,13157],
    [-649,-337,-233,-169,-79,-61,-49,-37,-29,131,167,391,989],
    [-43,27,47,53,79,119,183]]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem no_min_25 {x : Fin (2*3+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    (i : Fin (2*3+1)) (minim : ∀ j,(x i).natAbs≤(x j).natAbs) : x i ≠ 25 := by
  intro eq
  have checked : colorCheck 3 25 [(2,6),(3,3),(13,3)] groups25=true := by decide +kernel
  have impossible := color_obstruction (n:=3) (by decide) h odd one i minim (fs:=[(2,6),(3,3),(13,3)])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro t ht; rcases ht with rfl|rfl|rfl <;> decide)
    (by rw [eq];decide) (cs:=groups25) (by rwa [eq])
  have short : groups25.length<2*3 := by decide
  omega

private def groups27 : List (List ℤ) := [
    [-12057163,-6028595,-3014311,-1722475,-1507169,-927499,-861251,-463763,-430639,-246091,-231895,-215333,-132523,-123059,-115961,-71371,-66275,-61543,-35699,-35179,-33151,-30785,-18955,-17863,-17603,-16589,-10219,-9491,-8945,-8815,-5515,-5123,-4759,-4421,-2771,-2731,-2575,-1483,-1399,-1379,-1301,-811,-755,-713,-365,-235,-209,-139,-43,71,77,85,181,311,659,701,757,1247,1345,1429,2339,2677,2717,4367,4705,5461,8761,8891,9437,10165,16535,17549,17809,18901,30731,33097,35125,35645,61489,66221,71317,115907,123005,132469,215279,231841,246037,430585,463709,861197,927445,1507115,1722421,3014257,6028541,12057109],
    [-2393,-703,-419,-223,-131,-125,-83,-53,-41,-35,155,169,337,649,1325,2521,5069],
    [-29,29,365],
    [-391,-79,-55,-31]]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
theorem no_min_27 {x : Fin (2*3+1) → ℤ} (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1)
    (i : Fin (2*3+1)) (minim : ∀ j,(x i).natAbs≤(x j).natAbs) : x i ≠ 27 := by
  intro eq
  have checked : colorCheck 3 27 [(2,3),(7,3),(13,3)] groups27=true := by decide +kernel
  have impossible := color_obstruction (n:=3) (by decide) h odd one i minim (fs:=[(2,3),(7,3),(13,3)])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro t ht; rcases ht with rfl|rfl|rfl <;> decide)
    (by rw [eq];decide) (cs:=groups27) (by rwa [eq])
  have short : groups27.length<2*3 := by decide
  omega
end OMA.Pretzel

namespace OMA.Pretzel
theorem positive_minimum {n : ℕ} (hn : 0<n) {x : Fin (2*n+1) → ℤ}
    (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) :
    ∃ y : Fin (2*n+1) → ℤ, equations y ∧ (∀ j,Odd (y j)) ∧ (∀ j,y j≠1) ∧
      ∃ i,1<y i ∧ ∀ j,(y i).natAbs≤(y j).natAbs := by
  obtain ⟨i,mi⟩ := Finite.exists_min (fun j => (x j).natAbs)
  have z := odd_nonzero (odd i)
  have p := one i
  have m := no_minus_one hn h one i
  by_cases pos : 1<x i
  · exact ⟨x,h,odd,one,i,pos,mi⟩
  · refine ⟨-x,equations_neg h,fun j => (odd j).neg,?_,i,?_,?_⟩
    · intro j;have ex := no_minus_one hn h one j;change -x j≠1;omega
    · change 1 < -x i;omega
    · intro j;simpa using mi j

theorem seven_minimum {x : Fin (2*3+1) → ℤ} (h : equations x)
    (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) (i : Fin (2*3+1))
    (pos : 1<x i) (mi : ∀ j,(x i).natAbs≤(x j).natAbs) : 29≤x i := by
  have n3 := three_impossible (by decide : 2≤3) h odd one i
  have n5 := no_min_5 h odd one i mi
  have n7 := no_min_7 h odd one i mi
  have n9 := no_min_9 h odd one i mi
  have n11 := no_min_11 h odd one i mi
  have n13 := no_min_13 h odd one i mi
  have n15 := no_min_15 h odd one i mi
  have n17 := no_min_17 h odd one i mi
  have n19 := no_min_19 h odd one i mi
  have n21 := no_min_21 h odd one i mi
  have n23 := no_min_23 h odd one i mi
  have n25 := no_min_25 h odd one i mi
  have n27 := no_min_27 h odd one i mi
  obtain ⟨k,eq⟩ := odd i;omega
theorem all_seven_bounds {x : Fin (2*3+1) → ℤ} (h : equations x)
    (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) (j : Fin (2*3+1)) : 29≤(x j).natAbs := by
  obtain ⟨i,mi⟩ := Finite.exists_min (fun k => (x k).natAbs)
  apply le_trans _ (mi j)
  have nz := odd_nonzero (odd i)
  have np := one i
  have nm := no_minus_one (by decide : 0<3) h one i
  by_cases pos : 1<x i
  · have := seven_minimum h odd one i pos mi;omega
  · have negOne : ∀ k,(-x) k≠1 := by
      intro k;have nm := no_minus_one (by decide : 0<3) h one k;change -x k≠1;omega
    have := seven_minimum (equations_neg h) (fun k => (odd k).neg) negOne i
      (show 1< -x i by omega) (by simpa using mi)
    change 29≤ -x i at this;omega

theorem exclude_both_threes {n : ℕ} (hn : 2≤n) {x : Fin (2*n+1) → ℤ}
    (h : equations x) (odd : ∀ j,Odd (x j)) (one : ∀ j,x j≠1) (i : Fin (2*n+1)) :
    (x i).natAbs≠3 := by
  have negOne : ∀ k,(-x) k≠1 := by
    intro k;have nm := no_minus_one (by omega : 0<n) h one k;change -x k≠1;omega
  have neg := three_impossible hn (equations_neg h) (fun k => (odd k).neg) negOne i
  have pos := three_impossible hn h odd one i
  change -x i≠3 at neg;omega
end OMA.Pretzel

namespace OMA.R_mo_503713_R1
open Finset OMA.Pretzel

/-- Interpolation reconstructs the even elementary symmetric equations from the values at the coordinates. -/
def H1 : Prop := ∀ n : ℕ, ∀ x : Fin (2*n+1) → ℤ, Function.Injective x → (∀ i,x i≠0) →
  (∀ i,(∏ j∈univ.erase i,(x i+x j))=(x i^2-1)^n) →
  ∀ k,1≤k → k≤n → OMA.S_mo_503713.esymm x (2*k)=(-1)^k*(n.choose k:ℤ)

/-- Search the finite signed-divisor pool for each positive prospective least coordinate.
The rank bound and the seven-coordinate obstruction remove initial anchors. -/
def H2 : Prop := ∀ n : ℕ, 2<n → ∃ a : ℤ, 3<a ∧ 2*n<3*a.natAbs ∧ (n=3 → 29≤a) ∧
  ∃ v : Fin (2*n+1) → ↥(insert a (Finset.image (fun d : ℤ => 2*d-a) (Int.divisors (((a^2-1)/4)^n))) : Finset ℤ),
    (∃ i,(v i:ℤ)=a) ∧ (∀ j,a.natAbs≤(v j:ℤ).natAbs) ∧
    Function.Injective (fun j => (v j:ℤ)) ∧ (∀ j,Odd (v j:ℤ) ∧ (v j:ℤ)≠1) ∧
    ∀ i,(∏ j∈univ.erase i,((v i:ℤ)+(v j:ℤ)))=((v i:ℤ)^2-1)^n

theorem interpolation_certificate : H1 := by
  intro n x inj nz anchors;exact anchor_sufficient inj nz anchors

theorem residual_necessary (given : type_of% @OMA.S_mo_503713.main) : H2 := by
  intro n hn
  obtain ⟨u,uo,u1,ue⟩ := given n hn
  obtain ⟨x,h,odd,one,i,pos,mi⟩ := positive_minimum (by omega : 0<n) ue uo u1
  have nt := three_impossible (by omega : 2≤n) h odd one i
  have big : 3<x i := by obtain ⟨k,e⟩ := odd i;omega
  refine ⟨x i,big,coordinate_size (by omega) h odd one i,?_,?v⟩
  · rintro rfl;exact seven_minimum h odd one i pos mi
  case v =>
    let v : Fin (2*n+1) → ↥(pool n (x i)) := fun j => ⟨x j,mem_pool (by omega) h odd one i j⟩
    exact ⟨v,⟨i,rfl⟩,mi,coords_injective (by omega) h odd one,fun j => ⟨odd j,one j⟩,
      fun j => anchor_necessary h j (odd_nonzero (odd j))⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_503713.main := by
  intro interp search n hn
  obtain ⟨a,_,_,_,v,_,_,inj,odd,anchor⟩ := search n hn
  let x := fun i => (v i:ℤ)
  exact ⟨x,fun j => (odd j).1,fun j => (odd j).2,
    interp n x inj (fun j => odd_nonzero (odd j).1) anchor⟩
end OMA.R_mo_503713_R1
