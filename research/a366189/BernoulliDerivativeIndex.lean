import Mathlib

/-!
# Integral derivative orders for Bernoulli polynomials (OEIS A366189)

Exact prime-digit formula, first occurrences, and sharp square-root bound
for Peter Luschny’s sequence, registered by Sudharsan Rajendiran. The proofs
use Mathlib’s Bernoulli polynomials, von Staudt–Clausen theorem, and Lucas
theorem. Bernd C. Kellner previously proved fixed-order finiteness and a
positive-order denominator identity. The companion note proves a quantitative
asymptotic using the reciprocal-prime estimate of Bordellès et al.
-/

namespace OMA.BernoulliIndex

def digitSum (p n : ℕ) : ℕ := (p.digits n).sum

def obstruction (n p : ℕ) : ℕ := min (n % p) (digitSum p n + 1 - p)

def primeRange (n : ℕ) : Finset ℕ := (Finset.range (n+2)).filter Nat.Prime

def index (n : ℕ) : ℕ := (primeRange n).sup (obstruction n) + 1

theorem digitSum_split {p n : ℕ} (hp : 2 ≤ p) :
    digitSum p n = n%p + digitSum p (n/p) := by
  by_cases h : n=0
  · simp [h, digitSum]
  · simp only [digitSum, Nat.digits_def' hp (Nat.pos_of_ne_zero h), List.sum_cons]

theorem digitSum_single {p a : ℕ} (ha : a<p) : digitSum p a = a := by
  by_cases h : a=0
  · simp [digitSum, h]
  · simp [digitSum, Nat.digits_of_lt p a h ha]

theorem digitSum_two {p n : ℕ} (hp : 2 ≤ p) (hn : n < p*p) :
    digitSum p n = n%p + n/p := by
  rw [digitSum_split hp, digitSum_single ((Nat.div_lt_iff_lt_mul (by omega : 0<p)).2 hn)]

theorem obstruction_two {p n : ℕ} (hp : 2 ≤ p) (hn : n < p*p) :
    obstruction n p = n%p + n/p + 1 - p := by
  have hq : n/p < p := (Nat.div_lt_iff_lt_mul (by omega : 0<p)).2 hn
  simp only [obstruction, digitSum_two hp hn]
  omega

theorem obstruction_le_sqrt {n p : ℕ} (hp : 2≤p) :
    obstruction n p ≤ n.sqrt := by
  have hr := Nat.mod_lt n (by omega : 0<p)
  by_cases hs : p ≤ n.sqrt
  · exact (min_le_left _ _).trans (by omega)
  · have hs' : n.sqrt < p := by omega
    have hq : n/p ≤ n.sqrt := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<p)).2
      exact (Nat.lt_succ_sqrt n).trans_le (Nat.mul_le_mul_left _ hs')
    rw [obstruction_two hp (Nat.sqrt_lt.mp hs')]
    omega

theorem obstruction_top {n p : ℕ} (hn : 0 < n) (hp : 2≤p)
    (ht : n.sqrt ≤ obstruction n p) :
    p = n.sqrt+1 ∧ n+1=p*p := by
  have hr := Nat.mod_lt n (by omega : 0<p)
  have hro : obstruction n p ≤ n%p := min_le_left _ _
  have hs : n.sqrt < p := by omega
  have hq : n/p ≤ n.sqrt := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<p)).2
    exact (Nat.lt_succ_sqrt n).trans_le (Nat.mul_le_mul_left _ hs)
  have hh : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
  rw [obstruction_two hp (Nat.sqrt_lt.mp hs)] at ht
  have hquot : n/p = n.sqrt := by omega
  have hrem : n%p + 1 = p := by omega
  have hdiv := Nat.div_add_mod n p
  rw [hquot] at hdiv
  have hprod : n+1=(n.sqrt+1)*p := by nlinarith
  have hlim : n < (n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
  have hp' : p=n.sqrt+1 := by
    by_contra h
    have hinc : (n.sqrt+1)*(n.sqrt+1) < (n.sqrt+1)*p :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  exact ⟨hp',by simpa [← hp'] using hprod⟩

theorem square_before {p n : ℕ} (hp : 2 ≤ p) (hn : n+1=p*p) :
    n.sqrt+1=p ∧ obstruction n p=n.sqrt := by
  obtain ⟨k,rfl⟩ : ∃ k, p=k+1 := ⟨p-1,by omega⟩
  have hh : k=n.sqrt := Nat.eq_sqrt.mpr ⟨by nlinarith,by nlinarith⟩
  have hn' : n=k+(k+1)*k := by nlinarith
  have hrem : n%(k+1)=k := by simp [hn',Nat.mod_eq_of_lt (Nat.lt_succ_self k)]
  have hquot : n/(k+1)=k := by simp [hn',Nat.add_mul_div_left, Nat.div_eq_of_lt (Nat.lt_succ_self k)]
  rw [obstruction_two hp (by omega), hrem, hquot, ← hh]
  omega

theorem index_le_sqrt_succ (n : ℕ) : index n ≤ n.sqrt+1 := by
  apply Nat.succ_le_succ
  apply Finset.sup_le
  intro p h
  exact obstruction_le_sqrt (Finset.mem_filter.mp h).2.two_le

theorem index_eq_sqrt_succ_iff {n : ℕ} (hn : 0<n) :
    index n = n.sqrt + 1 ↔ ∃ p, p.Prime ∧ n+1=p*p := by
  have hs : (primeRange n).Nonempty := ⟨2, by simp [primeRange, Nat.prime_two]; omega⟩
  constructor
  · intro h
    obtain ⟨p,hp,ht⟩ := Finset.exists_mem_eq_sup (primeRange n) hs (obstruction n)
    have hprime := (Finset.mem_filter.mp hp).2
    simp only [index, Nat.add_right_cancel_iff, ht] at h
    exact ⟨p,hprime,(obstruction_top hn hprime.two_le h.ge).2⟩
  · rintro ⟨p,hp,he⟩
    have hpp := hp.two_le
    have hmem : p ∈ primeRange n := by
      simp only [primeRange,Finset.mem_filter,Finset.mem_range]
      exact ⟨by nlinarith [Nat.le_mul_self p],hp⟩
    have heq := (square_before hpp he).2
    have hlo := Finset.le_sup (f:=obstruction n) hmem
    have hhi := index_le_sqrt_succ n
    simp only [index] at *
    omega

theorem digitSum_expand {p r q : ℕ} (hp : 2 ≤ p) (hr : r < p) :
    digitSum p (r + p*q) = r + digitSum p q := by
  rw [digitSum_split hp]
  simp [Nat.add_mul_div_left, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, show 0<p by omega]

theorem digits_after_sub {n k p : ℕ} (hp : 2≤p) (hk : k≤n%p) :
    digitSum p (n-k) + k = digitSum p n := by
  have hr := Nat.mod_lt n (by omega : 0<p)
  have hsum := Nat.mod_add_div n p
  have he : n-k = (n%p-k)+p*(n/p) := by omega
  rw [he,digitSum_expand hp (by omega),digitSum_split (n:=n) hp]
  omega

theorem not_dvd_desc_iff {n k p : ℕ} (hp : p.Prime) (hk : k≤n) :
    ¬p ∣ n.descFactorial k ↔ k≤n%p := by
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finsetProd_iff]
  have hr := Nat.mod_lt n hp.pos
  have hd := Nat.mod_add_div n p
  constructor
  · intro h
    by_contra! he
    apply h
    use n%p, Finset.mem_range.mpr he, n/p
    omega
  · rintro he ⟨i,hi,hdvd⟩
    have hil := Finset.mem_range.mp hi
    have hm : n-i=(n%p-i)+p*(n/p) := by omega
    have hdv := Nat.mod_eq_zero_of_dvd hdvd
    rw [hm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)] at hdv
    omega

theorem digit_obstruction_iff {p n k : ℕ} (hp : p.Prime) (hk : 1≤k) (hkn : k≤n) :
    (¬p ∣ n.descFactorial k ∧ p ≤ digitSum p (n-k+1)) ↔ k ≤ obstruction n p := by
  rw [not_dvd_desc_iff hp hkn]
  have he : n-k+1=n-(k-1) := by omega
  unfold obstruction
  constructor
  · rintro ⟨h,h'⟩
    have hs := digits_after_sub hp.two_le (n:=n) (k:=k-1) (by omega)
    rw [he] at h'
    omega
  · intro h
    have hle : k≤n%p := by omega
    have hs := digits_after_sub hp.two_le (n:=n) (k:=k-1) (by omega)
    rw [he]
    omega

theorem obstruction_eq_zero_of_lt {n p : ℕ} (hn : n+1 < p) :
    obstruction n p = 0 := by
  simp [obstruction,digitSum_single (by omega : n<p),show n+1-p=0 by omega]

theorem obstruction_lt_iff {k n : ℕ} (hk : 0<k) :
    (∀ p, p.Prime → obstruction n p < k) ↔ index n ≤ k := by
  constructor
  · intro h
    have hsup : (primeRange n).sup (obstruction n) ≤ k-1 := by
      apply Finset.sup_le
      intro p hp
      have := h p (Finset.mem_filter.mp hp).2
      omega
    unfold index
    omega
  · intro h p hp
    by_cases hm : p<n+2
    · have hm' : p ∈ primeRange n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,hp⟩
      have hl := Finset.le_sup (f:=obstruction n) hm'
      unfold index at h
      omega
    · rw [obstruction_eq_zero_of_lt (by omega)]
      exact hk

theorem large_base_lower {n p : ℕ} (hp : p.Prime) (hs : n.sqrt < p) :
    n/p + 2 ≤ index n + (p - n%p) := by
  have hlo : obstruction n p < index n := (obstruction_lt_iff (n:=n)
    (k:=index n) (by unfold index; omega)).mpr (le_refl _) p hp
  have hr := Nat.mod_lt n hp.pos
  rw [obstruction_two hp.two_le (Nat.sqrt_lt.mp hs)] at hlo
  omega

end OMA.BernoulliIndex

namespace OMA.BernoulliIndex

/-- A rational in the image of the ordinary integers. -/
def integral (x : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = x

theorem integral_iff_den (x : ℚ) : integral x ↔ x.den = 1 := by
  constructor
  · rintro ⟨z,rfl⟩; simp
  · intro h; exact ⟨x.num, Rat.coe_int_num_of_den_eq_one h⟩

theorem integral_nat (n : ℕ) : integral n := ⟨n,by simp⟩

theorem integral_add {x y : ℚ} (hx : integral x) (hy : integral y) : integral (x+y) := by
  obtain ⟨z,rfl⟩ := hx; obtain ⟨v,rfl⟩ := hy; exact ⟨z+v,by simp⟩

theorem integral_sub {x y : ℚ} (hx : integral x) (hy : integral y) : integral (x-y) := by
  obtain ⟨z,rfl⟩ := hx; obtain ⟨v,rfl⟩ := hy; exact ⟨z-v,by simp⟩

theorem integral_mul {x y : ℚ} (hx : integral x) (hy : integral y) : integral (x*y) := by
  obtain ⟨z,rfl⟩ := hx; obtain ⟨v,rfl⟩ := hy; exact ⟨z*v,by simp⟩

theorem integral_sum (S : Finset ℕ) {f : ℕ → ℚ} (h : ∀ p ∈ S, integral (f p)) :
    integral (S.sum f) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact integral_add (h a (by simp)) (ih (fun p hp => h p (by simp [hp])))

theorem integral_div_nat {C p : ℕ} (hp : 0 < p) : integral ((C : ℚ) / p) ↔ p ∣ C := by
  have hq : (p : ℚ) ≠ 0 := by positivity
  constructor
  · rintro ⟨z,hz⟩
    have hz' : (z : ℚ)*(p : ℚ)=C := (eq_div_iff hq).mp hz
    have H : (p : ℤ) ∣ (C : ℤ) := ⟨z,by exact_mod_cast (mul_comm (z : ℚ) (p : ℚ) ▸ hz').symm⟩
    exact_mod_cast H
  · rintro ⟨v,rfl⟩
    exact ⟨v, by push_cast; field_simp⟩

theorem integral_sum_reciprocals {S : Finset ℕ} {C : ℕ} (hs : ∀ p ∈ S, p.Prime) :
    integral (∑ p ∈ S, (C : ℚ)/p) ↔ ∀ p ∈ S, p ∣ C := by
  constructor
  · intro hint p hp
    have hprime := hs p hp
    let P := (S.erase p).prod id
    have hpP : ¬p ∣ P := by
      change ¬p ∣ (S.erase p).prod id
      rw [hprime.prime.dvd_finsetProd_iff]
      rintro ⟨q,hq,hd⟩
      obtain ⟨hne,hqs⟩ := Finset.mem_erase.mp hq
      exact hne (((Nat.prime_dvd_prime_iff_eq hprime (hs q hqs)).mp hd).symm)
    have hrest : integral (∑ q ∈ S.erase p, ((P*C : ℕ) : ℚ)/q) := by
      apply integral_sum
      intro q hq
      apply (integral_div_nat (hs q (Finset.mem_of_mem_erase hq)).pos).mpr
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hq) _
    have hall := integral_mul (integral_nat P) hint
    rw [Finset.mul_sum] at hall
    simp_rw [mul_div_assoc' , ← Nat.cast_mul] at hall
    rw [← Finset.add_sum_erase S _ hp] at hall
    have hiso := integral_sub hall hrest
    rw [add_sub_cancel_right] at hiso
    exact (hprime.dvd_mul.mp ((integral_div_nat hprime.pos).mp hiso)).resolve_left hpP
  · intro h
    exact integral_sum S fun p hp => (integral_div_nat (hs p hp).pos).mpr (h p hp)

/-- The exact denominator test for an even Bernoulli number after integer scaling. -/
theorem even_bernoulli_integral (k C : ℕ) (hk : 0<k) :
    integral ((C : ℚ) * bernoulli (2*k)) ↔
      ∀ p, p.Prime → p-1 ∣ 2*k → p ∣ C := by
  let S := (Finset.range (2*k+2)).filter (fun p => p.Prime ∧ (p-1) ∣ 2*k)
  have hv : integral (bernoulli (2*k) + ∑ p ∈ S, (1 : ℚ)/p) := Bernoulli.vonStaudt_clausen k
  have hs : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hb : ∀ p, p.Prime → (p-1) ∣ 2*k → p ∈ S := by
    intro p hp hd
    have hl := Nat.le_of_dvd (by omega : 0<2*k) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,hd⟩
  have htotal := integral_mul (integral_nat C) hv
  rw [mul_add,Finset.mul_sum] at htotal
  simp_rw [mul_one_div] at htotal
  constructor
  · intro h p hprime hd
    have hw := integral_sub htotal h
    rw [add_sub_cancel_left] at hw
    exact (integral_sum_reciprocals hs).mp hw p (hb p hprime hd)
  · intro h
    have hsum := (integral_sum_reciprocals (C:=C) hs).mpr
      (fun p hp => h p (hs p hp) (Finset.mem_filter.mp hp).2.2)
    have hw := integral_sub htotal hsum
    simpa using hw

/-- At order one the sole denominator prime is two. Odd orders above one vanish. -/
def active (p j : ℕ) : Prop :=
  (j=1 ∧ p=2) ∨ (0<j ∧ Even j ∧ p-1 ∣ j)

theorem bernoulli_integral (C j : ℕ) :
    integral ((C : ℚ) * bernoulli j) ↔ ∀ p, p.Prime → active p j → p ∣ C := by
  rcases j with _|j
  · simp [active,bernoulli_zero,integral_nat]
  by_cases hs : j+1=1
  · have hzero : j=0 := by omega
    subst j
    simp only [Nat.zero_add, bernoulli_one]
    have he : (∀ p, p.Prime → active p 1 → p ∣ C) ↔ 2 ∣ C := by
      constructor
      · exact fun h => h 2 Nat.prime_two (Or.inl ⟨rfl,rfl⟩)
      · intro h p hp ha
        rcases ha with ⟨_,rfl⟩ | ⟨_,he,_⟩
        · exact h
        · obtain ⟨l,hl⟩ := he; omega
    rw [he, ← integral_div_nat (C:=C) (p:=2) (by decide)]
    have : (C : ℚ) * ((-1)/2) = -((C : ℚ)/2) := by ring
    change integral ((C : ℚ) * ((-1)/2)) ↔ _
    rw [this]
    constructor <;> rintro ⟨v,hv⟩ <;> exact ⟨-v,by push_cast; linarith⟩
  · rcases Nat.even_or_odd (j+1) with he|ho
    · obtain ⟨l,hl⟩ := he
      have hj : j+1=2*l := by omega
      rw [hj,even_bernoulli_integral l C (by omega)]
      constructor
      · intro h p hp ha
        rcases ha with ⟨h1,_⟩ | ⟨_,_,hd⟩
        · omega
        · exact h p hp hd
      · intro h p hp hd
        exact h p hp (Or.inr ⟨by omega,⟨l,by omega⟩,hd⟩)
    · rw [bernoulli_eq_zero_of_odd ho (by omega),mul_zero]
      constructor
      · intro _ p hp ha
        rcases ha with ⟨h1,_⟩ | ⟨_,⟨l,hl⟩,_⟩
        · omega
        · obtain ⟨v,hv⟩ := ho; omega
      · intro _; exact ⟨0,by simp⟩

end OMA.BernoulliIndex

namespace OMA.BernoulliIndex

theorem digitSum_pos {p n : ℕ} (hp : 2≤p) (hn : 0<n) : 0<digitSum p n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [digitSum_split hp]
    by_cases hr : n%p = 0
    · have hq : 0 < n/p := by
        apply Nat.pos_of_ne_zero
        intro hz
        have hd := Nat.mod_add_div n p
        rw [hr,hz,mul_zero,add_zero] at hd
        omega
      have := ih (n/p) (Nat.div_lt_self hn hp) hq
      omega
    · omega

theorem choose_digit_step {p n j : ℕ} (hp : p.Prime) :
    (¬p ∣ n.choose j) ↔ j%p≤n%p ∧ ¬p ∣ (n/p).choose (j/p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hl := @Choose.choose_modEq_choose_mod_mul_choose_div_nat n j p ‹_›
  have hmod : (p ∣ n.choose j) ↔ p ∣ (n%p).choose (j%p) * (n/p).choose (j/p) := by
    simp only [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => hl.symm.trans h, fun h => hl.trans h⟩
  rw [hmod,hp.dvd_mul]
  have hlow : (¬p ∣ (n%p).choose (j%p)) ↔ j%p≤n%p := by
    constructor
    · intro h
      by_contra! e
      exact h (by simp [Nat.choose_eq_zero_of_lt e])
    · intro e hd
      have hpos := hp.factorization_pos_of_dvd (Nat.choose_pos e).ne' hd
      rw [Nat.factorization_choose_eq_zero_of_lt (Nat.mod_lt n hp.pos)] at hpos
      omega
  tauto

theorem choose_digitSum_le {p n j : ℕ} (hp : p.Prime) (hj : ¬p ∣ n.choose j) :
    digitSum p j ≤ digitSum p n := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    by_cases hn : n=0
    · subst n
      have : j=0 := by
        by_contra h
        exact hj (by simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h)])
      simp [this]
    · obtain ⟨hlo,hhi⟩ := (choose_digit_step hp).mp hj
      have := ih (n/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.two_le) hhi
      rw [digitSum_split (n:=j) hp.two_le,digitSum_split (n:=n) hp.two_le]
      omega

theorem choose_with_digitSum {p n t : ℕ} (hp : p.Prime) (ht : t≤digitSum p n) :
    ∃ j≤n, digitSum p j=t ∧ ¬p ∣ n.choose j := by
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    by_cases hn : n=0
    · subst n
      have : t=0 := by simpa [digitSum] using ht
      exact ⟨0,by omega,by simp [digitSum,this],by simp [hp.not_dvd_one]⟩
    · let r := min t (n%p)
      have hr : r<p := lt_of_le_of_lt (min_le_right _ _) (Nat.mod_lt n hp.pos)
      have hr₁ : r≤t := min_le_left _ _
      have hr₂ : r≤n%p := min_le_right _ _
      have hs := digitSum_split (n:=n) hp.two_le
      have hupper : t-r≤digitSum p (n/p) := by dsimp [r]; omega
      obtain ⟨u,hu,hdig,hbin⟩ := ih (n/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.two_le) hupper
      use r+p*u
      have hmul := Nat.mul_le_mul_left p hu
      have hident := Nat.mod_add_div n p
      refine ⟨by omega,?_,?_⟩
      · rw [digitSum_expand hp.two_le hr,hdig]; omega
      · apply (choose_digit_step hp).mpr
        simpa [Nat.add_mul_div_left, Nat.mod_eq_of_lt hr,Nat.div_eq_of_lt hr,hp.pos] using
          And.intro hr₂ hbin

theorem prime_pred_dvd_sum_iff {p j : ℕ} (hp : p.Prime) : p-1 ∣ j ↔ p-1 ∣ digitSum p j := by
  by_cases h : p=2
  · simp [h]
  · have hmod : p%(p-1)=1 := by
      have ht := hp.two_le
      have he : p=(p-1)+1 := by omega
      nth_rw 1 [he]
      rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    exact Nat.dvd_iff_dvd_digits_sum (p-1) p hmod j

theorem active_digit_witness {p n : ℕ} (hp : p.Prime) :
    (∃ j≤n, active p j ∧ ¬p ∣ n.choose j) ↔ p-1 ≤ digitSum p n := by
  constructor
  · rintro ⟨j,hj,ha,hbin⟩
    have hs := choose_digitSum_le hp hbin
    rcases ha with ⟨rfl,rfl⟩ | ⟨hpos,_,hd⟩
    · have h1 : digitSum 2 1=1 := digitSum_single (by decide)
      omega
    · exact (Nat.le_of_dvd (digitSum_pos hp.two_le hpos) ((prime_pred_dvd_sum_iff hp).mp hd)).trans hs
  · intro h
    obtain ⟨j,hj,hjSum,hbin⟩ := choose_with_digitSum hp h
    have hpos : 0<j := by
      by_contra! e
      have : j=0 := by omega
      simp [this,digitSum] at hjSum
      have := hp.two_le
      omega
    have hd : p-1 ∣ j := (prime_pred_dvd_sum_iff hp).mpr (by rw [hjSum])
    refine ⟨j,hj,?_,hbin⟩
    by_cases htwo : p=2
    · subst p
      rcases Nat.even_or_odd j with he|ho
      · exact Or.inr ⟨hpos,he,hd⟩
      · have hu : j%2=1 := Nat.odd_iff.mp ho
        have hsplit := digitSum_split (p:=2) (n:=j) (by decide)
        have hq : j/2=0 := by
          by_contra e
          have := digitSum_pos (p:=2) (by decide) (Nat.pos_of_ne_zero e)
          omega
        exact Or.inl ⟨by omega,rfl⟩
    · obtain ⟨k,hk⟩ := hp.odd_of_ne_two htwo
      have hpred : p-1=2*k := by omega
      have hd2 : 2 ∣ j := dvd_trans (by rw [hpred]; exact dvd_mul_right 2 k) hd
      exact Or.inr ⟨hpos,even_iff_two_dvd.mpr hd2,hd⟩

end OMA.BernoulliIndex

namespace OMA.BernoulliIndex

def hasIntegralCoefficients (P : Polynomial ℚ) : Prop := ∀ i, (P.coeff i).den=1

noncomputable def integralIndex (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ i : ℕ, ((Polynomial.derivative^[k] (Polynomial.bernoulli n)).coeff i).den = 1}

theorem scaled_bernoulli_integral (n C : ℕ) :
    hasIntegralCoefficients (Polynomial.C (C : ℚ) * Polynomial.bernoulli n) ↔
    ∀ p, p.Prime → p-1 ≤ digitSum p n → p ∣ C := by
  have hcoeff (j : ℕ) (hj : j≤n) :
      (Polynomial.C (C : ℚ) * Polynomial.bernoulli n).coeff (n-j) =
      ((C*n.choose j : ℕ) : ℚ)*bernoulli j := by
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_bernoulli,if_pos (Nat.sub_le _ _),
      Nat.sub_sub_self hj,Nat.choose_symm hj,Nat.cast_mul]
    ring
  constructor
  · intro h p hp hsum
    obtain ⟨j,hj,ha,hb⟩ := (active_digit_witness hp).mpr hsum
    have hi := h (n-j)
    rw [hcoeff j hj] at hi
    exact (hp.dvd_mul.mp ((bernoulli_integral _ _).mp
      ((integral_iff_den _).mpr hi) p hp ha)).resolve_right hb
  · intro h i
    by_cases hi : i≤n
    · have he := hcoeff (n-i) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hi] at he
      rw [he,← integral_iff_den,bernoulli_integral]
      intro p hp ha
      by_cases hb : p ∣ n.choose (n-i)
      · exact dvd_mul_of_dvd_right hb _
      · have hs := (active_digit_witness hp).mp ⟨n-i,Nat.sub_le _ _,ha,hb⟩
        exact dvd_mul_of_dvd_left (h p hp hs) _
    · simp [Polynomial.coeff_bernoulli,hi]

theorem bernoulli_derivative_iterate (n k : ℕ) :
    Polynomial.derivative^[k] (Polynomial.bernoulli n) =
      (n.descFactorial k : Polynomial ℚ) * Polynomial.bernoulli (n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Polynomial.derivative_natCast_mul,
      Polynomial.derivative_bernoulli,Nat.descFactorial_succ,Nat.cast_mul,
      show n-k-1=n-(k+1) by omega]
    ring

theorem derivative_integral_criterion (n k : ℕ) :
    hasIntegralCoefficients (Polynomial.derivative^[k] (Polynomial.bernoulli n)) ↔
    ∀ p, p.Prime → p-1 ≤ digitSum p (n-k) → p ∣ n.descFactorial k := by
  rw [bernoulli_derivative_iterate]
  simpa only [map_natCast] using scaled_bernoulli_integral (n-k) (n.descFactorial k)

theorem index_positive (n : ℕ) : 0 < index n := by unfold index; omega

theorem index_le_self {n : ℕ} (hn : 0<n) : index n ≤ n := by
  apply (obstruction_lt_iff hn).mp
  intro p hp
  by_cases hs : p ≤ n
  · exact (min_le_left _ _).trans_lt ((Nat.mod_lt n hp.pos).trans_le hs)
  · have he : digitSum p n=n := digitSum_single (by omega)
    unfold obstruction
    omega

theorem positive_derivative_iff {n k : ℕ} (hk : 0<k) (hkn : k≤n) :
    hasIntegralCoefficients (Polynomial.derivative^[k] (Polynomial.bernoulli n)) ↔ index n ≤ k := by
  rw [derivative_integral_criterion, ← obstruction_lt_iff hk]
  constructor
  · intro h p hp
    by_contra! he
    have hr : k≤n%p := he.trans (min_le_left _ _)
    have hd := digits_after_sub hp.two_le hr
    have hnd := (not_dvd_desc_iff hp hkn).mpr hr
    have hsum : p-1 ≤ digitSum p (n-k) := by unfold obstruction at he; omega
    exact hnd (h p hp hsum)
  · intro h p hp hsum
    by_contra hnd
    have hr := (not_dvd_desc_iff hp hkn).mp hnd
    have hd := digits_after_sub hp.two_le hr
    have hlo := h p hp
    unfold obstruction at hlo
    omega

theorem zero_derivative_nonintegral {n : ℕ} (hn : 0<n) :
    ¬hasIntegralCoefficients (Polynomial.derivative^[0] (Polynomial.bernoulli n)) := by
  intro hi
  have hs := digitSum_pos (p:=2) (by decide) hn
  have hd := (derivative_integral_criterion n 0).mp hi 2 Nat.prime_two (by rw [Nat.sub_zero]; omega)
  simp at hd

/-- Exact finite prime-and-digit formula for the least integral derivative,
including the order-zero convention in the registration. -/
theorem integralIndex_eq {n : ℕ} (hn : 0<n) : integralIndex n = index n := by
  let S := {k : ℕ | hasIntegralCoefficients (Polynomial.derivative^[k] (Polynomial.bernoulli n))}
  change sInf S = index n
  have hmem : index n ∈ S := (positive_derivative_iff (index_positive n) (index_le_self hn)).mpr le_rfl
  apply le_antisymm (csInf_le (OrderBot.bddBelow S) hmem)
  apply le_csInf ⟨_,hmem⟩
  intro k hk
  by_cases hlo : n<k
  · exact (index_le_self hn).trans hlo.le
  · by_cases hz : k=0
    · subst k; exact (zero_derivative_nonintegral hn hk).elim
    · exact (positive_derivative_iff (by omega) (by omega)).mp hk

theorem sharp_bound {n : ℕ} (hn : 0<n) :
    integralIndex n ≤ n.sqrt+1 ∧
      (integralIndex n = n.sqrt+1 ↔ ∃ p, p.Prime ∧ n+1=p*p) := by
  rw [integralIndex_eq hn]
  exact ⟨index_le_sqrt_succ n,index_eq_sqrt_succ_iff hn⟩

end OMA.BernoulliIndex

namespace OMA.BernoulliIndex

noncomputable def nextPrime (k : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes k)

theorem nextPrime_spec (k : ℕ) : k ≤ nextPrime k ∧ (nextPrime k).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes k)

theorem nextPrime_min {k p : ℕ} (h : k≤p) (hp : p.Prime) : nextPrime k ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes k) ⟨h,hp⟩

theorem obstruction_record_lower {k n p : ℕ} (hk : 2≤k) (hp : p.Prime)
    (ho : k≤obstruction n p + 1) : k≤p ∧ k*p≤n+1 := by
  have hr := Nat.mod_lt n hp.pos
  have hu : obstruction n p ≤ n%p := min_le_left _ _
  have hkp : k≤p := by omega
  refine ⟨hkp,?_⟩
  by_contra! he
  have hl : n < p*p := lt_of_lt_of_le (by omega : n<k*p) (Nat.mul_le_mul_right _ hkp)
  rw [obstruction_two hp.two_le hl] at ho
  have hq : n/p < k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  have hq' : n/p+1=k := by omega
  have hr' : n%p+1=p := by omega
  have hd := Nat.mod_add_div n p
  nlinarith

theorem index_record_lower {n k : ℕ} (hn : 0<n) (hk : 2≤k) (hu : k≤ index n) :
    k*nextPrime k ≤ n+1 := by
  have hs : (primeRange n).Nonempty := ⟨2, by simp [primeRange,Nat.prime_two]; omega⟩
  obtain ⟨p,hp,ht⟩ := Finset.exists_mem_eq_sup (primeRange n) hs (obstruction n)
  have hprime := (Finset.mem_filter.mp hp).2
  simp only [index,ht] at hu
  obtain ⟨hkp,hle⟩ := obstruction_record_lower hk hprime hu
  exact (Nat.mul_le_mul_left k (nextPrime_min hkp hprime)).trans hle

theorem obstruction_at_record {k p : ℕ} (hk : 2≤k) (hp : p.Prime) (hkp : k≤p) :
    obstruction (k*p-1) p = k-1 := by
  have hpos := hp.pos
  have hmul : 0<k*p := Nat.mul_pos (by omega) hpos
  have hkn : k*p-1 = (p-1)+p*(k-1) := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm p k]
    have := Nat.le_mul_of_pos_left p (by omega : 0<k)
    omega
  have hr : k*p-1 < p*p := lt_of_lt_of_le (by omega : k*p-1<k*p) (Nat.mul_le_mul_right _ hkp)
  rw [obstruction_two hp.two_le hr,hkn]
  simp [Nat.add_mul_div_left,Nat.mod_eq_of_lt (show p-1<p by omega),
    Nat.div_eq_of_lt (show p-1<p by omega),hp.pos]
  omega

/-- Exact first positive degree attaining every order. -/
theorem first_occurrence {k : ℕ} (hk : 0<k) :
    IsLeast {n : ℕ | 0<n ∧ integralIndex n = k} (k*nextPrime k - 1) := by
  obtain ⟨hkp,hp⟩ := nextPrime_spec k
  have hp2 := hp.two_le
  have hmul : 2≤k*nextPrime k := le_trans hp2 (Nat.le_mul_of_pos_left _ hk)
  have hn : 0<k*nextPrime k-1 := by omega
  by_cases hk1 : k=1
  · subst k
    have hp1 : nextPrime 1=2 := le_antisymm (nextPrime_min (by decide) Nat.prime_two) hp2
    rw [hp1]
    norm_num
    constructor
    · refine ⟨by decide,?_⟩
      rw [integralIndex_eq (by decide)]
      exact le_antisymm (index_le_self (by decide)) (index_positive 1)
    · intro n h; exact h.1
  · have hk2 : 2≤k := by omega
    constructor
    · refine ⟨hn,?_⟩
      rw [integralIndex_eq hn]
      have hmem : nextPrime k ∈ primeRange (k*nextPrime k-1) := by
        apply Finset.mem_filter.mpr
        have := Nat.le_mul_of_pos_left (nextPrime k) hk
        exact ⟨Finset.mem_range.mpr (by omega),hp⟩
      have hlo := Finset.le_sup (f:=obstruction (k*nextPrime k-1)) hmem
      have hob := obstruction_at_record hk2 hp hkp
      have hlow : k≤ index (k*nextPrime k-1) := by unfold index; omega
      apply le_antisymm ?_ hlow
      by_contra! hlarge
      have hbad := index_record_lower hn (k:=k+1) (by omega) hlarge
      have hnext := nextPrime_spec (k+1)
      have hmono : nextPrime k ≤ nextPrime (k+1) := nextPrime_min (by omega) hnext.2
      have hprod := Nat.mul_le_mul_left (k+1) hmono
      have hcontr := hprod.trans hbad
      rw [Nat.add_mul,Nat.one_mul] at hcontr
      omega
    · intro n h
      obtain ⟨hn',he⟩ := h
      have hle : k≤ index n := (he ▸ (integralIndex_eq hn')).le
      have := index_record_lower hn' hk2 hle
      omega

/-- A coarse consequence of the reciprocal-prime estimate in the accompanying
note. The inequalities use only naturals and have no Bernoulli terms. -/
def primeWindows : Prop := ∃ N : ℕ, ∀ n, N≤n → ∃ p, p.Prime ∧ n.sqrt < p ∧
  n.sqrt ≤ 2*(n/p) ∧ 4*(p-n%p) ≤ n.sqrt

theorem finite_fibers_of_prime_windows (h : primeWindows) :
    ∀ k : ℕ, Set.Finite {n : ℕ | 1≤n ∧ integralIndex n=k} := by
  obtain ⟨N,hN⟩ := h
  intro k
  apply (Set.finite_lt_nat (max N ((4*k+1)*(4*k+1)))).subset
  intro n hn
  obtain ⟨hn,he⟩ := hn
  change n < max N ((4*k+1)*(4*k+1))
  by_cases hsmall : n<N
  · exact hsmall.trans_le (le_max_left _ _)
  · obtain ⟨p,hp,h1,h2,h3⟩ := hN n (by omega)
    have hl := large_base_lower hp h1
    rw [← integralIndex_eq hn,he] at hl
    have hs : n.sqrt < 4*k+1 := by omega
    exact (Nat.sqrt_lt.mp hs).trans_le (le_max_right _ _)

end OMA.BernoulliIndex
