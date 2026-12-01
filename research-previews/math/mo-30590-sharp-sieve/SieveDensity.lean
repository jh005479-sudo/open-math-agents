import ExactRoughPatterns

namespace RoughPatterns
open RoughAtlas

/-- In every deeper sieve, checking only the specified 460 positions suffices.
Their survival already forces each other position in this block to have a prime
factor at most 113. -/
theorem exact_at_every_safe_translate {B x : ℕ} (large : 113 ≤ B) :
    (∀ a ∈ offsets.toFinset, Rough B (x+a)) ↔
    (∀ a ≤ 3242, Rough B (x+a) ↔ a ∈ offsets.toFinset) := by
  constructor
  · intro safe a small
    constructor
    · intro rough
      have safe113 : ∀ j ∈ offsets.toFinset, Rough 113 (x+j) :=
        fun j hj p pp le => safe j hj p pp (le.trans large)
      have rough113 : Rough 113 (x+a) := fun p pp le => rough p pp (le.trans large)
      obtain ⟨w,D,_,all⟩ := (exact_cutoff 113).mp le_rfl
      have reference (j : ℕ) (hj : j ≤ 3242) : Rough 113 (w+j) ↔ j∈offsets.toFinset := by
        simpa using (all 0 j hj).1
      have keeps (j : ℕ) (hj : j∈offsets.toFinset) : Rough 113 (w+j) :=
        (reference j (in_window j (List.mem_toFinset.mp hj))).mpr hj
      exact (reference a small).mp ((forced_mask 113 w le_rfl keeps a).mpr
        ((forced_mask 113 x le_rfl safe113 a).mp rough113))
    · exact safe a
  · intro pattern a ha
    exact (pattern a (in_window a (List.mem_toFinset.mp ha))).mpr ha

end RoughPatterns

namespace SieveDensity

theorem count_complete_periods (P : ℕ → Prop) [DecidablePred P] (m : ℕ)
    (period : ∀ n, P (n+m) ↔ P n) (k : ℕ) : Nat.count P (m*k)= k*Nat.count P m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.count_add',Nat.succ_mul]
    have same : Nat.count (fun n => P (n+m)) (m*k) = Nat.count P (m*k) := by
      apply Nat.le_antisymm
      · exact Nat.count_mono_left (fun n _ => (period n).mp)
      · exact Nat.count_mono_left (fun n _ => (period n).mpr)
    rw [same,ih]

theorem period_error (P : ℕ → Prop) [DecidablePred P] (m : ℕ) (pos : 0 < m)
    (period : ∀ n, P (n+m) ↔ P n) (n : ℕ) :
    abs ((m:ℝ)*Nat.count P n - (Nat.count P m:ℝ)*n) ≤ (m:ℝ)^2 := by
  let q := n/m
  let r := n%m
  have split : n=m*q+r := (Nat.div_add_mod n m).symm
  have rem : r < m := Nat.mod_lt n pos
  have decomp := Nat.count_add P (m*q) r
  rw [←split,count_complete_periods P m period] at decomp
  let t := Nat.count (fun k => P (m*q+k)) r
  have ht : t ≤ m := (Nat.count_le (fun k => P (m*q+k))).trans rem.le
  have hc : Nat.count P m ≤ m := Nat.count_le P
  have c1 : (Nat.count P n:ℝ)=(q:ℝ)*Nat.count P m+t := by exact_mod_cast decomp
  have c2 : (n:ℝ)=(m:ℝ)*q+r := by exact_mod_cast split
  have key : (m:ℝ)*Nat.count P n - (Nat.count P m:ℝ)*n = m*t-(Nat.count P m:ℝ)*r := by
    rw [c1,c2]; ring
  rw [key,abs_le]
  have low : (Nat.count P m:ℝ)*r ≤ (m:ℝ)*m := by exact_mod_cast Nat.mul_le_mul hc rem.le
  have hi : (m:ℝ)*t ≤ (m:ℝ)*m := by exact_mod_cast Nat.mul_le_mul_left m ht
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) t), mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.count P m)) (Nat.cast_nonneg (α:=ℝ) r)]

open Filter Topology

theorem periodic_density (P : ℕ → Prop) [DecidablePred P] (m : ℕ) (pos : 0 < m)
    (period : ∀ n, P (n+m) ↔ P n) :
    Tendsto (fun n : ℕ => (Nat.count P n : ℝ) / n) atTop (𝓝 ((Nat.count P m : ℝ)/m)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have tends : Tendsto (fun n : ℕ => (m:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ tends
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hm : (0:ℝ) < m := by exact_mod_cast pos
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.dist_eq, div_sub_div _ _ (ne_of_gt hn') (ne_of_gt hm), abs_div, abs_of_pos (mul_pos hn' hm)]
  apply (div_le_iff₀ (mul_pos hn' hm)).mpr
  have id : (m:ℝ)/n*(n*m)=(m:ℝ)^2 := by field_simp
  rw [id]
  simpa only [mul_comm] using period_error P m pos period n

end SieveDensity

namespace SieveDensity
open Filter Topology

/-- The density-zero input used when a periodic pattern is restricted to
intervals that contain no primes. -/
theorem prime_density_zero :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / n) atTop (𝓝 0) := by
  have upper := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have denom : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have tends : Tendsto (fun n : ℕ => (Real.log 4+1)/Real.log (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop denom
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ tends
  filter_upwards [upper,eventually_ge_atTop 2] with n h hn
  have pos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  simp only [Nat.floor_natCast] at h
  calc
    (Nat.primeCounting n : ℝ)/n ≤ ((Real.log 4+1)*n / Real.log n)/n := (div_le_div_iff_of_pos_right pos).mpr h
    _ = (Real.log 4+1)/Real.log n := by field_simp

end SieveDensity

namespace SieveDensity

/-- A translation surviving a single prime on every requested offset. -/
def Keeps (S : Finset ℕ) (p x : ℕ) : Prop := ∀ a∈S, ¬p ∣ x+a
instance (S : Finset ℕ) (p x : ℕ) : Decidable (Keeps S p x) := by unfold Keeps; infer_instance

def Safe (S : Finset ℕ) (B x : ℕ) : Prop := ∀ p ∈ B.primesLE, Keeps S p x
instance (S : Finset ℕ) (B x : ℕ) : Decidable (Safe S B x) := by unfold Safe; infer_instance

def choices (S : Finset ℕ) (p : ℕ) := (Finset.range p).filter (Keeps S p)

private theorem keeps_congr {S : Finset ℕ} {p x y : ℕ} (h : x ≡ y [MOD p]) :
    Keeps S p x ↔ Keeps S p y := by
  unfold Keeps
  exact forall_congr' fun a => forall_congr' fun _ => not_congr ((h.add_right a).dvd_iff (dvd_refl p))

theorem safe_period (S : Finset ℕ) (B n : ℕ) : Safe S B (n+primorial B) ↔ Safe S B n := by
  unfold Safe
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply keeps_congr
  apply Nat.add_modEq_left_iff.mpr
  exact (Nat.prime_of_mem_primesLE hp).dvd_primorial_iff.mpr (Nat.mem_primesLE.mp hp).1

/-- The number of admissible translations over one period, with no
assumptions on the pattern. Even an obstructed pattern is counted correctly. -/
theorem count_residue_choices (S : Finset ℕ) (B : ℕ) :
    Nat.count (Safe S B) (primorial B) = ∏ p ∈ B.primesLE, (choices S p).card := by
  classical
  let A := (Finset.range (primorial B)).filter (Safe S B)
  let space := (p : ↥B.primesLE) → ↥(choices S p.val)
  let project : ↥A → space := fun x p =>
    ⟨x.val % p.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.prime_of_mem_primesLE p.property).pos),
      (keeps_congr (Nat.mod_modEq x.val p.val)).mpr ((Finset.mem_filter.mp x.property).2 p.val p.property)⟩⟩
  have inj : Function.Injective project := by
    intro x y eq
    apply Subtype.ext
    apply Nat.ModEq.eq_of_lt_of_lt _ (Finset.mem_range.mp (Finset.mem_filter.mp x.property).1) (Finset.mem_range.mp (Finset.mem_filter.mp y.property).1)
    exact (RoughPatterns.agree_on_primorial B x.val y.val).mpr (fun p prime le =>
      congrArg Subtype.val (congrFun eq ⟨p,Nat.mem_primesLE.mpr ⟨le,prime⟩⟩))
  have surj : Function.Surjective project := by
    intro y
    let r (p : ℕ) := if hp : p ∈ B.primesLE then (y ⟨p,hp⟩).val else 0
    have nz (p : ℕ) (hp : p∈B.primesLE) : id p ≠ 0 := (Nat.prime_of_mem_primesLE hp).ne_zero
    have co : Set.Pairwise (B.primesLE : Set ℕ) (fun i j => Nat.Coprime (id i) (id j)) :=
      fun i hi j hj ne => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hi) (Nat.prime_of_mem_primesLE hj)).mpr ne
    let v := Nat.chineseRemainderOfFinset r id B.primesLE nz co
    have lt : v.val < primorial B := Nat.chineseRemainderOfFinset_lt_prod r id nz co
    have same (p : ℕ) (hp : p∈B.primesLE) : v.val ≡ (y ⟨p,hp⟩).val [MOD p] := by
      simpa only [r,dif_pos hp,id_eq] using v.property p hp
    have good : Safe S B v.val := fun p hp => (keeps_congr (same p hp)).mpr (Finset.mem_filter.mp (y ⟨p,hp⟩).property).2
    refine ⟨⟨v.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,good⟩⟩,?_⟩
    funext p
    apply Subtype.ext
    have h := same p p.property
    change v.val%p.val = (y p).val
    change v.val%p.val = (y p).val%p.val at h
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp (y p).property).1)] at h
  rw [Nat.count_eq_card_filter_range]
  change A.card = _
  rw [← Fintype.card_coe, Fintype.card_congr (Equiv.ofBijective project ⟨inj,surj⟩)]
  change Fintype.card ((p : ↥B.primesLE) → ↥(choices S p.val)) = _
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe]
  exact Finset.prod_attach B.primesLE (fun p => (choices S p).card)

/-- Count distinct forbidden translation residues. Negation carries these
bijectively to the residues occupied by the offsets themselves. -/
def excludedCount (S : Finset ℕ) (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun x => ¬Keeps S p x)).card

theorem choices_card (S : Finset ℕ) (p : ℕ) :
    (choices S p).card = p - excludedCount S p := by
  have total := Finset.card_filter_add_card_filter_not (s:=Finset.range p) (Keeps S p)
  change (choices S p).card + excludedCount S p = (Finset.range p).card at total
  rw [Finset.card_range] at total
  omega

theorem safe_count_product (S : Finset ℕ) (B : ℕ) :
    Nat.count (Safe S B) (primorial B) = ∏ p ∈ B.primesLE, (p-excludedCount S p) := by
  simp only [count_residue_choices,choices_card]

end SieveDensity

namespace SieveDensity
open Filter Topology

/-- Every integer in the indicated block is composite. -/
def CompositeBlock (W x : ℕ) : Prop :=
  2 ≤ x ∧ ∀ j ∈ Finset.range (W+1), ¬(x+j).Prime

instance (W x : ℕ) : Decidable (CompositeBlock W x) := by unfold CompositeBlock; infer_instance

private theorem count_shifted_primes (n W j : ℕ) (hj : j ≤ W) :
    Nat.count (fun x => (x+j).Prime) n ≤ Nat.primeCounting (n+W) := by
  have split := Nat.count_add' Nat.Prime n j
  have h := Nat.count_monotone Nat.Prime (show n+j ≤ n+W+1 by omega)
  change _ ≤ Nat.count Nat.Prime (n+W+1)
  omega

theorem discard_estimate (P : ℕ → Prop) [DecidablePred P] (W n : ℕ) :
    Nat.count P n ≤ Nat.count (fun x => P x ∧ CompositeBlock W x) n + 2 +
      (W+1)*Nat.primeCounting (n+W) := by
  classical
  let keep := (Finset.range n).filter (fun x => P x ∧ CompositeBlock W x)
  let window := Finset.range (W+1)
  let hits (j : ℕ) := (Finset.range n).filter (fun x => (x+j).Prime)
  have cover : (Finset.range n).filter P ⊆ (keep ∪ Finset.range 2) ∪ window.biUnion hits := by
    intro x hx
    obtain ⟨small,px⟩ := Finset.mem_filter.mp hx
    by_cases lb : 2 ≤ x
    · by_cases no : ∀ j ∈ window, ¬(x+j).Prime
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨small,px,lb,no⟩))
      · push Not at no
        obtain ⟨j,hj,hit⟩ := no
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨small,hit⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_range.mpr (by omega)))
  have bound : (window.biUnion hits).card ≤ window.card*Nat.primeCounting (n+W) := by
    apply Finset.card_biUnion_le_card_mul
    intro j hj
    change ((Finset.range n).filter (fun x => (x+j).Prime)).card ≤ _
    rw [←Nat.count_eq_card_filter_range]
    exact count_shifted_primes n W j (by have h := Finset.mem_range.mp hj; omega)
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  have h := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have u := Finset.card_union_le keep (Finset.range 2)
  rw [show window.card = W+1 by simp [window]] at bound
  simp only [Finset.card_range] at u
  change _ ≤ keep.card+2+_
  exact h.trans (Nat.add_le_add u bound)

/-- Removing translates that meet a prime, zero or one leaves the density
of an arbitrary set of starts unchanged whenever that density exists. -/
theorem discard_primes (P : ℕ → Prop) [DecidablePred P] (W : ℕ) {d : ℝ}
    (lim : Tendsto (fun n : ℕ => (Nat.count P n:ℝ)/n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (Nat.count (fun x => P x ∧ CompositeBlock W x) n:ℝ)/n) atTop (𝓝 d) := by
  have scale : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have half := prime_density_zero.comp scale
  have vanish : Tendsto (fun n : ℕ => (Nat.primeCounting (2*n):ℝ)/n) atTop (𝓝 0) := by
    have twice := half.const_mul (2:ℝ)
    rw [mul_zero] at twice
    apply twice.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have two : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lower := (lim.sub two).sub (vanish.const_mul ((W+1:ℕ):ℝ))
  rw [sub_zero,mul_zero,sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower lim
  · filter_upwards [eventually_ge_atTop W,eventually_ge_atTop 1] with n hw hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have count := discard_estimate P W n
    have primes : Nat.primeCounting (n+W) ≤ Nat.primeCounting (2*n) :=
      Nat.count_monotone Nat.Prime (show n+W+1 ≤ 2*n+1 by omega)
    have bound := count.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (W+1) primes) _)
    have upper : (Nat.count P n:ℝ) ≤ (Nat.count (fun x => P x ∧ CompositeBlock W x) n:ℝ)+2+((W+1:ℕ):ℝ)*Nat.primeCounting (2*n) := by exact_mod_cast bound
    change (Nat.count P n:ℝ)/n-2/n-((W+1:ℕ):ℝ)*((Nat.primeCounting (2*n):ℝ)/n) ≤ _
    field_simp
    linarith
  · exact Eventually.of_forall fun n => by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (Nat.count_mono_left (n:=n) (p:=fun x => P x ∧ CompositeBlock W x) (q:=P) (fun _ _ h => h.1))

end SieveDensity

namespace SieveDensity
open RoughPatterns

/-- Distinct rough composite positions need different prime factors once
the cutoff is at least the width. All those least factors lie in the
short interval from the cutoff to the square root of the right endpoint. -/
theorem moving_cutoff_bound {S : Finset ℕ} {x W B : ℕ}
    (ne : S.Nonempty) (lb : 2 ≤ x) (window : ∀ a∈S, a ≤ W) (depth : W ≤ B)
    (rough : ∀ a∈S, Rough B (x+a)) (comp : ∀ a∈S, ¬(x+a).Prime) :
    B.primeCounting + S.card ≤ (x+W).sqrt.primeCounting := by
  let f (a : ℕ) := (x+a).minFac
  have prime (a : ℕ) : (f a).Prime := Nat.minFac_prime (by omega : x+a ≠ 1)
  have divides (a : ℕ) : f a ∣ x+a := Nat.minFac_dvd _
  have big (a : ℕ) (ha : a∈S) : B < f a := by
    by_contra! le
    exact rough a ha _ (prime a) le (divides a)
  have small (a : ℕ) (ha : a∈S) : f a ≤ (x+W).sqrt :=
    Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega : 0 < x+a) (comp a ha)).trans
      (Nat.add_le_add_left (window a ha) _))
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb eq
    have h1 : x+a ≡ 0 [MOD f a] := Nat.modEq_zero_iff_dvd.mpr (divides a)
    have h2 : x+b ≡ 0 [MOD f a] := Nat.modEq_zero_iff_dvd.mpr (eq ▸ divides b)
    have h := (h1.trans h2.symm).add_left_cancel' x
    exact h.eq_of_lt_of_lt ((window a ha).trans_lt (depth.trans_lt (big a ha))) ((window b hb).trans_lt (depth.trans_lt (big a ha)))
  obtain ⟨a,ha⟩ := ne
  have ordered : B ≤ (x+W).sqrt := (big a ha).le.trans (small a ha)
  have dis : Disjoint B.primesLE (S.image f) := by
    apply Finset.disjoint_left.mpr
    intro p hp hit
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hit
    exact (Nat.not_le.mpr (big j hj)) (Nat.mem_primesLE.mp hp).1
  have sub : B.primesLE ∪ S.image f ⊆ (x+W).sqrt.primesLE := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.primesLE_mono ordered h
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_primesLE.mpr ⟨small j hj,prime j⟩
  have h := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn inj,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at h

end SieveDensity

namespace SieveDensity
open RoughPatterns RoughAtlas Filter Topology

/-- For every position in the full window, being coprime to the primorial
agrees with membership in Engelsma's list of offsets. -/
def Pattern (B x : ℕ) : Prop := ∀ a ∈ Finset.range 3243,
  (x+a).Coprime (primorial B) ↔ a ∈ offsets.toFinset

instance (B x : ℕ) : Decidable (Pattern B x) := by unfold Pattern; infer_instance

private theorem rough_iff {B n : ℕ} : Rough B n ↔ n.Coprime (primorial B) := by
  constructor
  · intro h
    by_contra nc
    obtain ⟨p,hp,hit,dvd⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    exact h p hp (hp.dvd_primorial_iff.mp dvd) hit
  · intro h p hp le hit
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hit,hp.dvd_primorial_iff.mpr le⟩) h

private theorem pattern_rough (B x : ℕ) :
    Pattern B x ↔ ∀ a ≤ 3242, Rough B (x+a) ↔ a∈offsets.toFinset := by
  unfold Pattern
  simp only [Finset.mem_range,rough_iff]
  exact forall_congr' fun a => imp_congr_left (by omega)

private theorem safe_rough (S : Finset ℕ) (B x : ℕ) :
    Safe S B x ↔ ∀ a∈S, Rough B (x+a) := by
  constructor
  · intro h a ha p hp le
    exact h p (Nat.mem_primesLE.mpr ⟨le,hp⟩) a ha
  · intro h p hp a ha
    exact h a ha p (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1

theorem pattern_iff_safe {B x : ℕ} (large : 113 ≤ B) :
    Pattern B x ↔ Safe offsets.toFinset B x :=
  (pattern_rough B x).trans ((exact_at_every_safe_translate large).symm.trans (safe_rough _ B x).symm)

private theorem count_iff (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (same : ∀ x, P x ↔ Q x) (n : ℕ) : Nat.count P n = Nat.count Q n :=
  Nat.le_antisymm (Nat.count_mono_left (fun x _ => (same x).mp)) (Nat.count_mono_left (fun x _ => (same x).mpr))

noncomputable def proportion (B : ℕ) : ℝ :=
  if 113 ≤ B then ((∏ p ∈ B.primesLE, (p-excludedCount offsets.toFinset p) : ℕ) : ℝ)/(primorial B) else 0

theorem exact_pattern_density (B : ℕ) : Tendsto (fun n : ℕ => (Nat.count (Pattern B) n:ℝ)/n) atTop (𝓝 (proportion B)) := by
  by_cases large : 113 ≤ B
  · have limit := periodic_density (Safe offsets.toFinset B) (primorial B) (primorial_pos _) (safe_period _ B)
    rw [safe_count_product] at limit
    simp only [proportion,if_pos large,count_iff (Pattern B) (Safe offsets.toFinset B) (fun _ => pattern_iff_safe large)]
    exact limit
  · have impossible (x : ℕ) : ¬ Pattern B x := fun h => large (depth_necessary B x ((pattern_rough B x).mp h))
    have empty (n : ℕ) : Nat.count (Pattern B) n = 0 := by
      rw [Nat.count_eq_card_filter_range]
      simp [Finset.filter_false_of_mem (fun x (_ : x∈Finset.range n) => impossible x)]
    simp only [empty,Nat.cast_zero,zero_div,proportion,if_neg large]
    exact tendsto_const_nhds

/-- The exact sieve mask has the same density on blocks made exclusively of
composite integers, for every finite cutoff. -/
theorem exact_composite_density (B : ℕ) :
    Tendsto (fun n : ℕ => (Nat.count (fun x => Pattern B x ∧ CompositeBlock 3242 x) n:ℝ)/n) atTop (𝓝 (proportion B)) :=
  discard_primes (Pattern B) 3242 (exact_pattern_density B)

theorem proportion_pos_iff (B : ℕ) : 0 < proportion B ↔ 113 ≤ B := by
  by_cases h : 113 ≤ B
  · refine ⟨fun _ => h,fun _ => ?_⟩
    rw [proportion,if_pos h]
    apply div_pos _ (by exact_mod_cast primorial_pos B)
    apply Nat.cast_pos.mpr
    apply Finset.prod_pos
    intro p hp
    rw [←choices_card,Finset.card_pos]
    obtain ⟨r,keep⟩ := admissible_460 p (Nat.prime_of_mem_primesLE hp)
    refine ⟨r%p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.prime_of_mem_primesLE hp).pos),?_⟩⟩
    exact (keeps_congr (Nat.mod_modEq r p)).mpr keep
  · simp [proportion,h]

private theorem single_class {m : ℕ} (hm : 0 < m) (r : ℕ) :
    Nat.count (fun x => x ≡ r [MOD m]) m = 1 := by
  rw [Nat.count_eq_card_filter_range]
  have h : (Finset.range m).filter (fun x => x ≡ r [MOD m]) = {r%m} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    constructor
    · rintro ⟨lt,eq⟩
      change x%m=r%m at eq
      rwa [Nat.mod_eq_of_lt lt] at eq
    · rintro rfl
      exact ⟨Nat.mod_lt _ hm,Nat.mod_modEq _ _⟩
  rw [h,Finset.card_singleton]

theorem threshold_proportion : proportion 113 = 1/(31610054640417607788145206291543662493274686990 : ℝ) := by
  have count := count_iff (Safe offsets.toFinset 113) (fun x => x ≡ start [MOD primorial 113])
    (fun x => (safe_rough _ 113 x).trans (only_translation 113 x (by decide))) (primorial 113)
  rw [single_class (primorial_pos _)] at count
  have modulus : primorial 113 = 31610054640417607788145206291543662493274686990 := by decide +kernel
  unfold proportion
  rw [if_pos le_rfl,←safe_count_product,count,modulus]
  norm_num

/-- For a cutoff at least the diameter, the square-root window must contain
460 distinct primes strictly beyond the cutoff. -/
theorem moving_cutoff_460 {B x : ℕ} (hB : 3242 ≤ B) (mask : Pattern B x)
    (composite : CompositeBlock 3242 x) :
    B.primeCounting + 460 ≤ (x+3242).sqrt.primeCounting := by
  have kept := (safe_rough _ B x).mp ((pattern_iff_safe (by omega)).mp mask)
  have result := moving_cutoff_bound (S:=offsets.toFinset) (x:=x) (W:=3242) (B:=B)
    (Finset.card_pos.mp (by rw [card_offsets]; decide)) composite.1
    (fun a ha => in_window a (List.mem_toFinset.mp ha)) hB kept
    (fun a ha => composite.2 a (Finset.mem_range.mpr (by have h := in_window a (List.mem_toFinset.mp ha); omega)))
  rwa [card_offsets] at result

end SieveDensity

namespace SieveDensity
open RoughAtlas RoughPatterns

/-- Number of starts in one full primorial period that preserve all 460 sites. -/
def multiplicity (B : ℕ) : ℕ := Nat.count (Safe offsets.toFinset B) (primorial B)

private theorem choices_nonempty {p : ℕ} (hp : p.Prime) : (choices offsets.toFinset p).Nonempty := by
  obtain ⟨r,keep⟩ := admissible_460 p hp
  exact ⟨r%p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos),
    (keeps_congr (Nat.mod_modEq r p)).mpr keep⟩⟩

private theorem step (B : ℕ) : multiplicity (B+1) =
    multiplicity B * (if (B+1).Prime then (choices offsets.toFinset (B+1)).card else 1) := by
  unfold multiplicity
  rw [count_residue_choices,count_residue_choices,Nat.primesLE_succ]
  by_cases h : (B+1).Prime
  · rw [if_pos h,if_pos h,Finset.prod_insert (Nat.notMem_primesLE B),Nat.mul_comm]
  · rw [if_neg h,if_neg h,Nat.mul_one]

theorem multiplicity_mono : Monotone multiplicity := monotone_nat_of_le_succ fun B => by
  rw [step]
  apply Nat.le_mul_of_pos_right
  split_ifs with hp
  · exact Finset.card_pos.mpr (choices_nonempty hp)
  · decide

/-- Using the list avoids building large finite sets inside the arithmetic
certificate. The conversion to the mathematical predicate is proved below. -/
private def fast (p x : ℕ) := offsets.all (fun a => (x+a)%p != 0)

private theorem as_list (p : ℕ) :
    choices offsets.toFinset p = (Finset.range p).filter (fun x => fast p x = true) := by
  apply Finset.filter_congr
  intro x _
  change Keeps offsets.toFinset p x ↔ offsets.all (fun a => (x+a)%p != 0)=true
  rw [List.all_eq_true]
  constructor
  · intro keep a ha
    have no := keep a (List.mem_toFinset.mpr ha)
    simpa using (fun z => no (Nat.dvd_of_mod_eq_zero z) : (x+a)%p ≠ 0)
  · intro good a ha d
    have e := good a (List.mem_toFinset.mp ha)
    simp [Nat.mod_eq_zero_of_dvd d] at e

set_option maxRecDepth 12000 in
private theorem choices_127 : choices offsets.toFinset 127 = {64} := by
  rw [as_list]; decide +kernel

set_option maxRecDepth 12000 in
private theorem choices_131 : choices offsets.toFinset 131 = {66} := by
  rw [as_list]; decide +kernel

set_option maxRecDepth 12000 in
theorem choices_137 : choices offsets.toFinset 137 = {1,97} := by
  rw [as_list]; decide +kernel

private theorem single_at_113 : multiplicity 113=1 := by
  have h := count_iff (Safe offsets.toFinset 113) (fun x => x ≡ start [MOD primorial 113])
    (fun x => (safe_rough _ 113 x).trans (only_translation 113 x le_rfl)) (primorial 113)
  exact h.trans (single_class (primorial_pos _) _)

theorem single_through_136 (B : ℕ) (lo : 113 ≤ B) (hi : B ≤ 136) : multiplicity B=1 := by
  induction B,lo using Nat.le_induction with
  | base => exact single_at_113
  | succ b hb ih =>
    rw [step,ih (by omega),Nat.one_mul]
    split_ifs with pp
    · have small : ∀ n : Fin 137, 114 ≤ n.val → n.val.Prime → n.val=127 ∨ n.val=131 := by decide +kernel
      have classified : b+1=127 ∨ b+1=131 :=
        small ⟨b+1,by omega⟩ (show 114 ≤ b+1 by omega) pp
      rcases classified with eq | eq
      · rw [eq,choices_127,Finset.card_singleton]
      · rw [eq,choices_131,Finset.card_singleton]
    · rfl

theorem first_double : multiplicity 137=2 := by
  rw [show (137:ℕ)=136+1 by decide,step,single_through_136 136 (by decide) le_rfl]
  norm_num [choices_137]

theorem two_classes_iff (B : ℕ) : 2 ≤ multiplicity B ↔ 137 ≤ B := by
  constructor
  · intro two
    by_contra! small
    have top := multiplicity_mono (show B ≤ 136 by omega)
    rw [single_through_136 136 (by decide) le_rfl] at top
    omega
  · intro h
    exact first_double ▸ multiplicity_mono h

end SieveDensity

namespace SieveDensity
open RoughAtlas RoughPatterns

private def opposite (p a : ℕ) := if a=0 then 0 else p-a

private theorem opposite_lt {p a : ℕ} (ha : a<p) : opposite p a < p := by
  unfold opposite
  split <;> omega

private theorem opposite_hit {p a : ℕ} (ha : a<p) : p ∣ opposite p a+a := by
  unfold opposite
  split_ifs with h
  · simp [h]
  · rw [Nat.sub_add_cancel ha.le]

private theorem unique_hit {p x a : ℕ} (hx : x<p) (ha : a<p) (d : p ∣ x+a) :
    x=opposite p a := by
  have eq : x+a ≡ opposite p a+a [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr d).trans (Nat.modEq_zero_iff_dvd.mpr (opposite_hit ha)).symm
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' a eq) hx (opposite_lt ha)

theorem excluded_count_large (S : Finset ℕ) (p : ℕ) (size : ∀ a∈S, a<p) :
    excludedCount S p = S.card := by
  have eq : (Finset.range p).filter (fun x => ¬ Keeps S p x) = S.image (opposite p) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
    constructor
    · rintro ⟨hx,fail⟩
      unfold Keeps at fail
      push Not at fail
      obtain ⟨a,ha,d⟩ := fail
      exact ⟨a,ha,(unique_hit hx (size a ha) d).symm⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨opposite_lt (size a ha),fun good => good a ha (opposite_hit (size a ha))⟩
  rw [excludedCount,eq]
  apply Finset.card_image_of_injOn
  intro a ha b hb same
  have a_small := size a ha
  have b_small := size b hb
  unfold opposite at same
  split_ifs at same <;> omega

theorem excluded_count_stabilizes (p : ℕ) (hp : 3242<p) : excludedCount offsets.toFinset p=460 :=
  (excluded_count_large _ _ (fun a ha => (in_window a (List.mem_toFinset.mp ha)).trans_lt hp)).trans card_offsets

end SieveDensity

namespace SieveDensity
open RoughAtlas RoughPatterns

/-- The unfinished period costs at most one count per allowed residue. -/
theorem period_residue_error (P : ℕ → Prop) [DecidablePred P] (m : ℕ) (positive : 0 < m)
    (period : ∀ x, P (x+m) ↔ P x) (N : ℕ) :
    |(m:ℝ)*Nat.count P N-(N:ℝ)*Nat.count P m| ≤ (m:ℝ)*Nat.count P m := by
  let q := N/m
  have lo : m*q ≤ N := Nat.mul_div_le N m
  have hi : N ≤ m*(q+1) := by
    have h := Nat.div_add_mod N m
    have r := Nat.mod_lt N positive
    change N ≤ m*(N/m+1)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have left := Nat.count_monotone P lo
  have right := Nat.count_monotone P hi
  rw [count_complete_periods P m period q] at left
  rw [count_complete_periods P m period (q+1)] at right
  let C := Nat.count P m
  let U := Nat.count P N
  have loN : (m:ℝ)*q ≤ N := by exact_mod_cast lo
  have hiN : (N:ℝ) ≤ m*(q+1:ℝ) := by exact_mod_cast hi
  have loU : (q:ℝ)*C ≤ (U:ℝ) := by exact_mod_cast left
  have hiU : (U:ℝ) ≤ (q+1:ℝ)*C := by exact_mod_cast right
  have m0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have c0 : 0 ≤ (C:ℝ) := Nat.cast_nonneg _
  change |(m:ℝ)*U-N*C| ≤ m*C
  rw [abs_le]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left loU m0,mul_le_mul_of_nonneg_right hiN c0]
  · nlinarith only [mul_le_mul_of_nonneg_left hiU m0,mul_le_mul_of_nonneg_right loN c0]

/-- A uniform finite-window estimate, including all retained starts whose block has no primes. -/
theorem all_composite_count_error (B N : ℕ) (h : 113≤B) :
    |(Nat.count (fun x => Pattern B x ∧ CompositeBlock 3242 x) N:ℝ)-(N:ℝ)*proportion B| ≤
      (multiplicity B:ℝ)+2+3243*(Nat.primeCounting (N+3242):ℝ) := by
  let P := Pattern B
  let C := Nat.count (fun x => Pattern B x ∧ CompositeBlock 3242 x) N
  let M := primorial B
  let T := multiplicity B
  have mpos : 0 < (M:ℝ) := by exact_mod_cast primorial_pos B
  have count (n : ℕ) := count_iff P (Safe offsets.toFinset B) (fun x => pattern_iff_safe h) n
  have estimate := period_residue_error (Safe offsets.toFinset B) M (primorial_pos B) (safe_period _ B) N
  rw [←count N] at estimate
  change |(M:ℝ)*Nat.count P N-N*T| ≤ (M:ℝ)*T at estimate
  have value : proportion B = (T:ℝ)/M := by
    rw [proportion,if_pos h,←safe_count_product]; rfl
  have interval : |(Nat.count P N:ℝ)-N*proportion B| ≤ T := by
    rw [value]
    apply (mul_le_mul_iff_right₀ mpos).mp
    calc
      (M:ℝ)*|(Nat.count P N:ℝ)-N*((T:ℝ)/M)| = |(M:ℝ)*(Nat.count P N-N*((T:ℝ)/M))| := by rw [abs_mul,abs_of_pos mpos]
      _ = |(M:ℝ)*Nat.count P N-N*T| := by congr 1; field_simp
      _ ≤ _ := estimate
  have no_more : C ≤ Nat.count P N := Nat.count_mono_left (fun _ _ satisfied => satisfied.1)
  have excess := discard_estimate P 3242 N
  have top : (C:ℝ) ≤ Nat.count P N := by exact_mod_cast no_more
  have bot : (Nat.count P N:ℝ) ≤ C+2+3243*(Nat.primeCounting (N+3242):ℝ) := by exact_mod_cast excess
  change |(C:ℝ)-N*proportion B| ≤ _
  rw [abs_le] at interval ⊢
  change _ ≤ _ ∧ _ ≤ (T:ℝ)+2+3243*(Nat.primeCounting (N+3242):ℝ)
  constructor <;> linarith [interval.1,interval.2,Nat.cast_nonneg (α:=ℝ) (Nat.primeCounting (N+3242))]

end SieveDensity
