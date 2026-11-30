import OMAStatements.S_mo_396438

/-!
# Cantor bounds and division runs in a divide-or-reflect sequence

Alkan asks whether each positive integer occurs infinitely often in a sequence that alternates between division and reflection. Fix a divisor d=i+1≥2, start with a(1)=1, and form a(n+1) by dividing a(n) by d when possible and otherwise taking n+1−a(n). The registered conjecture remains open. This reduction proves that it is equivalent to the simpler assertion that every positive integer appears at least once. A visit to d^k m leads to m exactly k steps later. Equivalently, for every c not divisible by d, the sequence must enter division runs at values d^e c with arbitrarily large exponents e. The latter condition involves only arrivals at the beginning of division runs.

There is also a restriction on the graph at all scales. Let C_d be the Cantor set obtained from [0,1] by keeping the two outer subintervals of relative length 1/d at each stage. For each n there is a point z of C_d with |a(n)−nz|≤2i+6. Consequently all subsequential limits of a(n)/n lie in C_d, a set of Lebesgue measure zero for d≥3. When d=3 the Lean proof identifies C_d with Mathlib's standard middle-thirds Cantor set. The inclusion allows a proper subset of the Cantor set as the actual accumulation set.

Starting at any positive index n, scanning two interlaced consecutive runs for at most 2i further steps determines the next divisible value and its following quotient. There is an index t between n and n+2i+floor(log_d(n+2i))+1 where a(t)/t≥d/(d+1). At each such peak past index 1 the preceding value is t−a(t). Each fixed diagonal n−a(n)=m with d dividing m disappears past n=2m+1. For other m its infinite occurrence is equivalent to recurrence of m.

Credit to Alkan for the [MathOverflow problem](https://mathoverflow.net/questions/396438), to Andrea Marino for pointing out the two interlaced progressions between divisions in [the source discussion](https://mathoverflow.net/questions/396438#comment1016602_396438), and to @datdzrgb for the Lean statement. @hkvst's earlier desk note gives the exact return-map formula and analyzes its branches. @goncalomsdias discusses powers at reflection entries. The Cantor bound, measure and limiting results, logarithmic excursion window and recurrence equivalences are proved here against the registered recurrence.
-/

namespace OMA.DivideReflect

open OMA.S_mo_396438

theorem step {n : ℕ} (hn : 0<n) (i : ℕ) :
    a i (n+1) = if i+1 ∣ a i n then a i n / (i+1) else n+1-a i n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

theorem bounds (i n : ℕ) (hn : 0<n) : 0<a i n ∧ a i n≤n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n;simp [a]
    · obtain ⟨pos,le⟩ := ih (by omega)
      rw [step (by omega : 0<n)]
      split_ifs with div
      · exact ⟨Nat.div_pos (Nat.le_of_dvd pos div) (by omega),by
          have := Nat.div_le_self (a i n) (i+1);omega⟩
      · omega

theorem reflected_pair (i n : ℕ) (hn : 0<n)
    (h : ¬ i+1 ∣ a i n) (h' : ¬ i+1 ∣ a i (n+1)) :
    a i (n+2)=a i n+1 := by
  have cap := (bounds i n hn).2
  rw [show n+2=n+1+1 by omega,step (by omega : 0<n+1),if_neg h',step hn,if_neg h]
  omega

theorem even_track (i n j : ℕ) (hn : 0<n)
    (empty : ∀ k<2*j, ¬ i+1 ∣ a i (n+k)) : a i (n+2*j)=a i n+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have first := ih (fun k hk => empty k (by omega))
    have x := empty (2*j) (by omega)
    have y := empty (2*j+1) (by omega)
    rw [show n+2*(j+1)=(n+2*j)+2 by omega,reflected_pair i _ (by omega) x (by simpa [Nat.add_assoc] using y),first,Nat.add_assoc]

theorem division_in_window (i n : ℕ) (hn : 0<n) :
    ∃ k≤2*i, i+1 ∣ a i (n+k) := by
  by_contra! no
  let d := i+1
  let j := (d-a i n%d)%d
  have hj : j < d := Nat.mod_lt _ (by dsimp [d];omega)
  have eq := even_track i n j hn (fun k hk => no k (by dsimp [d] at hj;omega))
  apply no (2*j) (by dsimp [d] at hj;omega)
  rw [eq]
  change d ∣ a i n+j
  apply Nat.dvd_of_mod_eq_zero
  dsimp [j]
  rw [Nat.add_mod, Nat.mod_mod]
  have small := Nat.mod_lt (a i n) (by dsimp [d];omega : 0<d)
  by_cases zero : a i n%d=0
  · simp [zero]
  · rw [Nat.mod_eq_of_lt (by omega : d-a i n%d<d)]
    have e : a i n%d + (d-a i n%d) = d := by omega
    simp [e]

theorem cascade (i n k m : ℕ) (hn : 0<n) (eq : a i n = (i+1)^k*m) :
    a i (n+k) = m := by
  induction k generalizing n with
  | zero => simpa using eq
  | succ k ih =>
    have prod : a i n=(i+1)*((i+1)^k*m) := by rw [eq,pow_succ];ring
    have div : i+1 ∣ a i n := ⟨_,prod⟩
    have next : a i (n+1)=(i+1)^k*m := by rw [step hn,if_pos div,prod,Nat.mul_div_cancel_left _ (by omega)]
    exact (show n+(k+1)=(n+1)+k by omega) ▸ ih (n+1) (by omega) next

end OMA.DivideReflect

namespace OMA.DivideReflect
open OMA.S_mo_396438

private def age (i : ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => if i+1 ∣ a i n then 0 else age i n+1

theorem age_history (i n : ℕ) : age i n ≤ n-1 ∧
    ∀ k<age i n, ¬ i+1 ∣ a i (n-1-k) := by
  induction n with
  | zero => simp [age]
  | succ n ih =>
    rw [age]
    split_ifs with h
    · simp
    · have hn : n≠0 := by rintro rfl;simp [a] at h
      constructor
      · omega
      · intro k hk
        cases k with
        | zero => simpa using h
        | succ k =>
          have prev := ih.2 k (by omega)
          rwa [show n+1-1-(k+1)=n-1-k by omega]

theorem age_bound (i n : ℕ) : age i n ≤ 2*i+1 := by
  by_contra! h
  obtain ⟨cap,absent⟩ := age_history i n
  obtain ⟨t,ht,yes⟩ := division_in_window i (n-age i n) (by omega)
  let k := age i n-1-t
  have hk : k<age i n := by dsimp [k];omega
  have eq : n-1-k=n-age i n+t := by dsimp [k];omega
  exact absent k hk (eq.symm ▸ yes)

end OMA.DivideReflect

namespace OMA.DivideReflect
open OMA.S_mo_396438

/-- Track the orbit in any set closed under the two normalized moves. -/
theorem shadow (i : ℕ) (hi : 1 ≤ i) (S : Set ℝ) (start : (0:ℝ)∈S)
    (reflect : ∀ z∈S, 1-z∈S) (divide : ∀ z∈S, z/(i+1)∈S) (n : ℕ) :
    ∃ z∈S, z∈Set.Icc (0:ℝ) 1 ∧ |(a i n:ℝ)-(n:ℝ)*z| ≤ 5+age i n := by
  induction n with
  | zero => exact ⟨0,start,by norm_num,by simp [a,age]⟩
  | succ n ih =>
    by_cases zero : n=0
    · subst n
      refine ⟨1,by simpa using reflect 0 start,by norm_num,by simp [a,age]⟩
    obtain ⟨z,hz,⟨lo,up⟩,err⟩ := ih
    have hn : 0<n := by omega
    have hd : 0<(i:ℝ)+1 := by positivity
    have di : 1≤(i:ℝ) := by exact_mod_cast hi
    have az : |z|≤1 := by rwa [abs_of_nonneg lo]
    by_cases dvd : i+1 ∣ a i n
    · have exactD := Nat.div_mul_cancel dvd
      have eq : (a i (n+1):ℝ)*((i:ℝ)+1)=(a i n:ℝ) := by
        rw [step hn,if_pos dvd];exact_mod_cast exactD
      have d : (a i (n+1):ℝ)=(a i n:ℝ)/((i:ℝ)+1) := (eq_div_iff hd.ne').mpr eq
      refine ⟨z/(i+1),divide _ hz,⟨div_nonneg lo hd.le,(div_le_iff₀ hd).mpr (by linarith)⟩,?_⟩
      rw [age,if_pos dvd,d,Nat.cast_add,Nat.cast_one]
      rw [show (a i n:ℝ)/((i:ℝ)+1) - (n+1)* (z/(i+1)) =
          ((a i n-n*z)-z)/(i+1) by ring,abs_div,abs_of_pos hd]
      apply (div_le_iff₀ hd).mpr
      have upper : (age i n:ℝ) ≤ 2*(i:ℝ)+1 := by exact_mod_cast age_bound i n
      calc |((a i n:ℝ)-n*z)-z| ≤ |(a i n:ℝ)-n*z|+|z| := abs_sub _ _
           _ ≤ _ := by push_cast;linarith
    · have b := (bounds i n hn).2
      have d : (a i (n+1):ℝ)=(n+1)-(a i n:ℝ) := by
        rw [step hn,if_neg dvd,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
      refine ⟨1-z,reflect _ hz,⟨by linarith,by linarith⟩,?_⟩
      rw [age,if_neg dvd,d,Nat.cast_add,Nat.cast_one]
      rw [show (n+1:ℝ)-(a i n:ℝ)-(n+1)*(1-z)=z-((a i n:ℝ)-n*z) by ring]
      calc |z-((a i n:ℝ)-n*z)| ≤ |z| + |(a i n:ℝ)-n*z| := abs_sub _ _
           _ ≤ _ := by push_cast;linarith

end OMA.DivideReflect

namespace OMA.DivideReflect
open Set MeasureTheory Filter
open scoped Topology

private noncomputable def level (d : ℝ) : ℕ → Set ℝ
| 0 => Icc 0 1
| h+1 => ((d * ·) ⁻¹' level d h) ∪ ((fun x => d*(1-x)) ⁻¹' level d h)

private noncomputable def dust (d : ℝ) := ⋂ h, level d h

theorem level_closed (d : ℝ) (h : ℕ) : IsClosed (level d h) := by
  induction h with
  | zero => exact isClosed_Icc
  | succ h ih => exact (ih.preimage (by fun_prop)).union (ih.preimage (by fun_prop))

theorem level_zero (d : ℝ) (h : ℕ) : (0:ℝ)∈level d h := by
  induction h with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | succ h ih => exact Or.inl (by simpa using ih)

theorem level_reflect {x d : ℝ} (h : ℕ) (hx : x∈level d h) : 1-x∈level d h := by
  cases h with
  | zero => obtain ⟨lo,up⟩ := hx;exact ⟨by linarith,by linarith⟩
  | succ h =>
    rcases hx with l|r
    · right;change d*(1-(1-x))∈level d h;simpa using l
    · exact Or.inl r

theorem dust_closed (d : ℝ) : IsClosed (dust d) := isClosed_iInter (level_closed d)
theorem dust_zero (d : ℝ) : (0:ℝ)∈dust d := mem_iInter.mpr (level_zero d)
theorem dust_reflect {x d : ℝ} (hx : x∈dust d) : 1-x∈dust d :=
  mem_iInter.mpr fun h => level_reflect h (mem_iInter.mp hx h)

theorem dust_divide {x d : ℝ} (hd : 1≤d) (hx : x∈dust d) : x/d∈dust d := by
  have pos : 0<d := by linarith
  have bounds : x∈Icc (0:ℝ) 1 := mem_iInter.mp hx 0
  apply mem_iInter.mpr
  intro h
  cases h with
  | zero => exact ⟨div_nonneg bounds.1 pos.le,(div_le_iff₀ pos).mpr (by linarith [bounds.2])⟩
  | succ h =>
    left
    change d*(x/d)∈level d h
    rw [mul_div_cancel₀ _ pos.ne']
    exact mem_iInter.mp hx h

theorem volume_level {d : ℝ} (hd : 0<d) (h : ℕ) :
    volume (level d h) ≤ ENNReal.ofReal ((2/d)^h) := by
  induction h with
  | zero => simp [level,Real.volume_Icc]
  | succ h ih =>
    let S := (d * ·) ⁻¹' level d h
    have flip : volume ((fun x : ℝ => 1-x) ⁻¹' S) = volume S :=
      (volume.measurePreserving_sub_left (1:ℝ)).measure_preimage
        ((level_closed d h).preimage (by fun_prop)).measurableSet.nullMeasurableSet
    have size : volume S=ENNReal.ofReal d⁻¹ * volume (level d h) := by
      simpa [S,abs_of_pos (inv_pos.mpr hd)] using Real.volume_preimage_mul_left hd.ne' (level d h)
    change volume (S ∪ (fun x : ℝ => 1-x) ⁻¹' S) ≤ _
    calc
      _ ≤ volume S + volume ((fun x : ℝ => 1-x) ⁻¹' S) := measure_union_le _ _
      _ = ENNReal.ofReal d⁻¹ * volume (level d h) + ENNReal.ofReal d⁻¹ * volume (level d h) := by rw [flip,size]
      _ ≤ ENNReal.ofReal d⁻¹ * ENNReal.ofReal ((2/d)^h) + ENNReal.ofReal d⁻¹ * ENNReal.ofReal ((2/d)^h) :=
        add_le_add (mul_le_mul_right ih _) (mul_le_mul_right ih _)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),pow_succ]
        congr 1;ring

theorem dust_null {d : ℝ} (hd : 2<d) : volume (dust d)=0 := by
  have h : Tendsto (fun k : ℕ => ENNReal.ofReal ((2/d)^k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0≤2/d) ((div_lt_one (by linarith)).mpr hd))
  apply le_antisymm _ bot_le
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds h
  intro k
  exact (measure_mono (iInter_subset (level d) k)).trans (volume_level (by linarith) k)

end OMA.DivideReflect

namespace OMA.DivideReflect
open Set Filter MeasureTheory OMA.S_mo_396438
open scoped Topology

private def slopes (i : ℕ) : Set ℝ := {x | ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧
    Tendsto (fun k => (a i (t k):ℝ)/(t k:ℝ)) atTop (𝓝 x)}

theorem pointwise_shadow (i : ℕ) (hi : 1 ≤ i) (n : ℕ) :
    ∃ z∈dust (i+1), |(a i n:ℝ)-(n:ℝ)*z| ≤ 2*(i:ℝ)+6 := by
  obtain ⟨z,hz,_,e⟩ := shadow i hi (dust (i+1)) (dust_zero _) (fun _ h => dust_reflect h)
    (fun _ h => dust_divide (by linarith [Nat.cast_nonneg (α:=ℝ) i] : 1 ≤ (i:ℝ)+1) h) n
  have bound : (age i n:ℝ) ≤ 2*(i:ℝ)+1 := by exact_mod_cast age_bound i n
  exact ⟨z,hz,by linarith⟩

theorem slopes_subset (i : ℕ) (hi : 1 ≤ i) : slopes i ⊆ dust (i+1) := by
  rintro x ⟨t,ht,hx⟩
  choose z mem approx using pointwise_shadow i hi
  apply (dust_closed (i+1)).mem_of_tendsto (b:=atTop) (f:=fun k => z (t k)) _ (.of_forall (fun k => mem _))
  apply hx.congr_dist
  have top : Tendsto (fun k => (2*(i:ℝ)+6)/(t k:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp ht
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ top
  filter_upwards [ht.eventually_ge_atTop 1] with k hk
  have pos : 0 < (t k:ℝ) := by exact_mod_cast (show 0 < t k by omega)
  rw [Real.dist_eq,show (a i (t k):ℝ)/(t k:ℝ)-z (t k) =
      ((a i (t k):ℝ)-(t k:ℝ)*z (t k))/(t k:ℝ) by field_simp <;> ring,abs_div,abs_of_pos pos]
  exact div_le_div_of_nonneg_right (approx _) pos.le

/-- For every divisor at least three, the accumulation set of normalized values has Lebesgue measure zero. -/
theorem slopes_null {i : ℕ} (hi : 2 ≤ i) : volume (slopes i)=0 := by
  apply measure_mono_null (slopes_subset i (by omega))
  apply dust_null
  have : (2:ℝ) ≤ i := by exact_mod_cast hi
  linarith

end OMA.DivideReflect

namespace OMA.DivideReflect
open Set OMA.S_mo_396438

theorem ternary_level (h : ℕ) : level 3 h = preCantorSet h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    ext x
    rw [preCantorSet_succ,← ih]
    constructor
    · rintro (left|right)
      · exact Or.inl ⟨3*x,left,by ring⟩
      · exact Or.inr ⟨1-3*(1-x),level_reflect h right,by ring⟩
    · rintro (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
      · left;change (3:ℝ)*(z/3)∈level 3 h;rwa [show (3:ℝ)*(z/3)=z by ring]
      · right;change (3:ℝ)*(1-(2+z)/3)∈level 3 h
        rw [show (3:ℝ)*(1-(2+z)/3)=1-z by ring]
        exact level_reflect h hz

theorem ternary_slopes : slopes 2 ⊆ cantorSet := by
  have eq : dust 3=cantorSet := by unfold dust cantorSet;congr 1;funext n;exact ternary_level n
  rw [←eq]
  exact_mod_cast slopes_subset 2 (by decide)

end OMA.DivideReflect

namespace OMA.DivideReflect
open OMA.S_mo_396438

private def hits (i m : ℕ) : Prop := ∃ n : ℕ, 0 < n ∧ a i n=m

private def recurrent (i m : ℕ) : Prop := {n : ℕ | 0 < n ∧ a i n=m}.Infinite

theorem recurrent_of_tower (i m : ℕ) (all : ∀ k : ℕ, hits i ((i+1)^k*m)) : recurrent i m := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n,hn,e⟩ := all B
  exact ⟨n+B,⟨by omega,cascade i n B m hn e⟩,by omega⟩

theorem decompose {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) :
    ∃ c k : ℕ, 0 < c ∧ ¬d ∣ c ∧ m=d^k*c := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases dv : d ∣ m
    · have pos := Nat.div_pos (Nat.le_of_dvd hm dv) (by omega)
      obtain ⟨c,k,hc,dc,eq⟩ := ih (m/d) (Nat.div_lt_self hm (by omega)) pos
      refine ⟨c,k+1,hc,dc,?_⟩
      calc m = m/d*d := (Nat.div_mul_cancel dv).symm
           _ = _ := by rw [eq,pow_succ];ring
    · exact ⟨m,0,hm,dv,by simp⟩

/-- Starting at 1, or entering by reflection, is the only way into a maximal division run. -/
private def entry (i t : ℕ) : Prop := 0 < t ∧ (t=1 ∨ ¬i+1 ∣ a i (t-1))

theorem trace_entry {i n : ℕ} (hn : 0 < n) : ∃ t k : ℕ, entry i t ∧ t+k=n ∧
    a i t=(i+1)^k*a i n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases zero : n=0
    · subst n;exact ⟨1,0,⟨by decide,Or.inl rfl⟩,rfl,by simp⟩
    by_cases dv : i+1 ∣ a i n
    · obtain ⟨t,k,e,sum,eq⟩ := ih (by omega)
      refine ⟨t,k+1,e,by omega,?_⟩
      rw [step (by omega : 0 < n),if_pos dv,eq,pow_succ]
      have exactD := Nat.div_mul_cancel dv
      calc (i+1)^k*a i n = (i+1)^k*((a i n/(i+1))*(i+1)) := by rw [exactD]
           _ = _ := by ring
    · exact ⟨n+1,0,⟨by omega,Or.inr (by simpa using dv)⟩,rfl,by simp⟩

theorem recurrent_iff_surjective (i : ℕ) : (∀ m : ℕ, 0 < m → recurrent i m) ↔
    (∀ m : ℕ, 0 < m → hits i m) := by
  constructor
  · intro all m hm
    exact (all m hm).nonempty
  · intro all m hm
    exact recurrent_of_tower i m (fun k => all _ (by positivity))

end OMA.DivideReflect

namespace OMA.DivideReflect
open OMA.S_mo_396438

private def track (n x k : ℕ) := if k%2=0 then x+k/2 else n+1-x+k/2

theorem track_until (i n j : ℕ) (hn : 0 < n)
    (empty : ∀ k < j, ¬ i+1 ∣ a i (n+k)) : a i (n+j)=track n (a i n) j := by
  let t := j/2
  have small : ∀ k < 2*t, ¬i+1 ∣ a i (n+k) := fun k hk => empty _ (by dsimp [t] at hk;omega)
  have even := even_track i n t hn small
  by_cases h : j%2=0
  · have eq : j=2*t := by dsimp [t];omega
    simpa [track,h,← eq,t] using even
  · have eq : j=2*t+1 := by dsimp [t];omega
    have no := empty (2*t) (by omega)
    have next := step (by omega : 0 < n+2*t) i
    rw [if_neg no,even] at next
    have bound := (bounds i n hn).2
    simp only [track,if_neg h]
    dsimp [t] at eq next
    rw [show n+j=n+2*(j/2)+1 by omega,next]
    omega

/-- Scan just two short arithmetic progressions to get the next divisible value and its quotient. -/
theorem next_division (i n : ℕ) (hn : 0 < n) :
    ∃ t ≤ 2*i, i+1 ∣ track n (a i n) t ∧ (∀ k < t, ¬ i+1 ∣ track n (a i n) k) ∧
      (∀ k ≤ t, a i (n+k)=track n (a i n) k) ∧
      a i (n+t+1)=track n (a i n) t/(i+1) := by
  obtain ⟨w,cap,div⟩ := division_in_window i n hn
  have ex : ∃ k : ℕ, i+1 ∣ a i (n+k) := ⟨w,div⟩
  let t := Nat.find ex
  have yes : i+1 ∣ a i (n+t) := Nat.find_spec ex
  have no (k : ℕ) (lt : k < t) : ¬ i+1 ∣ a i (n+k) := Nat.find_min ex lt
  have eq (k : ℕ) (le : k ≤ t) := track_until i n k hn (fun v hv => no v (by omega))
  refine ⟨t,(Nat.find_min' ex div).trans cap,by rwa [←eq t le_rfl],?_,eq,?_⟩
  · intro k lt;rw [←eq k lt.le];exact no k lt
  · rw [step (by omega : 0 < n+t),if_pos yes,eq t le_rfl]

end OMA.DivideReflect

namespace OMA.DivideReflect
open OMA.S_mo_396438

/-- Far enough out, the complement of a term records exactly the preceding value, unless divisible. -/
theorem diagonal {i n m : ℕ} (hi : 1 ≤ i) (large : 2*m<n) :
    a i (n+1) = n+1-m ↔ a i n=m ∧ ¬ i+1 ∣ m := by
  have hn : 0<n := by omega
  have cap := (bounds i n hn).2
  rw [step hn]
  by_cases dvd : i+1 ∣ a i n
  · rw [if_pos dvd]
    have prod := Nat.div_mul_cancel dvd
    have low := Nat.mul_le_mul_left (a i n/(i+1)) (show 2 ≤ i+1 by omega)
    constructor
    · intro eq
      omega
    · rintro ⟨eq,notdiv⟩;exact (notdiv (eq ▸ dvd)).elim
  · rw [if_neg dvd]
    constructor
    · intro e
      have equal : a i n=m := by omega
      exact ⟨equal,equal ▸ dvd⟩
    · rintro ⟨e,_⟩;rw [e]

theorem free_diagonal_iff {i m : ℕ} (hi : 1 ≤ i) (free : ¬ i+1 ∣ m) :
    recurrent i m ↔ {n : ℕ | a i n=n-m}.Infinite := by
  constructor
  · intro r
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨n,⟨_,eq⟩,hn⟩ := r.exists_gt (max B (2*m))
    exact ⟨n+1,(diagonal hi (lt_of_le_of_lt (le_max_right _ _) hn)).mpr ⟨eq,free⟩,by omega⟩
  · intro r
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨t,eq,ht⟩ := r.exists_gt (max B (2*m)+1)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    change a i (n+1)=n+1-m at eq
    exact ⟨n,⟨by omega,((diagonal hi (by omega)).mp eq).1⟩,by omega⟩

theorem divisible_diagonal_finite {i m : ℕ} (hi : 1 ≤ i) (dvd : i+1 ∣ m) :
    {n : ℕ | a i n=n-m}.Finite := by
  apply (Set.finite_Iic (2*m+1)).subset
  intro t membership
  by_contra! big
  change ¬ t≤2*m+1 at big
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  exact ((diagonal hi (by omega)).mp membership).2 dvd

end OMA.DivideReflect

namespace OMA.DivideReflect
open OMA.S_mo_396438

/-- A high excursion occurs within a logarithmic window of every positive time. -/
theorem high_window (i n : ℕ) (hi : 1 ≤ i) (hn : 0 < n) :
    ∃ t ≥ n, t ≤ n+2*i+Nat.log (i+1) (n+2*i)+1 ∧
      (i+1)*t ≤ (i+2)*a i t := by
  obtain ⟨j,hj,div⟩ := division_in_window i n hn
  let p := n+j
  have bp := bounds i p (by dsimp [p];omega)
  by_cases big : (i+1)*p ≤ (i+2)*a i p
  · exact ⟨p,by dsimp [p];omega,by dsimp [p];omega,big⟩
  obtain ⟨c,k,hc,free,val⟩ := decompose (d:=i+1) (by omega) bp.1
  have hk : k≠0 := by
    rintro rfl
    simp only [pow_zero,one_mul] at val
    exact free (val ▸ div)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have le : (i+1)^(l+1) ≤ a i p := by rw [val];exact Nat.le_mul_of_pos_right _ hc
  have cap : l+1 ≤ Nat.log (i+1) (n+2*i) :=
    Nat.le_log_of_pow_le (by omega) ((le.trans bp.2).trans (by dsimp [p];omega))
  have small : (i+1)*c ≤ a i p := by
    rw [val]
    apply Nat.mul_le_mul_right c
    calc i+1 = (i+1)^1 := by simp
         _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have cs : (i+2)*c ≤ p := by
    have hprod : (i+1)*((i+2)*c) ≤ (i+1)*p := calc
      (i+1)*((i+2)*c) = (i+2)*((i+1)*c) := by ring
      _ ≤ (i+2)*a i p := Nat.mul_le_mul_left _ small
      _ ≤ (i+1)*p := by omega
    exact Nat.le_of_mul_le_mul_left hprod (by omega)
  let t := p+(l+1)+1
  have atC := cascade i p (l+1) c (by dsimp [p];omega) val
  have out : a i t = t-c := by
    dsimp [t]
    rw [step (by omega : 0 < p+(l+1)),atC,if_neg free]
  have cp : c ≤ t := by
    have u := Nat.le_mul_of_pos_left c (by omega : 0 < i+2)
    dsimp [t];omega
  refine ⟨t,by dsimp [t,p];omega,by dsimp [t,p];omega,?_⟩
  rw [out]
  have eq := Nat.sub_add_cancel cp
  have ct : (i+2)*c ≤ t := by dsimp [t];omega
  nlinarith only [congrArg (fun z => (i+2)*z) eq,ct]

/-- The preceding step of any such sufficiently late peak is the exact complementary low value. -/
theorem before_peak {i t : ℕ} (hi : 1 ≤ i) (ht : 0 < t)
    (peak : (i+1)*(t+1) ≤ (i+2)*a i (t+1)) :
    a i t+a i (t+1)=t+1 ∧ (i+2)*a i t ≤ t+1 := by
  have bound := (bounds i t ht).2
  have half : t+1 < 2*a i (t+1) := by
    by_contra! h
    have z := Nat.mul_le_mul_left (i+1) h
    have pos := (bounds i (t+1) (by omega)).1
    nlinarith [Nat.mul_pos hi pos]
  by_cases dv : i+1 ∣ a i t
  · have d := Nat.div_mul_cancel dv
    rw [step ht,if_pos dv] at half
    have small := Nat.mul_le_mul_left (a i t/(i+1)) (show 2 ≤ i+1 by omega)
    omega
  · have add : a i t+a i (t+1)=t+1 := by rw [step ht,if_neg dv];omega
    exact ⟨add,by nlinarith only [peak,congrArg (fun z => (i+2)*z) add]⟩

end OMA.DivideReflect

namespace OMA.R_mo_396438_R1
open OMA.DivideReflect OMA.S_mo_396438

/-- Every attained power-scale value forces a later visit to its quotient. -/
def H1 : Prop := ∀ i n k m : ℕ, 0 < n → a i n=(i+1)^k*m → a i (n+k)=m

/-- Every divisor-free core appears to arbitrarily high exponents at entries to division runs. -/
def H2 : Prop := ∀ i : ℕ, 1 ≤ i → ∀ c : ℕ, 0 < c → ¬i+1 ∣ c → ∀ B : ℕ,
    ∃ t e : ℕ, entry i t ∧ B ≤ e ∧ a i t=(i+1)^e*c

theorem first_hypothesis : H1 := cascade

theorem necessary (all : type_of% @OMA.S_mo_396438.main) : H2 := by
  intro i hi c hc _ B
  obtain ⟨n,hn,eq⟩ := (all i hi ((i+1)^B*c) (by positivity)).nonempty
  obtain ⟨t,k,e,_,val⟩ := trace_entry (i:=i) hn
  refine ⟨t,k+B,e,by omega,?_⟩
  rw [val,eq,pow_add,Nat.mul_assoc]

theorem main : H1 → H2 → type_of% @OMA.S_mo_396438.main := by
  intro advance towers i hi m hm
  obtain ⟨c,k,hc,free,eq⟩ := decompose (d:=i+1) (by omega) hm
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t,e,atEntry,high,value⟩ := towers i hi c hc free (k+B)
  have factor : a i t=(i+1)^(e-k)*m := by
    rw [value,eq,←Nat.mul_assoc,←pow_add,show e-k+k=e by omega]
  exact ⟨t+(e-k),⟨by have := atEntry.1;omega,advance i t _ m atEntry.1 factor⟩,by have := atEntry.1;omega⟩

end OMA.R_mo_396438_R1
