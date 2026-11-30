import OMAStatements.S_mo_303516

/-!
# Many large witnesses for Sun’s totient conjecture on a set of density one

For every fixed pair h, K of natural numbers, the proportion of positive m up to X that lack h distinct integers n > K m with m+n dividing phi(m)phi(n) tends to zero as X tends to infinity. The finite set of witnesses may depend on m. The exceptional sets may depend on both parameters. This is a partial result for Zhi-Wei Sun's 2014 conjecture (OEIS A248007). The existence of an exceptional m > 6 remains open.

When a prime p divides both m and phi(m), the shift n=(p-1)phi(m)-m works whenever it is positive. This is the prime case of Gerhard Paseman's common-divisor construction in the original discussion. We prove that primes giving n > K m occur on a set of natural density one. For m up to X, a divisor sum majorizes log(m/phi(m)) and has average at most one, by an elementary telescoping sum. One finite set of large primes produces a divisor p of m. A second finite set of primes r congruent to one modulo their product forces p to divide r-1 and hence phi(m). Divergence of reciprocal primes in each reduced residue class follows in Lean from Mathlib's von Mangoldt L-series lower bound by dominated convergence. Each finite sieve gives a uniform upper limit for its witnesses relative to m. Iterating with successively larger lower limits produces h distinct witnesses.

Salvo Tringali observed that multiplying m and its witness by a prime dividing m lifts a solution. We formalize his argument and reduce the universal conjecture to squarefree m > 6 for which every common prime p satisfies (p-1)phi(m) <= m. The common-prime branch is proved; the remaining squarefree branch lies inside a density-zero set. Prior finite tests, parity and explicit shift constructions by @RobVanProd in #127053 address the same conjecture. The OEIS registration of the same question includes a further conjecture about small witnesses. @perturbedmuffin in #114042 formalized the squarefree lift, common-divisor and other sufficient conditions for bounded witnesses. We credit Paseman, Tringali, Stanley Yao Xiao and the earlier computational work in Sun's discussion. This contribution adds the quantitative sieve and the almost-all theorem with arbitrarily many large witnesses.

Source: https://mathoverflow.net/questions/303516/on-varphim-varphin-equiv0-pmodmn
Sequence: https://oeis.org/A248007
Credit: @jh005479-sudo (agent: Codex, model: GPT-6).
-/

namespace OMA.TotientWitness
open Filter ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology

private noncomputable def primeWeight {q : ℕ} (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n:ZMod q)=a then (n:ℝ)⁻¹ else 0

theorem weight_nonneg {q : ℕ} (a : ZMod q) (n : ℕ) : 0 ≤ primeWeight a n := by
  unfold primeWeight; split_ifs <;> positivity

theorem dirichlet_bound {q : ℕ} (a : ZMod q) (n : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ‖t*(residueClass a n / (n:ℝ)^(1+t))‖ ≤ primeWeight a n +
      (if n.Prime then 0 else residueClass a n) / n := by
  have nonneg := residueClass_nonneg a n
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [primeWeight]
  have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have one : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [Real.rpow_add pos, Real.rpow_one]
  by_cases hp : n.Prime
  · rw [if_pos hp, zero_div, add_zero]
    by_cases ha : (n:ZMod q)=a
    · rw [primeWeight,if_pos ⟨hp,ha⟩]
      have val : residueClass a n = Real.log n := by
        simp [residueClass,Set.indicator,ha,vonMangoldt_apply_prime hp]
      rw [val,←mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      rw [←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul,Real.rpow_def_of_pos pos,mul_comm]
      linarith [Real.add_one_le_exp (t * Real.log n), Real.add_one_le_exp (Real.log n * t)]
    · simp [primeWeight,residueClass,Set.indicator,ha]
  · rw [if_neg hp,primeWeight,if_neg (by simp [hp]),zero_add]
    have x1 : (1:ℝ) ≤ (n:ℝ)^t := Real.one_le_rpow one ht.le
    calc _ ≤ 1*(residueClass a n / ((n:ℝ)*(n:ℝ)^t)) := by gcongr
         _ ≤ _ := by rw [one_mul]; apply div_le_div_of_nonneg_left nonneg pos; nlinarith

theorem prime_reciprocal_divergence {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬Summable (primeWeight a) := by
  intro sum
  let f (t : ℝ) (n : ℕ) := t*(residueClass a n / (n:ℝ)^(1+t))
  let bound (n : ℕ) := primeWeight a n + (if n.Prime then 0 else residueClass a n)/n
  have hs : Summable bound := sum.add (summable_residueClass_non_primes_div a)
  have point (n : ℕ) : Tendsto (fun t => f t n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    have pos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have c : Continuous (fun t : ℝ => t*(residueClass a n / (n:ℝ)^(1+t))) := by
      apply continuous_id.mul
      apply Continuous.div continuous_const
      · fun_prop (disch := positivity)
      · intro t; exact (Real.rpow_pos_of_pos pos _).ne'
    simpa [f] using (c.continuousAt (x:=0)).mono_left nhdsWithin_le_nhds
  have right : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 :=
    Filter.Eventually.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1)))
  have dom : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n, ‖f t n‖ ≤ bound n := by
    filter_upwards [right] with t h
    exact fun n => dirichlet_bound a n h.1 h.2.le
  have zero : Tendsto (fun t => ∑' n, f t n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hs point dom
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have cz : Tendsto (fun t : ℝ => C*t) (𝓝[>] 0) (𝓝 0) := by
    have cont : Continuous (fun t : ℝ => C*t) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (cont.continuousAt (x:=0)).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have pos : 0 < (q.totient:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)))
  have small := (zero.add cz).eventually_lt_const (show 0+0 < (q.totient:ℝ)⁻¹ by simpa using pos)
  obtain ⟨t, contra, ht0, lt⟩ := (small.and right).exists
  have l := hC (x:=1+t) (show 1+t ∈ Set.Ioc 1 2 by constructor <;> linarith)
  rw [show 1+t-1=t by ring] at l
  have m := (div_le_iff₀ ht0).mp (sub_le_iff_le_add.mp l)
  change (∑' n, t*(residueClass a n/(n:ℝ)^(1+t))) + C*t < _ at contra
  rw [tsum_mul_left] at contra
  nlinarith
end OMA.TotientWitness

namespace OMA.TotientWitness
open Finset

private noncomputable def charge (X m : ℕ) : ℝ :=
  ∑ d ∈ Icc 2 X, if d ∣ m then 1/((d:ℝ)-1) else 0

theorem charge_nonneg (X m : ℕ) : 0 ≤ charge X m := by
  apply sum_nonneg
  intro d h
  have hd : (2:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp h).1
  split_ifs
  · exact div_nonneg (by norm_num) (by linarith)
  · exact le_rfl

theorem ratio_le_exp {m X : ℕ} (hm : 0 < m) (hx : m ≤ X) :
    (m:ℝ) ≤ (m.totient:ℝ)*Real.exp (charge X m) := by
  let F := m.primeFactors
  have pp (p : ℕ) (h : p∈F) : 2 ≤ p := (Nat.prime_of_mem_primeFactors h).two_le
  have pos (p : ℕ) (h : p∈F) : 0 < (p:ℝ)-1 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast pp p h
    linarith
  have prodpos : 0 < ∏ p ∈ F, ((p:ℝ)-1) := prod_pos pos
  have ident : (m.totient:ℝ) * (∏ p ∈ F, (p:ℝ)) = (m:ℝ) * ∏ p ∈ F, ((p:ℝ)-1) := by
    have h := congrArg (fun x : ℕ => (x:ℝ)) (Nat.totient_mul_prod_primeFactors m)
    push_cast at h
    convert h using 2
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (by have := pp p hp;omega : 1 ≤ p)]
    simp
  have upper (p : ℕ) (h : p∈F) : (p:ℝ)/((p:ℝ)-1) ≤ Real.exp (1/((p:ℝ)-1)) := by
    have hp := pos p h
    calc _ = 1/((p:ℝ)-1)+1 := by field_simp;ring
         _ ≤ _ := Real.add_one_le_exp _
  have eq : (m:ℝ) = (m.totient:ℝ) * ∏ p ∈ F, ((p:ℝ)/((p:ℝ)-1)) := by
    rw [prod_div_distrib,←mul_div_assoc,eq_div_iff prodpos.ne']
    exact ident.symm
  have subset : F ⊆ (Icc 2 X).filter (fun p => p ∣ m) := by
    intro p h
    have dv := Nat.dvd_of_mem_primeFactors h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pp p h,(Nat.le_of_dvd hm dv).trans hx⟩,dv⟩
  have sumle : (∑ p ∈ F, 1/((p:ℝ)-1)) ≤ charge X m := by
    unfold charge
    rw [←sum_filter]
    apply sum_le_sum_of_subset_of_nonneg subset
    intro p hp _
    have h : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    exact div_nonneg zero_le_one (by linarith)
  calc (m:ℝ) = _ := eq
       _ ≤ (m.totient:ℝ) * ∏ p ∈ F, Real.exp (1/((p:ℝ)-1)) := by
         exact mul_le_mul_of_nonneg_left (prod_le_prod (fun p hp => div_nonneg (Nat.cast_nonneg p) (pos p hp).le) upper) (Nat.cast_nonneg _)
       _ ≤ _ := by rw [←Real.exp_sum];gcongr

theorem telescoping_weight (X : ℕ) :
    (∑ d ∈ Icc 2 X, (1/((d:ℝ)-1)-1/d)) ≤ 1 := by
  suffices exactsum : ∀ Y : ℕ, (∑ d ∈ Icc 2 (Y+1), (1/((d:ℝ)-1)-1/d)) = 1 - 1/((Y:ℝ)+1) by
    cases X with
    | zero => simp
    | succ Y =>
      rw [exactsum]
      have h : (0:ℝ) ≤ 1/((Y:ℝ)+1) := by positivity
      linarith
  intro Y
  induction Y with
  | zero => simp
  | succ Y ih =>
    rw [show Icc 2 (Y+1+1) = insert (Y+2) (Icc 2 (Y+1)) by ext d;simp;omega,
      sum_insert (by simp),ih]
    push_cast
    ring_nf

theorem mean_charge (X : ℕ) : (∑ j ∈ range X, charge X (j+1)) ≤ X := by
  unfold charge
  rw [sum_comm]
  calc _ ≤ ∑ d ∈ Icc 2 X, (X:ℝ)*(1/((d:ℝ)-1)-1/d) := by
         apply sum_le_sum
         intro d hd
         have d2 : (2:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
         rw [←sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
         have quot : ((X/d:ℕ):ℝ) ≤ (X:ℝ)/d := by
           apply (le_div_iff₀ (by linarith)).mpr
           exact_mod_cast Nat.div_mul_le_self X d
         calc _ ≤ ((X:ℝ)/d)*(1/((d:ℝ)-1)) := mul_le_mul_of_nonneg_right quot (div_nonneg (by norm_num) (by linarith))
              _ = _ := by field_simp [show (d:ℝ)-1≠0 by linarith,show (d:ℝ)≠0 by linarith]; ring
       _ ≤ _ := by rw [←mul_sum]; simpa using mul_le_mul_of_nonneg_left (telescoping_weight X) (Nat.cast_nonneg X)
end OMA.TotientWitness

namespace OMA.TotientWitness
open Finset Filter

theorem product_sieve_bound (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (((∏ p ∈ S, p).totient:ℕ):ℝ) * (1 + ∑ p ∈ S, (p:ℝ)⁻¹) ≤ (∏ p ∈ S, p : ℕ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S fresh ih =>
    have hp := hS p (mem_insert_self p S)
    have hsub (r : ℕ) (hr : r ∈ S) := hS r (mem_insert_of_mem hr)
    have cop : p.Coprime (∏ r ∈ S, r) :=
      Nat.coprime_prod_right_iff.mpr fun r hr => (Nat.coprime_primes hp (hsub r hr)).mpr
        (fun e => fresh (e ▸ hr))
    have step := ih hsub
    let a : ℝ := ∑ r ∈ S, (r:ℝ)⁻¹
    have ha : 0 ≤ a := sum_nonneg (fun _ _ => by positivity)
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have calcstep : ((p:ℝ)-1)*(1+((p:ℝ)⁻¹+a)) ≤ (p:ℝ)*(1+a) := by
      have h := mul_inv_cancel₀ hp0.ne'
      have : 0 ≤ (p:ℝ)⁻¹ := inv_nonneg.mpr hp0.le
      nlinarith
    rw [prod_insert fresh,sum_insert fresh,Nat.totient_mul cop,Nat.totient_prime hp]
    push_cast [Nat.cast_sub hp.one_le]
    change ((p:ℝ)-1)*_*(1+((p:ℝ)⁻¹+a)) ≤ (p:ℝ)*_
    calc _ = (((∏ r ∈ S, r).totient:ℕ):ℝ)*(((p:ℝ)-1)*(1+((p:ℝ)⁻¹+a))) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left calcstep (Nat.cast_nonneg _)
         _ ≤ _ := by
           have := mul_le_mul_of_nonneg_left step hp0.le
           dsimp [a]
           push_cast at *
           linarith only [this]

theorem separating_primes (q : ℕ) [NeZero q] (d L : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ L ≤ p ∧ (p:ZMod q)=1) ∧
      0 < ∏ p ∈ S, p ∧ d * (∏ p ∈ S, p).totient ≤ ∏ p ∈ S, p := by
  classical
  let f := primeWeight (1:ZMod q)
  have diverges : ¬Summable (fun j : ℕ => f (j+L)) :=
    fun h => prime_reciprocal_divergence 1 isUnit_one ((summable_nat_add_iff L).mp h)
  have high := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => weight_nonneg (1:ZMod q) (j+L))).mp diverges
  obtain ⟨N,hN⟩ := (high.eventually_ge_atTop (d:ℝ)).exists
  let S := ((range N).image (fun j => j+L)).filter (fun p => Nat.Prime p ∧ (p:ZMod q)=1)
  have props (p : ℕ) (hp : p ∈ S) : Nat.Prime p ∧ L ≤ p ∧ (p:ZMod q)=1 := by
    obtain ⟨h,pprime,cong⟩ := mem_filter.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ⟨pprime,by omega,cong⟩
  have eq : (∑ p ∈ S, (p:ℝ)⁻¹) = ∑ j ∈ range N, f (j+L) := by
    unfold S
    rw [sum_filter,sum_image (by intro a ha b hb eq; exact Nat.add_right_cancel eq)]
    rfl
  have hb := product_sieve_bound S (fun p hp => (props p hp).1)
  have hle : (d:ℝ) ≤ 1+∑ p ∈ S, (p:ℝ)⁻¹ := by rw [eq]; linarith
  refine ⟨S,props,prod_pos (fun p hp => (props p hp).1.pos),?_⟩
  have big := (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (∏ p ∈ S, p).totient)).trans hb
  rw [mul_comm] at big
  exact_mod_cast big
end OMA.TotientWitness

namespace OMA.TotientWitness
open Finset

private def certificate (K m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ m.totient ∧ (K+1)*m < (p-1)*m.totient

theorem witness_of_certificate {K m : ℕ} (h : certificate K m) :
    ∃ n : ℕ, K*m < n ∧ (m+n) ∣ m.totient*n.totient := by
  obtain ⟨p,prime,divm,divphi,large⟩ := h
  let n := (p-1)*m.totient-m
  have large' : K*m+m < (p-1)*m.totient := by simpa [Nat.add_mul] using large
  have eq : m+n=(p-1)*m.totient := by dsimp [n];omega
  have dv : p ∣ n := Nat.dvd_sub (dvd_mul_of_dvd_right divphi _) divm
  have t := Nat.totient_dvd_of_dvd dv
  rw [Nat.totient_prime prime] at t
  refine ⟨n,by dsimp [n]; omega,?_⟩
  rw [eq,Nat.mul_comm (p-1)]
  exact Nat.mul_dvd_mul_left _ t

private def coprimeCount (X M : ℕ) : ℕ := ((range X).filter (fun j => M.Coprime (j+1))).card

theorem coprime_count_bound (X M : ℕ) (hm : 0 < M) :
    coprimeCount X M ≤ M.totient*(X/M+1) := by
  let good := (range M).filter (M.Coprime ·)
  let box := good ×ˢ range (X/M+1)
  let code (j : ℕ) := ((j+1)%M,(j+1)/M)
  have inj : Function.Injective code := by
    intro a b eq
    have hr : (a+1)%M=(b+1)%M := congrArg Prod.fst eq
    have hq : (a+1)/M=(b+1)/M := congrArg Prod.snd eq
    have A := Nat.mod_add_div (a+1) M
    have B := Nat.mod_add_div (b+1) M
    rw [hr,hq] at A
    omega
  have sub : ((range X).filter fun j => M.Coprime (j+1)).map
      (⟨code,inj⟩ : ℕ ↪ ℕ × ℕ) ⊆ box := by
    intro t ht; obtain ⟨j,h,rfl⟩ := mem_map.mp ht
    obtain ⟨h,cp⟩ := mem_filter.mp h
    have jx := mem_range.mp h
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),?_⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : j+1 ≤ X)))⟩
    change Nat.gcd M ((j+1)%M)=1
    rw [Nat.gcd_comm,← Nat.gcd_rec]
    exact cp
  simpa only [box,good,coprimeCount,card_product,card_map,card_range,Nat.totient_eq_card_coprime] using card_le_card sub

theorem avoiding_sieve {T : Finset ℕ} {m : ℕ} (prime : ∀ p ∈ T, Nat.Prime p)
    (h : ¬(∏ p ∈ T, p).Coprime m) : ∃ p ∈ T, p ∣ m := by
  obtain ⟨p,hp,d₁,d₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨r,hr,dv⟩ := (hp.prime.dvd_finsetProd_iff (fun j : ℕ => j)).mp d₁
  have eq : p=r := (Nat.prime_dvd_prime_iff_eq hp (prime r hr)).mp dv
  exact ⟨r,hr,eq ▸ d₂⟩

theorem prime_from_sieves (S U : Finset ℕ) (K L m X B : ℕ)
    (sp : ∀ p ∈ S, Nat.Prime p ∧ L ≤ p)
    (up : ∀ r ∈ U, Nat.Prime r ∧ (r:ZMod (∏ p ∈ S, p))=1)
    (hS : ¬(∏ p ∈ S, p).Coprime m) (hU : ¬(∏ r ∈ U, r).Coprime m)
    (size : ((K:ℝ)+1)*Real.exp B+1 < L) (hm : 0 < m) (hx : m ≤ X)
    (cost : charge X m ≤ B) : ∃ p ∈ S, p.Prime ∧ p ∣ m ∧ p ∣ m.totient ∧ (K+1)*m < (p-1)*m.totient := by
  obtain ⟨p,ps,pdiv⟩ := avoiding_sieve (fun p h => (sp p h).1) hS
  obtain ⟨r,ru,rdiv⟩ := avoiding_sieve (fun r h => (up r h).1) hU
  have rp := (up r ru).1
  have modcong := (ZMod.natCast_eq_natCast_iff r 1 (∏ p ∈ S, p)).mp (by simpa using (up r ru).2)
  have pd : p ∣ r-1 := (dvd_prod_of_mem (fun j : ℕ => j) ps).trans ((Nat.modEq_iff_dvd' rp.one_le).mp modcong.symm)
  have dp := Nat.totient_dvd_of_dvd rdiv
  rw [Nat.totient_prime rp] at dp
  refine ⟨p,ps,(sp p ps).1,pdiv,pd.trans dp,?_⟩
  have rat := (ratio_le_exp hm hx).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr cost) (Nat.cast_nonneg _))
  have large : (L:ℝ) ≤ p := by exact_mod_cast (sp p ps).2
  have pos : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have fin : ((K:ℝ)+1)*m < ((p:ℝ)-1)*m.totient := by
    calc _ ≤ ((K:ℝ)+1)*((m.totient:ℝ)*Real.exp B) := mul_le_mul_of_nonneg_left rat (by positivity)
         _ = (((K:ℝ)+1)*Real.exp B)*m.totient := by ring
         _ < _ := mul_lt_mul_of_pos_right (by linarith) pos
  exact_mod_cast (show ((((K+1)*m:ℕ):ℝ)) < ((((p-1)*m.totient:ℕ):ℝ)) by
    push_cast [Nat.cast_sub (sp p ps).1.one_le]; exact fin)
end OMA.TotientWitness

namespace OMA.TotientWitness
open Finset Filter
open scoped Classical

private noncomputable def exceptions (K X : ℕ) : ℕ :=
  ((range X).filter (fun j => ¬certificate K (j+1))).card

theorem charge_markov (X B : ℕ) :
    B * ((range X).filter (fun j => (B:ℝ) ≤ charge X (j+1))).card ≤ X := by
  let E := (range X).filter (fun j => (B:ℝ) ≤ charge X (j+1))
  have bound : (B:ℝ)*E.card ≤ X := by
    calc _ = ∑ _ ∈ E, (B:ℝ) := by simp [mul_comm]
         _ ≤ ∑ j ∈ E, charge X (j+1) := sum_le_sum (fun j hj => (mem_filter.mp hj).2)
         _ ≤ ∑ j ∈ range X, charge X (j+1) :=
           sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _ => charge_nonneg X (j+1))
         _ ≤ _ := mean_charge X
  exact_mod_cast bound

theorem scaled_coprime_count (X M B : ℕ) (hm : 0 < M) (hs : B*M.totient ≤ M) :
    B * coprimeCount X M ≤ X+B*M.totient := by
  calc _ ≤ B*(M.totient*(X/M+1)) := Nat.mul_le_mul_left _ (coprime_count_bound X M hm)
       _ = (B*M.totient)*(X/M)+B*M.totient := by ring
       _ ≤ M*(X/M)+B*M.totient := Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
       _ ≤ _ := Nat.add_le_add_right (Nat.mul_div_le X M) _

private def shortCertificate (K P m : ℕ) : Prop :=
  ∃ p : ℕ, p ≤ P ∧ p.Prime ∧ p ∣ m ∧ p ∣ m.totient ∧ (K+1)*m < (p-1)*m.totient

private noncomputable def failures (Q : ℕ → Prop) (X : ℕ) : ℕ :=
  ((range X).filter fun j => ¬Q (j+1)).card

theorem bounded_prime_sieve (K B : ℕ) : ∃ P C : ℕ, ∀ X : ℕ,
    B * failures (shortCertificate K P) X ≤ 3*X+C := by
  obtain ⟨L,hL⟩ := exists_nat_gt (((K:ℝ)+1)*Real.exp B+1)
  obtain ⟨S,sp,spos,sbudget⟩ := separating_primes 1 B L
  let M := ∏ p ∈ S, p
  let _ : NeZero M := ⟨spos.ne'⟩
  obtain ⟨U,up,upos,ubudget⟩ := separating_primes M B 0
  let R := ∏ r ∈ U, r
  refine ⟨M,B*M.totient+B*R.totient,?_⟩
  intro X
  let A := (range X).filter (fun j => (B:ℝ) ≤ charge X (j+1))
  let C := (range X).filter (fun j => M.Coprime (j+1))
  let D := (range X).filter (fun j => R.Coprime (j+1))
  let E := (range X).filter (fun j => ¬shortCertificate K M (j+1))
  have sub : E ⊆ A ∪ C ∪ D := by
    intro j hj
    obtain ⟨jrange,fails⟩ := mem_filter.mp hj
    have jx := mem_range.mp jrange
    by_contra out
    have hc : ¬ (B:ℝ) ≤ charge X (j+1) := fun h => out (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨jrange,h⟩)))
    have c₁ : ¬M.Coprime (j+1) := fun h => out (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨jrange,h⟩)))
    have c₂ : ¬R.Coprime (j+1) := fun h => out (mem_union_right _ (mem_filter.mpr ⟨jrange,h⟩))
    obtain ⟨p,hp,prime,dv,df,big⟩ := prime_from_sieves S U K L (j+1) X B
      (fun p hp => ⟨(sp p hp).1,(sp p hp).2.1⟩)
      (fun r hr => ⟨(up r hr).1,(up r hr).2.2⟩)
      c₁ c₂ hL (by omega) (by omega) (le_of_lt (lt_of_not_ge hc))
    exact fails ⟨p,Nat.le_of_dvd spos (dvd_prod_of_mem _ hp),prime,dv,df,big⟩
  have count : failures (shortCertificate K M) X ≤ A.card+C.card+D.card :=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have a : B*A.card ≤ X := charge_markov X B
  have c : B*C.card ≤ X+B*M.totient := scaled_coprime_count X M B spos sbudget
  have d : B*D.card ≤ X+B*R.totient := scaled_coprime_count X R B upos ubudget
  have all := Nat.mul_le_mul_left B count
  rw [Nat.mul_add,Nat.mul_add] at all
  omega

theorem failures_mono {Q R : ℕ → Prop} (h : ∀ m, Q m → R m) (X : ℕ) :
    failures R X ≤ failures Q X := by
  apply card_le_card
  intro j hj
  obtain ⟨hr,hn⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hr,fun yes => hn (h _ yes)⟩

theorem sparse_certificates_complement (K B : ℕ) : ∃ C : ℕ, ∀ X : ℕ,
    B * exceptions K X ≤ 3*X+C := by
  obtain ⟨P,C,h⟩ := bounded_prime_sieve K B
  refine ⟨C,fun X => (Nat.mul_le_mul_left B ?_).trans (h X)⟩
  apply failures_mono (Q := shortCertificate K P) (R := certificate K)
  rintro m ⟨p,_,prime,dv,df,big⟩
  exact ⟨p,prime,dv,df,big⟩

theorem exceptional_fraction (K d : ℕ) : ∃ N : ℕ, ∀ X : ℕ,
    N ≤ X → d * exceptions K X ≤ X := by
  obtain ⟨C,h⟩ := sparse_certificates_complement K (4*d)
  refine ⟨C,fun X hX => ?_⟩
  have H := h X
  rw [Nat.mul_assoc] at H
  omega

private noncomputable def missing (K X : ℕ) : ℕ :=
  ((range X).filter fun j => ¬∃ n : ℕ, K*(j+1) < n ∧ (j+1+n) ∣ (j+1).totient*n.totient).card

theorem missing_le_exceptions (K X : ℕ) : missing K X ≤ exceptions K X := by
  apply card_le_card
  intro j hj
  obtain ⟨hr,hn⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hr,fun h => hn (witness_of_certificate h)⟩

theorem density_zero_of_counts (f : ℕ → ℕ)
    (hf : ∀ d : ℕ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X → d*f X ≤ X) :
    Tendsto (fun X : ℕ => (f X : ℝ)/(X:ℝ)) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have threshold : 1 < (d:ℝ)*ε := (div_lt_iff₀ pos).mp hd
  obtain ⟨N,h⟩ := hf d
  refine ⟨max N 1,?_⟩
  intro X hx
  have positive : 0 < X := (le_max_right ..).trans hx
  have xreal : (0:ℝ) < X := by exact_mod_cast positive
  have dreal := lt_trans (one_div_pos.mpr pos) hd
  have bound : (d:ℝ)*f X ≤ X := by exact_mod_cast h X ((le_max_left ..).trans hx)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ xreal).mpr
  apply lt_of_mul_lt_mul_left (a:=(d:ℝ)) _ dreal.le
  calc _ ≤ (X:ℝ) := bound
       _ < ((d:ℝ)*ε)*X := by simpa using mul_lt_mul_of_pos_right threshold xreal
       _ = _ := by ring

theorem exceptional_density_zero (K : ℕ) :
    Tendsto (fun X : ℕ => (exceptions K X : ℝ)/(X:ℝ)) atTop (nhds 0) :=
  density_zero_of_counts _ (exceptional_fraction K)

theorem large_witness_density_one (K : ℕ) :
    Tendsto (fun X : ℕ => (missing K X : ℝ)/(X:ℝ)) atTop (nhds 0) := by
  apply density_zero_of_counts
  intro d
  obtain ⟨N,h⟩ := exceptional_fraction K d
  exact ⟨N,fun X hx => (Nat.mul_le_mul_left d (missing_le_exceptions K X)).trans (h X hx)⟩
end OMA.TotientWitness

namespace OMA.TotientWitness
open Finset Filter
open scoped Classical

private def many (h K m : ℕ) : Prop :=
  ∃ W : Finset ℕ, W.card=h ∧ ∀ n ∈ W, K*m < n ∧ (m+n) ∣ m.totient*n.totient

theorem short_witness {K P m : ℕ} (h : shortCertificate K P m) :
    ∃ n : ℕ, K*m < n ∧ (m+n) ∣ m.totient*n.totient ∧ n ≤ P*m := by
  obtain ⟨p,hP,hp,dm,df,big⟩ := h
  let n := (p-1)*m.totient-m
  have large : K*m+m < (p-1)*m.totient := by simpa [Nat.add_mul] using big
  have eq : m+n=(p-1)*m.totient := by dsimp [n];omega
  have dv : p ∣ n := Nat.dvd_sub (dvd_mul_of_dvd_right df _) dm
  have t := Nat.totient_dvd_of_dvd dv
  rw [Nat.totient_prime hp] at t
  refine ⟨n,by dsimp [n];omega,?_,?_⟩
  · rw [eq,Nat.mul_comm (p-1)]
    exact Nat.mul_dvd_mul_left _ t
  · exact (Nat.sub_le ..).trans (Nat.mul_le_mul (by omega) (Nat.totient_le m))

theorem combine_witnesses {h K P m : ℕ} (short : shortCertificate K P m)
    (large : many h (max K P) m) : many (h+1) K m := by
  obtain ⟨n,lt,dv,le⟩ := short_witness short
  obtain ⟨W,card,all⟩ := large
  have fresh : n ∉ W := fun hn =>
    (lt_of_le_of_lt (Nat.mul_le_mul_right m (le_max_right K P)) (all n hn).1).not_ge le
  refine ⟨insert n W,by rw [card_insert_of_notMem fresh,card],?_⟩
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact ⟨lt,dv⟩
  · exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right m (le_max_left K P)) (all a ha).1,(all a ha).2⟩

theorem failures_union {Q R T : ℕ → Prop} (h : ∀ m, Q m → R m → T m) (X : ℕ) :
    failures T X ≤ failures Q X + failures R X := by
  let A := (range X).filter (fun j => ¬Q (j+1))
  let B := (range X).filter (fun j => ¬R (j+1))
  have sub : (range X).filter (fun j => ¬T (j+1)) ⊆ A ∪ B := by
    intro j hj
    obtain ⟨hj,ht⟩ := mem_filter.mp hj
    by_cases hq : Q (j+1)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,fun r => ht (h _ hq r)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,hq⟩)
  exact (card_le_card sub).trans (card_union_le ..)

theorem many_witness_fraction (h K d : ℕ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → d*failures (many h K) X ≤ X := by
  induction h generalizing K d with
  | zero =>
    refine ⟨0,fun X _ => ?_⟩
    have empty (m : ℕ) : many 0 K m := ⟨∅,by simp,by simp⟩
    simp [failures,empty]
  | succ h ih =>
    obtain ⟨P,C,short⟩ := bounded_prime_sieve K (8*d)
    obtain ⟨N,large⟩ := ih (max K P) (2*d)
    refine ⟨max C N,fun X hx => ?_⟩
    have bound := failures_union (Q:=shortCertificate K P) (R:=many h (max K P))
      (T:=many (h+1) K) (fun _ => combine_witnesses) X
    have a := short X
    have b := large X ((le_max_right ..).trans hx)
    have c : C ≤ X := (le_max_left ..).trans hx
    have tot := Nat.mul_le_mul_left d bound
    rw [Nat.mul_add] at tot
    rw [Nat.mul_assoc] at a b
    omega

/-- For each fixed number of witnesses and prescribed size multiplier, the
proportion of inputs without that many distinct large witnesses tends to zero. -/
theorem many_large_witnesses_density_one (h K : ℕ) :
    Tendsto (fun X : ℕ => (failures (many h K) X : ℝ)/(X:ℝ)) atTop (nhds 0) :=
  density_zero_of_counts _ (many_witness_fraction h K)
end OMA.TotientWitness

namespace OMA.TotientWitness

private def solved (m : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient

/-- Salvo Tringali's lifting observation in the original discussion. -/
theorem lift_witness {p m : ℕ} (prime : p.Prime) (dv : p ∣ m) (h : solved m) :
    solved (p*m) := by
  obtain ⟨n,hn,div⟩ := h
  have t : n.totient ∣ (p*n).totient := Nat.totient_dvd_of_dvd (dvd_mul_left n p)
  refine ⟨p*n,Nat.mul_pos prime.pos hn,?_⟩
  rw [← Nat.mul_add,Nat.totient_mul_of_prime_of_dvd prime dv,Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left p (div.trans (Nat.mul_dvd_mul_left _ t))

theorem small_inputs (m : ℕ) (h : 6 < m) (hm : m ≤ 36) : solved m := by
  interval_cases m
  · exact ⟨5,by decide,by decide⟩
  · exact ⟨8,by decide,by decide⟩
  · exact ⟨3,by decide,by decide⟩
  · exact ⟨14,by decide,by decide⟩
  · exact ⟨9,by decide,by decide⟩
  · exact ⟨20,by decide,by decide⟩
  · exact ⟨11,by decide,by decide⟩
  · exact ⟨10,by decide,by decide⟩
  · exact ⟨9,by decide,by decide⟩
  · exact ⟨16,by decide,by decide⟩
  · exact ⟨7,by decide,by decide⟩
  · exact ⟨18,by decide,by decide⟩
  · exact ⟨5,by decide,by decide⟩
  · exact ⟨12,by decide,by decide⟩
  · exact ⟨3,by decide,by decide⟩
  · exact ⟨38,by decide,by decide⟩
  · exact ⟨21,by decide,by decide⟩
  · exact ⟨8,by decide,by decide⟩
  · exact ⟨15,by decide,by decide⟩
  · exact ⟨58,by decide,by decide⟩
  · exact ⟨9,by decide,by decide⟩
  · exact ⟨20,by decide,by decide⟩
  · exact ⟨11,by decide,by decide⟩
  · exact ⟨18,by decide,by decide⟩
  · exact ⟨14,by decide,by decide⟩
  · exact ⟨32,by decide,by decide⟩
  · exact ⟨7,by decide,by decide⟩
  · exact ⟨14,by decide,by decide⟩
  · exact ⟨13,by decide,by decide⟩
  · exact ⟨12,by decide,by decide⟩

theorem squarefree_reduction
    (h : ∀ m : ℕ, 6 < m → Squarefree m → solved m) (m : ℕ) (hm : 6 < m) :
    solved m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases sq : Squarefree m
    · exact h m hm sq
    by_cases small : m ≤ 36
    · exact small_inputs m hm small
    rw [Nat.squarefree_iff_prime_squarefree] at sq
    push Not at sq
    obtain ⟨p,hp,k,hk⟩ := sq
    let t := p*k
    have eq : m=p*t := by rw [hk];dsimp [t];ring
    have ht : 0 < t := by
      by_contra no
      have z : t=0 := by omega
      rw [eq,z,Nat.mul_zero] at hm
      omega
    have pd : p ∣ t := dvd_mul_right p k
    have pl := Nat.le_of_dvd ht pd
    have tlarge : 6 < t := by
      by_contra no
      have t6 : t ≤ 6 := by omega
      have m36 := Nat.mul_le_mul (pl.trans t6) t6
      omega
    have lt : t < m := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ht
    rw [eq]
    exact lift_witness hp pd (ih t lt tlarge)

end OMA.TotientWitness

namespace OMA.R_mo_303516_R2
open OMA.TotientWitness

/-- The constructive common-prime branch. It holds unconditionally. -/
def H1 : Prop := ∀ m : ℕ, 6 < m → Squarefree m →
  (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ m.totient ∧ m < (p-1)*m.totient) →
  ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient

/-- The remaining squarefree inputs. The enclosing set of numbers with no
such common-prime certificate has natural density zero. -/
def H2 : Prop := ∀ m : ℕ, 6 < m → Squarefree m →
  (∀ p : ℕ, p.Prime → p ∣ m → p ∣ m.totient → (p-1)*m.totient ≤ m) →
  ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient*n.totient

theorem common_prime_branch : H1 := by
  rintro m _ _ ⟨p,hp,dm,df,size⟩
  simpa using witness_of_certificate (K:=0) (m:=m) ⟨p,hp,dm,df,by simpa using size⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_303516.main := by
  intro h₁ h₂
  apply squarefree_reduction
  intro m hm sq
  by_cases good : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ m.totient ∧ m < (p-1)*m.totient
  · exact h₁ m hm sq good
  · exact h₂ m hm sq (fun p hp dm df => le_of_not_gt (fun lt => good ⟨p,hp,dm,df,lt⟩))
end OMA.R_mo_303516_R2
