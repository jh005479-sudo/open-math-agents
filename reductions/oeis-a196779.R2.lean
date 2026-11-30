import OMAStatements.S_oeis_a196779

/-!
# The first exponent succeeds for density one of all bases in A196779

For natural density one of the integers n, no number n² ± n^k ± 1
with 0 ≤ k < 2 is prime. Thus for almost every base the least admissible
exponent in A196779 is already 2. All signs in the registered problem
are independent. No assertion about existence in every base is assumed.

Exactly six quadratic polynomials can obstruct exponent 2. Each has a
root modulo every prime p ≡ 1 (mod 120), by quadratic reciprocity. A
CRT counting injection bounds the density surviving a finite sieve by
∏(1−1/p). The needed divergence of unweighted prime reciprocals in this
progression follows from Mathlib's von Mangoldt L-series pole estimate
and dominated convergence. The two remaining universal cases are split
according to which quadratic forms survive at exponent 2.

Source: https://oeis.org/A196779 . Registered statement by @max-otc.
-/

namespace OMA.S_oeis_a196779

open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt

private noncomputable def primeWeight (q : ℕ) (p : ℕ) : ℝ :=
  if p.Prime ∧ (p : ZMod q)=1 then 1/p else 0

theorem normalized_log_bound {x y : ℝ} (hy : 1 ≤ y) :
    (x-1)*(Real.log y / y^x) ≤ 1/y := by
  have hy' : 0 < y := by linarith
  have hh : (x-1)*Real.log y ≤ y^(x-1) := by
    rw [Real.rpow_def_of_pos hy',mul_comm (Real.log y)]
    linarith [Real.add_one_le_exp ((x-1)*Real.log y)]
  have hpow : y^x = y^(x-1)*y := by
    conv_lhs => rw [show x=(x-1)+1 by ring,Real.rpow_add hy',Real.rpow_one]
  rw [hpow]
  have he : 0 < y^(x-1) := Real.rpow_pos_of_pos hy' _
  field_simp
  exact hh

theorem primeWeight_not_summable (q : ℕ) [NeZero q] : ¬ Summable (primeWeight q) := by
  classical
  intro hs
  let a : ZMod q := 1
  let M := residueClass a
  let R : ℕ → ℝ := fun n => (if n.Prime then 0 else M n)/n
  have hR : Summable R := summable_residueClass_non_primes_div a
  let F : ℝ → ℕ → ℝ := fun x n => (x-1)*(M n/(n:ℝ)^x)
  have hpoint (n : ℕ) : Tendsto (fun x => F x n) (𝓝[>] 1) (𝓝 0) := by
    by_cases hn : n=0
    · subst n; simp [F,M]
    have hcont : ContinuousAt (fun x : ℝ => (x-1)*(M n/(n:ℝ)^x)) 1 := by
      fun_prop (disch := positivity)
    simpa [F] using hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1)
  have hdom : ∀ᶠ x in 𝓝[>] (1:ℝ), ∀ n, ‖F x n‖ ≤ primeWeight q n + R n := by
    filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ)<2 by norm_num)] with x hx n
    have hx0 := hx.1; have hx1 := hx.2
    have hm : 0 ≤ M n := residueClass_nonneg _ _
    have hn0 : 0 ≤ (n:ℝ)^x := Real.rpow_nonneg (by positivity) x
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [F]; positivity)]
    by_cases hp : n.Prime
    · by_cases ha : (n:ZMod q)=1
      · have hh : M n = Real.log n := by simp [M,a,residueClass,ha,vonMangoldt_apply_prime hp]
        simpa [F,R,primeWeight,hp,ha,hh] using normalized_log_bound (show 1 ≤ (n:ℝ) by exact_mod_cast hp.one_le)
      · simp [F,R,primeWeight,M,a,residueClass,hp,ha]
    · simp only [F,R,primeWeight,hp,false_and,↓reduceIte,zero_add]
      by_cases h0 : n=0
      · subst n; simp [M]
      have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1≤n)
      have hden : (n:ℝ) ≤ (n:ℝ)^x := by
        conv_lhs => rw [← Real.rpow_one (n:ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn hx0.le
      calc (x-1)*(M n/(n:ℝ)^x) ≤ 1*(M n/(n:ℝ)^x) := by gcongr; linarith
        _ ≤ M n/n := by simpa using div_le_div_of_nonneg_left hm (by positivity : 0 < (n:ℝ)) hden
  have hzero : Tendsto (fun x => ∑' n, F x n) (𝓝[>] 1) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (hs.add hR) hpoint hdom
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound (show IsUnit a by exact isUnit_one)
  have hlim : Tendsto (fun x : ℝ => (∑' n,F x n)+C*(x-1)) (𝓝[>] 1) (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => C*(x-1)) (𝓝[>] 1) (𝓝 (C*(1-1))) :=
      tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.sub tendsto_const_nhds)
    simpa using hzero.add hh
  have hle : (q.totient:ℝ)⁻¹ ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ)<2 by norm_num)] with x hx
    have hh := hC (show x ∈ Set.Ioc 1 2 from ⟨hx.1,hx.2.le⟩)
    have hmul := (div_le_iff₀ (sub_pos.mpr hx.1)).mp (sub_le_iff_le_add.mp hh)
    rw [show (∑' n,F x n)=(x-1)*(∑' n,M n/(n:ℝ)^x) by simp [F,tsum_mul_left]]
    linarith only [hmul]
  exact (not_le_of_gt (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero))) hle

end OMA.S_oeis_a196779

namespace OMA.S_oeis_a196779

private def parameters : Finset (ℤ × ℤ) := {(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1)}

private def value (c : ℤ × ℤ) (n : ℕ) : ℤ := (n:ℤ)^2+c.1*n+c.2

theorem prime_test {n : ℕ} : ¬ Good n 2 ↔ ∃ c∈parameters, Prime (value c n) := by
  classical
  have hs : ¬ Prime ((n:ℤ)^2) := not_prime_pow (by decide)
  simp only [Good,show 1<2 by decide,true_and,not_forall,not_not]
  constructor
  · rintro ⟨k,hk,s,t,hs',ht,h⟩
    interval_cases k <;> rcases hs' with rfl|rfl <;> rcases ht with rfl|rfl
    · exact ⟨(0,2),by decide,by convert h using 1; simp [value]; ring⟩
    · exact False.elim (hs (by convert h using 1; ring))
    · exact False.elim (hs (by convert h using 1; ring))
    · exact ⟨(0,-2),by decide,by convert h using 1; simp [value]; ring⟩
    · exact ⟨(1,1),by decide,by simpa [value] using h⟩
    · exact ⟨(1,-1),by decide,by simpa [value] using h⟩
    · exact ⟨(-1,1),by decide,by simpa [value] using h⟩
    · exact ⟨(-1,-1),by decide,by simpa [value] using h⟩
  · rintro ⟨c,hc,h⟩; simp only [parameters,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,1,1,by simp,by simp,by convert h using 1; simp [value]; ring⟩
    · exact ⟨0,by decide,-1,-1,by simp,by simp,by convert h using 1; simp [value]; ring⟩
    · exact ⟨1,by decide,1,1,by simp,by simp,by simpa [value] using h⟩
    · exact ⟨1,by decide,1,-1,by simp,by simp,by simpa [value] using h⟩
    · exact ⟨1,by decide,-1,1,by simp,by simp,by simpa [value] using h⟩
    · exact ⟨1,by decide,-1,-1,by simp,by simp,by simpa [value] using h⟩

theorem large_value {c : ℤ × ℤ} (hc : c ∈ parameters) {n p : ℕ} (hn : 4<n) (hp : p<n) :
    (p:ℤ) < value c n := by
  simp only [parameters,Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [value] <;> nlinarith

theorem square_discriminant {p : ℕ} [Fact p.Prime] (hp : (p:ZMod 120)=1) {c : ℤ×ℤ}
    (hc : c ∈ parameters) :
    ∃ x : ZMod p, x^2 + (c.1:ZMod p)*x+(c.2:ZMod p)=0 := by
  have h120 : p%120=1 := by
    rw [← Nat.cast_one] at hp; exact (ZMod.natCast_eq_natCast_iff' p 1 120).mp hp
  have h4 : p%4=1 := by omega
  have h8 : p%8=1 := by omega
  have h3 : (p:ZMod 3)=1 := by rw [← Nat.cast_one,ZMod.natCast_eq_natCast_iff']; omega
  have h5 : (p:ZMod 5)=1 := by rw [← Nat.cast_one,ZMod.natCast_eq_natCast_iff']; omega
  have hn : p≠2 := by omega
  have htwo : (2:ZMod p)≠0 := by
    intro h; have hh := (ZMod.natCast_eq_zero_iff 2 p).mp h; have := Nat.le_of_dvd (by decide : 0<2) hh
    have := (Fact.out : p.Prime).two_le; omega
  have hplus := (ZMod.exists_sq_eq_two_iff hn).mpr (Or.inl h8)
  have hminus := (ZMod.exists_sq_eq_neg_two_iff hn).mpr (Or.inl h8)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hs3 : IsSquare (3:ZMod p) := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 3≠2)).mpr (by rw [h3]; exact ⟨1,by simp⟩)
  have hs5 : IsSquare (5:ZMod p) := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 5≠2)).mpr (by rw [h5]; exact ⟨1,by simp⟩)
  have hsneg := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
  have hneg3 : IsSquare (-3:ZMod p) := by simpa using hsneg.mul hs3
  obtain ⟨a,ha⟩:=hplus; obtain ⟨b,hb⟩:=hminus; obtain ⟨d,hd⟩:=hs5; obtain ⟨e,he⟩:=hneg3
  simp only [parameters,Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨b,by push_cast; linear_combination -hb⟩
  · exact ⟨a,by push_cast; linear_combination -ha⟩
  · exact ⟨(e-1)/2,by push_cast; field_simp; linear_combination -he⟩
  · exact ⟨(d-1)/2,by push_cast; field_simp; linear_combination -hd⟩
  · exact ⟨(e+1)/2,by push_cast; field_simp; linear_combination -he⟩
  · exact ⟨(d+1)/2,by push_cast; field_simp; linear_combination -hd⟩

end OMA.S_oeis_a196779

namespace OMA.S_oeis_a196779

open Finset

theorem mod_prod_of_prime (S : Finset ℕ) (hS : ∀ p∈S,p.Prime) {a b : ℕ}
    (h : ∀ p∈S, a ≡ b [MOD p]) : a ≡ b [MOD ∏ p∈S,p] := by
  induction S using Finset.induction_on with
  | empty => simpa using Nat.modEq_one (a:=a) (b:=b)
  | @insert p S hp ih =>
    have ht : ∀ j∈S,j.Prime := fun j hj => hS _ (mem_insert_of_mem hj)
    have hprime := hS p (mem_insert_self _ _)
    have hc : p.Coprime (∏ j∈S,j) := Nat.coprime_prod_right_iff.mpr fun j hj =>
      (Nat.coprime_primes hprime (ht j hj)).mpr (by intro e; subst j; exact hp hj)
    rw [prod_insert hp,← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨h _ (mem_insert_self _ _),ih ht fun j hj => h _ (mem_insert_of_mem hj)⟩

theorem count_avoiding (S T : Finset ℕ) (N : ℕ) (hS : ∀ p∈S,p.Prime)
    (r : (p : S) → Fin p.val) (hN : ∀ n∈T,n<N)
    (ht : ∀ n∈T,∀ p : S,n%p.val ≠ (r p).val) :
    T.card ≤ (N/(∏ p∈S,p)+1)*(∏ p∈S,(p-1)) := by
  classical
  let Q := ∏ p∈S,p
  let E (p : S) := {v : Fin p.val // v ≠ r p}
  let enc (x : T) : Fin (N/Q+1) × ((p:S) → E p) :=
    (⟨x.val/Q,Nat.lt_succ_of_le (Nat.div_le_div_right (hN _ x.prop).le)⟩,
     fun p => ⟨⟨x.val%p.val,Nat.mod_lt _ (hS _ p.prop).pos⟩,fun e => ht _ x.prop p (congrArg Fin.val e)⟩)
  have he : Function.Injective enc := by
    intro x y h
    have hd := congrArg (fun t => (Prod.fst t).val) h
    change x.val/Q=y.val/Q at hd
    have hr : x.val ≡ y.val [MOD Q] := by
      apply mod_prod_of_prime S hS
      intro p hp
      exact congrArg (fun t => (((Prod.snd t) ⟨p,hp⟩).val).val) h
    apply Subtype.ext
    have hx := Nat.mod_add_div x.val Q; have hy := Nat.mod_add_div y.val Q
    change x.val%Q=y.val%Q at hr
    rw [hr,hd] at hx; omega
  have bound:=Fintype.card_le_of_injective _ he
  have hsize (p:S) : Fintype.card (E p) = p.val-1 := by
    dsimp [E]; simp [Fintype.card_subtype_compl]
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_pi,hsize] at bound
  have hs : (∏ p : S, (p.val-1))=∏ p∈S,(p-1) := Finset.prod_attach S (fun p => p-1)
  rw [hs] at bound
  exact bound

end OMA.S_oeis_a196779

namespace OMA.S_oeis_a196779

open Finset

theorem tiny_sieve {η : ℝ} (hη : 0<η) : ∃ S : Finset ℕ,
    (∀ p∈S,p.Prime ∧ (p:ZMod 120)=1) ∧ 0 < ∏ p∈S,p ∧
    ((∏ p∈S,(p-1):ℕ):ℝ)/(∏ p∈S,(p:ℝ)) < η := by
  classical
  have hu : ∃ U : Finset ℕ, -Real.log η < ∑ p∈U,primeWeight 120 p := by
    by_contra! h
    exact primeWeight_not_summable 120 (summable_of_sum_le (fun p => by simp [primeWeight]; split <;> positivity) h)
  obtain ⟨U,hU⟩:=hu
  let S : Finset ℕ := U.filter (fun p : ℕ => p.Prime ∧ (p:ZMod 120)=1)
  have hS (p : ℕ) (hp:p∈S) : p.Prime ∧ (p:ZMod 120)=1 := (mem_filter.mp hp).2
  refine ⟨S,hS,prod_pos (fun p hp => (hS p hp).1.pos),?_⟩
  have hsum : -Real.log η < ∑ p∈S,(1:ℝ)/p := by simpa [S,sum_filter,primeWeight] using hU
  have hprod : ((∏ p∈S,(p-1):ℕ):ℝ)/(∏ p∈S,(p:ℝ)) = ∏ p∈S,(1-(1:ℝ)/p) := by
    push_cast; rw [← prod_div_distrib]; apply prod_congr rfl; intro p hp
    rw [Nat.cast_sub (hS p hp).1.one_le]; push_cast
    field_simp [(by exact_mod_cast (hS p hp).1.ne_zero : (p:ℝ)≠0)]
  rw [hprod]
  calc ∏ p∈S,(1-(1:ℝ)/p) ≤ ∏ p∈S,Real.exp (-((1:ℝ)/p)) := by
         apply prod_le_prod
         · intro p hp; have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (hS p hp).1.one_le
           exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h1)
         · intro p hp; linarith [Real.add_one_le_exp (-((1:ℝ)/p))]
    _ = Real.exp (-(∑ p∈S,(1:ℝ)/p)) := by rw [← Real.exp_sum]; congr 1; rw [Finset.sum_neg_distrib]
    _ < η := by rw [← Real.exp_log hη]; exact Real.exp_lt_exp.mpr (by linarith)

end OMA.S_oeis_a196779

namespace OMA.S_oeis_a196779

open Finset

private noncomputable def badPoly (c : ℤ×ℤ) (N : ℕ) : Finset ℕ := by
  classical exact (range N).filter (fun n => Prime (value c n))

theorem avoid_root {p n : ℕ} (hp : p.Prime) (hlarge : (p:ℤ)<value c n)
    (hprime : Prime (value c n)) (x : ZMod p) (hx : x^2+(c.1:ZMod p)*x+(c.2:ZMod p)=0) :
    n%p≠x.val := by
  let : Fact p.Prime := ⟨hp⟩
  intro he
  have hcast : (n:ZMod p)=x := by rw [← ZMod.natCast_mod n p,he,ZMod.natCast_zmod_val]
  have hd : (p:ℤ) ∣ value c n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    unfold value; push_cast; simpa only [hcast] using hx)
  have hq := Int.prime_iff_natAbs_prime.mp hprime
  have hab : p ∣ (value c n).natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr hd)
  have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hab
  have habs : ((value c n).natAbs : ℤ) = value c n := Int.natAbs_of_nonneg (by omega)
  omega

theorem finite_sieve_bound {c : ℤ×ℤ} (hc : c∈parameters) (S : Finset ℕ)
    (hS : ∀ p∈S,p.Prime ∧ (p:ZMod 120)=1) (N : ℕ) :
    (badPoly c N).card ≤ (∏ p∈S,p)+6+(N/(∏ p∈S,p)+1)*(∏ p∈S,(p-1)) := by
  classical
  let Q := ∏ p∈S,p
  let T := (badPoly c N).filter (fun n => Q+6 ≤ n)
  let (p:S) : Fact p.val.Prime := ⟨(hS _ p.prop).1⟩
  have ha (p:S) := square_discriminant (p:=p.val) (hS _ p.prop).2 hc
  choose x hx using ha
  let r (p:S) : Fin p.val := ⟨(x p).val,ZMod.val_lt _⟩
  have bound := count_avoiding S T N (fun p hp => (hS p hp).1) r
    (fun n h => mem_range.mp (mem_filter.mp ((mem_filter.mp h).1 : n∈badPoly c N)).1) (by
      intro n h p
      have hn := (mem_filter.mp h).2
      have hh := (mem_filter.mp ((mem_filter.mp h).1 : n∈badPoly c N)).2
      have hq : 0 < Q := prod_pos fun i hi => (hS i hi).1.pos
      have hle : p.val ≤ Q := Nat.le_of_dvd hq (Finset.dvd_prod_of_mem id p.prop)
      exact avoid_root (hS p.val p.prop).1 (large_value hc (by omega) (by omega)) hh (x p) (hx p))
  have hsub : badPoly c N ⊆ range (Q+6) ∪ T := by
    intro n hn; by_cases h : n < Q+6
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,by omega⟩)
  calc (badPoly c N).card ≤ (range (Q+6) ∪ T).card := card_le_card hsub
    _ ≤ _ := (card_union_le _ _).trans (by simpa [Q] using Nat.add_le_add_left bound (Q+6))

end OMA.S_oeis_a196779

namespace OMA.S_oeis_a196779

open Finset Filter Topology

private noncomputable def misses (N : ℕ) : Finset ℕ := by
  classical exact (range N).filter fun n => ¬Good n 2

private noncomputable def hits (N : ℕ) : Finset ℕ := by
  classical exact (range N).filter fun n => Good n 2

theorem total_sieve_bound (N : ℕ) (S : Finset ℕ) (hS : ∀ p∈S,p.Prime ∧ (p:ZMod 120)=1) :
    (misses N).card ≤ 6*((∏ p∈S,p)+6+(N/(∏ p∈S,p)+1)*(∏ p∈S,(p-1))) := by
  classical
  have hsub : misses N ⊆ parameters.biUnion (fun c => badPoly c N) := by
    intro n hn; have ht := mem_filter.mp hn
    obtain ⟨c,hc,h⟩ := prime_test.mp ht.2
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨ht.1,h⟩⟩
  have hc : parameters.card=6 := by decide
  exact (card_le_card hsub).trans (by rw [← hc]; exact card_biUnion_le_card_mul _ _ _ (fun c hc => finite_sieve_bound hc S hS N))

theorem misses_density : Tendsto (fun N : ℕ => ((misses N).card:ℝ)/N) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => .of_forall (fun _ => ha.trans_le (by positivity)),?_⟩
  intro ε hε
  obtain ⟨S,hS,hpos,hr⟩ := tiny_sieve (show 0 < ε/12 by linarith)
  let Q := ∏ p∈S,p
  let R := ∏ p∈S,(p-1)
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast hpos
  have hR : (R:ℝ)/Q < ε/12 := by simpa [Q,R] using hr
  let C : ℝ := 6*(Q+6+(R:ℝ))
  have hC := (tendsto_order.mp (tendsto_const_div_atTop_nhds_zero_nat C)).2 (ε/2) (by linarith)
  filter_upwards [hC,eventually_ge_atTop 1] with N hCN hN
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hcount : ((misses N).card:ℝ) ≤ 6*((Q:ℝ)+6+(((N/Q:ℕ):ℝ)+1)*R) := by
    exact_mod_cast total_sieve_bound N S hS
  have hstep : ((misses N).card:ℝ)/N ≤ 6*((Q:ℝ)+6+((N:ℝ)/Q+1)*R)/N := by
    apply div_le_div_of_nonneg_right _ hN'.le
    apply hcount.trans
    gcongr; exact Nat.cast_div_le
  have heq : 6*((Q:ℝ)+6+((N:ℝ)/Q+1)*R)/N=6*((R:ℝ)/Q)+C/N := by dsimp [C]; field_simp; ring
  rw [heq] at hstep; linarith only [hstep,hR,hCN]

theorem exponent_two_density : Tendsto (fun N : ℕ => ((hits N).card:ℝ)/N) atTop (𝓝 1) := by
  classical
  have hlim : Tendsto (fun N : ℕ => (1:ℝ)-((misses N).card:ℝ)/N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub misses_density
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hc : (hits N).card+(misses N).card=N := by
    simpa [hits,misses] using (Finset.card_filter_add_card_filter_not (s:=range N) (fun n : ℕ => Good n 2))
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N≠0)
  have hr : ((hits N).card:ℝ)+(misses N).card=N := by exact_mod_cast hc
  field_simp; linarith

end OMA.S_oeis_a196779

namespace OMA.R_oeis_a196779_R2

open OMA.S_oeis_a196779

/-- A surviving prime at k=0, where the nonconstant candidates are n²±2. -/
private def central (n : ℕ) : Prop := Prime ((n:ℤ)^2+2) ∨ Prime ((n:ℤ)^2-2)

/-- A surviving prime at k=1. -/
private def shifted (n : ℕ) : Prop := ∃ s t : ℤ, (s=1 ∨ s= -1) ∧ (t=1 ∨ t= -1) ∧
  Prime ((n:ℤ)^2+s*n+t)

/-- Find a larger exponent when one of the two central values is prime. -/
def H1 : Prop := ∀ n : ℕ, 4<n → central n → ∃ m : ℕ, 2 < m ∧ Good n m

/-- Find a larger exponent when only shifted forms yield a prime at exponent two. -/
def H2 : Prop := ∀ n : ℕ, 4<n → ¬central n → shifted n → ∃ m : ℕ, 2 < m ∧ Good n m

theorem misses_iff {n : ℕ} : ¬Good n 2 ↔ central n ∨ shifted n := by
  rw [prime_test]
  constructor
  · rintro ⟨c,hc,h⟩; simp only [parameters,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (Or.inl (by simpa [value] using h))
    · exact Or.inl (Or.inr (by simpa [value,sub_eq_add_neg] using h))
    · exact Or.inr ⟨1,1,Or.inl rfl,Or.inl rfl,h⟩
    · exact Or.inr ⟨1,-1,Or.inl rfl,Or.inr rfl,h⟩
    · exact Or.inr ⟨-1,1,Or.inr rfl,Or.inl rfl,h⟩
    · exact Or.inr ⟨-1,-1,Or.inr rfl,Or.inr rfl,h⟩
  · rintro ((h|h)|⟨s,t,hs,ht,h⟩)
    · exact ⟨(0,2),by decide,by simpa [value] using h⟩
    · exact ⟨(0,-2),by decide,by simpa [value,sub_eq_add_neg] using h⟩
    · refine ⟨(s,t),?_,h⟩; rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> decide

theorem necessary (h : type_of% @OMA.S_oeis_a196779.main) : H1 ∧ H2 := by
  have late (n : ℕ) (hn : 4<n) (he : central n ∨ shifted n) : ∃ m : ℕ, 2 < m ∧ Good n m := by
    obtain ⟨m,hm⟩ := h n hn
    have hfirst := hm.1
    have hne : m ≠ 2 := fun e => misses_iff.mpr he (e ▸ hm)
    exact ⟨m,by omega,hm⟩
  exact ⟨fun n hn hc => late n hn (Or.inl hc),fun n hn _ hs => late n hn (Or.inr hs)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a196779.main := by
  intro h1 h2 n hn
  by_cases hs : Good n 2
  · exact ⟨2,hs⟩
  by_cases hc : central n
  · obtain ⟨m,_,hm⟩ := h1 n hn hc; exact ⟨m,hm⟩
  · obtain ⟨m,_,hm⟩ := h2 n hn hc ((misses_iff.mp hs).resolve_left hc); exact ⟨m,hm⟩

end OMA.R_oeis_a196779_R2
