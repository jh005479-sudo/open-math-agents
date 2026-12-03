import OMAStatements.S_oeis_a192062

/-!
# The iterated prime quotients in OEIS A192062

The pair recurrences give the doubling and triangular-number identities.
For a positive column j, let a and b be the roots of x² - √j x - 1.
Their power sums give the array A up to a factor that only depends on
the parity of the row. Every successive prime multiplier is odd, so the
normalizing factors cancel. The cyclotomic substitution formula identifies
each further rational quotient as an algebraic integer, hence an integer.
In column zero the first ratio is 1 or 3 according to parity, and all
later ratios are 1.

Source: Kenneth J. Ramsey, https://oeis.org/A192062 and https://oeis.org/A191971.
Statement: 7fff-zip, lefttosolve2/open-math-agents#107853.
-/

namespace Ramsey
open OMA.S_oeis_a192062
abbrev e (j k : ℕ) := (tPair j k).1
abbrev o (j k : ℕ) := (tPair j k).2

theorem es (j k : ℕ) : e j (k+1)=e j k+o j k := rfl
theorem os (j k : ℕ) : o j (k+1)=o j k+j*(e j k+o j k) := rfl

theorem trace_pair (j k : ℕ) :
    (aPair j k).1 + j*e j k = 2*o j k ∧ (aPair j k).2 = 2*e j k+o j k := by
  induction k with
  | zero => simp [aPair,e,o,tPair]
  | succ k ih =>
    change (aPair j k).1+j*(aPair j k).2+j*e j (k+1)=_ ∧
      (aPair j k).1+(j+1)*(aPair j k).2=_
    rw [es,os,ih.2]
    constructor <;> nlinarith [ih.1]

theorem addition (j k l : ℕ) :
    e j (k+l)+j*e j k*e j l=e j k*o j l+e j l*o j k ∧
    o j (k+l)=o j k*o j l+j*e j k*e j l := by
  induction l with
  | zero => simp [e,o,tPair]
  | succ l ih =>
    rw [← Nat.add_assoc,es,os,es,os,ih.2]
    constructor
    · nlinarith [ih.1]
    · nlinarith [congrArg (fun n : ℕ => j*n) ih.1]

theorem invariant (j k : ℕ) : o j k ^ 2=j*e j k*(e j k+o j k)+1 := by
  induction k with
  | zero => simp [e,o,tPair]
  | succ k ih => rw [es,os]; nlinarith [ih]

theorem evenT (j k : ℕ) : T (2*k) j=e j k := by simp [T,e]
theorem oddT (j k : ℕ) : T (2*k+1) j=o j k := by
  simp [T,o,show (2*k+1)%2=1 by omega,show (2*k+1)/2=k by omega]
theorem evenA (j k : ℕ) : A (2*k) j=(aPair j k).1 := by simp [A]
theorem oddA (j k : ℕ) : A (2*k+1) j=(aPair j k).2 := by
  simp [A,show (2*k+1)%2=1 by omega,show (2*k+1)/2=k by omega]

theorem doubling (n j : ℕ) : T (2*n) j = A n j*T n j := by
  obtain ⟨k,h|h⟩ := Nat.even_or_odd' n <;> subst n
  · rw [evenT,evenT,evenA,show 2*k=k+k by omega]
    nlinarith [(addition j k k).1,congrArg (fun a : ℕ => a*e j k) (trace_pair j k).1]
  · rw [evenT,oddT,oddA,show 2*k+1=(k+k)+1 by omega,es,(trace_pair j k).2]
    nlinarith [(addition j k k).1,(addition j k k).2]

theorem triangles (j k : ℕ) :
    (0<k → j*T (2*k-1) j*(T (2*k) j)^2*T (2*k+1) j =
      (j*(T (2*k) j)^2)*(j*(T (2*k) j)^2+1)) ∧
    j*T (2*k) j*(T (2*k+1) j)^2*T (2*k+2) j =
      (j*T (2*k) j*T (2*k+2) j)*(j*T (2*k) j*T (2*k+2) j+1) := by
  rw [evenT,oddT,show 2*k+2=2*(k+1) by omega,evenT,es]
  constructor
  · intro hk
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw [show 2*(i+1)-1=2*i+1 by omega,oddT,os,es]
    have h : o j i*(o j i+j*(e j i+o j i))=j*(e j i+o j i)^2+1 := by
      nlinarith [invariant j i]
    calc
      _ = (j*(e j i+o j i)^2)*(o j i*(o j i+j*(e j i+o j i))) := by ring
      _ = _ := by rw [h]
  · rw [invariant]; ring

end Ramsey


namespace Ramsey
open OMA.S_oeis_a192062 Polynomial

noncomputable def scale (j : ℕ) : ℝ := Real.sqrt j
noncomputable def firstRoot (j : ℕ) : ℝ := (scale j + Real.sqrt ((j:ℝ)+4))/2
noncomputable def secondRoot (j : ℕ) : ℝ := (scale j - Real.sqrt ((j:ℝ)+4))/2

theorem scale_sq (j : ℕ) : scale j ^ 2 = (j:ℝ) := Real.sq_sqrt (by positivity)
theorem root_equations (j : ℕ) :
    firstRoot j+secondRoot j=scale j ∧ firstRoot j*secondRoot j= -1 := by
  dsimp [firstRoot,secondRoot]
  constructor
  · ring
  · nlinarith [scale_sq j,Real.sq_sqrt (show 0 ≤ (j:ℝ)+4 by positivity)]
theorem root_laws {j : ℕ} {z : ℝ} (hz : z=firstRoot j ∨ z=secondRoot j) :
    z^2=1+scale j*z := by
  have h := root_equations j
  rw [← h.1]
  rcases hz with rfl|rfl <;> nlinarith [h.2]

theorem root_integral {j : ℕ} {z : ℝ} (hz : z=firstRoot j ∨ z=secondRoot j) :
    IsIntegral ℤ z := by
  use (X^4 - C ((j:ℤ)+2)*X^2+1 : ℤ[X])
  constructor
  · monicity <;> decide
  · simp
    have kv := scale_sq j
    have v := root_laws hz
    nlinarith [congrArg (fun t : ℝ => t^2) (show z^2-1=scale j*z by linarith),
      congrArg (fun t : ℝ => t*z^2) kv]

theorem trace_roots (j k : ℕ) :
    ((aPair j k).1:ℝ)=firstRoot j^(2*k)+secondRoot j^(2*k) ∧
    scale j*((aPair j k).2:ℝ)=firstRoot j^(2*k+1)+secondRoot j^(2*k+1) := by
  induction k with
  | zero => norm_num [aPair,(root_equations j).1]
  | succ k ih =>
    have next (z : ℝ) (hz : z=firstRoot j ∨ z=secondRoot j) :
        z^(2*(k+1))=z^(2*k)+scale j*z^(2*k+1) ∧
        z^(2*(k+1)+1)=scale j*z^(2*k)+((j:ℝ)+1)*z^(2*k+1) := by
      have e := root_laws hz
      rw [show 2*(k+1)=2*k+2 by omega, pow_add z (2*k) 2,pow_succ z (2*k+2),pow_succ z (2*k)]
      constructor
      · rw [e]; ring
      · rw [pow_add z (2*k) 2]
        have z3 : z^2*z=scale j+((j:ℝ)+1)*z := by
          nlinarith [congrArg (fun a : ℝ => a*z) e,congrArg (fun a : ℝ => scale j*a) e,
            congrArg (fun a : ℝ => a*z) (scale_sq j)]
        linear_combination z^(2*k)*z3
    have a := next _ (Or.inl rfl)
    have b := next _ (Or.inr rfl)
    constructor
    · change (((aPair j k).1+j*(aPair j k).2 : ℕ):ℝ)=_
      push_cast; rw [a.1,b.1]
      nlinarith [ih.1,congrArg (fun x : ℝ => scale j*x) ih.2,
        congrArg (fun x : ℝ => x*((aPair j k).2:ℝ)) (scale_sq j)]
    · change scale j*(((aPair j k).1+(j+1)*(aPair j k).2 : ℕ):ℝ)=_
      push_cast; rw [a.2,b.2]
      nlinarith [congrArg (fun x : ℝ => scale j*x) ih.1,congrArg (fun x : ℝ => ((j:ℝ)+1)*x) ih.2]

noncomputable def normalizer (j n : ℕ) : ℝ := if n%2=0 then 1 else scale j

theorem A_roots (j n : ℕ) : normalizer j n*(A n j:ℝ) = firstRoot j^n+secondRoot j^n := by
  obtain ⟨k,h|h⟩ := Nat.even_or_odd' n <;> subst n
  · simpa [normalizer,evenA] using (trace_roots j k).1
  · simpa [normalizer,oddA,show (2*k+1)%2=1 by omega] using (trace_roots j k).2

end Ramsey

namespace Ramsey
open OMA.S_oeis_a192062 Polynomial
noncomputable def pnum (i : ℕ) := Nat.nth Nat.Prime i
noncomputable def order : ℕ → ℕ
  | 0 => 2
  | r+1 => order r*pnum (r+1)
noncomputable def degree : ℕ → ℕ
  | 0 => 1
  | r+1 => degree r*(pnum (r+1)-1)

theorem prime_num (i : ℕ) : (pnum i).Prime := Nat.prime_nth_prime _
theorem prime_inc : StrictMono pnum := Nat.nth_strictMono Nat.infinite_setOfPred_prime
theorem prime_odd (r : ℕ) : pnum (r+1)%2=1 := by
  have b := prime_inc (show 0<r+1 by omega)
  have two : pnum 0=2 := Nat.nth_prime_zero_eq_two
  exact Nat.odd_iff.mp ((prime_num _).odd_of_ne_two (by omega))
theorem new_prime {r s : ℕ} (h : r<s) : ¬pnum s ∣ order r := by
  induction r with
  | zero =>
    have lt := prime_inc h
    rw [show pnum 0=2 from Nat.nth_prime_zero_eq_two] at lt
    exact Nat.not_dvd_of_pos_of_lt (by decide) lt
  | succ r ih =>
    change ¬pnum s ∣ order r*pnum (r+1)
    intro bad
    rcases (prime_num s).dvd_mul.mp bad with d|d
    · exact ih (by omega) d
    · exact Nat.not_dvd_of_pos_of_lt (prime_num _).pos (prime_inc h) d

noncomputable def ratioRoot (j : ℕ) : ℝ := -(firstRoot j)^2
noncomputable def factor (r j n : ℕ) : ℝ :=
  secondRoot j^(degree r*n)*(cyclotomic (order r) ℝ).eval (ratioRoot j^n)

theorem factor_zero (j n : ℕ) :
    factor 0 j n=firstRoot j^n+secondRoot j^n := by
  have hf : secondRoot j * ratioRoot j=firstRoot j := by
    dsimp [ratioRoot]; nlinarith [congrArg (fun y : ℝ => y*firstRoot j) (root_equations j).2]
  simp only [factor,degree,order,one_mul,cyclotomic_two,eval_add,eval_X,eval_one,mul_add,mul_one,
    ← mul_pow,hf]

theorem factor_next (r j n : ℕ) :
    factor r j (pnum (r+1)*n)=factor (r+1) j n*factor r j n := by
  let p := pnum (r+1)
  let x := ratioRoot j^n
  have cyc := congrArg (eval x) (cyclotomic_expand_eq_cyclotomic_mul (prime_num (r+1))
    (new_prime (Nat.lt_succ_self r)) ℝ)
  simp only [expand_eval,eval_mul] at cyc
  have hp := (prime_num (r+1)).pos
  have size : degree r*(p*n)=degree (r+1)*n+degree r*n := by
    change degree r*(p*n)=degree r*(p-1)*n+degree r*n
    have e : p-1+1=p := by dsimp [p]; omega
    calc _ = degree r*((p-1+1)*n) := by rw [e]
         _ = _ := by ring
  have powx : ratioRoot j^(p*n)=x^p := by dsimp [x]; rw [← pow_mul,Nat.mul_comm]
  change secondRoot j^(degree r*(p*n))*_ = _
  simp only [factor,order] at *
  rw [size,pow_add,powx,cyc]
  ring

theorem integral_eval (f : ℤ[X]) {x : ℝ} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ ((f.map (Int.castRingHom ℝ)).eval x) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => simpa using ihp.add ihq
  | monomial n a =>
    simpa using (isIntegral_algebraMap (R:=ℤ) (A:=ℝ) (x:=a)).mul (hx.pow n)

theorem factor_integral (r j n : ℕ) : IsIntegral ℤ (factor r j n) := by
  unfold factor
  apply ((root_integral (j:=j) (Or.inr rfl)).pow _).mul
  rw [← map_cyclotomic_int]
  exact integral_eval _ ((((root_integral (j:=j) (Or.inl rfl)).pow 2).neg).pow _)

end Ramsey

namespace Ramsey
open OMA.S_oeis_a192062

theorem A_pos (j n : ℕ) : 0 < A n j := by
  have both (k : ℕ) : 0 < (aPair j k).1 ∧ 0 < (aPair j k).2 := by
    induction k with
    | zero => simp [aPair]
    | succ k ih =>
      change 0<(aPair j k).1+j*(aPair j k).2 ∧ 0<(aPair j k).1+(j+1)*(aPair j k).2
      omega
  unfold A; split <;> obtain ⟨_,_⟩ := both (n/2) <;> assumption

theorem stage_pos (r n j : ℕ) : 0<stage r n j := by
  induction r generalizing n with
  | zero => unfold stage; exact_mod_cast A_pos j n
  | succ r ih => exact div_pos (ih _) (ih _)

theorem parity (r n : ℕ) : (pnum (r+1)*n)%2=n%2 := by
  rw [Nat.mul_mod,prime_odd]; simp

noncomputable def weight (r j n : ℕ) : ℝ := if r=0 then normalizer j n else 1
theorem weight_same (r j n : ℕ) :
    weight r j (pnum (r+1)*n)=weight r j n := by simp [weight,normalizer,parity]
theorem weight_pos {j : ℕ} (hj : 0 < j) (r n : ℕ) : 0<weight r j n := by
  simp only [weight,normalizer]
  split
  · split
    · norm_num
    · exact Real.sqrt_pos.2 (by exact_mod_cast hj)
  · norm_num

theorem identifies {j : ℕ} (hj : 0<j) (r n : ℕ) :
    factor r j n=weight r j n*(stage r n j:ℝ) := by
  induction r generalizing n with
  | zero =>
    rw [factor_zero]; simpa [stage,weight] using (A_roots j n).symm
  | succ r ih =>
    let p := pnum (r+1)
    have s := factor_next r j n
    rw [ih (pnum (r+1)*n),ih n,weight_same] at s
    have w := (weight_pos hj r n).ne'
    have positive : (stage r n j:ℝ) ≠ 0 := by exact_mod_cast (stage_pos r n j).ne'
    simp only [weight, Nat.succ_ne_zero, if_false, one_mul, stage, Rat.cast_div]
    apply (eq_div_iff positive).mpr
    apply mul_left_cancel₀ w
    simpa only [pnum, mul_left_comm, mul_comm, mul_assoc] using s.symm

theorem zero_pair (k : ℕ) : aPair 0 k=(2,2*k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [aPair,ih]; omega

theorem zero_A (n : ℕ) : A n 0 = if n%2=0 then 2 else n := by
  simp only [A,zero_pair]
  split <;> omega

theorem first_zero (n : ℕ) : stage 1 n 0 = if n%2=0 then 1 else (pnum 1:ℚ) := by
  change (A (pnum (0+1)*n) 0:ℚ)/(A n 0:ℚ)=_
  rw [zero_A,zero_A,parity]
  split_ifs with h
  · norm_num
  · push_cast
    have hn : (n:ℚ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    field_simp

theorem later_zero (k n : ℕ) : stage (k+2) n 0=1 := by
  induction k generalizing n with
  | zero =>
    change stage 1 (pnum (1+1)*n) 0 / stage 1 n 0 = 1
    rw [first_zero,first_zero,parity]
    split
    · norm_num
    · exact div_self (by exact_mod_cast (prime_num 1).ne_zero)
  | succ k ih =>
    change stage (k+2) _ 0/stage (k+2) n 0=1
    rw [ih,ih]; norm_num

theorem integral_stages (r n j : ℕ) : ∃ z : ℤ, stage r n j = z := by
  rcases r with _|r
  · exact ⟨A n j,by simp [stage]⟩
  by_cases h : j=0
  · subst j
    rcases r with _|r
    · rw [first_zero]; split
      · exact ⟨1,by norm_num⟩
      · exact ⟨pnum 1,by simp⟩
    · exact ⟨1,by simpa using later_zero r n⟩
  have eq := identifies (by omega : 0<j) (r+1) n
  simp only [weight, Nat.succ_ne_zero, if_false, one_mul] at eq
  have integ := factor_integral (r+1) j n
  rw [eq] at integ
  have hr : IsIntegral ℤ (stage (r+1) n j) :=
    IsIntegral.tower_bot (algebraMap ℚ ℝ).injective integ
  obtain ⟨z,hz⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hr
  exact ⟨z,hz.symm⟩

end Ramsey

theorem OMA.solution : type_of% @OMA.S_oeis_a192062.main :=
  ⟨Ramsey.doubling, Ramsey.integral_stages,
    fun i j => (Ramsey.triangles j i).1, fun i j => (Ramsey.triangles j i).2⟩
