import Mathlib
noncomputable section

/-! Algebraic obstruction for the Gaussian boundary jets in every odd
dimension at least five. The variable is reflected so that the boundary
contact factor is (1+X)^(d+1). -/

open Polynomial
namespace GaussianOdd

/-- The first and third coefficients after multiplying by exp(zX). -/
def first (z : ℝ) (q : ℝ[X]) := q.coeff 1+z*q.coeff 0
def third (z : ℝ) (q : ℝ[X]) :=
  q.coeff 3+z*q.coeff 2+z^2/2*q.coeff 1+z^3/6*q.coeff 0

def residual (d : ℕ) (z t : ℝ) (q : ℝ[X]) :=
  X*q.derivative-C (d:ℝ)*q+C z*(X*q)+C t*(X*(X*q))

private theorem high (d n : ℕ) (z t : ℝ) (q : ℝ[X]) :
    (residual d z t q).coeff (n+2) =
      (n+2-(d:ℝ))*q.coeff (n+2)+z*q.coeff (n+1)+t*q.coeff n := by
  simp only [residual,coeff_add,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_derivative,Nat.cast_add,Nat.cast_one]
  ring

private theorem first_residual (d : ℕ) (z t : ℝ) (q : ℝ[X]) :
    first z (residual d z t q)=(1-(d:ℝ))*first z q := by
  simp only [first,residual,coeff_add,coeff_sub,coeff_X_mul,coeff_X_mul_zero,coeff_C_mul,coeff_derivative]
  push_cast; ring

private theorem third_residual (d : ℕ) (z t : ℝ) (q : ℝ[X]) :
    third z (residual d z t q)=(3-(d:ℝ))*third z q+t*first z q := by
  simp only [third,first,residual,coeff_add,coeff_sub,coeff_X_mul,coeff_X_mul_zero,coeff_C_mul,coeff_derivative]
  push_cast; ring

private theorem residual_nonzero {t : ℝ} (ht : 0<t) {q : ℝ[X]} (hq : q≠0) (d : ℕ) (z : ℝ) :
    residual d z t q ≠ 0 := by
  intro h
  have v := high d q.natDegree z t q
  rw [h,coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<q.natDegree+2),
    coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<q.natDegree+1)] at v
  have lead : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hq
  exact (mul_ne_zero ht.ne' lead) (by linarith)

private theorem degree_bound (d : ℕ) (z t : ℝ) (q : ℝ[X]) :
    (residual d z t q).natDegree  ≤  q.natDegree+2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  obtain ⟨n,rfl⟩ : ∃ n, i=n+2 := ⟨i-2,by omega⟩
  rw [high,coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<n+2),
    coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<n+1),
    coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<n)]
  ring

private def productLine (m : ℕ) (a b : ℝ) : ℝ[X] :=
  C b*(X*(1+X)^m)+C a*(1+X)^m

private theorem product_coeffs (m : ℕ) (a b : ℝ) :
    let p := productLine m a b
    p.coeff 0=a ∧ p.coeff 1=b+a*m ∧
    p.coeff 2=b*m+a*m.choose 2 ∧ p.coeff 3=b*m.choose 2+a*m.choose 3 := by
  dsimp only
  simp [productLine,coeff_X_mul,coeff_one_add_X_pow]

private theorem two_odd_coefficients (m : ℕ) (hm : 4 ≤ m) (z a b : ℝ) (hz : 0<z)
    (h1 : first z (productLine m a b)=0) (h3 : third z (productLine m a b)=0) :
    a=0 ∧ b=0 := by
  obtain ⟨v0,v1,v2,v3⟩ := product_coeffs m a b
  rw [first,v0,v1] at h1
  rw [third,v0,v1,v2,v3] at h3
  have c2 := Nat.choose_succ_right_eq m 1
  have c3 := Nat.choose_succ_right_eq m 2
  simp only [Nat.reduceAdd,Nat.choose_one_right] at c2 c3
  have m1 : 1 ≤ m := by omega
  have m2 : 2 ≤ m := by omega
  have e2 : (m.choose 2:ℝ)*2 = (m:ℝ)*(m-1) := by
    simpa [Nat.cast_sub m1] using congrArg (fun x : ℕ => (x:ℝ)) c2
  have e3 : (m.choose 3:ℝ)*3 = (m.choose 2:ℝ)*(m-2) := by
    simpa [Nat.cast_sub m2] using congrArg (fun x : ℕ => (x:ℝ)) c3
  have hb : b= -a*((m:ℝ)+z) := by linarith
  rw [hb] at h3
  let V := (m:ℝ)*(m-1)*(m+1)+3*m^2*z+3*m*z^2+z^3
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hm1 : 0<(m:ℝ)-1 := by linarith
  have pos : 0<V := by dsimp [V]; positivity
  have eq : a*V=0 := by
    dsimp [V]
    linear_combination -3*h3+(a*((2:ℝ)*m+2)/2)*(-e2)+a*e3
  have ha := (mul_eq_zero.mp eq).resolve_right pos.ne'
  exact ⟨ha,by simp [ha] at hb; exact hb⟩

/-- No nonzero exterior polynomial of the admissible degree can have the
Gaussian contact at the boundary and the first two required odd coefficients
at the origin. At d=3 only the first odd coefficient is required. -/
theorem no_matching_odd (d : ℕ) (hd : 3 ≤ d) (z t : ℝ) (hz : 0<z) (ht : 0<t)
    (q : ℝ[X]) (qn : q≠0) (qd : q.natDegree ≤ d)
    (contact : (1+X)^(d+1) ∣ residual d z t q)
    (parity1 : first z q=0) (parity3 : d=3 ∨ third z q=0) : False := by
  let r := residual d z t q
  have rn : r≠0 := residual_nonzero ht qn d z
  have r1 : first z r=0 := by simp [r,first_residual,parity1]
  have r3 : third z r=0 := by
    rw [show r=residual d z t q from rfl,third_residual,parity1]
    rcases parity3 with h|h
    · simp [h]
    · simp [h]
  obtain ⟨l,hl⟩ := contact
  have ln : l≠0 := by intro h; apply rn; simp [r,hl,h]
  have bn : (1+(X:ℝ[X]))≠0 := by
    rw [add_comm,←(C_1 : C (1:ℝ)=1)]
    exact X_add_C_ne_zero 1
  have deg : ((1+(X:ℝ[X]))^(d+1)).natDegree=d+1 := by
    rw [natDegree_pow,add_comm (1:ℝ[X]) X,←(C_1 : C (1:ℝ)=1),natDegree_X_add_C]; simp
  have eqdeg := congrArg Polynomial.natDegree hl
  rw [natDegree_mul (pow_ne_zero _ bn) ln,deg] at eqdeg
  have ldeg : l.natDegree ≤ 1 := by have h := degree_bound d z t q; omega
  let a := l.coeff 0
  let b := l.coeff 1
  have identity : r=productLine (d+1) a b := by
    change residual d z t q=_
    rw [hl,eq_X_add_C_of_natDegree_le_one ldeg]
    dsimp [productLine,a,b]; ring
  rw [identity] at r1 r3
  obtain ⟨ha,hb⟩ := two_odd_coefficients (d+1) (by omega) z a b hz r1 r3
  exact rn (by rw [identity,ha,hb]; simp [productLine])

end GaussianOdd


open Polynomial
open scoped ContDiff
namespace GaussianOdd

/-- Finite Taylor data at a common base point. -/
def Agree (n : ℕ) (x : ℝ) (f g : ℝ → ℝ) :=
  ∀ i ≤ n, iteratedDeriv i f x=iteratedDeriv i g x

private theorem agree_mul {n : ℕ} {x : ℝ} {f g u : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hu : ContDiff ℝ ∞ u)
    (h : Agree n x f g) : Agree n x (fun y => u y*f y) (fun y => u y*g y) := by
  intro i hi
  rw [iteratedDeriv_fun_mul (hu.of_le (mod_cast le_top)).contDiffAt
    (hf.of_le (mod_cast le_top)).contDiffAt,
    iteratedDeriv_fun_mul (hu.of_le (mod_cast le_top)).contDiffAt
    (hg.of_le (mod_cast le_top)).contDiffAt]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h (i-j) (by omega)]

private theorem agree_add {n : ℕ} {x : ℝ} {f g u v : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : Agree n x f g) (k : Agree n x u v) :
    Agree n x (fun y => f y+u y) (fun y => g y+v y) := by
  intro i hi
  rw [iteratedDeriv_fun_add (hf.of_le (mod_cast le_top)).contDiffAt
    (hu.of_le (mod_cast le_top)).contDiffAt,
    iteratedDeriv_fun_add (hg.of_le (mod_cast le_top)).contDiffAt
    (hv.of_le (mod_cast le_top)).contDiffAt,h i hi,k i hi]

private theorem agree_deriv {n : ℕ} {x : ℝ} {f g : ℝ → ℝ} (h : Agree (n+1) x f g) :
    Agree n x (deriv f) (deriv g) := by
  intro i hi
  rw [←iteratedDeriv_succ',←iteratedDeriv_succ']
  exact h (i+1) (by omega)

def gaussian (d : ℕ) (z t x : ℝ) :=
  x^d*Real.exp (-z*x-t*x^2/2)

private theorem gaussian_ode (d : ℕ) (z t x : ℝ) :
    x*deriv (gaussian d z t) x+(-(d:ℝ)+z*x+t*x^2)*gaussian d z t x=0 := by
  have hd : HasDerivAt (fun y : ℝ => -z*y-t*y^2/2) (-z-t*(2*x)/2) x := by
    have h₁ : HasDerivAt (fun y : ℝ => -z*y) (-z) x := by
      simpa using (hasDerivAt_id x).const_mul (-z)
    have h₂ : HasDerivAt (fun y : ℝ => t*y^2/2) (t*(2*x)/2) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul t).div_const 2
    exact h₁.sub h₂
  have h := ((hasDerivAt_pow d x).fun_mul hd.exp).deriv
  change x*deriv (fun y : ℝ => y^d*Real.exp (-z*y-t*y^2/2)) x+_ = _
  rw [h]
  unfold gaussian
  cases d with
  | zero => simp; ring
  | succ d => simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]; ring

private theorem polynomial_iterated (i : ℕ) (p : ℝ[X]) :
    iteratedDeriv i p.eval = (derivative^[i] p).eval := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ',show deriv p.eval=p.derivative.eval from funext fun _ => p.deriv,
      ih,Function.iterate_succ_apply]

private theorem power_divides_of_vanishing (p : ℝ[X]) (n : ℕ)
    (h : ∀ i<n, iteratedDeriv i p.eval (-1)=0) : (1+X)^n∣p := by
  have div : X^n ∣ taylor (-1:ℝ) p := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [taylor_coeff]
    have hv := h i hi
    rw [polynomial_iterated] at hv
    have eq := congrFun (factorial_smul_hasseDeriv (R:=ℝ) (k:=i)) p
    rw [←eq] at hv
    change (i.factorial • hasseDeriv i p).eval (-1) = 0 at hv
    simp only [nsmul_eq_mul, eval_natCast_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by positivity)
  obtain ⟨l,hl⟩ := div
  have eq := congrArg (taylor (1:ℝ)) hl
  rw [taylor_taylor,add_neg_cancel,taylor_zero,taylor_mul,taylor_X_pow,C_1,add_comm X 1] at eq
  exact ⟨taylor 1 l,eq⟩

/-- Exact matching of the derivatives of an exterior polynomial and the
reflected radial Gaussian yields high order contact for its ODE residual. -/
theorem gaussian_contact (d : ℕ) (z t : ℝ) (q : ℝ[X])
    (h : Agree (d+1) (-1) q.eval (gaussian d z t)) :
    (1+X)^(d+1) ∣ X*q.derivative-C (d:ℝ)*q+C z*(X*q)+C t*(X*(X*q)) := by
  let f := gaussian d z t
  let a (x : ℝ) := -(d:ℝ)+z*x+t*x^2
  have hf : ContDiff ℝ ∞ f := by unfold f gaussian; fun_prop
  have hq : ContDiff ℝ ∞ q.eval := by
    exact q.contDiff_aeval (𝕜:=ℝ) ∞
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have d1 := agree_mul (contDiff_infty_iff_deriv.mp hq).2 (contDiff_infty_iff_deriv.mp hf).2 (u:=id) contDiff_id (agree_deriv h)
  have d2 := agree_mul hq hf ha (n:=d) (x:=(-1)) (fun i hi => h i (by omega))
  have both := agree_add (contDiff_id.mul (contDiff_infty_iff_deriv.mp hq).2) (contDiff_id.mul (contDiff_infty_iff_deriv.mp hf).2) (ha.mul hq) (ha.mul hf) d1 d2
  have l : (fun y : ℝ => id y*deriv q.eval y+a y*q.eval y) =
      (X*q.derivative-C (d:ℝ)*q+C z*(X*q)+C t*(X*(X*q))).eval := by
    funext x
    simp [a,Polynomial.deriv]
    ring
  have r : (fun y : ℝ => id y*deriv f y+a y*f y) = fun _ => 0 := by
    funext x; exact gaussian_ode d z t x
  apply power_divides_of_vanishing
  intro i hi
  have hv := both i (by omega)
  rw [l,r] at hv
  simpa using hv

end GaussianOdd

open Polynomial
open scoped ContDiff
namespace GaussianOdd

/-- Polynomial representatives of all decaying radial modes in dimension
2k+3. Raising the dimension adds the exponential seed and differentiates
the entire previous space using the radial operator. -/
def Exterior (z : ℝ) : ℕ → ℝ[X] → Prop
  | 0, q => q.natDegree ≤ 1
  | k+1, q => ∃ (a : ℝ) (p : ℝ[X]), Exterior z k p ∧
      q=C a*X^(2*k+3)-residual (2*k+1) z 0 p

private theorem seed_first (n : ℕ) (hn : 2 ≤ n) (z a : ℝ) :
    first z (C a * X^n)=0 := by
  simp [first,coeff_C_mul,coeff_X_pow,show 0≠n by omega,show 1≠n by omega]

private theorem seed_third (n : ℕ) (hn : 4 ≤ n) (z a : ℝ) :
    third z (C a * X^n)=0 := by
  simp [third,coeff_C_mul,coeff_X_pow,show 0≠n by omega,show 1≠n by omega,
    show 2≠n by omega,show 3≠n by omega]

private theorem first_sub (z : ℝ) (p q : ℝ[X]) :
    first z (p-q)= first z p-first z q := by simp [first,coeff_sub]; ring

private theorem third_sub (z : ℝ) (p q : ℝ[X]) :
    third z (p-q)= third z p-third z q := by simp [third,coeff_sub]; ring

private theorem mode_bounds (k : ℕ) (z : ℝ) (p : ℝ[X]) (h : Exterior z k p) :
    p.natDegree ≤ 2*k+1 ∧ (1 ≤ k → first z p=0) ∧ (2 ≤ k → third z p=0) := by
  induction k generalizing p with
  | zero =>
    refine ⟨h,?_,?_⟩ <;> omega
  | succ k ih =>
    obtain ⟨a,q,hq,rfl⟩ := h
    obtain ⟨degree,h1,h3⟩ := ih q hq
    have n : 2*(k+1)+1=2*k+3 := by omega
    rw [n]
    refine ⟨?_,?_,?_⟩
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le ..).trans (natDegree_X_pow_le _)
      · exact (degree_bound (2*k+1) z 0 q).trans (by omega)
    · intro _
      rw [first_sub,seed_first _ (by omega) z a,first_residual]
      by_cases hk : k=0
      · simp [hk]
      · simp [h1 (by omega)]
    · intro hlev
      rw [third_sub,seed_third _ (by omega) z a,third_residual]
      by_cases hk : k=1
      · norm_num [hk]
      · simp [h3 (by omega)]

/-- In every odd dimension n=2k+3 at least five, no decaying exterior mode
combination agrees with the radial Gaussian through its first n-1 derivatives. -/
theorem no_odd_gaussian_exterior (k : ℕ) (hk : 1 ≤ k) (z t : ℝ) (hz : 0<z) (ht : 0<t)
    (q : ℝ[X]) (mode : Exterior z k q)
    (matchAt : Agree (2*k+2) (-1) q.eval (gaussian (2*k+1) z t)) : False := by
  obtain ⟨deg,par1,par3⟩ := mode_bounds k z q mode
  have qn : q≠0 := by
    intro h
    have eq := matchAt 0 (by omega)
    simp [h,gaussian,Real.exp_ne_zero] at eq
  apply no_matching_odd (2*k+1) (by omega) z t hz ht q qn deg
  · exact gaussian_contact (2*k+1) z t q matchAt
  · exact par1 hk
  · by_cases small : k=1
    · exact Or.inl (by omega)
    · exact Or.inr (par3 (by omega))

end GaussianOdd
