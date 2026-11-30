import OMAStatements.S_oeis_a307743
import Mathlib.NumberTheory.Chebyshev

/-!
# The prime-power contribution to Serov's weighted Chebyshev function

I. V. Serov introduced A307742 and A307743 in 2019. Write q for the
A064097 quasi-logarithm and a(n) for the sum of q(p) over prime powers
p^j up to n. The original A064097 definition is completely additive.
We derive it here from the catalogue recurrence. The prime-power
reindexing follows Mathlib's proof of Chebyshev.psi_eq_sum_mul_log_prime.
The A064097 desk also has stronger results on q itself, including
asymptotic decay of 2^q(n)/n². The November 30 A307743 note by
@perturbedmuffin identified the weighted prime-sum question.

Here a(n) is exactly q(lcm(1,...,n)). It satisfies
  psi(n) ≤ a(n) log 2 ≤ 2 psi(n),
and in particular n/2 ≤ a(n) for n ≥ 6. Our elementary source of
these inequalities is n ≤ 2^q(n) ≤ n². At an odd argument the first
descent produces an even argument, and the next step halves it.

Write P(n) for the sum of 1+q(p-1) over primes p ≤ n. The contribution
a(n)-P(n) of proper prime powers is at most a constant times sqrt n,
by the classical Chebyshev bound for psi-theta. It is at least
a(floor(sqrt n)): squaring embeds every previous prime power into
the proper powers with its weight unchanged. The contribution thus
has exactly square-root order.

The requested square-root approximation is equivalent to the following
two estimates on primes alone. First P(n)/n has a limit of Serov's
specified form. Second P(2n)-2P(n) has square-root size. For sufficiency,
iterate the doubling estimate up to 2^k n, divide by 2^k, and take
the limit with n fixed. A doubling bound D gives the explicit resulting
error 3D sqrt n. Both prime estimates remain open.

Sources: https://oeis.org/A307743 and https://oeis.org/A064097.
-/

namespace ParallelQuasi
open OMA.S_oeis_a307743 Nat Finset Filter Real
open scoped Asymptotics Topology

theorem q_one : q 1 = 0 := by rw [q]; simp

theorem step {n : ℕ} (h : 1 < n) : q n = 1 + q (n - n/n.minFac) := by
  rw [q, dif_neg (by omega : ¬n≤1)]

theorem twice {k : ℕ} (h : 0<k) : q (2*k) = 1+q k := by
  rw [step (by omega),show (2*k).minFac=2 from (Nat.minFac_eq_two_iff _).mpr (dvd_mul_right 2 k)]
  congr 2
  omega

theorem geometric (n : ℕ) (pos : 0<n) : n≤2^(q n) ∧ 2^(q n)≤n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases n1 : n=1
    · simp [n1,q_one]
    have n2 : 1<n := by omega
    let p := n.minFac
    let t := n/p
    have pp : p.Prime := minFac_prime n1
    have p2 := pp.two_le
    have eqn : p*t=n := Nat.mul_div_cancel' (minFac_dvd n)
    have tp : 0<t := Nat.div_pos (minFac_le pos) pp.pos
    have tn : t<n := Nat.div_lt_self pos pp.one_lt
    have two : 2*t≤n := by nlinarith
    have vpos : 0<n-t := by omega
    have vlt : n-t<n := by omega
    have a := ih (n-t) vlt vpos
    have s : q n = 1+q (n-t) := step n2
    constructor
    · rw [s,pow_add]
      norm_num
      omega
    · by_cases e : 2∣n
      · obtain ⟨k,hk⟩ := e
        have kp : 0<k := by omega
        have h := (ih k (by omega) kp).2
        rw [hk,twice kp,pow_add]
        nlinarith
      · have oddv : 2∣n-t := by
          have hn : n%2=1 := by omega
          have ht : t%2=1 := by
            by_contra bad
            have ee : 2∣t := by omega
            exact e (eqn ▸ dvd_mul_of_dvd_right ee p)
          omega
        obtain ⟨k,hk⟩ := oddv
        have kp : 0<k := by omega
        have h := (ih k (by omega) kp).2
        rw [s,hk,twice kp,pow_add,pow_add]
        nlinarith

theorem weight_bounds (n : ℕ) (np : 0<n) :
    Real.log n ≤ (q n : ℝ)*Real.log 2 ∧ (q n : ℝ)*Real.log 2 ≤ 2*Real.log n := by
  obtain ⟨lo,up⟩ := geometric n np
  have h₁ := Real.log_le_log (by exact_mod_cast np : 0<(n:ℝ)) (by exact_mod_cast lo : (n:ℝ) ≤ (2:ℝ)^(q n))
  have h₂ := Real.log_le_log (by positivity : 0<(2:ℝ)^(q n)) (by exact_mod_cast up : (2:ℝ)^(q n)≤(n:ℝ)^2)
  simpa only [Real.log_pow,Nat.cast_ofNat] using And.intro h₁ h₂

theorem weighted_lambda (n : ℕ) :
    ArithmeticFunction.vonMangoldt n ≤ (b n : ℝ)*Real.log 2 ∧
    (b n : ℝ)*Real.log 2 ≤ 2*ArithmeticFunction.vonMangoldt n := by
  rw [ArithmeticFunction.vonMangoldt_apply,b,lamExp]
  split_ifs with pp
  · exact weight_bounds _ (Nat.minFac_pos n)
  · simp [q_one]

theorem prime_step {p : ℕ} (h : p.Prime) : b p=1+q (p-1) := by
  simp [b,lamExp,h.prime.isPrimePow,h.minFac_eq,step h.one_lt,Nat.div_self h.pos]

theorem A_sum (n : ℕ) : (a n : ℝ)=∑k∈Ioc 0 n,(b k : ℝ) := by
  have sets : Icc 1 n = Ioc 0 n := by ext k; simp; omega
  simp [a,sets]

theorem chebyshev_bounds (n : ℕ) :
    Chebyshev.psi n ≤ (a n : ℝ)*Real.log 2 ∧ (a n : ℝ)*Real.log 2 ≤ 2*Chebyshev.psi n := by
  rw [A_sum,Chebyshev.psi,Nat.floor_natCast,Finset.sum_mul,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => (weighted_lambda k).1,
    Finset.sum_le_sum fun k _ => (weighted_lambda k).2⟩

theorem q_factorization (n : ℕ) (np : 0<n) : q n = (n.primeFactorsList.map q).sum := by
  let h := fun (x:ℕ) => (x.primeFactorsList.map q).sum
  have mult (x y:ℕ) (xp:0<x) (yp:0<y) : h (x*y)=h x + h y := by
    have perm := (Nat.perm_primeFactorsList_mul xp.ne' yp.ne').map q
    simpa [h] using perm.sum_eq
  change q n=h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases base : n=1
    · simp [base,h,q_one]
    let p := n.minFac
    let t := n/p
    have hp : p.Prime := minFac_prime base
    have pt : p*t=n := Nat.mul_div_cancel' (minFac_dvd n)
    have tp : 0<t := div_pos (minFac_le np) hp.pos
    have tn : t<n := div_lt_self np hp.one_lt
    have pp : 0<p-1 := by have := hp.one_lt;omega
    have pred : p-1<n := by have := minFac_le np;change n.minFac-1<n;omega
    have smaller : (p-1)*t=n-t := by rw [Nat.sub_mul,pt];simp
    have posnext : 0<(p-1)*t := Nat.mul_pos pp tp
    have nnext : (p-1)*t<n := by rw [smaller];omega
    have pstep : q p=1+q (p-1) := by simp [step hp.one_lt,hp.minFac_eq,Nat.div_self hp.pos]
    calc
      q n = 1+q ((p-1)*t) := by rw [step (by omega : 1<n),smaller]
      _ = 1+(h (p-1)+h t) := by rw [ih _ nnext posnext,mult _ _ pp tp]
      _ = q p+h t := by rw [pstep,ih _ pred pp];omega
      _ = h (p*t) := by rw [mult _ _ hp.pos tp];simp [h,Nat.primeFactorsList_prime hp]
      _ = h n := by rw [pt]

theorem q_mul (x y : ℕ) (xp : 0<x) (yp : 0<y) : q (x*y)=q x+q y := by
  rw [q_factorization _ (Nat.mul_pos xp yp),q_factorization _ xp,q_factorization _ yp]
  simpa using ((Nat.perm_primeFactorsList_mul xp.ne' yp.ne').map q).sum_eq

theorem lcm_formula (n : ℕ) : a n=q (Nat.lcmUpto n) := by
  have bzero (m : ℕ) (hm : ¬IsPrimePow m) : b m=0 := by simp [b,lamExp,hm,q_one]
  have sumP : a n=∑p∈primesLE n,p.log n*q p := calc
    _ = ∑m∈Icc 1 n,b m := rfl
    _ = ∑m∈((Icc 1 n).filter Prime).biUnion (fun p => image (p ^ ·) (Icc 1 (p.log n))),b m := by
      refine (sum_subset (fun z hz => ?_) (fun x hx missing => ?_)).symm
      · simp only [mem_biUnion,mem_filter,mem_Icc,mem_image] at hz ⊢
        obtain ⟨p,_,k,⟨_,hk⟩,rfl⟩ := hz
        exact ⟨by grind,pow_le_of_le_log (by grind) hk⟩
      · apply bzero
        rintro primePower
        obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp primePower
        have hpn : p≤n := (le_of_dvd (by have := (mem_Icc.mp hx).1;omega) (dvd_pow_self p hk.ne')).trans (mem_Icc.mp hx).2
        exact missing (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,hpn⟩,hp⟩,
          mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,le_log_of_pow_le hp.one_lt (mem_Icc.mp hx).2⟩,rfl⟩⟩)
    _ = ∑p∈Icc 1 n with p.Prime,∑m∈image (fun k => p^k) (Icc 1 (p.log n)),b m := by
      rw [sum_biUnion <| by rw [pairwiseDisjoint_iff];grind [Prime.pow_inj']]
    _ = ∑p∈primesLE n, ∑k∈Icc 1 (p.log n), b (p^k) := by
      refine sum_congr (primesLE_eq_filter_Icc_one n).symm fun p hp => ?_
      exact sum_image fun a _ b _ hab => Nat.pow_right_injective (two_le_of_mem_primesLE hp) hab
    _ = ∑p∈primesLE n, ∑k∈Icc 1 (p.log n),q p := by
      refine sum_congr rfl fun p hp => sum_congr rfl fun k hk => ?_
      have pp := prime_of_mem_primesLE hp
      have kp : 0<k := (mem_Icc.mp hk).1
      simp [b,lamExp,isPrimePow_pow_iff kp.ne',pp.prime.isPrimePow,pow_minFac kp.ne',pp.minFac_eq]
    _ = _ := by simp
  have prod (S : Finset ℕ) (f : ℕ→ℕ) (hf : ∀x∈S,0<f x) : q (∏x∈S,f x)=∑x∈S,q (f x) := by
    induction S using Finset.induction_on with
    | empty => simp [q_one]
    | @insert x S hx ih =>
      rw [prod_insert hx,sum_insert hx,q_mul _ _ (hf _ (mem_insert_self _ _)) (Finset.prod_pos (by grind)),ih (by grind)]
  have pw (p e : ℕ) (pp : 0<p) : q (p^e)=e*q p := by
    induction e with
    | zero => simp [q_one]
    | succ e ih => rw [pow_succ,q_mul _ _ (by positivity) pp,ih];ring
  rw [sumP,Nat.lcmUpto_eq_prod_pow_log,prod _ _ (fun p hp => pow_pos (prime_of_mem_primesLE hp).pos _)]
  exact sum_congr rfl fun p hp => (pw _ _ (prime_of_mem_primesLE hp).pos).symm

theorem dyadic (F : ℕ → ℝ) (L D : ℝ) (N : ℕ) (dp : 0≤D)
    (mean : Tendsto (fun t : ℕ => F t / (t:ℝ)) atTop (𝓝 L))
    (osc : ∀t≥N, |F (2*t)-2*F t| ≤ D*Real.sqrt t) :
    ∀n≥max 1 N, |F n-L*(n:ℝ)| ≤ 3*D*Real.sqrt n := by
  intro n lower
  have np : 0<n := by omega
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  let y := fun k : ℕ => 2^k*n
  have ystep (k) : y (k+1)=2*y k := by simp [y,pow_succ];ring
  have yr (k) : (y k:ℝ)=(2:ℝ)^k*n := by simp [y]
  have lowerY (k) : N≤y k := by
    have powpos : 0<2^k := by positivity
    simp only [y]
    exact (le_trans (by omega : N≤n) (Nat.le_mul_of_pos_left n powpos))
  have s2 : Real.sqrt 2≤(5/3:ℝ) := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  have chain (k : ℕ) :
      |F (y k) - (2:ℝ)^k*F n| + (3*D)*Real.sqrt (y k) ≤ (2:ℝ)^k*(3*D*Real.sqrt n) := by
    induction k with
    | zero => simp [y]
    | succ k ih =>
      have tri := abs_add_le (F (2*y k)-2*F (y k)) (2*(F (y k)-(2:ℝ)^k*F n))
      rw [show F (2*y k)-2*F (y k)+(2*(F (y k)-(2:ℝ)^k*F n))=F (2*y k)-(2:ℝ)^(k+1)*F n by rw [pow_succ];ring,
        abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at tri
      have os := osc _ (lowerY k)
      rw [ystep,Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
      have sqle := mul_le_mul_of_nonneg_right s2 (Real.sqrt_nonneg (y k))
      have rr := mul_le_mul_of_nonneg_left sqle (mul_nonneg (by norm_num : (0:ℝ)≤3) dp)
      rw [pow_succ (2:ℝ) k] at tri ⊢
      linarith
  have upper (k : ℕ) : |(F (y k)/(y k:ℝ))*(n:ℝ) - F n| ≤ 3*D*Real.sqrt n := by
    have h := chain k
    have p : 0<(2:ℝ)^k := by positivity
    have drop : |F (y k)-(2:ℝ)^k*F n|≤(2:ℝ)^k*(3*D*Real.sqrt n) :=
      le_trans (by linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) dp) (Real.sqrt_nonneg (y k))]) h
    have eqn : F (y k)/(y k:ℝ)*(n:ℝ)-F n = (F (y k)-(2:ℝ)^k*F n)/(2:ℝ)^k := by
      rw [yr];field_simp
    rw [eqn,abs_div,abs_of_pos p,div_le_iff₀ p]
    simpa only [mul_comm (3*D*Real.sqrt n)] using drop
  have ytop : Tendsto y atTop atTop := by
    apply tendsto_atTop_mono (f:=fun k : ℕ => (2:ℕ)^k) (fun k => ?_)
    · exact tendsto_pow_atTop_atTop_of_one_lt (by decide)
    · change 2^k≤2^k*n
      exact Nat.le_mul_of_pos_right _ np
  have lim := (((mean.comp ytop).mul_const (n:ℝ)).sub_const (F n)).abs
  have res := le_of_tendsto lim (Eventually.of_forall upper)
  simpa only [abs_sub_comm] using res

theorem elementary_size (n : ℕ) (hn : 6≤n) :
    (n:ℝ)/2 ≤ (a n:ℝ) ∧ (a n:ℝ)*Real.log 2 ≤ 2*(Real.log 4+4)*n := by
  have power (j : ℕ) : (j+6+1)^2 ≤ 2^(j+6) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show (j+1+6)=(j+6)+1 by omega,pow_succ (2:ℕ) (j+6)]
      calc
        _ ≤ 2*(j+6+1)^2 := by ring_nf;omega
        _ ≤ _ := by omega
  have pn : (n+1)^2≤2^n := by simpa only [Nat.sub_add_cancel hn] using power (n-6)
  have logs := Real.log_le_log (by positivity : 0<((n:ℝ)+1)^2) (by exact_mod_cast pn : ((n:ℝ)+1)^2≤(2:ℝ)^n)
  rw [Real.log_pow,Real.log_pow] at logs
  norm_num at logs
  have geom := chebyshev_bounds n
  have low := Chebyshev.psi_ge n
  have up := Chebyshev.psi_le_const_mul_self (by positivity : 0≤(n:ℝ))
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · apply (le_of_mul_le_mul_right (a:=Real.log 2) (by linarith [geom.1] : (n:ℝ)/2*Real.log 2≤(a n:ℝ)*Real.log 2) lp)
  · linarith

theorem prime_evidence :
    let primeSum := fun n : ℕ => ∑ p ∈ (Ioc 0 n).filter Nat.Prime, (1+(q (p-1):ℝ))
    (∀n : ℕ, 0≤(a n:ℝ)-primeSum n ∧ ((a n:ℝ)-primeSum n)*Real.log 2 ≤ 2*(Chebyshev.psi n-Chebyshev.theta n)) ∧
    (∀n : ℕ, (a n.sqrt:ℝ)≤(a n:ℝ)-primeSum n) ∧
    (∃E : ℝ, 0≤E ∧ ∀n : ℕ, |(a n:ℝ)-primeSum n|≤E*Real.sqrt n) ∧
    ((type_of% @OMA.S_oeis_a307743.main) ↔ (∃c : ℝ, Tendsto (fun n : ℕ => primeSum n/(n:ℝ)) atTop (𝓝 (2*(c+1)/c))) ∧ (∃D : ℝ, 0≤D ∧ ∃N : ℕ, ∀n≥N, |primeSum (2*n)-2*primeSum n| ≤ D*Real.sqrt n)) := by
  let primeSum := fun n : ℕ => ∑ p ∈ (Ioc 0 n).filter Nat.Prime, (1+(q (p-1):ℝ))
  change (∀n : ℕ, 0≤(a n:ℝ)-primeSum n ∧ ((a n:ℝ)-primeSum n)*Real.log 2 ≤ 2*(Chebyshev.psi n-Chebyshev.theta n)) ∧
    (∀n : ℕ, (a n.sqrt:ℝ)≤(a n:ℝ)-primeSum n) ∧
    (∃E : ℝ, 0≤E ∧ ∀n : ℕ, |(a n:ℝ)-primeSum n|≤E*Real.sqrt n) ∧
    ((type_of% @OMA.S_oeis_a307743.main) ↔ (∃c : ℝ, Tendsto (fun n : ℕ => primeSum n/(n:ℝ)) atTop (𝓝 (2*(c+1)/c))) ∧ (∃D : ℝ, 0≤D ∧ ∃N : ℕ, ∀n≥N, |primeSum (2*n)-2*primeSum n| ≤ D*Real.sqrt n))
  have prime_tail (n : ℕ) :
      0 ≤ (a n : ℝ)-primeSum n ∧
      ((a n : ℝ)-primeSum n)*Real.log 2 ≤ 2*(Chebyshev.psi n-Chebyshev.theta n) := by
    classical
    have split := Finset.sum_filter_add_sum_filter_not (Ioc 0 n) Nat.Prime (fun k => (b k:ℝ))
    have matchP : ∑p∈(Ioc 0 n).filter Nat.Prime,(b p:ℝ) = primeSum n := by
      apply sum_congr rfl
      intro p hp
      rw [prime_step (mem_filter.mp hp).2]
      push_cast
      rfl
    rw [matchP,←A_sum] at split
    rw [show (a n:ℝ)-primeSum n=∑k∈(Ioc 0 n).filter (fun k => ¬k.Prime),(b k:ℝ) by linarith,
      Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,Finset.sum_mul,Finset.mul_sum]
    exact ⟨Finset.sum_nonneg (by intros; positivity),Finset.sum_le_sum fun k _ => (weighted_lambda k).2⟩
  have tail_two_sided (n : ℕ) :
      (a n.sqrt:ℝ) ≤ (a n:ℝ)-primeSum n := by
    classical
    let S := Ioc 0 (Nat.sqrt n)
    let T := (Ioc 0 n).filter (fun k => ¬ k.Prime)
    have sq_b (k : ℕ) : b (k^2)=b k := by
      by_cases pp : IsPrimePow k
      · simp [b,lamExp,isPrimePow_pow_iff (by decide : 2≠0),Nat.pow_minFac (by decide : 2≠0),pp]
      · simp [b,lamExp,isPrimePow_pow_iff (by decide : 2≠0),pp]
    have sub : S.image (fun k : ℕ => k^2) ⊆ T := by
      intro z hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      obtain ⟨kp,kn⟩ := mem_Ioc.mp hk
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨by positivity,?_⟩,?_⟩
      · exact (Nat.pow_le_pow_left kn 2).trans (Nat.sqrt_le' n)
      · exact Nat.Prime.not_prime_pow (by decide)
    have inject : Function.Injective (fun k : ℕ => k^2) := by intro a b h; nlinarith
    have hle := Finset.sum_le_sum_of_subset_of_nonneg sub (f:=fun k:ℕ => (b k:ℝ)) (by intros;positivity)
    rw [Finset.sum_image (fun _ _ _ _ e => inject e)] at hle
    simp_rw [sq_b] at hle
    have split := Finset.sum_filter_add_sum_filter_not (Ioc 0 n) Nat.Prime (fun k => (b k:ℝ))
    have mp : ∑p∈(Ioc 0 n).filter Nat.Prime,(b p:ℝ) = primeSum n := by
      apply sum_congr rfl
      intro p hp
      rw [prime_step (mem_filter.mp hp).2]
      push_cast
      rfl
    rw [mp,←A_sum] at split
    change (∑ k∈Ioc 0 n.sqrt,(b k:ℝ)) ≤ ∑ k ∈ (Ioc 0 n).filter (fun k => ¬k.Prime),(b k:ℝ) at hle
    rw [←A_sum] at hle
    linarith
  have tail_upper : ∃E : ℝ, 0≤E ∧ ∀ n : ℕ, |(a n:ℝ)-primeSum n| ≤ E*Real.sqrt n := by
    obtain ⟨C,h⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨2*max C 0/Real.log 2,by positivity,?_⟩
    intro n
    obtain ⟨np,up⟩ := prime_tail n
    rw [abs_of_nonneg np,div_mul_eq_mul_div,le_div_iff₀ lp]
    have ext := mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg n)
    linarith [h n]
  have finish
      (h₁ : ∃c : ℝ,Tendsto (fun n : ℕ => primeSum n/(n:ℝ)) atTop (𝓝 (2*(c+1)/c)))
      (h₂ : ∃D : ℝ, 0≤D ∧ ∃N : ℕ,∀n≥N, |primeSum (2*n)-2*primeSum n| ≤ D*Real.sqrt n) :
      type_of% @OMA.S_oeis_a307743.main := by
    obtain ⟨c,mean⟩ := h₁
    obtain ⟨D,dp,N,osc⟩ := h₂
    obtain ⟨E,ep,tail⟩ := tail_upper
    have stable := dyadic primeSum (2*(c+1)/c) D N dp mean osc
    refine ⟨c,Asymptotics.isBigO_iff.mpr ⟨E+3*D,Filter.eventually_atTop.mpr ⟨max 1 N,?_⟩⟩⟩
    intro n hn
    simp only [Real.norm_eq_abs,abs_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have ph := stable n hn
    have tri := abs_add_le ((a n:ℝ)-primeSum n) (primeSum n - (2*(c+1)/c)*(n:ℝ))
    rw [show ((a n:ℝ)-primeSum n)+(primeSum n-(2*(c+1)/c)*(n:ℝ))=(a n:ℝ)-2*(n:ℝ)*(c+1)/c by ring] at tri
    linarith [tail n]
  have necessary (target : type_of% @OMA.S_oeis_a307743.main) :
      (∃c : ℝ,Tendsto (fun n : ℕ => primeSum n/(n:ℝ)) atTop (𝓝 (2*(c+1)/c))) ∧
      (∃D : ℝ, 0≤D ∧ ∃N : ℕ,∀n≥N, |primeSum (2*n)-2*primeSum n| ≤ D*Real.sqrt n) := by
    obtain ⟨c,h⟩ := target
    obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp h
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hC
    obtain ⟨E,ep,tail⟩ := tail_upper
    let L := 2*(c+1)/c
    let D := E+max 0 C
    have dp : 0≤D := by dsimp [D];positivity
    have close (n:ℕ) (lo : N≤n) : |primeSum n-L*n| ≤ D*Real.sqrt n := by
      have reg := hN n lo
      simp only [Real.norm_eq_abs,abs_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at reg
      have up := mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.sqrt_nonneg n)
      have ex := tail n
      rw [abs_sub_comm] at ex
      have tri := abs_add_le (primeSum n-(a n:ℝ)) ((a n:ℝ)-2*(n:ℝ)*(c+1)/c)
      rw [show primeSum n-(a n:ℝ)+((a n:ℝ)-2*(n:ℝ)*(c+1)/c)=primeSum n - L*n by dsimp [L];ring] at tri
      dsimp [D]
      linarith
    constructor
    · refine ⟨c,?_⟩
      have bound : ∀ᶠ n : ℕ in atTop, ‖primeSum n/(n:ℝ)-L‖≤D*(Real.sqrt (n:ℝ))⁻¹ := by
        filter_upwards [eventually_ge_atTop (max 1 N)] with n lo
        have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
        rw [Real.norm_eq_abs,show primeSum n/(n:ℝ)-L=(primeSum n-L*n)/n by field_simp,abs_div,abs_of_pos np,←Real.sqrt_div_self,←mul_div_assoc]
        exact div_le_div_of_nonneg_right (close n (by omega)) np.le
      have lim : Tendsto (fun n : ℕ => D*(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul D
      have out := (squeeze_zero_norm' bound lim).add_const L
      simpa [L] using out
    · refine ⟨4*D,by positivity,N,?_⟩
      intro n lo
      have h₁ := close n lo
      have h₂ := close (2*n) (by omega)
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : 0≤(2:ℝ))] at h₂
      have small : Real.sqrt 2≤2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg n)) dp
      have tri := abs_sub_le (primeSum (2*n)-L*(2*(n:ℝ))) (0:ℝ) (2*(primeSum n-L*n))
      rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ)),
        show (primeSum (2*n)-L*(2*(n:ℝ)))-(2*(primeSum n-L*n))=primeSum (2*n)-2*primeSum n by ring] at tri
      linarith
  exact ⟨prime_tail,tail_two_sided,tail_upper,⟨necessary,fun h => finish h.1 h.2⟩⟩

theorem weighted_tail_bounds :
    let primeSum := fun n : ℕ => ∑ p ∈ (Ioc 0 n).filter Nat.Prime, (1+(q (p-1):ℝ))
    ∀n : ℕ, 0≤(a n:ℝ)-primeSum n ∧ ((a n:ℝ)-primeSum n)*Real.log 2 ≤ 2*(Chebyshev.psi n-Chebyshev.theta n) :=
  prime_evidence.1

theorem square_injection :
    let primeSum := fun n : ℕ => ∑ p ∈ (Ioc 0 n).filter Nat.Prime, (1+(q (p-1):ℝ))
    ∀n : ℕ, (a n.sqrt:ℝ)≤(a n:ℝ)-primeSum n :=
  prime_evidence.2.1

theorem higher_power_error :
    let primeSum := fun n : ℕ => ∑ p ∈ (Ioc 0 n).filter Nat.Prime, (1+(q (p-1):ℝ))
    ∃E : ℝ, 0≤E ∧ ∀n : ℕ, |(a n:ℝ)-primeSum n|≤E*Real.sqrt n :=
  prime_evidence.2.2.1

theorem criterion :
    let primeSum := fun n : ℕ => ∑ p ∈ (Ioc 0 n).filter Nat.Prime, (1+(q (p-1):ℝ))
    (type_of% @OMA.S_oeis_a307743.main) ↔ (∃c : ℝ, Tendsto (fun n : ℕ => primeSum n/(n:ℝ)) atTop (𝓝 (2*(c+1)/c))) ∧ (∃D : ℝ, 0≤D ∧ ∃N : ℕ, ∀n≥N, |primeSum (2*n)-2*primeSum n| ≤ D*Real.sqrt n) :=
  prime_evidence.2.2.2

end ParallelQuasi

namespace OMA.R_oeis_a307743_R1
open OMA.S_oeis_a307743 ParallelQuasi Nat Finset Filter Real
open scoped Topology

def H1 : Prop :=
  let primeSum := fun n : ℕ => ∑ p ∈ (Ioc 0 n).filter Nat.Prime, (1+(q (p-1):ℝ))
  ∃c : ℝ, Tendsto (fun n : ℕ => primeSum n/(n:ℝ)) atTop (𝓝 (2*(c+1)/c))

def H2 : Prop :=
  let primeSum := fun n : ℕ => ∑ p ∈ (Ioc 0 n).filter Nat.Prime, (1+(q (p-1):ℝ))
  ∃D : ℝ, 0≤D ∧ ∃N : ℕ, ∀n≥N, |primeSum (2*n)-2*primeSum n| ≤ D*Real.sqrt n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307743.main :=
  fun h₁ h₂ => criterion.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a307743_R1
