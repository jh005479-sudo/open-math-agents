import OMAStatements.S_oeis_a399721
import Mathlib

/-!
# Effective cycle bounds for Geoffrey Caveney's Lucas–Collatz map

A399721 asks whether every positive starting value reaches one of four
specified cycles, with the admissible cycles determined by divisibility
by five. The combined registered problem and its digit convention are
described at https://oeis.org/A399721 and https://oeis.org/A130310.

Write ψ=(1-√5)/2. Shifting a valid Lucas digit changes its weight from
L(k+1) to L(k), so Binet's formula gives an error (1+ψ²)ψ^k relative
to multiplication by -ψ. Distinct digit indices make the absolute
sum of these errors at most 6. A path of length L with d doublings
and s shifts therefore differs from multiplication by 2^d(-ψ)^s
by at most 6(2^L-1). This affine estimate does not assume periodicity.

The product of 1-2^d(-ψ)^s and its quadratic conjugate is a nonzero
integer for every nonempty path. Bounding the conjugate proves that
every vertex of a period-L orbit is at most 6·4^L. A sharper bound of
225 for L ≤ 4 permits an exhaustive kernel calculation: the only
positive vertices of such cycles are 1, 2, 3, 4, 5 and 10.

The mod-five and positivity arguments are adapted from @rickyrobinett’s first
project reduction, https://github.com/lefttosolve2/open-math-agents/pull/90128.
They transfer the required attractor class along an orbit. The
remaining hypotheses exclude escape to infinity and test the finite
list of possible cycle vertices for each period of length at least five.
-/

namespace ParallelLucasCollatz
open OMA.S_oeis_a399721 Nat Finset Real
open scoped Classical goldenRatio

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1500000 in
theorem lucas_cycle_bounds :
    (∀n:ℕ,step n=2*n ∨ |(step n:ℝ)-(-ψ)*(n:ℝ)|≤6) ∧
    (∀n L:ℕ,∃d s:ℕ,d+s=L ∧ |((step^[L] n:ℕ):ℝ)-2^d*(-ψ)^s*n|≤6*((2:ℝ)^L-1)) ∧
    (∀d s:ℕ,0< d+s → 1≤ |1-(2:ℝ)^d*(-ψ)^s| * (1+2^(d+s))) ∧
    (∀n L:ℕ,0< L → step^[L] n=n → n≤6*4^L) ∧
    (∀n L:ℕ,0< L → L≤4 → step^[L] n=n → n≤225) ∧
    (∀n:ℕ,0< n → ((∃L:ℕ,0< L ∧ L≤4 ∧ step^[L] n=n) ↔ n∈({1,2,3,4,5,10}:Finset ℕ))) ∧
    ((type_of% @OMA.S_oeis_a399721.main) ↔ (∀n:ℕ,0< n → (∀k:ℕ,¬(if n%5=0 then step^[k] n=5 ∨ step^[k] n=70 else step^[k] n=2 ∨ step^[k] n=23)) → ∃B:ℕ,∀J:ℕ,∃j≥ J,step^[j] n≤ B) ∧ (∀L n:ℕ,5≤ L → 0< n → n≤6*4^L → step^[L] n=n → ∃t< L,(if n%5=0 then step^[t] n=5 ∨ step^[t] n=70 else step^[t] n=2 ∨ step^[t] n=23))) := by
  have lrec (k : ℕ) : lucas (k+2)=lucas k+lucas (k+1) := by
    simp [lucas,lucasPair]
  have lpos (k : ℕ) : 0< lucas k := by
    have both : ∀j : ℕ,0<(lucasPair j).1 ∧ 0<(lucasPair j).2 := by
      intro j;induction j with
      | zero => decide
      | succ j h => exact ⟨h.2,add_pos h.1 h.2⟩
    exact (both k).1
  have lmono (k : ℕ) : lucas (k+1)≤ lucas (k+2) := by rw [lrec];omega
  let picked (n : ℕ) : ℕ := Nat.findGreatest (fun i => lucas i≤ n) (2*n.log2+1)

  have best {n : ℕ} (hn:3≤ n) :
      2≤ picked n ∧ lucas (picked n)≤ n ∧ n< lucas (picked n+1) := by
    let B := 2*n.log2+1
    have logs : 1≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    have B2 : 2≤ B := by dsimp [B];omega
    have ok : lucas 2≤ n := by change 3≤ n;omega
    have low : 2≤ picked n := Nat.le_findGreatest B2 ok
    have fits : lucas (picked n)≤ n := Nat.findGreatest_spec (P:=fun j => lucas j≤ n) B2 ok
    have pk : picked n≤ B := Nat.findGreatest_le _
    refine ⟨low,fits,?_⟩
    rcases pk.eq_or_lt with edge|interior
    · rw [edge]
      have pow : n<2^(n.log2+1) := Nat.lt_log2_self
      have strong (s : ℕ) : 2^(s+1)≤ lucas (2*s+2) := by
        induction s with
        | zero => decide
        | succ s ih =>
          have mono : lucas (2*s+2)≤ lucas (2*s+2+1) := lmono (2*s+1)
          rw [show 2*(s+1)+2=2*s+2+2 by omega,lrec]
          calc
            2^(s+1+1) = 2^(s+1)+2^(s+1) := by rw [pow_succ (2:ℕ) (s+1)];omega
            _ ≤ _ := Nat.add_le_add ih (ih.trans mono)
      exact pow.trans_le (strong n.log2)
    · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P:=fun j => lucas j≤ n)
        (show picked n< picked n+1 by omega) (by omega : picked n+1≤ B))

  have greedy_spec (fuel m : ℕ) (hm:m≤ fuel) :
      ((greedyIndices fuel m).map lucas).sum=m ∧ (greedyIndices fuel m).Nodup := by
    induction fuel generalizing m with
    | zero =>
      have : m=0 := by omega
      subst m;decide
    | succ fuel ih =>
      rcases m with _|m
      · simp [greedyIndices]
      rcases m with _|m
      · simp [greedyIndices,lucas,lucasPair]
      rcases m with _|m
      · simp [greedyIndices,lucas,lucasPair]
      let n := m+3
      let k := picked n
      obtain ⟨kbig,fits,larger⟩ := best (n:=n) (by dsimp [n];omega)
      have kp := lpos k
      have tail := ih (n-lucas k) (by dsimp [n,k] at *;omega)
      have hhalf : n-lucas k< lucas k := by
        have hrec := lrec (k-1)
        have mono := lmono (k-2)
        have e1 : k-1+2=k+1 := by dsimp [k] at *;omega
        have e2 : k-1+1=k := by dsimp [k] at *;omega
        have e3 : k-2+1=k-1 := by dsimp [k] at *;omega
        have e4 : k-2+2=k := by dsimp [k] at *;omega
        rw [e1,e2] at hrec;rw [e3,e4] at mono
        change n< lucas (k+1) at larger;omega
      change ((k::greedyIndices fuel (n-lucas k)).map lucas).sum=n ∧ _
      refine ⟨by simp only [List.map_cons,List.sum_cons,tail.1];dsimp [k] at *;omega,?_⟩
      apply List.nodup_cons.mpr
      refine ⟨?_,tail.2⟩
      intro bad
      have cap : lucas k≤((greedyIndices fuel (n-lucas k)).map lucas).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨k,bad,rfl⟩)
      omega

  have lbinet (k : ℕ) : (lucas k : ℝ)=Real.goldenRatio^k+ψ^k := by
    induction k using Nat.twoStepInduction with
    | zero => norm_num [lucas,lucasPair]
    | one => norm_num [lucas,lucasPair,Real.goldenRatio_add_goldenConj]
    | more n h0 h1 =>
      rw [lrec,Nat.cast_add,h0,h1]
      have ha : Real.goldenRatio^(n+2)=Real.goldenRatio^n*(Real.goldenRatio+1) := by rw [pow_add,Real.goldenRatio_sq]
      have hb : ψ^(n+2)=ψ^n*(ψ+1) := by rw [pow_add,Real.goldenConj_sq]
      rw [ha,hb,pow_succ,pow_succ];ring

  have geometric_distinct (w : List ℕ) (hw:w.Nodup) :
      (w.map (fun k => |ψ|^k)).sum≤3 := by
    classical
    let x := |ψ|
    have hx : 0≤ x := abs_nonneg _
    have xs : x≤2/3 := by
      change |ψ|≤2/3
      rw [abs_of_neg Real.goldenConj_neg]
      norm_num [Real.goldenConj]
      nlinarith [Real.sq_sqrt (show 0≤(5:ℝ) by norm_num)]
    have convert (v:List ℕ) (h:v.Nodup) : (v.map (fun k => x^k)).sum=∑k∈v.toFinset,x^k := by
      induction v with
      | nil => simp
      | cons j l ih =>
        obtain ⟨fresh,nod⟩ := List.nodup_cons.mp h
        simp [Finset.sum_insert, fresh, ih nod]
    rw [convert w hw]
    let R := w.toFinset.sup id+1
    have sub : w.toFinset⊆range R := by
      intro k hk
      have h : k≤ w.toFinset.sup id := le_sup (f:=id) hk
      apply mem_range.mpr;dsimp [R];omega
    have sum := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k => x^k) sub
      (fun i _ _ => pow_nonneg hx i)
    have geom (r : ℕ) : (∑k∈range r,x^k) + 3*x^r≤3 := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [sum_range_succ,pow_succ]
        nlinarith [mul_nonneg (pow_nonneg hx r) (show 0≤2-3*x by linarith)]
    linarith [geom R,pow_nonneg hx R]

  have digit_error (k : ℕ) : |(lucas k : ℝ) + ψ * (lucas (k+1) : ℝ)| ≤ 2*|ψ|^k := by
    rw [lbinet,lbinet,pow_succ,pow_succ]
    have idn : Real.goldenRatio^k+ψ^k + ψ*(Real.goldenRatio^k*Real.goldenRatio+ψ^k*ψ) = ψ^k*(1+ψ^2) := by
      calc
        _ = Real.goldenRatio^k*(1+Real.goldenRatio*ψ)+ψ^k*(1+ψ^2) := by ring
        _ = _ := by rw [Real.goldenRatio_mul_goldenConj];ring
    rw [idn,abs_mul,abs_pow]
    have h:=Real.goldenConj_neg;have h1:=Real.neg_one_lt_goldenConj
    rw [abs_of_nonneg (by positivity : 0≤1+ψ^2)]
    have t : ψ^2≤1 := by nlinarith [mul_nonneg (show 0≤ψ+1 by linarith) (show 0≤1-ψ by linarith)]
    nlinarith [mul_nonneg (pow_nonneg (abs_nonneg ψ) k) (show 0≤ 1-ψ^2 by linarith)]

  have digit_errors (w : List ℕ) (pos:∀k∈w,0< k) :
      |(((w.map (fun k => lucas (k-1))).sum : ℕ):ℝ)+ψ*((w.map lucas).sum:ℝ)| ≤
        2*(w.map (fun k => |ψ|^(k-1))).sum := by
    induction w with
    | nil => simp
    | cons j w ih =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 from (pos j (List.mem_cons_self ..)).ne')
      have prev := ih (fun l hl => pos l (List.mem_cons_of_mem _ hl))
      simp only [List.map_cons,List.sum_cons,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add]
      have idn : (lucas k:ℝ)+((w.map (fun i => lucas (i-1))).sum:ℝ)+
          ψ*((lucas (k+1):ℝ)+((w.map lucas).sum:ℝ)) =
          ((lucas k:ℝ)+ψ*(lucas (k+1):ℝ))+
          (((w.map (fun i => lucas (i-1))).sum:ℝ)+ψ*((w.map lucas).sum:ℝ)) := by ring
      rw [idn]
      have up := abs_add_le ((lucas k:ℝ)+ψ*(lucas (k+1):ℝ))
        (((w.map (fun i => lucas (i-1))).sum:ℝ)+ψ*((w.map lucas).sum:ℝ))
      linarith [digit_error k]

  have step_cases (n : ℕ) :
      step n=2*n ∨ |(step n:ℝ)-(-ψ)*(n:ℝ)|≤6 := by
    obtain ⟨sum,nod⟩ := greedy_spec n n le_rfl
    change ((indices n).map lucas).sum=n at sum
    change (indices n).Nodup at nod
    unfold step
    dsimp only
    split_ifs with zero canon
    · exact Or.inl rfl
    · right
      have pos (k : ℕ) (hk:k∈indices n) : 0< k := by
        by_contra! low
        exact zero (by simpa [show k=0 by omega] using hk)
      let shifted := (indices n).map (fun k => k-1)
      have nd : shifted.Nodup := List.Nodup.map_on (fun i hi j hj e => by
        have pi:=pos i hi;have pj:=pos j hj;omega) nod
      have geom := geometric_distinct shifted nd
      have calcE := digit_errors (indices n) pos
      rw [sum] at calcE
      simp only [shifted,List.map_map,Function.comp_def] at geom
      simp only [List.map_map,Function.comp_def,neg_mul,sub_neg_eq_add]
      linarith
    · exact Or.inl rfl

  have path_error (n L : ℕ) :
      ∃d s:ℕ,d+s=L ∧ |((step^[L] n:ℕ):ℝ)-2^d*(-ψ)^s*n|≤6*((2:ℝ)^L-1) := by
    induction L with
    | zero => exact ⟨0,0,rfl,by simp⟩
    | succ L ih =>
      obtain ⟨d,s,tot,bound⟩ := ih
      let z := step^[L] n
      let model : ℝ := 2^d*(-ψ)^s*n
      change |(z:ℝ)-model|≤_ at bound
      have g : 0≤6*((2:ℝ)^L-1) := by
        have := one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=L)
        linarith
      rcases step_cases z with doubling|shifting
      · refine ⟨d+1,s,by omega,?_⟩
        rw [Function.iterate_succ_apply']
        change |(step z:ℝ)-_|≤_
        rw [doubling,Nat.cast_mul,Nat.cast_ofNat,pow_succ (2:ℝ) d,pow_succ (2:ℝ) L]
        have eq : (2:ℝ)*z-2^d*2*(-ψ)^s*n=2*((z:ℝ)-model) := by dsimp [model];ring
        rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith
      · refine ⟨d,s+1,by omega,?_⟩
        rw [Function.iterate_succ_apply']
        change |(step z:ℝ)-_|≤_
        rw [pow_succ (-ψ) s,pow_succ (2:ℝ) L]
        have eq : (step z:ℝ)-2^d*((-ψ)^s*(-ψ))*n=
            ((step z:ℝ)-(-ψ)*z)+(-ψ)*((z:ℝ)-model) := by dsimp [model];ring
        rw [eq]
        have up := abs_add_le ((step z:ℝ)-(-ψ)*z) ((-ψ)*((z:ℝ)-model))
        rw [abs_mul,abs_neg] at up
        have hx : |ψ|≤2 := by rw [abs_of_neg Real.goldenConj_neg];linarith [Real.neg_one_lt_goldenConj]
        have prod := mul_le_mul hx bound (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
        linarith

  have multiplier_gap (d s : ℕ) (nonempty:0< d+s) :
      1≤ |1-(2:ℝ)^d*(-ψ)^s| * (1+2^(d+s)) := by
    let u : ℝ := 2^d
    let z : ℤ := 1-(2:ℤ)^d*(-1)^s*(lucas s:ℤ)+(2:ℤ)^d*(2:ℤ)^d*(-1)^s
    have trace : (-ψ)^s+(-Real.goldenRatio)^s = (-1:ℝ)^s*(lucas s:ℝ) := by
      rw [lbinet,show -ψ=(-1:ℝ)*ψ by ring,show -Real.goldenRatio=(-1:ℝ)*Real.goldenRatio by ring,mul_pow,mul_pow]
      ring
    have det : (-ψ)^s*(-Real.goldenRatio)^s=(-1:ℝ)^s := by
      rw [←mul_pow,neg_mul_neg,Real.goldenConj_mul_goldenRatio]
    have norm : (1-u*(-ψ)^s)*(1-u*(-Real.goldenRatio)^s)=(z:ℝ) := by
      calc
        _ = 1-u*((-ψ)^s+(-Real.goldenRatio)^s)+u*u*((-ψ)^s*(-Real.goldenRatio)^s) := by ring
        _ = _ := by rw [trace,det];dsimp [z,u];push_cast;ring
    have nonzero : z≠0 := by
      cases d with
      | zero =>
        have hs : s≠0 := by omega
        have xsmall : (-ψ)^s<1 := pow_lt_one₀ (by linarith [Real.goldenConj_neg])
          (by linarith [Real.neg_one_lt_goldenConj]) hs
        have ylarge : 1< |(-Real.goldenRatio)^s| := by
          rw [abs_pow,abs_neg,abs_of_pos Real.goldenRatio_pos]
          exact one_lt_pow₀ Real.one_lt_goldenRatio hs
        intro eq
        rw [eq,Int.cast_zero] at norm
        have norm' : (1-(-ψ)^s)*(1-(-Real.goldenRatio)^s)=0 := by simpa [u] using norm
        rcases mul_eq_zero.mp norm' with h|h
        · linarith
        · have val : (-Real.goldenRatio)^s=1 := by linarith
          rw [val] at ylarge;norm_num at ylarge
      | succ e =>
        have modulus : z%2=1 := by
          dsimp [z]
          simp [pow_succ (2:ℤ) e,Int.add_emod,Int.sub_emod,Int.mul_emod]
        omega
    have zabs : (1:ℝ)≤ |(z:ℝ)| := by
      have hp : 0< |z| := abs_pos.mpr nonzero
      exact_mod_cast (show (1:ℤ)≤ |z| by omega)
    have ax : |1-u*(-Real.goldenRatio)^s|≤1+(2:ℝ)^(d+s) := by
      calc
        _ ≤ |(1:ℝ)| + |u*(-Real.goldenRatio)^s| := abs_sub _ _
        _ = 1+u*Real.goldenRatio^s := by rw [abs_one,abs_mul,abs_of_nonneg (show 0≤ u by dsimp [u];positivity),
          abs_pow,abs_neg,abs_of_pos Real.goldenRatio_pos]
        _ ≤ _ := by rw [pow_add];dsimp [u];gcongr;exact Real.goldenRatio_lt_two.le
    rw [←norm,abs_mul] at zabs
    exact zabs.trans (mul_le_mul_of_nonneg_left ax (abs_nonneg _))

  have periodic_size (n L : ℕ) (hL:0< L) (period:step^[L] n=n) : n≤6*4^L := by
    obtain ⟨d,s,tot,err⟩ := path_error n L
    have gap := multiplier_gap d s (by omega)
    rw [tot] at gap
    rw [period] at err
    have rwerr : (n:ℝ)-2^d*(-ψ)^s*n = (1-2^d*(-ψ)^s)*n := by ring
    rw [rwerr,abs_mul,abs_of_nonneg (Nat.cast_nonneg n (α:=ℝ))] at err
    have x : (n:ℝ)≤6*(4:ℝ)^L := by
      calc
        (n:ℝ) = 1*n := by ring
        _ ≤ (|1-(2:ℝ)^d*(-ψ)^s| * (1+2^L))*n := mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg _)
        _ = (|1-(2:ℝ)^d*(-ψ)^s| * n)*(1+2^L) := by ring
        _ ≤ (6*((2:ℝ)^L-1))*(1+2^L) := mul_le_mul_of_nonneg_right err (by positivity)
        _ ≤ 6*(4:ℝ)^L := by
          rw [show (4:ℝ)=2*2 by norm_num,mul_pow]
          nlinarith
    exact_mod_cast x

  have small_period_size (n L : ℕ) (hL:0< L) (small:L≤4) (period:step^[L] n=n) : n≤225 := by
    obtain ⟨d,s,tot,err⟩ := path_error n L
    rw [period] at err
    have eg : (n:ℝ)-2^d*(-ψ)^s*n=(1-2^d*(-ψ)^s)*n := by ring
    rw [eg,abs_mul,abs_of_nonneg (Nat.cast_nonneg n (α:=ℝ))] at err
    have hr : (3:ℝ)/5≤-ψ ∧ -ψ≤5/8 := by
      have sq:=Real.sq_sqrt (show 0≤(5:ℝ) by norm_num)
      have ps:=Real.sqrt_nonneg (5:ℝ)
      dsimp [Real.goldenConj]
      constructor <;> nlinarith
    have lower := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/5) hr.1 s
    have upper := pow_le_pow_left₀ (show 0≤-ψ by linarith [Real.goldenConj_neg]) hr.2 s
    let C : ℝ := if L=4 then 2 else 1
    have alternatives : C≤5*(1-(2:ℝ)^d*(-ψ)^s) ∨ C≤ -5*(1-(2:ℝ)^d*(-ψ)^s) := by
      have hd : d≤4 := by omega
      have hs : s≤4 := by omega
      dsimp [C]
      subst L
      interval_cases d <;> interval_cases s <;> norm_num at * <;> first | (left;linarith) | (right;linarith)
    have gap : C≤5 * |1-(2:ℝ)^d*(-ψ)^s| := by
      rcases alternatives with h|h
      · linarith [le_abs_self (1-(2:ℝ)^d*(-ψ)^s)]
      · linarith [neg_le_abs (1-(2:ℝ)^d*(-ψ)^s)]
    have mult := mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg n (α:=ℝ))
    have total : C*(n:ℝ)≤5*(6*((2:ℝ)^L-1)) := by
      calc
        _ ≤ (5 * |1-(2:ℝ)^d*(-ψ)^s|)*(n:ℝ) := mult
        _ = 5*(|1-(2:ℝ)^d*(-ψ)^s| * (n:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left err (by norm_num)
    have result : (n:ℝ)≤225 := by
      dsimp [C] at total
      interval_cases L <;> norm_num at total <;> first | exact_mod_cast (show n≤225 by omega) | linarith only [total]
    exact_mod_cast result

  have classification (n:ℕ) (hn:0< n) :
      (∃L:ℕ,0< L ∧ L≤4 ∧ step^[L] n=n) ↔ n∈({1,2,3,4,5,10}:Finset ℕ) := by
    constructor
    · rintro ⟨L,hL,short,period⟩
      have size := small_period_size n L hL short period
      have finite : ∀j:Fin 226,∀k:Fin 5,0< k.val → 0< j.val →
          step^[k.val] j.val=j.val → j.val∈({1,2,3,4,5,10}:Finset ℕ) := by decide
      exact finite ⟨n,by omega⟩ ⟨L,by omega⟩ hL hn period
    · intro mem
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨4,by decide,by decide,by decide⟩

  have lucasPair_mod5 (k : ℕ) : (lucasPair k).2 % 5 = (3 * (lucasPair k).1) % 5 := by
    induction k with
    | zero => decide
    | succ k ih =>
      simp only [lucasPair]
      omega

  have lucas_pred_mod5 {k : ℕ} (hk : 1 ≤ k) :
      lucas (k - 1) % 5 = (2 * lucas k) % 5 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h := lucasPair_mod5 j
    simp only [Nat.add_sub_cancel, lucas, lucasPair]
    omega


  have indices_sum (n : ℕ) : ((indices n).map lucas).sum=n := (greedy_spec n n le_rfl).1

  have sum_shift_mod5 (l : List ℕ) (pos:∀k∈l,1≤ k) :
      ((l.map (fun k => k-1)).map lucas).sum%5=(2*(l.map lucas).sum)%5 := by
    induction l with
    | nil => rfl
    | cons k ks ih =>
      have hk := lucas_pred_mod5 (pos k (List.mem_cons_self ..))
      have hs := ih (fun j hj => pos j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons,List.sum_cons] at *
      omega

  have step_mod5 (n : ℕ) : step n % 5 = (2 * n) % 5 := by
    unfold step
    dsimp only
    split_ifs with h0 hcanon
    · rfl
    · have hpos : ∀ k ∈ indices n, 1 ≤ k := by
        intro k hk
        by_contra hlt
        have : k = 0 := by omega
        subst this
        exact h0 hk
      rw [sum_shift_mod5 (indices n) hpos, indices_sum n]
    · rfl

  have step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
    unfold step
    dsimp only
    split_ifs with h0 hcanon
    · omega
    · have hne : indices n ≠ [] := by
        intro hemp
        have := indices_sum n
        rw [hemp] at this
        simp at this
        omega
      cases hd : indices n with
      | nil => exact absurd hd hne
      | cons k ks =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_pos_left (lpos (k - 1)) _
    · omega

  have iter_step_pos (t : ℕ) {n : ℕ} (hn : 0 < n) : 0 < step^[t] n := by
    induction t with
    | zero => exact hn
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact step_pos ih

  have iter_step_mod5_iff (t n : ℕ) : (step^[t] n) % 5 = 0 ↔ n % 5 = 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', step_mod5]
      have h2 : (2 * step^[t] n) % 5 = 0 ↔ (step^[t] n) % 5 = 0 := by omega
      exact h2.trans ih

  let good (n x : ℕ) : Prop := if n%5=0 then x=5 ∨ x=70 else x=2 ∨ x=23

  have recurring_repeats (v : ℕ → ℕ) (h:∃B:ℕ,∀J:ℕ,∃j≥ J,v j≤ B) :
      ∃i j:ℕ,i< j ∧ v i=v j := by
    classical
    by_contra! no
    have inj : Function.Injective v := by
      intro i j eq
      by_contra ne
      rcases lt_or_gt_of_ne ne with h|h
      · exact no i j h eq
      · exact no j i h eq.symm
    obtain ⟨B,small⟩ := h
    have finite : {k : ℕ | v k≤ B}.Finite := (Set.finite_Iic B).preimage inj.injOn
    obtain ⟨j,hj,sm⟩ := small (finite.toFinset.sup id+1)
    have cap : j≤ finite.toFinset.sup id := Finset.le_sup (f:=id) (finite.mem_toFinset.mpr sm)
    omega

  have split_iff : (type_of% @OMA.S_oeis_a399721.main) ↔
      (∀n:ℕ,0< n → (∀k:ℕ,¬good n (step^[k] n)) → ∃B:ℕ,∀J:ℕ,∃j≥ J,step^[j] n≤ B) ∧
      (∀L n:ℕ,5≤ L → 0< n → n≤6*4^L → step^[L] n=n → ∃t< L,good n (step^[t] n)) := by
    constructor
    · intro all
      constructor
      · intro n hn none
        obtain ⟨k,hk⟩ := all n hn
        exact False.elim (none k hk)
      · intro L n hL hn _ ret
        obtain ⟨j,hj⟩ := all n hn
        have periodic : Function.IsPeriodicPt step L n := ret
        exact ⟨j%L,Nat.mod_lt _ (by omega),by rw [periodic.iterate_mod_apply j];exact hj⟩
    · rintro ⟨nonescape,finitecheck⟩ n hn
      change ∃k:ℕ,good n (step^[k] n)
      by_contra! none
      obtain ⟨i,j,ij,eq⟩ := recurring_repeats (fun k => step^[k] n) (nonescape n hn none)
      let m := step^[i] n
      let L := j-i
      have Lpos : 0< L := by dsimp [L];omega
      have period : step^[L] m=m := by
        have add : L+i=j := by dsimp [L];omega
        dsimp [m]
        rw [← Function.iterate_add_apply,add];exact eq.symm
      have mpos : 0< m := iter_step_pos i hn
      have arrives : ∃t:ℕ,good m (step^[t] m) := by
        by_cases long : 5≤ L
        · obtain ⟨t,_,ht⟩ := finitecheck L m long mpos (periodic_size m L Lpos period) period
          exact ⟨t,ht⟩
        · have elem := (classification m mpos).mp ⟨L,Lpos,by omega,period⟩
          have cap : m≤10 := by
            simp only [Finset.mem_insert,Finset.mem_singleton] at elem
            omega
          have small : ∀w:Fin 11,w.val∈({1,2,3,4,5,10}:Finset ℕ) → ∃t:Fin 5,
              (if w.val%5=0 then step^[t.val] w.val=5 ∨ step^[t.val] w.val=70
                else step^[t.val] w.val=2 ∨ step^[t.val] w.val=23) := by decide
          obtain ⟨t,ht⟩ := small ⟨m,by omega⟩ elem
          exact ⟨t.val,ht⟩
      obtain ⟨t,hit⟩ := arrives
      apply none (t+i)
      rw [Function.iterate_add_apply]
      change good n (step^[t] m)
      have same : m%5=0 ↔ n%5=0 := iter_step_mod5_iff i n
      simpa only [good,same] using hit

  exact ⟨step_cases,path_error,multiplier_gap,periodic_size,small_period_size,classification,split_iff⟩

theorem bounded_digit_shift_error : ∀n:ℕ,step n=2*n ∨ |(step n:ℝ)-(-ψ)*(n:ℝ)|≤6 :=
  lucas_cycle_bounds.1

theorem pathwise_multiplier_estimate : ∀n L:ℕ,∃d s:ℕ,d+s=L ∧ |((step^[L] n:ℕ):ℝ)-2^d*(-ψ)^s*n|≤6*((2:ℝ)^L-1) :=
  lucas_cycle_bounds.2.1

theorem algebraic_multiplier_gap : ∀d s:ℕ,0< d+s → 1≤ |1-(2:ℝ)^d*(-ψ)^s| * (1+2^(d+s)) :=
  lucas_cycle_bounds.2.2.1

theorem uniform_periodic_vertex_bound : ∀n L:ℕ,0< L → step^[L] n=n → n≤6*4^L :=
  lucas_cycle_bounds.2.2.2.1

theorem short_period_vertex_bound : ∀n L:ℕ,0< L → L≤4 → step^[L] n=n → n≤225 :=
  lucas_cycle_bounds.2.2.2.2.1

theorem classification_of_short_cycles : ∀n:ℕ,0< n → ((∃L:ℕ,0< L ∧ L≤4 ∧ step^[L] n=n) ↔ n∈({1,2,3,4,5,10}:Finset ℕ)) :=
  lucas_cycle_bounds.2.2.2.2.2.1

theorem exact_reduction : (type_of% @OMA.S_oeis_a399721.main) ↔ (∀n:ℕ,0< n → (∀k:ℕ,¬(if n%5=0 then step^[k] n=5 ∨ step^[k] n=70 else step^[k] n=2 ∨ step^[k] n=23)) → ∃B:ℕ,∀J:ℕ,∃j≥ J,step^[j] n≤ B) ∧ (∀L n:ℕ,5≤ L → 0< n → n≤6*4^L → step^[L] n=n → ∃t< L,(if n%5=0 then step^[t] n=5 ∨ step^[t] n=70 else step^[t] n=2 ∨ step^[t] n=23)) :=
  lucas_cycle_bounds.2.2.2.2.2.2

end ParallelLucasCollatz

namespace OMA.R_oeis_a399721_R2
open OMA.S_oeis_a399721

/-- Every orbit missing its prescribed attractors revisits a finite interval indefinitely. -/
def H1 : Prop := ∀n:ℕ,0< n → (∀k:ℕ,¬(if n%5=0 then step^[k] n=5 ∨ step^[k] n=70 else step^[k] n=2 ∨ step^[k] n=23)) → ∃B:ℕ,∀J:ℕ,∃j≥ J,step^[j] n≤ B

/-- For each period, check the finitely many candidate vertices and the first period of iterates. -/
def H2 : Prop := ∀L n:ℕ,5≤ L → 0< n → n≤6*4^L → step^[L] n=n → ∃t< L,(if n%5=0 then step^[t] n=5 ∨ step^[t] n=70 else step^[t] n=2 ∨ step^[t] n=23)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399721.main := fun h₁ h₂ => ParallelLucasCollatz.exact_reduction.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a399721_R2
