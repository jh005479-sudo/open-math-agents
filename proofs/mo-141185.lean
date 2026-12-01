import OMAStatements.S_mo_141185

/-!
# A dilogarithm ladder at the n-nacci constants

Tito Piezas III asked whether the four-term identity holds for every positive
integer index. CarP24 identified it as a classical Lewin ladder and referred to
B. Gordon and R. J. McIntosh, “Algebraic dilogarithm identities” (1997).
See https://mathoverflow.net/a/516260.

The substitution t = 1 / x^(n+1) reduces the problem to a functional identity
on (0,1). We derive the derivative from the defining series, show that the
four logarithmic terms cancel, and use the value at zero.
-/

namespace OMA.DilogLadder
open Set OMA.S_mo_141185

theorem series_deriv {x : ℝ} (hx : |x|<1) :
    HasDerivAt Li2 (∑' k : ℕ,x^k/((k:ℝ)+1)) x := by
  let r := (|x|+1)/2
  have hr : |x|<r := by dsimp [r];linarith
  have r0 : 0<r := lt_of_le_of_lt (abs_nonneg _) hr
  have r1 : r<1 := by dsimp [r];linarith
  let g := fun (n : ℕ) (z : ℝ) => z^(n+1)/((n:ℝ)+1)^2
  let dg := fun (n : ℕ) (z : ℝ) => z^n/((n:ℝ)+1)
  apply hasDerivAt_tsum_of_isPreconnected (g:=g) (g':=dg)
    (summable_geometric_of_lt_one r0.le r1) (t:=Ioo (-r) r) isOpen_Ioo isPreconnected_Ioo
    (y₀:=0)
  · intro n y _
    have den : (n:ℝ)+1≠0 := by positivity
    change HasDerivAt (fun z : ℝ => z^(n+1)/((n:ℝ)+1)^2) (y^n/((n:ℝ)+1)) y
    convert (hasDerivAt_pow (n+1) y).div_const (((n:ℝ)+1)^2) using 1
    all_goals first | rfl | (push_cast; field_simp)
  · intro n y hy
    have bound : |y|≤r := (abs_lt.mpr hy).le
    dsimp [dg]
    rw [abs_div,abs_pow,abs_of_nonneg (by positivity : (0:ℝ)≤n+1)]
    exact (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n])).trans (pow_le_pow_left₀ (abs_nonneg _) bound _)
  · exact ⟨by linarith, r0⟩
  · simp [g]
  · exact abs_lt.mp hr

theorem log_deriv {x : ℝ} (hp : 0<x) (hx : x<1) :
    HasDerivAt Li2 (-Real.log (1-x)/x) x := by
  have ab : |x|<1 := by rwa [abs_of_pos hp]
  have logsum := (Real.hasSum_pow_div_log_of_abs_lt_one ab).mul_right x⁻¹
  have eq : (fun k : ℕ => x^(k+1)/((k:ℝ)+1)*x⁻¹)=(fun k : ℕ => x^k/((k:ℝ)+1)) := by
    funext k;rw [pow_succ];field_simp
  rw [eq,←div_eq_mul_inv] at logsum
  simpa only [logsum.tsum_eq] using series_deriv ab

theorem li_zero : Li2 0=0 := by simp [Li2]
end OMA.DilogLadder

namespace OMA.DilogLadder
open Set OMA.S_mo_141185

private noncomputable def ladder (t : ℝ) : ℝ :=
  Li2 (t^2) - 4 * Li2 t + 4 * Li2 (2*t/(1+t)) - Li2 (4*t/(1+t)^2)

theorem args_lt {t : ℝ} (hp : 0≤t) (ht : t<1) :
    t^2<1 ∧ 2*t/(1+t)<1 ∧ 4*t/(1+t)^2<1 := by
  have hd : 0 < 1+t := by linarith
  refine ⟨by nlinarith [mul_pos (sub_pos.mpr ht) hd], (div_lt_one hd).mpr (by linarith), ?_⟩
  apply (div_lt_one (sq_pos_of_pos hd)).mpr
  nlinarith [sq_pos_of_pos (sub_pos.mpr ht)]

theorem ladder_deriv {t : ℝ} (hp : 0<t) (ht : t<1) : HasDerivAt ladder 0 t := by
  have hd : 0 < 1+t := by linarith
  have hm : 0 < 1-t := by linarith
  obtain ⟨hs,hu,hv⟩ := args_lt hp.le ht
  have dden : HasDerivAt (fun x : ℝ => 1+x) 1 t := (hasDerivAt_id t).const_add 1
  have du : HasDerivAt (fun x : ℝ => 2*x/(1+x)) (2/(1+t)^2) t := by
    apply (((hasDerivAt_id t).const_mul 2).div dden hd.ne').congr_deriv
    dsimp; ring
  have dv : HasDerivAt (fun x : ℝ => 4*x/(1+x)^2) (4*(1-t)/(1+t)^3) t := by
    apply (((hasDerivAt_id t).const_mul 4).div (dden.pow 2) (pow_ne_zero _ hd.ne')).congr_deriv
    dsimp; field_simp; ring
  have ds : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    simpa using (hasDerivAt_pow 2 t)
  have deriv := ((((log_deriv (sq_pos_of_pos hp) hs).comp_of_eq t ds rfl).sub
    ((log_deriv hp ht).const_mul 4)).add
    (((log_deriv (by positivity) hu).comp_of_eq t du rfl).const_mul 4)).sub
    ((log_deriv (by positivity) hv).comp_of_eq t dv rfl)
  have ls : Real.log (1-t^2) = Real.log (1-t)+Real.log (1+t) := by
    rw [show 1-t^2=(1-t)*(1+t) by ring, Real.log_mul hm.ne' hd.ne']
  have lu : Real.log (1-2*t/(1+t)) = Real.log (1-t)-Real.log (1+t) := by
    rw [show 1-2*t/(1+t)=(1-t)/(1+t) by field_simp; ring, Real.log_div hm.ne' hd.ne']
  have lv : Real.log (1-4*t/(1+t)^2) = 2*(Real.log (1-t)-Real.log (1+t)) := by
    rw [show 1-4*t/(1+t)^2=((1-t)/(1+t))^2 by field_simp;ring,
        Real.log_pow, Real.log_div hm.ne' hd.ne']
    norm_num
  apply deriv.congr_deriv
  rw [ls,lu,lv]
  field_simp; ring

theorem ladder_eq_zero {t : ℝ} (hp : 0<t) (ht : t<1) : ladder t=0 := by
  have hzero : ladder 0=0 := by simp [ladder,li_zero]
  have hcont : ContinuousOn ladder (Icc 0 t) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with e|hpos
    · subst y
      have hl := (series_deriv (by norm_num : |(0:ℝ)|<1)).continuousAt
      have hd : (1+(0:ℝ))≠0 := by norm_num
      have u : ContinuousAt (fun z : ℝ => 2*z/(1+z)) 0 :=
        (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) hd
      have v : ContinuousAt (fun z : ℝ => 4*z/(1+z)^2) 0 :=
        (continuousAt_const.mul continuousAt_id).div ((continuousAt_const.add continuousAt_id).pow 2) (pow_ne_zero _ hd)
      have hs : ContinuousAt Li2 ((0:ℝ)^2) := by simpa using hl
      have hu : ContinuousAt Li2 (2*(0:ℝ)/(1+0)) := by simpa using hl
      have hv : ContinuousAt Li2 (4*(0:ℝ)/(1+0)^2) := by simpa using hl
      exact ((((hs.comp (f:=fun z : ℝ => z^2) (continuousAt_id.pow 2)).sub (continuousAt_const.mul hl)).add
        (continuousAt_const.mul (hu.comp (f:=fun z : ℝ => 2*z/(1+z)) u))).sub (hv.comp (f:=fun z : ℝ => 4*z/(1+z)^2) v)).continuousWithinAt
    · exact (ladder_deriv hpos (hy.2.trans_lt ht)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope ladder (fun _ => (0:ℝ)) hp hcont
    (fun y hy => ladder_deriv hy.1 (hy.2.trans ht))
  rw [hzero,sub_zero,sub_zero] at h
  exact (div_eq_zero_iff.mp h.symm).resolve_right hp.ne'
end OMA.DilogLadder

open OMA.DilogLadder OMA.S_mo_141185

theorem OMA.solution : type_of% @OMA.S_mo_141185.main := by
  intro n hn x hx _ hroot
  have hx0 : 0<x := by linarith
  let t := 1 / x^(n+1)
  have tp : 0<t := by dsimp [t]; positivity
  have ht : t<1 := (div_lt_one (by positivity : 0<x^(n+1))).mpr (one_lt_pow₀ hx (by omega))
  have tx : t*x=1/x^n := by dsimp [t]; rw [pow_succ]; field_simp
  have rel : (1+t)*x=2 := by
    have h : 2-x=1/x^n := (eq_div_iff (pow_ne_zero _ hx0.ne')).mpr (by rwa [mul_comm])
    rw [add_mul,one_mul,tx,←h];ring
  have hd : 0<1+t := by linarith
  have u : 2*t/(1+t)=1/x^n := by
    rw [←tx];apply (div_eq_iff hd.ne').mpr
    linear_combination -t*rel
  have v : 4*t/(1+t)^2=1/x^(n-1) := by
    have tx2 : t*x^2=1/x^(n-1) := by
      dsimp [t];rw [show n+1=(n-1)+2 by omega,pow_add];field_simp
    rw [←tx2];apply (div_eq_iff (pow_ne_zero _ hd.ne')).mpr
    calc
      4*t = t*2^2 := by ring
      _ = t*((1+t)*x)^2 := by rw [rel]
      _ = _ := by ring
  have sq : t^2=1/x^(2*n+2) := by
    dsimp [t];rw [div_pow,one_pow,←pow_mul,show (n+1)*2=2*n+2 by omega]
  have h := ladder_eq_zero tp ht
  unfold ladder at h
  simpa only [sq, u, v] using h
