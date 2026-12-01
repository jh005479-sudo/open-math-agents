import A362809SearchBounds

namespace A362809FactorSearch
open ArithmeticFunction Finset

/-- All prime divisors of m start at lo. The definition also handles m=1. -/
def Starts (lo m : ℕ) : Prop := ∀ q, q.Prime → q ∣ m → lo ≤ q

theorem prime_step {m lo : ℕ} (hm : 1 < m) (starts : Starts lo m) :
    ∃ p j r : ℕ, p.Prime ∧ lo ≤ p ∧ p=m.minFac ∧ 0 < r ∧ p.Coprime r ∧
      m = p^(j+1)*r ∧ Starts (p+1) r := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ m := Nat.minFac_dvd _
  obtain ⟨e,r,hnd,heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m≠0) p hp.ne_one
  have he : 0 < e := by
    by_contra! z
    have he0 : e=0 := by omega
    simp [he0] at heq
    exact hnd (heq ▸ hd)
  obtain ⟨j,rfl⟩ : ∃ j, e=j+1 := ⟨e-1,by omega⟩
  have hr : 0 < r := by
    by_contra! z
    have : r=0 := by omega
    simp [this] at heq
    omega
  refine ⟨p,j,r,hp,starts p hp hd,rfl,hr,hp.coprime_iff_not_dvd.mpr hnd,heq,?_⟩
  intro q hq hqr
  have hqm : q ∣ m := heq ▸ dvd_mul_of_dvd_right hqr _
  have le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqm
  have ne : p ≠ q := fun h => hnd (h ▸ hqr)
  omega

/-- A bounded wheel step. Exhausting the small scan keeps a conservative lower bound. -/
def wheel : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => if n.gcd 2310=1 then n else wheel k (n+1)

theorem wheel_ge (k n : ℕ) : n ≤ wheel k n := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih => simp only [wheel]; split <;> first | exact le_rfl | exact (Nat.le_succ _).trans (ih _)

theorem wheel_le (k n p : ℕ) (h : n ≤ p) (hc : p.Coprime 2310) : wheel k n ≤ p := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    simp only [wheel]; split
    · exact h
    · rename_i bad
      have ne : n ≠ p := fun e => bad (e ▸ hc)
      exact ih _ (by omega)

/-- Universal upper bound on the divisor-sum ratio of a prime power
when only a lower bound l on its prime is known. -/
theorem power_ratio (p l e : ℕ) (hp : p.Prime) (hl : 2 ≤ l) (hlp : l ≤ p) :
    sigma 1 (p^e)*(l-1) ≤ p^e*l := by
  rw [sigma_one_apply_prime_pow hp]
  let g := ∑ i ∈ range (e+1), p^i
  have ge : p^e ≤ g := by
    dsimp [g]; rw [sum_range_succ]; omega
  have geom : g*(p-1)+1=p^e*p := by
    simpa [g,pow_succ] using A362809Obstruction.geom p hp.one_lt.le e
  change g*(l-1) ≤ p^e*l
  have gpos : p^e+(g-p^e)=g := by omega
  have ppos : p-1+1=p := by have := hp.one_lt; omega
  have lpos : l-1+1=l := by omega
  have h := Nat.mul_le_mul_left (g-p^e) (show l-1 ≤ p-1 by omega)
  nlinarith only [h,geom,congrArg (fun z => z*(p-1)) gpos,
    congrArg (fun z => z*(l-1)) gpos,congrArg (fun z => p^e*z) ppos,
    congrArg (fun z => p^e*z) lpos]

/-- Returns false only when every admissible divisor-sum ratio is too small. -/
def enough : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k+1, l, room, a, b =>
    if b<a then true else if room<l then false else
      enough k (wheel 14 (l+1)) (room/l) (a*l) (b*(l-1))

theorem enough_sound (k l room a b m : ℕ) (hl : 2 ≤ l) (hm : 0 < m)
    (hr : m ≤ room) (hc : m.Coprime 2310) (hs : Starts l m)
    (ratio : b*m < a*sigma 1 m) : enough k l room a b = true := by
  induction k generalizing l room a b m with
  | zero => rfl
  | succ k ih =>
    simp only [enough]
    split
    · rfl
    · rename_i hba
      have hm' : 1 < m := by
        by_contra! z
        have one : m=1 := by omega
        simp [one] at ratio
        omega
      obtain ⟨p,j,r,hp,lower,_hmin,rpos,cp,eqn,tail⟩ := prime_step hm' hs
      have ppower : p ≤ p^(j+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ j+1)
      have lpow := lower.trans ppower
      have prodle : l*r ≤ room := (Nat.mul_le_mul_right r lpow).trans (eqn ▸ hr)
      have lr : l ≤ room := by have := Nat.mul_le_mul_left l rpos; simpa using (by omega : l*1 ≤ room)
      rw [if_neg (by omega : ¬room < l)]
      have hrc : r.Coprime 2310 := hc.coprime_dvd_left (eqn ▸ dvd_mul_left _ _)
      have tail' : Starts (wheel 14 (l+1)) r := by
        intro q hq hd
        exact wheel_le _ _ _ (by have := tail q hq hd; omega) (hrc.coprime_dvd_left hd)
      apply ih _ _ _ _ r ((show 2 ≤ l+1 by omega).trans (wheel_ge _ _)) rpos
        ((Nat.le_div_iff_mul_le (by omega : 0 < l)).mpr (by simpa [mul_comm] using prodle)) hrc tail'
      rw [eqn,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left _)] at ratio
      have hrp := power_ratio p l (j+1) hp hl lower
      have lim := Nat.mul_lt_mul_of_pos_right ratio (show 0 < l-1 by omega)
      by_contra! opp
      have s1 := Nat.mul_le_mul_left (a*sigma 1 r) hrp
      have s2 := Nat.mul_le_mul_left (p^(j+1)) opp
      nlinarith only [lim,s1,s2]

end A362809FactorSearch
