import A362809FactorSearch
namespace A362809FactorSearch
open ArithmeticFunction Finset

structure Candidate (B u s l m : ℕ) : Prop where
  upos : 0 < u
  mpos : 0 < m
  sigma_eq : s = sigma 1 u
  cop : u.Coprime m
  rough : (u*m).Coprime 2310
  bound : u*m ≤ B
  starts : Starts l m
  equation : 2*sigma 1 (u*m) = 3*(u*m+1)

def sigmaPower (p e : ℕ) : ℕ := (p^(e+1)-1)/(p-1)

theorem sigmaPower_correct {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaPower p e = sigma 1 (p^e) := by
  have h := A362809Obstruction.geom p hp.one_lt.le e
  have pos : 0 < p-1 := by have := hp.one_lt; omega
  unfold sigmaPower
  rw [←h, Nat.add_sub_cancel, Nat.mul_div_cancel _ pos, sigma_one_apply_prime_pow hp]

theorem Candidate.min_rough {B u s l m : ℕ} (h : Candidate B u s l m) :
    m.Coprime 2310 := h.rough.coprime_dvd_left (dvd_mul_left _ _)

theorem Candidate.skip {B u s l m : ℕ} (h : Candidate B u s l m)
    (later : l < m.minFac) : Candidate B u s (wheel 14 (l+1)) m := by
  refine { h with starts := ?_ }
  intro q hq hd
  exact wheel_le _ _ _ (by have := Nat.minFac_le_of_dvd hq.two_le hd; omega)
    (h.min_rough.coprime_dvd_left hd)

theorem Candidate.descend {B u s l m p j r : ℕ} (h : Candidate B u s l m)
    (hp : p.Prime) (hr : 0 < r) (cpr : p.Coprime r) (eqn : m=p^(j+1)*r)
    (tail : Starts (p+1) r) :
    Candidate B (u*p^(j+1)) (s*sigmaPower p (j+1)) (wheel 14 (p+1)) r := by
  have xu : u.Coprime (p^(j+1)) := h.cop.coprime_dvd_right (eqn ▸ dvd_mul_right _ _)
  have ur : u.Coprime r := h.cop.coprime_dvd_right (eqn ▸ dvd_mul_left _ _)
  have rr := h.min_rough.coprime_dvd_left (show r ∣ m from eqn ▸ dvd_mul_left _ _)
  have H : (u*p^(j+1))*r = u*m := by rw [eqn,mul_assoc]
  refine ⟨Nat.mul_pos h.upos (pow_pos hp.pos _),hr,?_, ur.mul_left (cpr.pow_left _),
    H ▸ h.rough,H ▸ h.bound,?_,H ▸ h.equation⟩
  · rw [sigmaPower_correct hp,h.sigma_eq,isMultiplicative_sigma.map_mul_of_coprime xu]
  · intro q hq hd
    exact wheel_le _ _ _ (tail q hq hd) (rr.coprime_dvd_left hd)

theorem Candidate.coprime_prefix {B u s l m : ℕ} (h : Candidate B u s l m) :
    u.gcd s=1 := by
  rw [h.sigma_eq]
  exact A362809SearchBounds.coprime_prefix u m h.cop
    (h.rough.coprime_dvd_right (by decide : 3 ∣ 2310)) h.equation

theorem Candidate.ratio {B u s l m : ℕ} (h : Candidate B u s l m) :
    (3*u)*m < (2*s)*sigma 1 m := by
  have eqn := h.equation
  rw [isMultiplicative_sigma.map_mul_of_coprime h.cop,←h.sigma_eq] at eqn
  nlinarith only [eqn]

theorem Candidate.room {B u s l m : ℕ} (h : Candidate B u s l m) : m ≤ B/u :=
  (Nat.le_div_iff_mul_le h.upos).mpr (by simpa [mul_comm] using h.bound)

def terminal (B u s l : ℕ) : Bool :=
  let p := 3*(u-1)/(3*u-2*s)-1
  decide (l ≤ p ∧ u*p ≤ B ∧ 2*s*(p+1)=3*(u*p+1) ∧ p.Coprime 2310 ∧ p.Prime)

theorem Candidate.terminal {B u s l m : ℕ} (h : Candidate B u s l m) (hp : m.Prime) :
    terminal B u s l = true := by
  have sig : sigma 1 m = m+1 := by
    simpa [sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i:=1) hp
  have eqn := h.equation
  rw [isMultiplicative_sigma.map_mul_of_coprime h.cop,sig,←h.sigma_eq] at eqn
  have hu : 1 < u := by
    by_contra! hn
    have hu' : u=1 := by have := h.upos;omega
    have hs' := h.sigma_eq
    simp [hu'] at hs'
    simp [hu',hs'] at eqn
  obtain ⟨lt,factor⟩ := (A362809LastPrime.one_prime_test u m hu hp h.cop).mp h.equation
  rw [←h.sigma_eq] at lt factor
  have pos := Nat.sub_pos_of_lt lt
  have calcP : 3*(u-1)/(3*u-2*s)-1=m := by
    rw [←factor,Nat.mul_div_cancel_left _ pos]; omega
  unfold A362809FactorSearch.terminal
  dsimp only
  rw [calcP,decide_eq_true_eq]
  exact ⟨h.starts m hp (dvd_refl _),h.bound,by nlinarith only [eqn],h.min_rough,hp⟩

end A362809FactorSearch
