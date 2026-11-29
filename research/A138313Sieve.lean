import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! Finite prime corrections to the harmonic sum. At a new prime p the
coefficient of the first dilation is 1/(p(p-1)), and the second dilation
has its negative. This prime-by-prime identity underlies the limit in A138313. -/
namespace TotientHarmonic
open Finset
noncomputable section

def primesBelow (t : Nat) := (range t).filter Nat.Prime
def coefficient (p : Nat) : ℝ := 1 / ((p:ℝ)*((p:ℝ)-1))
def factor (q n : Nat) : ℝ :=
  if q*q ∣ n then 0 else if q ∣ n then (q:ℝ)/((q:ℝ)-1) else 1
def weight (P : Finset Nat) (n : Nat) : ℝ := (∏ q ∈ P, factor q n)/(n:ℝ)
def cumulative (w : Nat → ℝ) (n : Nat) := ∑ j ∈ range n, w (j+1)
def sieveSum (t n : Nat) := cumulative (weight (primesBelow t)) n
def dilate (p : Nat) (w : Nat → ℝ) (n : Nat) := if p ∣ n then w (n/p) else 0

private theorem scale {P : Finset Nat} {p : Nat} (hp : p.Prime) (outside : p ∉ P)
    (primes : ∀ q ∈ P, q.Prime) (n : Nat) : weight P (p*n) = weight P n / p := by
  have same : ∏ q ∈ P, factor q (p*n) = ∏ q ∈ P, factor q n := by
    apply prod_congr rfl
    intro q hq
    have cp := (Nat.coprime_primes (primes q hq) hp).mpr (show q ≠ p from fun e => outside (e ▸ hq))
    have cs : (q*q).Coprime p := cp.mul_left cp
    simp only [factor,cp.dvd_mul_left,cs.dvd_mul_left]
  rw [weight,weight,same,Nat.cast_mul]
  ring

theorem weight_insert {P : Finset Nat} {p : Nat} (hp : p.Prime) (outside : p ∉ P)
    (primes : ∀ q ∈ P, q.Prime) (n : Nat) :
    weight (insert p P) n = weight P n + coefficient p *
      (dilate p (weight P) n - dilate (p*p) (weight P) n) := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have pn : (p:ℝ) ≠ 0 := by linarith
  have pm : (p:ℝ)-1 ≠ 0 := by linarith
  have ins : weight (insert p P) n = factor p n * weight P n := by
    simp only [weight,prod_insert outside]; ring
  rw [ins]
  by_cases d : p ∣ n
  · obtain ⟨m,rfl⟩ := d
    have dp : p ∣ p*m := dvd_mul_right p m
    have cut : (p*m)/p = m := Nat.mul_div_cancel_left m hp.pos
    by_cases dm : p ∣ m
    · obtain ⟨v,rfl⟩ := dm
      have dpp : p*p ∣ p*(p*v) := ⟨v,by ring⟩
      have cut2 : p*(p*v)/(p*p) = v := by rw [← Nat.mul_assoc]; exact Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hp.pos)
      simp only [factor,dpp,if_true,dilate,dp,cut,cut2,zero_mul]
      rw [scale hp outside primes,scale hp outside primes]
      unfold coefficient
      field_simp
      ring
    · have nd : ¬ p*p ∣ p*m := by simpa only [Nat.mul_dvd_mul_iff_left hp.pos] using dm
      simp only [factor,nd,ite_false,dp,ite_true,dilate,cut,sub_zero,scale hp outside primes]
      unfold coefficient
      field_simp
      ring
  · have nd : ¬ p*p ∣ n := fun h => d ((dvd_mul_right p p).trans h)
    simp [factor,d,nd,dilate]

theorem sum_dilate {p : Nat} (hp : 0 < p) (w : Nat → ℝ) (n : Nat) :
    cumulative (dilate p w) n = cumulative w (n/p) := by
  induction n with
  | zero => simp [cumulative]
  | succ n ih =>
    rw [cumulative,Finset.sum_range_succ]
    change cumulative (dilate p w) n + dilate p w (n+1) = _
    rw [ih]
    by_cases h : p ∣ n+1
    · rw [dilate,if_pos h,Nat.succ_div_of_dvd h]
      simp only [cumulative,Finset.sum_range_succ]
    · rw [dilate,if_neg h,Nat.succ_div_of_not_dvd h,add_zero]

theorem partial_step (t n : Nat) :
    sieveSum (t+1) n = sieveSum t n +
      (if t.Prime then coefficient t * (sieveSum t (n/t) - sieveSum t (n/(t*t))) else 0) := by
  by_cases ht : t.Prime
  · have ins : primesBelow (t+1) = insert t (primesBelow t) := by
      simp [primesBelow,range_add_one,Finset.filter_insert,ht]
    have outside : t ∉ primesBelow t := by simp [primesBelow]
    have primes : ∀ q ∈ primesBelow t, q.Prime := fun _ h => (mem_filter.mp h).2
    simp only [sieveSum,ins,if_pos ht,cumulative,weight_insert ht outside primes,Finset.sum_add_distrib,
      ← Finset.mul_sum,Finset.sum_sub_distrib]
    change _ = _ + coefficient t * (cumulative (weight (primesBelow t)) (n/t) -
      cumulative (weight (primesBelow t)) (n/(t*t)))
    rw [← sum_dilate ht.pos,← sum_dilate (Nat.mul_pos ht.pos ht.pos)]
    rfl
  · have eq : primesBelow (t+1) = primesBelow t := by simp [primesBelow,range_add_one,Finset.filter_insert,ht]
    simp [sieveSum,eq,ht]

theorem start (n : Nat) : sieveSum 0 n = (harmonic n : ℝ) := by
  simp [sieveSum,primesBelow,weight,cumulative,harmonic,one_div,Rat.cast_sum]

theorem full_weight {t n : Nat} (hn : 0 < n) (lt : n < t) :
    weight (primesBelow t) n = if Squarefree n then 1 / (n.totient:ℝ) else 0 := by
  classical
  have sub : n.primeFactors ⊆ primesBelow t := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)).trans_lt lt),Nat.prime_of_mem_primeFactors hp⟩
  by_cases sf : Squarefree n
  · rw [if_pos sf,weight]
    have reduce : ∏ p ∈ n.primeFactors, factor p n = ∏ p ∈ primesBelow t, factor p n := by
      apply Finset.prod_subset sub
      intro p hp miss
      have pr := (Finset.mem_filter.mp hp).2
      have nd : ¬p ∣ n := fun d => miss (Nat.mem_primeFactors.mpr ⟨pr,d,hn.ne'⟩)
      have ns : ¬p*p ∣ n := fun d => nd ((dvd_mul_right p p).trans d)
      simp [factor,ns,nd]
    rw [← reduce]
    have product : (∏ p ∈ n.primeFactors, factor p n) =
        (∏ p ∈ n.primeFactors, (p:ℝ)) / (∏ p ∈ n.primeFactors, ((p-1:Nat):ℝ)) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      simp [factor,(Nat.squarefree_iff_prime_squarefree.mp sf) p prime,Nat.dvd_of_mem_primeFactors hp,
        Nat.cast_sub (show 1 ≤ p by have := prime.two_le; omega)]
    rw [product]
    have totpos := Nat.totient_pos.mpr hn
    have non : (∏ p ∈ n.primeFactors, ((p-1:Nat):ℝ)) ≠ 0 := by
      apply ne_of_gt; apply Finset.prod_pos
      intro p hp; exact_mod_cast (show 0 < p-1 by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
    have id : (n.totient:ℝ)*(∏ p ∈ n.primeFactors, (p:ℝ)) =
        (n:ℝ)*(∏ p ∈ n.primeFactors, ((p-1:Nat):ℝ)) := by
      have h := congrArg (fun k : Nat => (k:ℝ)) (Nat.totient_mul_prod_primeFactors n)
      simpa only [Nat.cast_mul,Nat.cast_prod] using h
    have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have nt : (n.totient:ℝ) ≠ 0 := by exact_mod_cast totpos.ne'
    field_simp
    linarith
  · rw [if_neg sf,weight]
    rw [Nat.squarefree_iff_prime_squarefree] at sf
    push Not at sf
    obtain ⟨p,prime,d⟩ := sf
    have pm := sub (Nat.mem_primeFactors.mpr ⟨prime,(dvd_mul_right p p).trans d,hn.ne'⟩)
    rw [Finset.prod_eq_zero pm (show factor p n = 0 by simp [factor,d]),zero_div]

end
end TotientHarmonic
