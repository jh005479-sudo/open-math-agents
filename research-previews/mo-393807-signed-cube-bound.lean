import OMAStatements.S_mo_393807
import Mathlib

/-!
# Explicit sparse signed matrices for row indicators

Partial progress on MathOverflow 393807, asked by BenBar:
https://mathoverflow.net/questions/393807/linear-combinations-of-special-matrices

For any positive n, at most 2^1024 n^(1024/789) matrices are sufficient.
Index the inputs by Boolean words of length d. Assign each row a distinct
t-element support S, and label its columns by distinct words outside S.
Within the face carrying a column label, sign each vertex by the parity of
its zero bits on S. Adding the inputs with all bits one on a target support
recovers its entire row. Every other row cancels along a free coordinate.
The hypotheses n ≤ choose(d,t) and n ≤ 2^(d−t) make both labelings possible.

Iterating the layer (d,t)=(1024,235) and rounding n up to the next scale
gives the stated uniform exponent. Fixed-weight supports with disjoint faces
use the same combinatorial idea as Reed–Muller majority-logic decoding.
The conjectured O(n log n) target remains open.

The last theorem gives a separate sufficient condition for that target.
It converts n disjoint signed representations of a single cyclic impulse
using translates of m common templates into a family of m*n sparse matrices.
-/
namespace OMA.SignedCube
open OMA.S_mo_393807
abbrev Cube (d : ℕ) := Fin d → Bool

def digit (active x : Bool) : ℝ := if active && !x then 0 else 1
def stencil (active label x : Bool) : ℝ :=
  if active then (if x then 1 else -1) else (if x = label then 1 else 0)

theorem stencil_target (q b : Bool) : (∑ x : Bool, digit q x * stencil q b x) = 1 := by
  cases q <;> cases b <;> norm_num [Fintype.sum_bool,digit,stencil]

theorem stencil_cancel (b : Bool) : (∑ x : Bool, digit false x * stencil true b x) = 0 := by
  cases b <;> norm_num [Fintype.sum_bool,digit,stencil]

def decoder {d : ℕ} (S : Finset (Fin d)) (x : Cube d) : ℝ :=
  ∏ l, digit (decide (l ∈ S)) (x l)

def input {d n : ℕ} (S : Fin n → Finset (Fin d)) (labels : Fin n → Fin n → Cube d)
    (x : Cube d) : Matrix (Fin n) (Fin n) ℝ := fun r j =>
  ∏ l, stencil (decide (l ∈ S r)) (labels r j l) (x l)

theorem face_sum {d n : ℕ} (S : Fin n → Finset (Fin d)) (labels : Fin n → Fin n → Cube d)
    (i r j : Fin n) :
    ∑ x, decoder (S i) x * input S labels x r j =
      ∏ l, ∑ b : Bool, digit (decide (l ∈ S i)) b * stencil (decide (l ∈ S r)) (labels r j l) b := by
  simp only [decoder,input,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ:=fun _ : Fin d => Bool) (fun l b => digit (decide (l ∈ S i)) b * stencil (decide (l ∈ S r)) (labels r j l) b)).symm

theorem decodes {d n : ℕ} (S : Fin n → Finset (Fin d)) (labels : Fin n → Fin n → Cube d)
    (incomp : ∀ i r, i ≠ r → ∃ l ∈ S r, l ∉ S i) (i : Fin n) :
    (∑ x, decoder (S i) x • input S labels x) = outputMat i := by
  ext r j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,outputMat,Matrix.of_apply,face_sum]
  by_cases eq : r = i
  · subst r; simp only [stencil_target,Finset.prod_const_one,if_true]
  · obtain ⟨l,hr,hi⟩ := incomp i r (Ne.symm eq)
    rw [if_neg eq]
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    simpa only [decide_eq_false hi,decide_eq_true hr] using stencil_cancel (labels r j l)

end OMA.SignedCube

namespace OMA.SignedCube
open OMA.S_mo_393807

theorem input_ok {d n : ℕ} (S : Fin n → Finset (Fin d)) (labels : Fin n → Fin n → Cube d)
    (distinct : ∀ r j k, (∀ l ∉ S r, labels r j l = labels r k l) → j = k)
    (x : Cube d) : IsInput (input S labels x) := by
  constructor
  · intro r j
    unfold input
    apply Finset.prod_induction _ (fun a : ℝ => a = -1 ∨ a = 0 ∨ a = 1)
    · intro a b ha hb
      rcases ha with h|h|h <;> rcases hb with g|g|g <;> rw [h,g] <;> norm_num
    · norm_num
    · intro l _
      cases decide (l ∈ S r) <;> cases labels r j l <;> cases x l <;> norm_num [stencil]
  · intro r j k hj hk
    apply distinct r j k
    intro l hl
    have forced (c : Fin n) (hc : input S labels x r c ≠ 0) : x l = labels r c l := by
      by_contra h
      apply hc
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [stencil,hl,h])
    exact (forced j hj).symm.trans (forced k hk)

def HasFamily (n k : ℕ) : Prop :=
  ∃ M : Fin k → Matrix (Fin n) (Fin n) ℝ, (∀ t, IsInput (M t)) ∧
    ∀ i : Fin n, outputMat i ∈ Submodule.span ℝ (Set.range M)

theorem cube_family {n d t : ℕ} (hs : n ≤ d.choose t) (hj : n ≤ 2^(d-t)) :
    HasFamily n (2^d) := by
  classical
  obtain ⟨supports⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := {s : Finset (Fin d) // s.card = t}) (by simpa using hs)
  let S (r : Fin n) := (supports r).val
  have sz (r : Fin n) : (S r).card = t := (supports r).property
  have em (r : Fin n) : Nonempty (Fin n ↪ (↥((S r)ᶜ) → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [sz] using hj)
  let lab (r : Fin n) := Classical.choice (em r)
  let labels (r j : Fin n) (l : Fin d) := if hl : l ∈ (S r)ᶜ then lab r j ⟨l,hl⟩ else false
  have distinct (r j k : Fin n) (h : ∀ l ∉ S r, labels r j l = labels r k l) : j = k := by
    apply (lab r).injective
    funext l
    simpa [labels,Finset.mem_compl.mp l.property] using h l (Finset.mem_compl.mp l.property)
  have inc (i r : Fin n) (hir : i ≠ r) : ∃ l ∈ S r, l ∉ S i := by
    by_contra! h
    have eq : S r = S i := Finset.eq_of_subset_of_card_le (fun l hl => h l hl) (by rw [sz,sz])
    exact hir ((supports.injective (Subtype.ext eq)).symm)
  let e : Cube d ≃ Fin (2^d) := Fintype.equivFinOfCardEq (by simp [Cube])
  refine ⟨fun a => input S labels (e.symm a),fun a => input_ok S labels distinct _,?_⟩
  intro i
  rw [← decodes S labels inc i]
  apply Submodule.sum_mem
  intro x _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨e x,by simp⟩

end OMA.SignedCube

namespace OMA.SignedCube

set_option maxRecDepth 8192
set_option exponentiation.threshold 1200

theorem block_binom (d t l : ℕ) : (d.choose t)^l ≤ (d*l).choose (t*l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.add_choose_eq]
    exact (Nat.mul_le_mul_right _ ih).trans
      (Finset.single_le_sum (f := fun ij : ℕ × ℕ => (d*l).choose ij.1 * d.choose ij.2)
        (fun _ _ => Nat.zero_le _) (show (t*l,t) ∈ Finset.HasAntidiagonal.antidiagonal (t*l+t) by simp))

theorem block_size : 2^789 ≤ Nat.choose 1024 235 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

theorem block_family (n l : ℕ) (h : n ≤ (2^789)^l) : HasFamily n ((2^1024)^l) := by
  rw [← pow_mul]
  apply cube_family (t := 235*l)
  · exact h.trans ((Nat.pow_le_pow_left block_size l).trans (block_binom 1024 235 l))
  · rw [← Nat.sub_mul, pow_mul]
    exact h

theorem real_bound (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, HasFamily n k ∧ (k : ℝ) ≤ 2^1024 * (n : ℝ)^((1024:ℝ)/789) := by
  let l := Nat.log (2^789) n
  have lo : ((2:ℕ)^789)^l ≤ n := Nat.pow_log_le_self _ hn.ne'
  have hi : n ≤ ((2:ℕ)^789)^(l+1) := (Nat.lt_pow_succ_log_self (b := 2^789) (by decide) n).le
  refine ⟨(2^1024)^(l+1),block_family _ _ hi,?_⟩
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlo : ((2:ℝ)^789)^l ≤ n := by exact_mod_cast lo
  have hscale : ((2:ℝ)^1024)^l = (((2:ℝ)^789)^l)^((1024:ℝ)/789) := by
    simp only [← pow_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (2:ℝ) (789*l), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    congr 1
    ring
  rw [hscale]
  exact Real.rpow_le_rpow (by positivity) hlo (by norm_num)

end OMA.SignedCube

namespace OMA.SignedCube
open OMA.S_mo_393807

/-- The same short list of cyclic signal templates is shared by every column.
The signed masks are disjoint across columns and each sums the cyclic shifts to a unit impulse. -/
def CyclicRecovery (n m : ℕ) [NeZero n] : Prop :=
  ∃ g : Fin m → Fin n → ℝ, ∃ a : Fin n → Fin m → Fin n → ℝ,
    (∀ j h s, a j h s = -1 ∨ a j h s = 0 ∨ a j h s = 1) ∧
    (∀ h s j k, a j h s ≠ 0 → a k h s ≠ 0 → j = k) ∧
    ∀ j (v : Fin n), (∑ h, ∑ u, g h (u+v) * a j h u) = if v = 0 then 1 else 0

theorem cyclic_imp_family {n m : ℕ} [NeZero n] (recov : CyclicRecovery n m) :
    HasFamily n (m*n) := by
  classical
  obtain ⟨g,a,hs,hd,hu⟩ := recov
  let E := Fin m × Fin n
  let e : E ≃ Fin (m*n) := Fintype.equivFinOfCardEq (by simp [E])
  let M (p : E) : Matrix (Fin n) (Fin n) ℝ := fun r j => a j p.1 (p.2-r)
  refine ⟨fun t => M (e.symm t),fun t => ⟨fun r j => hs j _ _,fun r j k => hd _ _ j k⟩,?_⟩
  intro i
  have eq : (∑ p : E, g p.1 (p.2-i) • M p) = outputMat i := by
    ext r j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,outputMat,Matrix.of_apply]
    change (∑ p : Fin m × Fin n, g p.1 (p.2-i) * a j p.1 (p.2-r)) = _
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ h, ∑ u, g h (u+(r-i)) * a j h u := by
        apply Finset.sum_congr rfl
        intro h _
        exact Fintype.sum_equiv (Equiv.subRight r) _ _ (fun s => by
          change g h (s-i) * a j h (s-r) = g h ((s-r)+(r-i)) * a j h (s-r)
          abel_nf)
      _ = _ := by simpa [sub_eq_zero] using hu j (r-i)
  rw [← eq]
  apply Submodule.sum_mem
  intro p _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e p,by simp⟩)

end OMA.SignedCube
