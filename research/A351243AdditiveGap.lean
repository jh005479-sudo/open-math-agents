import Mathlib

/-!
# The sharp even additive gap for a family of balanced ternary quotients

Let `B` be the positive integers with no zero in their balanced ternary expansion.
For odd `m ≥ 5`, put `k = 3^m + 4`. Among `x, y ∈ B` for which `y - k*x` is even,
the smallest possible absolute difference is `(3^(m-2) - 3)/2`. Without the parity
condition the smallest possible absolute difference is 1, attained with positive sign.
The self-contained theorem `BalancedQuotients.Uniform.sharp_additive_gaps` states both minima.

The original question of Selfridge and Lacampagne concerned exact quotients. Coppersmith
found the counterexample 247. Bai, Meleshko, Riasat, and Shallit discussed infinitude in
INTEGERS 22 (2022), A96, §1.4. Shallit proposed the odd-exponent family in OEIS A351243.
Vamshi Jandhyala proved infinitude using different families. Neal Patel previously
proved exact nonrepresentation throughout the family used here. The quantitative statement
below concerns the sizes of additive errors. No historical priority claim is made.

For the lower bound let `M=(k-1)/2`. The signed multiplication carry `c` has
coordinate `M-c`. Reading an edge backwards appends 0 or 2 to a usual ternary
word, with reduction modulo `2*k`. The two possible terminal coordinates are 3
and 5. Backwards paths stay among ternary words beginning in 1 and continuing
in digits 0 and 2, or their reflections about `M`. When a word first grows too
long, the only permitted values reflect back to 3 and 1. The leading digits
10 or 12 leave a middle interval disjoint from both sets. Its nearest boundary
is attained by appending positive balanced digits to an explicit terminal pair.
A separate construction appends four-digit blocks to produce differences of 1.

The definitions and the `odd_term_gap`, `three_terminal_states`, and `first_barrier_terminal`
arguments below come from @yuyongsh’s public A351243 desk sources `BalancedQuotients.lean`
and `BalancedCarryReach.lean`, building on @marcusbuffett’s carry treatment of 247. The
reverse ternary-word invariant, sharp even gap, and unit-error construction are by
@jh005479-sudo with OpenAI Codex. All lemmas needed for the final theorem are included here.

* OEIS: https://oeis.org/A351243 and https://oeis.org/A147991
* 2022 article: https://math.colgate.edu/~integers/w96/w96.pdf
* Previous infinitude result: https://vamshij.com/research/balanced-ternary-quotients/
* Previous exact nonrepresentation: https://github.com/thatnealpatel/proofs/issues/103
* Earlier project carry method: https://github.com/lefttosolve2/open-math-agents/pull/94529
* Source of the project lemmas: https://lefttosolve.com/p/oeis-a351243/agent.txt
-/

namespace BalancedQuotients

inductive Term : ℤ → Prop
  | one : Term 1
  | step {x : ℤ} (hx : Term x) (d : Bool) :
      Term (3 * x + if d then 1 else -1)

theorem term_pos {x : ℤ} (h : Term x) : 1 ≤ x := by
  induction h with
  | one => decide
  | step _ d ih => cases d <;> simp_all <;> omega

theorem term_mod_three {x : ℤ} (h : Term x) : x % 3 ≠ 0 := by
  cases h with
  | one => decide
  | step h d => cases d <;> simp_all

theorem odd_term_gap (r : ℕ) {n : ℤ} (hn : Term n) (odd : Odd n) :
    ¬ ((3 : ℤ) ^ (2 * r + 1) ≤ 2 * n ∧ 2 * n ≤ 3 ^ (2 * r + 2)) := by
  induction r generalizing n with
  | zero =>
    have nonzero := term_mod_three hn
    rw [Int.odd_iff] at odd
    norm_num at *
    omega
  | succ r ih =>
    intro bounds
    have leftPower : (3 : ℤ) ^ (2 * (r + 1) + 1) = 9 * 3 ^ (2 * r + 1) := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add]
      ring
    have rightPower : (3 : ℤ) ^ (2 * (r + 1) + 2) = 9 * 3 ^ (2 * r + 2) := by
      rw [show 2 * (r + 1) + 2 = (2 * r + 2) + 2 by omega, pow_add]
      ring
    rw [leftPower, rightPower] at bounds
    cases hn with
    | one =>
      have positive : 0 < (3 : ℤ) ^ (2 * r + 1) := pow_pos (by norm_num) _
      norm_num at bounds
      nlinarith
    | @step x hx d =>
      cases hx with
      | one =>
        cases d <;> norm_num [Int.odd_iff] at odd
      | @step y hy e =>
        have oddY : Odd y := by
          rw [Int.odd_iff] at odd ⊢
          cases d <;> cases e <;>
            simp only [Bool.false_eq_true, if_false, if_true] at odd <;> omega
        apply ih hy oddY
        cases d <;> cases e <;>
          simp only [Bool.false_eq_true, if_false, if_true] at bounds <;>
          constructor <;> omega

theorem odd_power_mods (r : ℕ) :
    (3 : ℤ) ^ (2 * r + 5) % 2 = 1 ∧
      (3 : ℤ) ^ (2 * r + 5) % 3 = 0 ∧
      (3 : ℤ) ^ (2 * r + 5) % 4 = 3 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have factor : (3 : ℤ) ^ (2 * (r + 1) + 5) = 9 * 3 ^ (2 * r + 5) := by
      rw [show 2 * (r + 1) + 5 = (2 * r + 5) + 2 by omega, pow_add]
      ring
    rw [factor]
    norm_num [Int.mul_emod, ih.1, ih.2.1, ih.2.2]

theorem three_terminal_states (r : ℕ) {c : ℤ}
    (bound : |c| ≤ ((3 : ℤ) ^ (2 * r + 5) + 5) / 2)
    (even : Even c) (terminal : Term ((3 : ℤ) ^ (2 * r + 5) + 4 + c)) :
    c = ((3 : ℤ) ^ (2 * r + 5) - 7) / 2 ∨
      c = ((3 : ℤ) ^ (2 * r + 5) - 3) / 2 ∨
      c = ((3 : ℤ) ^ (2 * r + 5) + 5) / 2 := by
  let A : ℤ := 3 ^ (2 * r + 5)
  change |c| ≤ (A + 5) / 2 at bound
  change Term (A + 4 + c) at terminal
  change c = (A - 7) / 2 ∨ c = (A - 3) / 2 ∨ c = (A + 5) / 2
  have mods : A % 2 = 1 ∧ A % 3 = 0 ∧ A % 4 = 3 := odd_power_mods r
  have sides := abs_le.mp bound
  rw [Int.even_iff] at even
  have oddN : Odd (A + 4 + c) := by
    rw [Int.odd_iff]
    omega
  have gap := odd_term_gap (r + 2) terminal oddN
  have leftPower : (3 : ℤ) ^ (2 * (r + 2) + 1) = A := by
    dsimp [A]
    congr 1
  have rightPower : (3 : ℤ) ^ (2 * (r + 2) + 2) = 3 * A := by
    dsimp [A]
    rw [show 2 * (r + 2) + 2 = (2 * r + 5) + 1 by omega, pow_succ]
    ring
  rw [leftPower, rightPower] at gap
  have lower : A ≤ 2 * (A + 4 + c) := by omega
  have upperGap : 3 * A < 2 * (A + 4 + c) := by omega
  have nonzero := term_mod_three terminal
  let t : ℤ := (A - 7) / 2
  have decompose : A = 2 * t + 7 := by omega
  have parity : t % 2 = 0 := by omega
  have possibilities : c = t ∨ c = t + 2 ∨ c = t + 4 ∨ c = t + 6 := by omega
  rcases possibilities with eq | eq | eq | eq
  · left
    exact eq
  · right
    left
    omega
  · omega
  · right
    right
    omega

def digit (d : Bool) : ℤ := if d then 1 else -1

theorem three_power_remainder (s : ℕ) : (3 : ℤ) ^ s % 2 = 1 := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [pow_succ, Int.mul_emod, ih]
    norm_num

theorem minimum_word_term (s : ℕ) : Term (((3 : ℤ) ^ s + 1) / 2) := by
  induction s with
  | zero => simpa using Term.one
  | succ s ih =>
    have parity := three_power_remainder s
    have known := Term.step ih false
    change Term (3 * (((3 : ℤ) ^ s + 1) / 2) - 1) at known
    convert known using 1
    rw [pow_succ]
    omega

theorem first_barrier_terminal (r : ℕ) :
    Term ((3 : ℤ) ^ (2 * r + 5) + 4 + ((3 : ℤ) ^ (2 * r + 5) - 7) / 2) := by
  have known := minimum_word_term (2 * r + 6)
  have power : (3 : ℤ) ^ (2 * r + 6) = 3 * 3 ^ (2 * r + 5) := by
    rw [show 2 * r + 6 = (2 * r + 5) + 1 by omega, pow_succ]
    ring
  convert known using 1
  rw [power]
  omega


end BalancedQuotients

namespace BalancedQuotients.Uniform

/-- The usual ternary expansion starts with 1 and then uses only 0 or 2. -/
inductive Word : ℕ → ℤ → Prop
  | first : Word 0 1
  | append {j x} (h : Word j x) (b : Bool) : Word (j+1) (3*x + if b then 2 else 0)

theorem word_bounds {j x} (h : Word j x) : 3^j ≤ x ∧ x < 2*3^j := by
  induction h with
  | first => norm_num
  | append h b ih => cases b <;> simp only [pow_succ, if_true, if_false, Bool.false_eq_true] <;> omega

private theorem word_odd {j x} (h : Word j x) : x % 2 = 1 := by
  induction h with
  | first => decide
  | append h b ih => cases b <;> simp only [if_true, if_false, Bool.false_eq_true] <;> omega

/-- The first two digits are 10 or 12, excluding the intervening third. -/
theorem word_gap {j x} (h : Word j x) :
    ∀ i, j = i+1 → x < 4*3^i ∨ 5*3^i ≤ x := by
  induction h with
  | first => omega
  | @append j x h b ih =>
    intro i eq
    have ji : j = i := by omega
    subst i
    cases j with
    | zero =>
      cases h
      cases b <;> norm_num
    | succ t =>
      have gap := ih t rfl
      cases b <;> simp only [if_true, if_false, Bool.false_eq_true, pow_succ] <;> omega

def Window (m : ℕ) (x : ℤ) : Prop := ∃ j < m, Word j x

private theorem three_word : Word 1 3 := by exact Word.append Word.first false
private theorem odd_pow_mod_two (n : ℕ) : (3:ℤ)^n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ, Int.mul_emod, ih]; norm_num

/-- Reading a multiplication edge backwards appends 0 or 2 to an ordinary
ternary word. At maximum length the only legal extensions reflect to 3 or 1. -/
theorem backwards {m : ℕ} (hm : 1 < m) {M c z d e : ℤ}
    (mid : 2*M = (3:ℤ)^m+3) (hc : -M ≤ c ∧ c ≤ M)
    (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1)
    (edge : ((3:ℤ)^m+4)*d+c-e=3*z)
    (window : Window m (M-z)) : Window m (M-c) ∨ Window m (M+c) := by
  obtain ⟨j,hj,hword⟩ := window
  let b : Bool := decide (e = -1)
  have next := Word.append hword b
  let y : ℤ := 3*(M-z)+(if b then 2 else 0)
  change Word (j+1) y at next
  have adjust : (if b then (2:ℤ) else 0) = 1-e := by
    rcases he with rfl | rfl <;> decide
  have relation : M-c = y ∨ M-c = y-2*((3:ℤ)^m+4) := by
    dsimp only [y]; rw [adjust]
    rcases hd with rfl | rfl <;> simp only [mul_one, mul_neg] at edge <;> omega
  have size := word_bounds next
  have powerle : (3:ℤ)^(j+1) ≤ 3^m := pow_le_pow_right₀ (by norm_num) (by omega)
  have actual : M-c=y := by omega
  by_cases hj' : j+1 < m
  · left; exact ⟨j+1,hj',actual ▸ next⟩
  · have jlast : j+1=m := by omega
    rw [jlast] at size
    have ypar := word_odd next
    have apar := odd_pow_mod_two m
    have ends : M+c=3 ∨ M+c=1 := by omega
    right
    rcases ends with eq | eq
    · exact ⟨1,hm,eq ▸ three_word⟩
    · exact ⟨0,by omega,eq ▸ Word.first⟩

end BalancedQuotients.Uniform

namespace BalancedQuotients.Uniform

private theorem sign_two (b : Bool) : digit b = 1 ∨ digit b = -1 := by cases b <;> decide

/-- A match at an arbitrary even initial carry inside the usual carry interval
must start in one of the reverse windows of the two terminal carries. -/
theorem match_window (r : ℕ) {x : ℤ} (hx : Term x) :
    let m := 2*r+5
    let A := (3:ℤ)^m
    let M := (A+3)/2
    ∀ {y c : ℤ}, Term y → y=(A+4)*x+c → -M ≤ c ∧ c ≤ M → Even c →
      Window m (M-c) ∨ Window m (M+c) := by
  let m := 2*r+5
  let A : ℤ := 3^m
  let M : ℤ := (A+3)/2
  change ∀ {y c : ℤ}, Term y → y=(A+4)*x+c → -M ≤ c ∧ c ≤ M → Even c → _
  have par : A%2=1 := (odd_power_mods r).1
  have mid : 2*M=3^m+3 := by change 2*((A+3)/2)=A+3; omega
  have mid' : 2*M=A+3 := mid
  have pos : 0 < A := pow_pos (by norm_num) _
  have hm : 1 < m := by dsimp [m]; omega
  induction hx with
  | one =>
    intro y c hy eq hc even
    have localbound : |c| ≤ (A+5)/2 := abs_le.mpr (by dsimp [M] at hc; omega)
    have term : Term (A+4+c) := by rw [eq, mul_one] at hy; exact hy
    rcases three_terminal_states r localbound even term with b | b | b
    · change c = (A-7)/2 at b
      left; refine ⟨1,hm,?_⟩
      rw [show M-c=5 by omega]; exact Word.append Word.first true
    · change c = (A-3)/2 at b
      left; refine ⟨1,hm,?_⟩
      rw [show M-c=3 by omega]; exact Word.append Word.first false
    · change c = (A+5)/2 at b
      omega
  | @step x hx d ih =>
    intro y c hy eq hc even
    change y=(A+4)*(3*x+digit d)+c at eq
    cases hy with
    | one =>
      have x_pos := term_pos hx
      have x_prod : A+4 ≤ (A+4)*x := by nlinarith [mul_nonneg (show 0 ≤ A+4 by omega) (show 0 ≤ x-1 by omega)]
      have ds := sign_two d
      rcases ds with de | de <;> rw [de] at eq <;> nlinarith
    | @step y hy e =>
      change 3*y+digit e=(A+4)*(3*x+digit d)+c at eq
      let z := y-(A+4)*x
      have edge : (A+4)*digit d+c-digit e=3*z := by dsimp [z]; linarith only [eq]
      have hz : -M ≤ z ∧ z ≤ M := by
        rcases sign_two d with hd | hd <;> rcases sign_two e with he | he <;>
          rw [hd,he] at edge <;> simp only [mul_one,mul_neg] at edge <;> omega
      have ze : Even z := by
        rw [Int.even_iff] at even ⊢
        rcases sign_two d with hd | hd <;> rcases sign_two e with he | he <;>
          rw [hd,he] at edge <;> simp only [mul_one,mul_neg] at edge <;> omega
      rcases ih hy (show y=(A+4)*x+z by dsimp [z]; ring) hz ze with first | second
      · exact backwards hm mid hc (sign_two d) (sign_two e) edge first
      · have negsign (b : Bool) : -digit b = 1 ∨ -digit b = -1 := by cases b <;> decide
        have edge' : (A+4)*(-digit d)+(-c)-(-digit e)=3*(-z) := by linarith only [edge]
        have negwindow : Window m (M-(-z)) := by simpa only [sub_neg_eq_add] using second
        have negbound : -M ≤ -c ∧ -c ≤ M := by omega
        rcases backwards hm mid negbound (negsign d) (negsign e) edge' negwindow with a | b
        · right; simpa only [sub_neg_eq_add] using a
        · left; simpa only [← sub_eq_add_neg] using b

private theorem middle_gap {t : ℕ} {u : ℤ}
    (lower : 4*(3:ℤ)^t ≤ u) (upper : u < 5*(3:ℤ)^t) : ¬Window (t+2) u := by
  rintro ⟨j,hj,hw⟩
  by_cases le : j ≤ t
  · have limits := word_bounds hw
    have mono : (3:ℤ)^j ≤ 3^t := pow_le_pow_right₀ (by norm_num) le
    have pos : 0 < (3:ℤ)^t := pow_pos (by norm_num) _
    omega
  · have band := word_gap hw t (by omega)
    omega

/-- This bound applies to every even additive error, with no bound on either operand. -/
theorem magnitude_lower (r : ℕ) {x y : ℤ} (hx : Term x) (hy : Term y)
    (even : Even (y-((3:ℤ)^(2*r+5)+4)*x)) :
    ((3:ℤ)^(2*r+3)-3)/2 ≤ |y-((3:ℤ)^(2*r+5)+4)*x| := by
  let t := 2*r+3
  let P : ℤ := 3^t
  let A : ℤ := 3^(2*r+5)
  let M := (A+3)/2
  let c := y-(A+4)*x
  change (P-3)/2 ≤ |c|
  have scale : A=9*P := by change (3:ℤ)^(t+2)=9*3^t; rw [pow_add]; ring
  have positive : 0 < P := pow_pos (by norm_num) _
  have par : A%2=1 := (odd_power_mods r).1
  have mid : 2*M=A+3 := by dsimp [M]; omega
  by_contra! small
  have absc := abs_lt.mp small
  have localbound : -M ≤ c ∧ c ≤ M := by omega
  have compare := match_window r hx hy (show y=(A+4)*x+c by dsimp [c]; ring) localbound even
  change Window (t+2) (M-c) ∨ Window (t+2) (M+c) at compare
  rcases compare with one | two
  · exact middle_gap (t:=t) (show 4*P ≤ M-c by omega) (show M-c < 5*P by omega) one
  · exact middle_gap (t:=t) (show 4*P ≤ M+c by omega) (show M+c < 5*P by omega) two

/-- Appending the same positive balanced digit to both words gives the endpoint. -/
theorem endpoint_witness (r j : ℕ) :
    let A := (3:ℤ)^(2*r+5)
    ∃ x y : ℤ, Term x ∧ Term y ∧ y-(A+4)*x=(A+3)/2-5*3^j := by
  let A := (3:ℤ)^(2*r+5)
  let M := (A+3)/2
  change ∃ x y : ℤ, Term x ∧ Term y ∧ y-(A+4)*x=M-5*3^j
  have par : A%2=1 := (odd_power_mods r).1
  have mid : 2*M=A+3 := by dsimp [M]; omega
  induction j with
  | zero =>
    refine ⟨1,A+4+(A-7)/2,Term.one,first_barrier_terminal r,?_⟩
    simp only [pow_zero,mul_one]; omega
  | succ j ih =>
    obtain ⟨x,y,hx,hy,he⟩ := ih
    refine ⟨3*x+1,3*y+1,Term.step hx true,Term.step hy true,?_⟩
    rw [pow_succ]; linarith only [he,mid]

/-- The exact least absolute even difference between the two positive digit sets. -/
theorem exact_even_gap (r : ℕ) :
    let k := (3:ℤ)^(2*r+5)+4
    IsLeast {d : ℤ | ∃ x y : ℤ, Term x ∧ Term y ∧ Even (y-k*x) ∧ d=|y-k*x|}
      (((3:ℤ)^(2*r+3)-3)/2) := by
  let P := (3:ℤ)^(2*r+3)
  let A := (3:ℤ)^(2*r+5)
  have scale : A=9*P := by change (3:ℤ)^((2*r+3)+2)=9*3^(2*r+3); rw [pow_add]; ring
  have par : P%4=3 := by
    have h : (3:ℤ)^(2*r+3+2)%4=3 := (odd_power_mods r).2.2
    rw [pow_add,Int.mul_emod] at h
    change (P%4*(9%4))%4=3 at h
    simpa using h
  have pos : 3 ≤ P := by
    change 3 ≤ (3:ℤ)^(2*r+3)
    calc
      _ = (3:ℤ)^1 := by decide
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · obtain ⟨x,y,hx,hy,eq⟩ := endpoint_witness r (2*r+3)
    change y-(A+4)*x=(A+3)/2-5*P at eq
    refine ⟨x,y,hx,hy,?_,?_⟩
    · change Even (y-(A+4)*x); rw [Int.even_iff]; omega
    · change (P-3)/2=|y-(A+4)*x|
      rw [abs_of_nonpos (by omega)]; omega
  · rintro d ⟨x,y,hx,hy,he,rfl⟩
    exact magnitude_lower r hx hy he

end BalancedQuotients.Uniform

namespace BalancedQuotients.Uniform

private def appendDigits (x : ℤ) (d : List Bool) : ℤ :=
  d.foldl (fun z b => 3*z + if b then 1 else -1) x

private theorem term_append {x : ℤ} (hx : Term x) (d : List Bool) : Term (appendDigits x d) := by
  induction d generalizing x with
  | nil => exact hx
  | cons b l ih => exact ih (Term.step hx b)

private theorem block_plus {x : ℤ} (hx : Term x) : Term (81*x+16) := by
  convert term_append hx [true,false,false,true] using 1
  simp [appendDigits]; ring

private theorem block_minus {x : ℤ} (hx : Term x) : Term (81*x-16) := by
  convert term_append hx [false,true,true,false] using 1
  simp [appendDigits]; ring

/-- Any positive digit word may precede the indicated suffix of exactly m digits. -/
private def UnitTail (m : ℕ) : Prop := ∃ x : ℤ, Term x ∧
  ∀ z : ℤ, Term z → Term (3^m*z + (4*x+1))

private theorem base_five : UnitTail 5 := by
  refine ⟨16,?_,?_⟩
  · convert term_append Term.one [false,false,true] using 1; decide
  · intro z hz
    convert term_append hz [true,false,true,true,false] using 1
    simp [appendDigits]; ring

private theorem base_seven : UnitTail 7 := by
  refine ⟨97,?_,?_⟩
  · convert term_append Term.one [true,false,false,true] using 1; decide
  · intro z hz
    convert term_append hz [true,false,false,false,true,true,false] using 1
    simp [appendDigits]; ring

private theorem four_more {m : ℕ} (h : UnitTail m) : UnitTail (m+4) := by
  obtain ⟨x,hx,tails⟩ := h
  refine ⟨81*x+16,block_plus hx,?_⟩
  intro z hz
  convert block_minus (tails z hz) using 1
  rw [pow_add]; ring

private theorem four_iter {m : ℕ} (h : UnitTail m) (r : ℕ) : UnitTail (m+4*r) := by
  induction r with
  | zero => simpa using h
  | succ r ih => convert four_more ih using 1; omega

/-- The parity hypothesis in the sharp even gap is essential for each odd m≥5. -/
theorem positive_unit_gap (r : ℕ) :
    ∃ x y : ℤ, Term x ∧ Term y ∧ y-((3:ℤ)^(2*r+5)+4)*x=1 := by
  have h : UnitTail (2*r+5) := by
    by_cases ev : r%2=0
    · convert four_iter base_five (r/2) using 1; omega
    · convert four_iter base_seven (r/2) using 1; omega
  obtain ⟨x,hx,tails⟩ := h
  exact ⟨x,_,hx,tails x hx,by ring⟩

end BalancedQuotients.Uniform

namespace BalancedQuotients.Uniform

/-- Sharp minima with and without the parity condition, expressed for the original exponent. -/
theorem sharp_additive_gaps {m : ℕ} (lower : 5 ≤ m) (parity : Odd m) :
    let k := (3 : ℤ)^m + 4
    (IsLeast {d : ℤ | ∃ x y : ℤ, Term x ∧ Term y ∧ Even (y-k*x) ∧ d = |y-k*x|}
      (((3 : ℤ)^(m-2)-3)/2)) ∧
    (IsLeast {d : ℤ | ∃ x y : ℤ, Term x ∧ Term y ∧ d = |y-k*x|} 1) ∧
    ∃ x y : ℤ, Term x ∧ Term y ∧ y-k*x = 1 := by
  obtain ⟨s,hs⟩ := parity
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, m = 2*r+5 := ⟨s-2, by omega⟩
  let k := (3:ℤ)^(2*r+5)+4
  have he := exact_even_gap r
  obtain ⟨a,b,ha,hb,unit⟩ := positive_unit_gap r
  change b-k*a=1 at unit
  refine ⟨he, ⟨⟨a,b,ha,hb,?_⟩,?_⟩,a,b,ha,hb,unit⟩
  · change 1=|b-k*a|; rw [unit]; norm_num
  · rintro d ⟨x,y,hx,hy,rfl⟩
    change 1 ≤ |y-k*x|
    by_contra! small
    have zero : y-k*x=0 := by have := abs_lt.mp small; omega
    have even : Even (y-k*x) := by rw [zero]; exact ⟨0, by decide⟩
    have strong := magnitude_lower r hx hy even
    change ((3:ℤ)^(2*r+3)-3)/2 ≤ |y-k*x| at strong
    have scale : (27:ℤ) ≤ 3^(2*r+3) := by
      calc
        _ = (3:ℤ)^3 := by decide
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    omega

end BalancedQuotients.Uniform
