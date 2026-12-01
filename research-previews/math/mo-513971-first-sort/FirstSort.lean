import Mathlib

/-!
# The probability that one row sort already orders the columns

Given an initially uniform binary rectangle, sort the rows lexicographically and
ask if the columns are already sorted. The column order is read from top to bottom.
The last theorem bounds the logarithmic error from the reciprocal of the factorial
for square matrices. The stopping time starts at one as in MathOverflow 513971.

Authors: @jh005479-sudo with Codex. See the accompanying note for the counting argument.
-/

namespace AlternatingSort


abbrev Word (n : ℕ) := Lex (Fin n → Bool)

def bag {n : ℕ} {α : Type*} (f : Fin n → α) : Sym α n :=
  ⟨(List.ofFn f : Multiset α), by simp⟩

theorem bag_injective_sorted {α : Type*} [LinearOrder α] {n : ℕ}
    {f g : Fin n → α} (hf : Monotone f) (hg : Monotone g) (h : bag f = bag g) : f = g := by
  have he : (List.ofFn f : Multiset α) = (List.ofFn g : Multiset α) :=
    congrArg (fun a : Sym α n => a.val) h
  exact List.ofFn_injective ((Multiset.coe_eq_coe.mp he).eq_of_pairwise'
    hf.sortedLE_ofFn.pairwise hg.sortedLE_ofFn.pairwise)


theorem card_word (n : ℕ) : Fintype.card (Word n) = 2 ^ n := by
  change Fintype.card (Fin n → Bool) = _
  simp


abbrev Rect (n d : ℕ) := Fin n → Fin d → Bool
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def move {n d : ℕ} (A : Rect n d) (r : Perm n) (c : Perm d) : Rect n d :=
  fun i j => A (r i) (c j)
def rows {n d : ℕ} (A : Rect n d) (i : Fin n) : Word d := toLex (A i)
def cols {n d : ℕ} (A : Rect n d) (j : Fin d) : Word n := toLex (fun i => A i j)
def rowMajor {n d : ℕ} (A : Rect n d) : Lex (Fin n → Word d) := toLex (rows A)

theorem row_swap_improves {n d : ℕ} (A : Rect n d) {i j : Fin n}
    (hij : i < j) (h : rows A j < rows A i) :
    rowMajor (move A (Equiv.swap i j) (Equiv.refl _)) < rowMajor A := by
  refine ⟨i, ?_, ?_⟩
  · intro x hx
    change toLex (fun u => A (Equiv.swap i j x) u) = toLex (A x)
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hx) (ne_of_lt (hx.trans hij))]
  · change toLex (fun v => A (Equiv.swap i j i) v) < toLex (A i)
    rw [Equiv.swap_apply_left]
    exact h

theorem col_swap_improves {n d : ℕ} (A : Rect n d) {i j : Fin d}
    (hij : i < j) (h : cols A j < cols A i) :
    rowMajor (move A (Equiv.refl _) (Equiv.swap i j)) < rowMajor A := by
  obtain ⟨t, hearly, hdiff⟩ := h
  change ∀ u, u < t → A u j = A u i at hearly
  change A t j < A t i at hdiff
  refine ⟨t, ?_, i, ?_, ?_⟩
  · intro u hu
    apply funext
    intro a
    change A u (Equiv.swap i j a) = A u a
    by_cases hl : a = i
    · subst a
      simpa using hearly u hu
    by_cases hr : a = j
    · subst a
      simpa using (hearly u hu).symm
    rw [Equiv.swap_apply_of_ne_of_ne hl hr]
  · intro u hu
    change A t (Equiv.swap i j u) = A t u
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hu) (ne_of_lt (hu.trans hij))]
  · change A t (Equiv.swap i j i) < A t i
    simpa using hdiff

theorem double_sorted {n d : ℕ} (A : Rect n d) :
    ∃ (r : Perm n) (c : Perm d),
      Monotone (rows (move A r c)) ∧ Monotone (cols (move A r c)) := by
  classical
  obtain ⟨⟨r,c⟩, _, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Perm n × Perm d)) (fun p => rowMajor (move A p.1 p.2))
    Finset.univ_nonempty
  refine ⟨r,c, ?_, ?_⟩
  · intro i j hij
    by_contra! h
    have hlt : i < j := lt_of_le_of_ne hij (fun e => by cases e; exact (lt_irrefl _ h))
    exact (not_lt_of_ge (hmin (((Equiv.swap i j).trans r), c) (Finset.mem_univ _)))
      (row_swap_improves (move A r c) hlt h)
  · intro i j hij
    by_contra! h
    have hlt : i < j := lt_of_le_of_ne hij (fun e => by cases e; exact (lt_irrefl _ h))
    exact (not_lt_of_ge (hmin (r, ((Equiv.swap i j).trans c)) (Finset.mem_univ _)))
      (col_swap_improves (move A r c) hlt h)

noncomputable def sortedRows {n d : ℕ} (A : Rect n d) : Rect n d :=
  move A (Tuple.sort (rows A)) (Equiv.refl _)
def finishesInOne {n d : ℕ} (A : Rect n d) : Prop := Monotone (cols (sortedRows A))

theorem good_column_order {n d : ℕ} (A : Rect n d) :
    ∃ c : Perm d, finishesInOne (move A (Equiv.refl _) c) := by
  obtain ⟨r, c, hr, hc⟩ := double_sorted A
  refine ⟨c, ?_⟩
  let B := move A (Equiv.refl _) c
  have heq : rows B ∘ Tuple.sort (rows B) = rows B ∘ r :=
    Tuple.unique_monotone (Tuple.monotone_sort (rows B)) hr
  have he : sortedRows B = move A r c := by
    funext i j
    exact congrFun (congrArg ofLex (congrFun heq i)) j
  change Monotone (cols (sortedRows B))
  rwa [he]

theorem one_step_lower (n d : ℕ) :
    2 ^ (n*d) ≤ d.factorial * Nat.card {A : Rect n d // finishesInOne A} := by
  classical
  let _ := Fintype.ofFinite {A : Rect n d // finishesInOne A}
  let σ (A : Rect n d) := (good_column_order A).choose
  let enc (A : Rect n d) : Perm d × {A : Rect n d // finishesInOne A} :=
    (σ A, ⟨move A (Equiv.refl _) (σ A), (good_column_order A).choose_spec⟩)
  have hinj : Function.Injective enc := by
    intro A B h
    have hs : σ A = σ B := congrArg Prod.fst h
    have hM : move A (Equiv.refl _) (σ A) = move B (Equiv.refl _) (σ B) :=
      congrArg (fun p => p.2.val) h
    funext i j
    obtain ⟨a, rfl⟩ := (σ A).surjective j
    have hh := congrFun (congrFun hM i) a
    change A i (σ A a) = B i (σ B a) at hh
    simpa only [hs] using hh
  have hc := Fintype.card_le_of_injective enc hinj
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Rect, Fintype.card_fun, Fintype.card_bool, ← pow_mul, Nat.mul_comm d n] using hc



def truncateWord {k m : ℕ} (w : Word (k+m)) : Word k :=
  toLex (fun i => w (Fin.castAdd m i))

theorem truncate_mono (k m : ℕ) : Monotone (@truncateWord k m) := by
  intro x y hxy
  by_contra! h
  obtain ⟨t,he,ht⟩ := h
  apply (not_lt_of_ge hxy)
  refine ⟨Fin.castAdd m t, ?_, ht⟩
  intro j hj
  have hj' : j.val < t.val := hj
  let u : Fin k := ⟨j.val, hj'.trans t.isLt⟩
  exact he u hj'

def frontWords {n k m : ℕ} (A : Rect n (k+m)) (i : Fin n) : Word k :=
  truncateWord (rows A i)
def backWords (k : ℕ) {n m : ℕ} (A : Rect n (k+m)) (j : Fin m) : Word n :=
  cols A (Fin.natAdd k j)

theorem front_sorted (n k m : ℕ) (A : Rect n (k+m)) :
    Monotone (@frontWords n k m (sortedRows A)) :=
  (truncate_mono k m).comp (Tuple.monotone_sort (rows A))

noncomputable def rectDescriptor (k m : ℕ) {n : ℕ} (A : Rect n (k+m)) :
    Perm n × Sym (Word k) n × Sym (Word n) m :=
  (Tuple.sort (rows A), bag (@frontWords n k m (sortedRows A)),
    bag (backWords k (sortedRows A)))

theorem rectDescriptor_injective (n k m : ℕ) :
    Function.Injective
      (fun A : {A : Rect n (k+m) // finishesInOne A} => rectDescriptor k m A.val) := by
  intro ⟨A, ha⟩ ⟨B, hb⟩ h
  have hp : Tuple.sort (rows A) = Tuple.sort (rows B) := congrArg Prod.fst h
  have hl := bag_injective_sorted (front_sorted n k m A) (front_sorted n k m B)
    (congrArg (fun z => z.2.1) h)
  have last_sorted (X : Rect n (k+m)) (hx : finishesInOne X) :
      Monotone (backWords k (sortedRows X)) := by
    intro i j hij
    apply hx
    exact (show k+i.val ≤ k+j.val from Nat.add_le_add_left hij k)
  have hr := bag_injective_sorted (last_sorted A ha) (last_sorted B hb)
    (congrArg (fun z => z.2.2) h)
  apply Subtype.ext
  funext i j
  obtain ⟨u,rfl⟩ := (Tuple.sort (rows A)).surjective i
  refine Fin.addCases (motive := fun j =>
    A (Tuple.sort (rows A) u) j = B (Tuple.sort (rows A) u) j) ?_ ?_ j
  · intro t
    have hh := congrFun (congrArg ofLex (congrFun hl u)) t
    change A (Tuple.sort (rows A) u) (Fin.castAdd m t) =
      B (Tuple.sort (rows B) u) (Fin.castAdd m t) at hh
    simpa only [hp] using hh
  · intro t
    have hh := congrFun (congrArg ofLex (congrFun hr t)) u
    change A (Tuple.sort (rows A) u) (Fin.natAdd k t) =
      B (Tuple.sort (rows B) u) (Fin.natAdd k t) at hh
    simpa only [hp] using hh

theorem rect_upper (n k m : ℕ) :
    Nat.card {A : Rect n (k+m) // finishesInOne A} ≤
      n.factorial * ((2^k+n-1).choose n * (2^n+m-1).choose m) := by
  classical
  let _ := Fintype.ofFinite {A : Rect n (k+m) // finishesInOne A}
  rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_le_of_injective _ (rectDescriptor_injective n k m)
  simpa only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Sym.card_sym_eq_choose, card_word] using h


theorem rising_bound (b t : ℕ) (hb : 0 < b) :
    (b.ascFactorial t : ℝ) ≤ (b:ℝ)^t * Real.exp ((t:ℝ)*(t-1)/(2*b)) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_succ, pow_succ]
    have hf : (b:ℝ)+t ≤ b * Real.exp ((t:ℝ)/b) := by
      have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((t:ℝ)/b)) hb'.le
      calc
        (b:ℝ)+t = b*(t/b+1) := by field_simp; ring
        _ ≤ _ := hh
    have hexp : ((t:ℝ)+1)*((t+1)-1)/(2*b) =
        t/b + (t:ℝ)*(t-1)/(2*b) := by field_simp; ring
    rw [hexp, Real.exp_add]
    calc
      _ ≤ (b * Real.exp ((t:ℝ)/b)) * ((b:ℝ)^t * Real.exp ((t:ℝ)*(t-1)/(2*b))) :=
        mul_le_mul hf ih (by positivity) (by positivity)
      _ = _ := by ring

noncomputable def probability (n d : ℕ) : ℝ :=
  (Nat.card {A : Rect n d // finishesInOne A} : ℝ) / (2:ℝ)^(n*d)

theorem probability_lower (n d : ℕ) : (1:ℝ) / d.factorial ≤ probability n d := by
  have h := one_step_lower n d
  have h' : (2:ℝ)^(n*d) ≤ d.factorial * (Nat.card {A : Rect n d // finishesInOne A} : ℝ) := by
    exact_mod_cast h
  unfold probability
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [one_mul, mul_comm] using h'

theorem probability_upper (n k m : ℕ) :
    probability n (k+m) ≤
      Real.exp ((n:ℝ)*(n-1)/(2*(2:ℝ)^k) + (m:ℝ)*(m-1)/(2*(2:ℝ)^n)) / m.factorial := by
  let C := Nat.card {A : Rect n (k+m) // finishesInOne A}
  have comb : C * m.factorial ≤ (2^k).ascFactorial n * (2^n).ascFactorial m := by
    calc
      _ ≤ (n.factorial * ((2^k+n-1).choose n * (2^n+m-1).choose m)) * m.factorial :=
        Nat.mul_le_mul_right _ (rect_upper n k m)
      _ = _ := by rw [Nat.ascFactorial_eq_factorial_mul_choose', Nat.ascFactorial_eq_factorial_mul_choose']; ring
  have hc : (C:ℝ) * m.factorial ≤ ((2^k).ascFactorial n : ℝ) * ((2^n).ascFactorial m : ℝ) := by
    exact_mod_cast comb
  have a := rising_bound (2^k) n (by positivity)
  have b := rising_bound (2^n) m (by positivity)
  push_cast at a b
  have hab := mul_le_mul a b (by positivity) (by positivity)
  change (C:ℝ) / (2:ℝ)^(n*(k+m)) ≤ _
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ _ := hc.trans hab
    _ = _ := by rw [Real.exp_add, ← pow_mul, ← pow_mul, Nat.mul_add,
                   Nat.mul_comm n k, pow_add]; ring

theorem factorial_envelope (n k m : ℕ) (hs : n = k+m)
    (hk : n^2 ≤ 2^k) (hn : n^2 ≤ 2^n) :
    (1:ℝ) / n.factorial ≤ probability n n ∧
    probability n n ≤ Real.exp 1 / m.factorial := by
  refine ⟨probability_lower n n, ?_⟩
  have hu := probability_upper n k m
  rw [← hs] at hu
  apply hu.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hk' : (n:ℝ)^2 ≤ (2:ℝ)^k := by exact_mod_cast hk
  have hn' : (n:ℝ)^2 ≤ (2:ℝ)^n := by exact_mod_cast hn
  have hmm : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hmk : (m:ℝ)^2 ≤ (n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-m), mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (sub_nonneg.mpr hmm)]
  have h₁ : (n:ℝ)*(n-1)/(2*(2:ℝ)^k) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have h₂ : (m:ℝ)*(m-1)/(2*(2:ℝ)^n) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  linarith



theorem factorial_ratio_le (m k : ℕ) :
    (m+k).factorial ≤ m.factorial * (m+k)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.factorial_succ, pow_succ]
    have h := Nat.pow_le_pow_left (Nat.le_succ (m+k)) k
    calc
      _ ≤ (m+k+1) * (m.factorial * (m+k)^k) := Nat.mul_le_mul_left _ ih
      _ ≤ (m+k+1) * (m.factorial * (m+k+1)^k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
      _ = _ := by simp only [Nat.succ_eq_add_one]; ring

theorem square_le_pow_two (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ 2 i]
    nlinarith [Nat.zero_le ((i-2)^2), Nat.mul_le_mul_right i hi]

theorem relative_factorial_bounds (n : ℕ) (hn : 4 ≤ n) :
    1 ≤ probability n n * n.factorial ∧
    probability n n * n.factorial ≤ Real.exp 1 * (n:ℝ)^(2*Nat.clog 2 n) := by
  let a := 2 * Nat.clog 2 n
  let k := min n a
  let m := n-k
  have hk : k ≤ n := min_le_left _ _
  have hs : n = k+m := by dsimp [m]; omega
  have hnn := square_le_pow_two n hn
  have hna : n^2 ≤ 2^a := by
    have hh := Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) n) 2
    simpa only [← pow_mul, Nat.mul_comm (Nat.clog 2 n) 2] using hh
  have hnk : n^2 ≤ 2^k := by
    rcases le_total n a with h|h
    · simpa [k,min_eq_left h] using hnn
    · simpa [k,min_eq_right h] using hna
  obtain ⟨hlo,hhi⟩ := factorial_envelope n k m hs hnk hnn
  refine ⟨(div_le_iff₀ (by positivity)).mp hlo, ?_⟩
  have hr : (n.factorial:ℝ) ≤ m.factorial * (n:ℝ)^k := by
    have hf := factorial_ratio_le m k
    rw [show m+k=n by omega] at hf
    exact_mod_cast hf
  have ha : (n:ℝ)^k ≤ (n:ℝ)^a :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (min_le_right _ _)
  calc
    _ ≤ (Real.exp 1 / m.factorial) * n.factorial :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    _ ≤ (Real.exp 1 / m.factorial) * (m.factorial * (n:ℝ)^k) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = Real.exp 1 * (n:ℝ)^k := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

theorem log_factorial_error (n : ℕ) (hn : 4 ≤ n) :
    0 ≤ Real.log (probability n n) + Real.log n.factorial ∧
    Real.log (probability n n) + Real.log n.factorial ≤
      1 + (2 * Nat.clog 2 n : ℕ) * Real.log n := by
  obtain ⟨hl, hu⟩ := relative_factorial_bounds n hn
  have hp : 0 < probability n n :=
    lt_of_lt_of_le (by positivity : (0:ℝ) < 1/n.factorial) (probability_lower n n)
  have he := Real.log_le_log (by positivity : (0:ℝ) < probability n n * n.factorial) hu
  rw [Real.log_mul hp.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at he
  have hlo := Real.log_nonneg hl
  rw [Real.log_mul hp.ne' (by positivity)] at hlo
  exact ⟨hlo, he⟩

end AlternatingSort
