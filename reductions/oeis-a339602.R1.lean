import OMAStatements.S_oeis_a339602

/-!
# Nonperiodicity, unique dyadic hits, and finite witnesses for the XOR recurrence

The recurrence adds one after taking the bitwise XOR of the term two places back and the binary reversal of the preceding term. The OEIS asks whether it is periodic, whether each power of two above one occurs exactly once and in order, and whether every odd integer eventually outnumbers the next even integer in all prefixes.

The first two questions have unconditional answers. Consecutive ordered pairs never repeat, so even eventual periodicity is impossible. Write the terms at positions 2n and 2n+1 as 2b and 2u+1. For n>0, if 2^k ≤ b < 2^(k+1), then u < 2^k, and the next even half belongs to (2^k, 2^(k+1)]. No binary size range can trap the orbit because the ordered pairs in a finite box are distinct. Each power of two above one is therefore hit exactly once, and these hits come in order.

The count of each even value 2x, x>0, is constant from prefix length 2(2x+1)^2 onward and is at most 2^floor(log2 x). The frequency conjecture is equivalent to finite witnesses for each odd number. For a predecessor of a power of two, it asks only for a second occurrence. For the other odd numbers, one prefix must beat the explicitly computable final count of the even successor. Both residual conditions are necessary. A recurrence certificate also proves the catalogue comparison for every odd value from 1 through 31 at every prefix length m≥508. The general assertion over all odd integers remains open.

Source and original questions: https://oeis.org/A339602
-/

namespace BitWalk
open OMA.S_oeis_a339602

private def state (n : ℕ) := (term n, term (n + 1))
private def next (q : ℕ × ℕ) := (q.2, (q.1 ^^^ reverseBits q.2) + 1)

theorem state_next (n : ℕ) : state (n+1) = next (state n) := rfl

theorem next_injective : Function.Injective next := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  have hy : y = y' := congrArg Prod.fst h
  subst y'
  have hx : (x ^^^ reverseBits y) + 1 = (x' ^^^ reverseBits y) + 1 := congrArg Prod.snd h
  have hc := congrArg (fun a : ℕ => a ^^^ reverseBits y) (Nat.add_right_cancel hx)
  simpa [Nat.xor_assoc] using hc

theorem term_pos (n : ℕ) : 0 < term (n+1) := by
  cases n with
  | zero => decide
  | succ n => exact Nat.succ_pos _

theorem state_injective : Function.Injective state := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j with
    | zero => rfl
    | succ j =>
      have e : 0 = term (j+1) := congrArg Prod.fst h
      have := term_pos j
      omega
  | succ i ih =>
    intro j h
    cases j with
    | zero =>
      have e : term (i+1) = 0 := congrArg Prod.fst h
      have := term_pos i
      omega
    | succ j =>
      rw [state_next, state_next] at h
      exact congrArg Nat.succ (ih (next_injective h))

theorem no_eventual_period (N p : ℕ) (hp : 0 < p) :
    ¬ (∀ n ≥ N, term (n+p) = term n) := by
  intro h
  have e : state (N+p) = state N := by
    apply Prod.ext
    · exact h _ le_rfl
    · change term (N+p+1) = term (N+1)
      rw [show N+p+1 = N+1+p by omega]
      exact h (N+1) (by omega)
  have := state_injective e
  omega

theorem reverse_mod_two {x : ℕ} (hx : 0 < x) : reverseBits x % 2 = 1 := by
  have nz := Nat.digits_ne_nil_iff_ne_zero (b := 2) |>.2 hx.ne'
  have last := Nat.getLast_digit_ne_zero 2 hx.ne'
  have small := Nat.digits_lt_base (by decide : 1 < 2) (List.getLast_mem (l := Nat.digits 2 x) nz)
  have one : (Nat.digits 2 x).getLast nz = 1 := by omega
  rw [List.getLast_eq_head_reverse] at one
  rw [reverseBits, Nat.ofDigits_mod_eq_head!]
  have revnz : (Nat.digits 2 x).reverse ≠ [] := by simpa using nz
  have eqhead (l : List ℕ) (h : l ≠ []) : l.head! = l.head h := by
    cases l with
    | nil => exact False.elim (h rfl)
    | cons a as => rfl
  rw [eqhead _ revnz, one]

theorem reverse_bound {x k : ℕ} (h : x < 2^k) : reverseBits x < 2^k := by
  apply lt_of_lt_of_le (Nat.ofDigits_lt_base_pow_length (l := (Nat.digits 2 x).reverse) (by decide : 1 < 2) ?_)
  · apply Nat.pow_le_pow_right (by decide)
    simpa using (Nat.digits_length_le_iff (by decide : 1 < 2) x).2 h
  · intro d hd
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)

theorem reverse_double (x : ℕ) : reverseBits (2*x) = reverseBits x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rfl
  · simp [reverseBits, Nat.digits_base_mul (by decide : 1 < 2) hx, Nat.ofDigits_append]

theorem reverse_pow (k : ℕ) : reverseBits (2^k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rwa [pow_succ', reverse_double]

theorem parity (n : ℕ) : term (2*n) % 2 = 0 ∧ term (2*n+1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have prev := term_pos (2*n)
    have prev' := term_pos (2*n+1)
    have he : term (2*n+2) % 2 = 0 := by
      change ((term (2*n) ^^^ reverseBits (term (2*n+1))) + 1) % 2 = 0
      rw [Nat.add_mod, Nat.xor_mod_two_eq, Nat.add_mod (term (2*n)), ih.1,
        reverse_mod_two prev]
    have ho : term (2*n+1+2) % 2 = 1 := by
      change ((term (2*n+1) ^^^ reverseBits (term (2*n+1+1))) + 1) % 2 = 1
      rw [Nat.add_mod, Nat.xor_mod_two_eq, Nat.add_mod (term (2*n+1)), ih.2,
        reverse_mod_two prev']
    simpa [Nat.mul_succ, Nat.add_assoc] using And.intro he ho

private def evenHalf (n : ℕ) := term (2*n) / 2
private def oddHalf (n : ℕ) := term (2*n+1) / 2

theorem term_even (n : ℕ) : term (2*n) = 2 * evenHalf n := by
  have := (parity n).1
  unfold evenHalf
  omega

theorem term_odd (n : ℕ) : term (2*n+1) = 2 * oddHalf n + 1 := by
  have := (parity n).2
  unfold oddHalf
  omega

theorem half_injective : Function.Injective (fun n => (evenHalf n, oddHalf n)) := by
  intro i j h
  have e : state (2*i) = state (2*j) := by
    apply Prod.ext
    · change term (2*i) = term (2*j)
      rw [term_even i,term_even j, (show evenHalf i = evenHalf j from congrArg Prod.fst h)]
    · change term (2*i+1) = term (2*j+1)
      rw [term_odd i,term_odd j, (show oddHalf i = oddHalf j from congrArg Prod.snd h)]
  have := state_injective e
  omega
end BitWalk

namespace BitWalk
open OMA.S_oeis_a339602

theorem half_step (n : ℕ) :
    evenHalf (n+1) = (evenHalf n ^^^ (reverseBits (2*oddHalf n+1)/2)) + 1 ∧
    oddHalf (n+1) = (oddHalf n ^^^ (reverseBits (evenHalf (n+1))/2)) := by
  have rawE : term (2*(n+1)) = (term (2*n) ^^^ reverseBits (term (2*n+1))) + 1 := by
    rw [Nat.mul_succ, term]
    rfl
  have rawO : term (2*(n+1)+1) =
      (term (2*n+1) ^^^ reverseBits (term (2*(n+1)))) + 1 := by
    rw [Nat.mul_succ]
    exact term.eq_3 (2*n+1)
  have pe : (term (2*n) ^^^ reverseBits (term (2*n+1))) % 2 = 1 := by
    rw [Nat.xor_mod_two_eq, Nat.add_mod, (parity n).1, reverse_mod_two (term_pos (2*n))]
  have po : (term (2*n+1) ^^^ reverseBits (term (2*(n+1)))) % 2 = 0 := by
    have hp : 0 < term (2*(n+1)) := by simpa [Nat.mul_succ, Nat.add_assoc] using term_pos (2*n+1)
    rw [Nat.xor_mod_two_eq, Nat.add_mod, (parity n).2, reverse_mod_two hp]
  constructor
  · have d := Nat.xor_div_two (a := term (2*n)) (b := reverseBits (term (2*n+1)))
    rw [← term_odd n]
    change term (2*(n+1))/2 = (term (2*n)/2 ^^^ reverseBits (term (2*n+1))/2) + 1
    omega
  · have d := Nat.xor_div_two (a := term (2*n+1)) (b := reverseBits (term (2*(n+1))))
    have r : reverseBits (term (2*(n+1))) = reverseBits (evenHalf (n+1)) := by
      rw [term_even (n+1),reverse_double]
    change term (2*(n+1)+1)/2 = (term (2*n+1)/2 ^^^ reverseBits (evenHalf (n+1))/2)
    rw [← r]
    omega

private def level (n : ℕ) := Nat.log 2 (evenHalf n)

theorem half_pos {n : ℕ} (hn : 0 < n) : 0 < evenHalf n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [(half_step m).1]
  omega

theorem level_lo {n : ℕ} (hn : 0 < n) : 2 ^ level n ≤ evenHalf n :=
  Nat.pow_log_le_self _ (half_pos hn).ne'

theorem level_hi (n : ℕ) : evenHalf n < 2^(level n+1) :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem xor_stays {a c k : ℕ} (lo : 2^k ≤ a) (hi : a < 2^(k+1)) (small : c < 2^k) :
    2^k ≤ a ^^^ c ∧ a ^^^ c < 2^(k+1) := by
  have grow : 2^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_, Nat.xor_lt_two_pow hi (small.trans_le grow)⟩
  by_contra! h
  have e := Nat.xor_lt_two_pow h small
  simp at e
  omega

theorem shell_step {n : ℕ} (hn : 0 < n) (hu : oddHalf n < 2^level n) :
    2^level n < evenHalf (n+1) ∧ evenHalf (n+1) ≤ 2^(level n+1) ∧
    oddHalf (n+1) < 2^level n := by
  obtain ⟨he,ho⟩ := half_step n
  have tw : 2^(level n+1) = 2^level n * 2 := pow_succ ..
  have rv := reverse_bound (x := 2*oddHalf n+1) (k := level n+1) (by omega)
  have cut : reverseBits (2*oddHalf n+1)/2 < 2^level n := by omega
  obtain ⟨lo,hi⟩ := xor_stays (level_lo hn) (level_hi n) cut
  have l : 2^level n < evenHalf (n+1) := by omega
  have h : evenHalf (n+1) ≤ 2^(level n+1) := by omega
  refine ⟨l,h,?_⟩
  apply ho.trans_lt
  apply Nat.xor_lt_two_pow hu
  rcases h.lt_or_eq with h | h
  · have r := reverse_bound h
    omega
  · rw [h,reverse_pow]
    exact Nat.two_pow_pos _

theorem shell_invariant (n : ℕ) (hn : 0 < n) : oddHalf n < 2^level n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨lo,hi,small⟩ := shell_step (Nat.succ_pos m) ih
    have below : 2^(level (m+1)) ≤ evenHalf (m+1+1) := lo.le
    have le : level (m+1) ≤ level (m+1+1) :=
      (Nat.le_log_iff_pow_le (by decide) (half_pos (by omega)).ne').2 below
    exact lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) le)

theorem step_bounds {n : ℕ} (hn : 0 < n) :
    2^level n < evenHalf (n+1) ∧ evenHalf (n+1) ≤ 2^(level n+1) :=
  ⟨(shell_step hn (shell_invariant _ hn)).1,(shell_step hn (shell_invariant _ hn)).2.1⟩

theorem level_mono : Monotone level := by
  apply monotone_nat_of_le_succ
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · exact (Nat.le_log_iff_pow_le (by decide) (half_pos (by omega)).ne').2 (step_bounds hn).1.le

theorem past_lower {i j : ℕ} (hi : 0 < i) (hij : i < j) : 2^level i < evenHalf j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (level_mono (show i ≤ j by omega)))
    (step_bounds (by omega : 0 < j)).1

end BitWalk

namespace BitWalk
open OMA.S_oeis_a339602

theorem odd_lt_even {n : ℕ} (hn : 0 < n) : oddHalf n < evenHalf n :=
  (shell_invariant n hn).trans_le (level_lo hn)

theorem escape_box {T : ℕ} (hT : 0 < T) : ∃ n ≤ T^2, T ≤ evenHalf n := by
  by_contra! small
  let embed (i : Fin (T^2+1)) : Fin T × Fin T :=
    (⟨evenHalf i,small i.val (by omega)⟩,⟨oddHalf i,by
      rcases Nat.eq_zero_or_pos i.val with h | h
      · simpa [h,oddHalf,term] using hT
      · exact (odd_lt_even h).trans (small i.val (by omega))⟩)
  have inj : Function.Injective embed := by
    intro i j h
    apply Fin.ext
    apply half_injective
    exact Prod.ext (congrArg (fun z : Fin T × Fin T => z.1.val) h)
      (congrArg (fun z : Fin T × Fin T => z.2.val) h)
  have hc := Fintype.card_le_of_injective embed inj
  simp [pow_two] at hc

theorem threshold_persists {i j k : ℕ} (hi : 2^k ≤ evenHalf i) (hij : i ≤ j) :
    2^k ≤ evenHalf j := by
  have ip : 0 < i := by
    by_contra! h
    have e : i = 0 := by omega
    rw [e] at hi
    have z : evenHalf 0 = 0 := by decide
    have p := Nat.two_pow_pos k
    omega
  have le : k ≤ level i := (Nat.le_log_iff_pow_le (by decide) (half_pos ip).ne').2 hi
  exact (Nat.pow_le_pow_right (by decide) (le.trans (level_mono hij))).trans (level_lo (by omega))

theorem reaches_power (k : ℕ) :
    ∃ i ≤ (2^k)^2, evenHalf i = 2^k ∧ ∀ j, evenHalf j = 2^k → j = i := by
  have pos := Nat.two_pow_pos k
  have ex := escape_box pos
  let P (i : ℕ) := 2^k ≤ evenHalf i
  have hex : ∃ i, P i := by obtain ⟨n,_,h⟩ := ex; exact ⟨n,h⟩
  let i := Nat.find hex
  have hi : 2^k ≤ evenHalf i := Nat.find_spec hex
  have before : ∀ j < i, evenHalf j < 2^k := by
    intro j hj
    exact Nat.lt_of_not_ge (Nat.find_min hex hj)
  have ibound : i ≤ (2^k)^2 := by
    obtain ⟨n,hn,h⟩ := ex
    exact (Nat.find_min' hex h).trans hn
  have zero : evenHalf 0 = 0 := by decide
  have one : evenHalf 1 = 1 := by decide
  have ip : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega,zero] at hi
    omega
  have exact_hit : evenHalf i = 2^k := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
    rw [hj] at hi ⊢
    rcases Nat.eq_zero_or_pos j with rfl | jp
    · change evenHalf 1 = 2^k
      change 2^k ≤ evenHalf 1 at hi
      omega
    · change evenHalf (j+1) = 2^k
      change 2^k ≤ evenHalf (j+1) at hi
      have b := before j (by omega)
      have low := level_lo jp
      have lt : level j < k := by
        by_contra! ng
        have := Nat.pow_le_pow_right (by decide : 0 < 2) ng
        omega
      have bound := (step_bounds jp).2
      have cap := Nat.pow_le_pow_right (by decide : 0 < 2) (show level j + 1 ≤ k by omega)
      omega
  refine ⟨i,ibound,exact_hit,?_⟩
  intro j h
  rcases lt_trichotomy j i with lt | eq | gt
  · have := before j lt
    omega
  · exact eq
  · have cap := past_lower ip gt
    have lev : level i = k := by simp [level, exact_hit]
    rw [lev,h] at cap
    omega

theorem power_order {k l i j : ℕ} (h : k < l)
    (hi : evenHalf i = 2^k) (hj : evenHalf j = 2^l) : i < j := by
  by_contra! le
  have a := level_mono le
  have li : level i = k := by simp [level,hi]
  have lj : level j = l := by simp [level,hj]
  omega

theorem full_power_once (k : ℕ) :
    ∃! n, term n = 2^(k+1) := by
  obtain ⟨i,_,hit,unique⟩ := reaches_power k
  refine ⟨2*i,?_,?_⟩
  · change term (2*i) = 2^(k+1)
    rw [term_even,hit,pow_succ']
  intro n hn
  obtain ⟨j,rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [term_even, pow_succ'] at hn
    exact congrArg (2*·) (unique j (by omega))
  · rw [term_odd, pow_succ'] at hn
    omega

theorem even_value_settled (x n : ℕ) (hn : 2 * (2*x+1)^2 ≤ n) (hx : 0 < x) :
    term n ≠ 2*x := by
  let k := Nat.log 2 x + 1
  have above : x < 2^k := Nat.lt_pow_succ_log_self (by decide) x
  have size : 2^k ≤ 2*x := by
    have low := Nat.pow_log_le_self 2 hx.ne'
    change 2^(Nat.log 2 x + 1) ≤ 2*x
    rw [pow_succ]
    omega
  obtain ⟨i,ib,hit,_⟩ := reaches_power k
  have bc : (2^k)^2 ≤ (2*x+1)^2 := by gcongr; omega
  obtain ⟨j,rfl | rfl⟩ := Nat.even_or_odd' n
  · have bound := threshold_persists hit.ge (show i ≤ j by omega)
    rw [term_even]
    omega
  · rw [term_odd]
    omega

end BitWalk

namespace BitWalk
open OMA.S_oeis_a339602

theorem count_step (m x : ℕ) :
    prefixCount (m+1) x = prefixCount m x + (if term m = x then 1 else 0) := by
  classical
  by_cases h : term m = x <;> simp [prefixCount, Finset.range_add_one, Finset.filter_insert, h]

theorem count_mono (x : ℕ) : Monotone (fun n => prefixCount n x) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [count_step]
  exact Nat.le_add_right _ _

theorem count_frozen {x s : ℕ} (absent : ∀ i ≥ s, term i ≠ x) :
    ∀ m ≥ s, prefixCount m x = prefixCount s x := by
  intro m h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, count_step, if_neg (absent _ (by omega)), Nat.add_zero]
    exact ih (by omega)

private def deadline (x : ℕ) := 2*(2*x+1)^2

theorem count_final {x : ℕ} (hx : 0 < x) (m : ℕ) (hm : deadline x ≤ m) :
    prefixCount m (2*x) = prefixCount (deadline x) (2*x) :=
  count_frozen (fun i h => even_value_settled x i h hx) m hm

theorem all_counts_iff_finite :
    (type_of% @OMA.S_oeis_a339602.main) ↔
    ∀ x > 0, ∃ m, prefixCount (deadline x) (2*x) < prefixCount m (2*x-1) := by
  constructor
  · intro h x hx
    have odd : Odd (2*x-1) := ⟨x-1,by omega⟩
    obtain ⟨N,hN⟩ := h _ odd
    refine ⟨max N (deadline x),?_⟩
    have a := hN _ (le_max_left _ (deadline x))
    rwa [show 2*x-1+1 = 2*x by omega,count_final hx _ (le_max_right N _)] at a
  · intro h p hp
    obtain ⟨t,ht⟩ := hp
    let x := t+1
    have hx : 0 < x := Nat.succ_pos _
    have ep : 2*x-1 = p := by dsimp [x]; omega
    have es : p+1 = 2*x := by omega
    obtain ⟨m,hm⟩ := h x hx
    refine ⟨max m (deadline x),?_⟩
    intro n hn
    rw [es, count_final hx _ ((le_max_right _ _).trans hn)]
    rw [ep] at hm
    exact hm.trans_le (count_mono _ ((le_max_left _ _).trans hn))

theorem power_count_one (k : ℕ) : prefixCount (deadline (2^k)) (2*(2^k)) = 1 := by
  classical
  obtain ⟨i,_,hit,un⟩ := reaches_power k
  have ei : term (2*i) = 2*(2^k) := by rw [term_even,hit]
  have lt : 2*i < deadline (2^k) := by
    by_contra! le
    exact even_value_settled _ _ le (Nat.two_pow_pos _) ei
  unfold prefixCount
  rw [Finset.card_eq_one]
  refine ⟨2*i,Finset.ext (fun j => ?_)⟩
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨_,e⟩
    exact (full_power_once k).unique (y₁ := j) (y₂ := 2*i) (by simpa [pow_succ'] using e) (by simpa [pow_succ'] using ei)
  · rintro rfl
    exact ⟨lt,ei⟩

theorem compare_after_crossing {x s : ℕ}
    (cross : 2^(Nat.log 2 x + 1) ≤ evenHalf s)
    (lead : prefixCount (2*s) (2*x) < prefixCount (2*s) (2*x-1)) :
    ∀ m ≥ 2*s, prefixCount m (2*x) < prefixCount m (2*x-1) := by
  have above := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have stop : ∀ i ≥ 2*s, term i ≠ 2*x := by
    intro i hi
    obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' i
    · have large := threshold_persists cross (show s ≤ j by omega)
      rw [term_even]
      omega
    · rw [term_odd]
      omega
  intro m hm
  rw [count_frozen stop m hm]
  exact lead.trans_le (count_mono _ hm)

end BitWalk

namespace BitWalk
open OMA.S_oeis_a339602

theorem even_index_of_hit {n x : ℕ} (h : term n = 2*x) :
    n = 2*(n/2) ∧ evenHalf (n/2) = x := by
  obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' n
  · rw [term_even] at h
    simp [show evenHalf j = x by omega]
  · rw [term_odd] at h
    omega

/-- The number of possible adjacent odd halves bounds the entire multiplicity
of a positive even integer, including in arbitrarily long prefixes. -/
theorem multiplicity_bound (m x : ℕ) (hx : 0 < x) :
    prefixCount m (2*x) ≤ 2^(Nat.log 2 x) := by
  classical
  let S := (Finset.range m).filter (fun i => term i = 2*x)
  let T := Finset.range (2^(Nat.log 2 x))
  have mapsto (i : ℕ) (h : i ∈ S) : oddHalf (i/2) ∈ T := by
    obtain ⟨_,e⟩ := Finset.mem_filter.mp h
    obtain ⟨_,v⟩ := even_index_of_hit e
    have pos : 0 < i/2 := by
      by_contra! z
      rw [show i/2=0 by omega] at v
      have zero : evenHalf 0 = 0 := by decide
      omega
    have bound := shell_invariant (i/2) pos
    simpa [T,level,v] using bound
  have inj : (S : Set ℕ).InjOn (fun i => oddHalf (i/2)) := by
    intro i hi j hj same
    obtain ⟨ei,vi⟩ := even_index_of_hit (Finset.mem_filter.mp hi).2
    obtain ⟨ej,vj⟩ := even_index_of_hit (Finset.mem_filter.mp hj).2
    have ij : i/2 = j/2 := half_injective (Prod.ext (vi.trans vj.symm) same)
    omega
  have h := Finset.card_le_card_of_injOn (fun i => oddHalf (i/2)) (fun i hi => mapsto i hi) inj
  simpa [T,S,prefixCount] using h

end BitWalk

namespace BitWalk
open OMA.S_oeis_a339602

/-- A certificate lists the first entry at each step and both terminal entries.
Checking the recurrence once certifies the same prefix for all frequency tests. -/
private def certifies (a b : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], c, d => a == c && b == d
  | x :: xs, c, d => a == x && certifies b ((a ^^^ reverseBits b)+1) xs c d

theorem certifies_sound (i : ℕ) (xs : List ℕ) (c d : ℕ)
    (h : certifies (term i) (term (i+1)) xs c d = true) :
    term (i + xs.length) = c ∧ term (i + xs.length + 1) = d ∧
    ∀ x, prefixCount (i+xs.length) x = prefixCount i x + xs.count x := by
  induction xs generalizing i with
  | nil =>
    simpa [certifies] using h
  | cons a xs ih =>
    simp only [certifies, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨eq,chain⟩ := h
    obtain ⟨hc,hd,counts⟩ := ih (i+1) chain
    have idx : i+(a::xs).length = (i+1)+xs.length := by simp; omega
    rw [idx]
    refine ⟨hc,hd,?_⟩
    intro x
    rw [counts, count_step, List.count_cons]
    by_cases e : a = x <;> simp [eq,e, Nat.add_assoc, Nat.add_comm]

private def chunk0 : List ℕ := [0, 1, 2, 1, 4, 1, 6, 3, 6, 1, 8, 1, 10, 5, 16, 5, 22, 9, 32, 9, 42, 29, 62, 3, 62, 29, 42, 9, 36, 1, 38, 25]
theorem chunk0_checked : certifies 0 1 chunk0 54 3 = true := by decide

private def chunk1 : List ℕ := [54, 3, 54, 25, 38, 1, 40, 5, 46, 25, 62, 7, 58, 17, 44, 29, 60, 19, 38, 11, 44, 7, 44, 11, 34, 27, 58, 13, 50, 31, 46, 3]
theorem chunk1_checked : certifies 54 3 chunk1 46 31 = true := by decide

private def chunk2 : List ℕ := [46, 31, 50, 13, 58, 27, 34, 11, 48, 9, 58, 31, 38, 7, 34, 23, 64, 23, 94, 43, 108, 49, 80, 53, 124, 43, 74, 3, 74, 43, 128, 43]
theorem chunk2_checked : certifies 46 31 chunk2 182 71 = true := by decide

private def chunk3 : List ℕ := [182, 71, 200, 85, 158, 45, 180, 1, 182, 109, 238, 27, 246, 117, 162, 49, 130, 113, 198, 19, 224, 21, 246, 123, 154, 35, 172, 23, 178, 91, 224, 93]
theorem chunk3_checked : certifies 182 71 chunk3 190 33 = true := by decide

private def chunk4 : List ℕ := [190, 33, 160, 37, 138, 117, 222, 15, 210, 69, 132, 101, 216, 127, 168, 107, 196, 73, 142, 57, 170, 109, 242, 35, 196, 1, 198, 99, 166, 7, 162, 67]
theorem chunk4_checked : certifies 190 33 chunk4 196 97 = true := by decide

private def chunk5 : List ℕ := [196, 97, 136, 113, 208, 123, 192, 121, 144, 113, 216, 107, 180, 71, 198, 37, 240, 43, 198, 73, 144, 65, 210, 11, 224, 13, 236, 59, 220, 1, 222, 123]
theorem chunk5_checked : certifies 196 97 chunk5 178 55 = true := by decide

private def chunk6 : List ℕ := [178, 55, 138, 103, 250, 57, 222, 67, 192, 65, 130, 1, 132, 33, 166, 69, 248, 91, 150, 51, 166, 87, 212, 125, 140, 77, 214, 39, 240, 41, 214, 67]
theorem chunk6_checked : certifies 178 55 chunk6 184 95 = true := by decide

private def chunk7 : List ℕ := [184, 95, 198, 61, 234, 107, 130, 43, 184, 55, 132, 23, 154, 79, 228, 105, 176, 101, 228, 67, 134, 35, 184, 63, 136, 47, 182, 67, 216, 89, 150, 49]
theorem chunk7_checked : certifies 184 95 chunk7 182 93 = true := by decide

private def chunk8 : List ℕ := [182, 93, 236, 107, 136, 123, 232, 109, 180, 65, 246, 47, 204, 29, 220, 39, 230, 65, 168, 85, 254, 43, 204, 25, 224, 31, 256, 31, 288, 23, 318, 239]
theorem chunk8_checked : certifies 182 93 chunk8 458 73 = true := by decide

private def chunk9 : List ℕ := [458, 73, 388, 11, 394, 169, 288, 161, 422, 107, 462, 141, 384, 143, 370, 19, 364, 127, 276, 47, 298, 135, 460, 225, 332, 133, 494, 107, 390, 169, 276, 249]
theorem chunk9_checked : certifies 458 73 chunk9 396 155 = true := by decide

private def chunk10 : List ℕ := [396, 155, 342, 79, 304, 87, 326, 147, 400, 129, 274, 17, 260, 81, 322, 213, 490, 123, 390, 185, 284, 201, 400, 219, 332, 191, 434, 37, 412, 87, 490, 249]
theorem chunk10_checked : certifies 396 155 chunk10 374 37 = true := by decide

private def chunk11 : List ℕ := [374, 37, 352, 41, 326, 237, 498, 115, 406, 161, 276, 241, 412, 131, 350, 119, 298, 223, 466, 73, 412, 59, 428, 81, 490, 255, 278, 47, 300, 71, 350, 179]
theorem chunk11_checked : certifies 374 37 chunk11 404 225 = true := by decide

private def chunk12 : List ℕ := [404, 225, 276, 177, 410, 3, 410, 177, 280, 129, 410, 51, 426, 153, 308, 193, 440, 251, 360, 215, 388, 149, 302, 125, 370, 225, 502, 63, 458, 153, 340, 205]
theorem chunk12_checked : certifies 404 225 chunk12 488 227 = true := by decide

private def chunk13 : List ℕ := [488, 227, 304, 251, 496, 229, 344, 209, 468, 135, 310, 95, 332, 59, 380, 71, 270, 167, 492, 201, 384, 203, 340, 159, 430, 117, 506, 203, 298, 99, 330, 199]
theorem chunk13_checked : certifies 488 227 chunk13 426 109 = true := by decide

private def chunk14 : List ℕ := [426, 109, 498, 243, 318, 11, 308, 83, 338, 199, 434, 93, 496, 67, 402, 209, 282, 97, 346, 213, 498, 75, 412, 57, 444, 67, 478, 181, 372, 233, 484, 167]
theorem chunk14_checked : certifies 426 109 chunk14 258 39 = true := by decide

private def chunk15 : List ℕ := [258, 39, 316, 95, 322, 219, 410, 105, 466, 255, 302, 23, 308, 79, 334, 171, 412, 217, 264, 249, 408, 203, 332, 175, 442, 21, 432, 15]
theorem chunk15_checked : certifies 258 39 chunk15 448 9 = true := by decide

private def sample : List ℕ := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15

set_option maxRecDepth 8192 in
theorem sample_length : sample.length = 508 := by decide

theorem certifies_append (a b c d e f : ℕ) (xs ys : List ℕ)
    (h : certifies a b xs c d = true) (g : certifies c d ys e f = true) :
    certifies a b (xs ++ ys) e f = true := by
  induction xs generalizing a b with
  | nil =>
    simp [certifies] at h
    obtain ⟨rfl,rfl⟩ := h
    exact g
  | cons x xs ih =>
    simp only [certifies, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.cons_append,certifies,Bool.and_eq_true,beq_iff_eq]
    exact ⟨h.1,ih _ _ h.2⟩

theorem sample_checked : certifies 0 1 sample 448 9 = true := by
  unfold sample
  apply certifies_append _ _ _ _ _ _ _ _ chunk0_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk1_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk2_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk3_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk4_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk5_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk6_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk7_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk8_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk9_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk10_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk11_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk12_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk13_checked
  apply certifies_append _ _ _ _ _ _ _ _ chunk14_checked
  exact chunk15_checked

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem first_sixteen (x : ℕ) (hx : 1 ≤ x) (hu : x ≤ 16) :
    ∀ m ≥ 508, prefixCount m (2*x) < prefixCount m (2*x-1) := by
  obtain ⟨he,_,counts⟩ := certifies_sound 0 sample 448 9 sample_checked
  rw [sample_length] at he counts
  change term 508 = 448 at he
  have val : evenHalf 254 = 224 := by unfold evenHalf; rw [show 2*254 = 508 by decide,he]
  apply compare_after_crossing (s := 254)
  · rw [val]
    interval_cases x <;> decide
  · have all : ∀ y : Fin 16, sample.count (2*(y.val+1)) < sample.count (2*(y.val+1)-1) := by decide
    have t := all ⟨x-1,by omega⟩
    simp only [show x-1+1 = x by omega] at t
    have c₁ := counts (2*x)
    have c₂ := counts (2*x-1)
    simpa [prefixCount] using (show prefixCount (0+508) (2*x) < prefixCount (0+508) (2*x-1) by
      rw [c₁,c₂]
      simpa [prefixCount] using t)

end BitWalk

namespace OMA.R_oeis_a339602_R1
open BitWalk OMA.S_oeis_a339602

/-- For the odd integers just below powers of two, a second occurrence suffices. -/
def H1 : Prop := ∀ k : ℕ, ∃ m, 2 ≤ prefixCount m (2*(2^k)-1)

/-- For the other odd integers, a single finite prefix must beat the final,
effectively bounded count of the even successor. -/
def H2 : Prop := ∀ x > 0, (∀ k : ℕ, x ≠ 2^k) →
  ∃ m, prefixCount (deadline x) (2*x) < prefixCount m (2*x-1)

theorem necessary (h : type_of% @OMA.S_oeis_a339602.main) : H1 ∧ H2 := by
  have hp := all_counts_iff_finite.1 h
  constructor
  · intro k
    obtain ⟨m,hm⟩ := hp (2^k) (Nat.two_pow_pos k)
    rw [power_count_one] at hm
    exact ⟨m,hm⟩
  · intro x hx _
    exact hp x hx

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339602.main := by
  intro h₁ h₂
  apply all_counts_iff_finite.2
  intro x hx
  by_cases power : ∃ k : ℕ, x = 2^k
  · obtain ⟨k,rfl⟩ := power
    obtain ⟨m,hm⟩ := h₁ k
    exact ⟨m,by rwa [power_count_one]⟩
  · exact h₂ x hx (by simpa using power)

end OMA.R_oeis_a339602_R1
