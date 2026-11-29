import Std

/-!
# Subpartitions of hooks and diagrams with rows (a,b,1,…,1)

A116473(n) counts Young diagrams with exactly n subdiagrams, including the
empty subdiagram. The conjecture of Franklin T. Adams-Watters is that this
count tends to infinity. Here a partition is encoded by its positive row
lengths in decreasing (weak) order. A subdiagram is bounded row by row.
This is the row-list description of containment in the Young lattice.

The source of the problem is https://oeis.org/A116473. Credit: @jh005479-sudo.

The formal results below give, for every n ≥ 3, a list of distinct partitions
showing a(n) ≥ τ(n−1) + τ(2n−3) − 2, where τ counts positive divisors.
The two families have second row length at most one and exactly two,
respectively. Both the enumeration of subpartitions and its lack of duplicates
are checked. The project uses Mathlib YoungDiagram, which has the equivalent
positive nonincreasing row-list representation YoungDiagram.equivListRowLens.

Analytic corollary (ordinary proof). For each fixed T, the indices with
a(n) ≤ T have upper Banach density zero. Thus even in a long interval placed
anywhere, the fraction of such indices tends uniformly to zero as its length
grows. Choose k with 2^k > T and ε > 0. By divergence of the sum of reciprocal
primes, choose k disjoint finite blocks of primes, each with reciprocal sum
greater than log(k/ε), taking 0 < ε < 1. A block fails at n when none of its
members divides n−1. Over the common period M (the product of all the primes)
the Chinese remainder theorem gives each block a failure fraction
∏(1−1/p) ≤ exp(−∑1/p) < ε/k. Outside their union, n−1 has at least k
distinct prime factors, hence at least 2^k divisors. Every interval of
length L has at most ε L + M such exceptional indices, apart from the initial
indices n < 3. Taking L to infinity and then ε to zero proves the claim.
This leaves open the possibility of infinitely many exceptional indices.
The analytic argument uses Euler's classical theorem, also formalized in
Mathlib.NumberTheory.SumPrimeReciprocals (Nat.Primes.not_summable_one_div).
-/
namespace A116473Rows

/-- All row lists contained in a shape, with an additional width bound. -/
def subrows : List Nat → Nat → List (List Nat)
  | [], _ => [[]]
  | r :: rs, width =>
    [] :: (List.range (min r width)).flatMap fun i =>
      (subrows rs (i+1)).map ((i+1) :: ·)

/-- A positive nonincreasing row list bounded coordinatewise by the outer list. -/
def Fits : List Nat → Nat → List Nat → Prop
  | _, _, [] => True
  | [], _, _ :: _ => False
  | r :: rs, width, t :: ts => 0 < t ∧ t ≤ r ∧ t ≤ width ∧ Fits rs t ts

theorem subrows_spec (shape : List Nat) (width : Nat) (s : List Nat) :
    s ∈ subrows shape width ↔ Fits shape width s := by
  induction shape generalizing width s with
  | nil => cases s <;> simp [subrows, Fits]
  | cons r rs ih =>
    cases s with
    | nil => simp [subrows, Fits]
    | cons t ts =>
      simp only [subrows, List.mem_cons, List.cons_ne_nil, false_or,
        List.mem_flatMap, List.mem_map, List.mem_range, List.cons.injEq, Fits]
      constructor
      · rintro ⟨i,lt,w,mem,eq,rfl⟩
        exact ⟨by omega, by omega, by omega, eq ▸ (ih _ _).mp mem⟩
      · rintro ⟨pos,hr,hw,fit⟩
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
        exact ⟨i,by omega,ts,(ih _ _).mpr fit,rfl,rfl⟩

theorem subrows_nodup (shape : List Nat) (width : Nat) : (subrows shape width).Nodup := by
  induction shape generalizing width with
  | nil => simp [subrows]
  | cons r rs ih =>
    apply List.nodup_cons.mpr
    constructor
    · simp
    · apply List.pairwise_flatMap.mpr
      constructor
      · intro i _
        exact (ih (i+1)).map _ (fun _ _ h e => h (List.cons.inj e).2)
      · apply List.Pairwise.imp (l := List.range (min r width)) _ List.nodup_range
        intro i j ne x hx y hy eq
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
        exact ne (Nat.succ.inj (List.cons.inj eq).1)

private theorem strip (h w : Nat) (positive : 0 < w) :
    (subrows (List.replicate h 1) w).length = h+1 := by
  induction h generalizing w with
  | zero => rfl
  | succ h ih =>
    rw [List.replicate_succ, subrows, Nat.min_eq_left positive]
    simpa using ih 1 (by decide)

private def total (f : Nat → Nat) (n : Nat) := ((List.range n).map (fun i => f (i+1))).sum

private theorem total_zero (f : Nat → Nat) : total f 0 = 0 := rfl

private theorem total_next (f : Nat → Nat) (a : Nat) :
    total f (a+1) = total f a + f (a+1) := by simp [total, List.range_succ]

private theorem row_step (r width : Nat) (rs : List Nat) :
    (subrows (r::rs) width).length = 1 + total (fun i => (subrows rs i).length) (min r width) := by
  simp [subrows, List.length_flatMap, total, Nat.add_comm]

private theorem second_row (b h width : Nat) :
    (subrows (b :: List.replicate h 1) width).length = 1 + (min b width)*(h+1) := by
  rw [row_step]
  generalize min b width = n
  induction n with
  | zero => simp [total_zero]
  | succ n ih =>
    rw [total_next, strip h _ (by omega), Nat.succ_mul]; omega

/-- A hook with a cells along the top and h further cells below the corner. -/
theorem hook_count (a h : Nat) :
    (subrows (a :: List.replicate h 1) a).length = 1 + a*(h+1) := by
  simpa using second_row a h a

/-- For n = d*t+1 each ordered positive factorization gives a different hook.
    Its first row recovers d, even for the one-row and one-column diagrams. -/
theorem hook_witness (d t : Nat) (hd : 0 < d) (ht : 0 < t) :
    ∃ shape : List Nat, shape.head? = some d ∧ Fits shape d shape ∧
        (subrows shape d).length = d*t+1 := by
  refine ⟨d :: List.replicate (t-1) 1, rfl, ?_, ?_⟩
  · refine ⟨hd,Nat.le_refl _,Nat.le_refl _,?_⟩
    generalize t-1 = h
    induction h generalizing d with
    | zero => trivial
    | succ h ih => exact ⟨by decide,Nat.le_refl _,hd,ih 1 (by decide)⟩
  · rw [hook_count, show t-1+1 = t by omega, Nat.add_comm]

private theorem total_congr {f g : Nat → Nat} (a : Nat)
    (eq : ∀ i, 0<i → i≤a → f i = g i) : total f a = total g a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [total_next, total_next, ih (fun i pos hi => eq i pos (by omega)),
      eq (a+1) (by omega) (by omega)]

private theorem total_linear (f : Nat → Nat) (a k : Nat) :
    total (fun i => 1 + f i*k) a = a + total f a*k := by
  induction a with
  | zero => simp [total_zero]
  | succ a ih => rw [total_next, total_next, ih, Nat.add_mul]; omega

private theorem triangular (a : Nat) : 2 * total id a = a*(a+1) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [total_next, Nat.mul_add, ih]; simp only [id_eq]; grind

private theorem clipped (b a : Nat) (le : b ≤ a) :
    2 * total (min b) a + b*b = b*(2*a+1) := by
  have diag : 2 * total (min b) b + b*b = b*(2*b+1) := by
    rw [total_congr (f := min b) (g := id) b (fun i _ hi => Nat.min_eq_right hi), triangular]
    grind
  induction a with
  | zero =>
    obtain rfl : b = 0 := by omega
    exact diag
  | succ a ih =>
    by_cases eq : b = a+1
    · simpa only [eq] using diag
    · rw [total_next, Nat.min_eq_left (by omega), Nat.mul_add]
      have := ih (by omega)
      grind

/-- For the partition (a,b,1^h), its subpartition count N satisfies
    2N-b-1 = (1+b(h+1))(2a-b+1). Here the identity is subtraction-free. -/
theorem two_row_factorization (a b h : Nat) (le : b ≤ a) :
    let N := (subrows (a :: b :: List.replicate h 1) a).length
    2*N + (1 + b*(h+1))*b = (1 + b*(h+1))*(2*a+1) + b+1 := by
  dsimp only
  rw [row_step, Nat.min_self, total_congr (g := fun i => 1 + min b i*(h+1))
    a (fun i _ _ => second_row b h i), total_linear]
  have eq := congrArg (· * (h+1)) (clipped b a le)
  grind


def divisors (n : Nat) : List Nat :=
  (List.range (n+1)).filter fun d => decide (0<d ∧ d ∣ n)

def innerDivisors (n : Nat) : List Nat :=
  (divisors n).filter fun d => decide (1<d ∧ d<n)

private theorem divisor_spec {n d : Nat} (hd : d ∈ divisors n) : 0<d ∧ d ∣ n := by
  exact of_decide_eq_true (List.mem_filter.mp hd).2

private theorem inner_spec {n d : Nat} (hd : d ∈ innerDivisors n) : 1<d ∧ d<n ∧ d ∣ n := by
  obtain ⟨base,extra⟩ := List.mem_filter.mp hd
  obtain ⟨gt,lt⟩ := of_decide_eq_true extra
  exact ⟨gt,lt,(divisor_spec base).2⟩

private def simple (n d : Nat) := d :: List.replicate ((n-1)/d-1) 1

private def double (n d : Nat) :=
  (d/2+1) :: 2 :: List.replicate (((2*n-3)/d)/2-1) 1

private theorem strip_fits (h w : Nat) (hw : 0 < w) :
    Fits (List.replicate h 1) w (List.replicate h 1) := by
  induction h generalizing w with
  | zero => trivial
  | succ h ih => exact ⟨by decide, Nat.le_refl _,hw,ih 1 (by decide)⟩

private theorem simple_good (n d : Nat) (hn : 3≤n) (hd : d ∈ divisors (n-1)) :
    Fits (simple n d) d (simple n d) ∧ (subrows (simple n d) d).length = n := by
  obtain ⟨pos,dvd⟩ := divisor_spec hd
  have qt := Nat.div_pos (Nat.le_of_dvd (by omega) dvd) pos
  refine ⟨⟨pos,Nat.le_refl _,Nat.le_refl _,strip_fits _ _ pos⟩,?_⟩
  rw [simple, hook_count, show (n-1)/d-1+1=(n-1)/d by omega, Nat.mul_div_cancel' dvd]
  omega

private theorem inner_odd (n d : Nat) (hn : 3≤n) (hd : d ∈ innerDivisors (2*n-3)) :
    d%2=1 ∧ ((2*n-3)/d)%2=1 ∧ 1 < (2*n-3)/d := by
  obtain ⟨gt,lt,dvd⟩ := inner_spec hd
  have eq := Nat.mul_div_cancel' dvd
  have parity := congrArg (· % 2) eq
  simp only [Nat.mul_mod d _ 2] at parity
  have a : d%2=1 := by
    apply Classical.byContradiction
    intro h
    rw [show d%2=0 by omega, Nat.zero_mul] at parity
    omega
  rw [a, Nat.one_mul, Nat.mod_mod] at parity
  refine ⟨a,by omega,?_⟩
  generalize hq : (2*n-3)/d = q at *
  cases q with
  | zero => simp at eq; omega
  | succ q =>
    cases q with
    | zero => simp at eq; omega
    | succ q => omega

private theorem double_good (n d : Nat) (hn : 3≤n) (hd : d ∈ innerDivisors (2*n-3)) :
    Fits (double n d) (d/2+1) (double n d) ∧
      (subrows (double n d) (d/2+1)).length = n := by
  obtain ⟨gt,_,dvd⟩ := inner_spec hd
  obtain ⟨odd,qodd,qgt⟩ := inner_odd n d hn hd
  let a := d/2+1
  let h := ((2*n-3)/d)/2-1
  have le : 2 ≤ a := by dsimp [a]; omega
  have eq₁ : 1 + 2*(h+1) = (2*n-3)/d := by dsimp [h]; omega
  have eq₂ : 2*a+1 = d+2 := by dsimp [a]; omega
  have factor := two_row_factorization a 2 h le
  dsimp only at factor
  rw [eq₁, eq₂, Nat.mul_add, Nat.div_mul_cancel dvd] at factor
  refine ⟨⟨by omega, Nat.le_refl _, Nat.le_refl _, by decide, Nat.le_refl _,le,
    strip_fits h 2 (by decide)⟩,?_⟩
  change (subrows (a :: 2 :: List.replicate h 1) a).length = n
  omega

/-- There are at least tau(n-1) + tau(2n-3) - 2 different partitions with
    exactly n subpartitions, for n ≥ 3. For the second summand the list is
    taken over the proper divisors d strictly between 1 and 2n-3. -/
theorem divisor_lower_bound (n : Nat) (hn : 3≤n) :
    ∃ examples : List (List Nat), examples.Nodup ∧
      examples.length = (divisors (n-1)).length + (innerDivisors (2*n-3)).length ∧
      ∀ s ∈ examples, Fits s (s.headD 0) s ∧ (subrows s (s.headD 0)).length = n := by
  let hooks := (divisors (n-1)).map (simple n)
  let doubles := (innerDivisors (2*n-3)).map (double n)
  refine ⟨hooks ++ doubles, ?_, by simp [hooks,doubles], ?_⟩
  · apply List.pairwise_append.mpr
    have nd (r : Nat) : (divisors r).Nodup := List.nodup_range.filter _
    refine ⟨(nd _).map _ (fun _ _ ne eq => ne (List.cons.inj eq).1), ?_, ?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ ((nd _).filter _)
      intro d e hd he ne eq
      have h := (List.cons.inj eq).1
      have od := (inner_odd n d hn hd).1
      have oe := (inner_odd n e hn he).1
      exact ne (by omega)
    · intro x hx y hy eq
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hy
      have tails := (List.cons.inj eq).2
      have mem : 2 ∈ List.replicate ((n-1)/d-1) 1 := tails ▸ List.mem_cons_self
      simp at mem
  · intro s hs
    rcases List.mem_append.mp hs with h|h
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact simple_good n d hn hd
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact double_good n d hn hd

/-- A residue modulo M supplies certified hook witnesses throughout that residue
    class: every divisor of M dividing (n−1) mod M also divides n−1. -/
theorem periodic_hook_bound (n M : Nat) (hn : 2 ≤ n) :
    ((divisors M).filter (fun d => decide (d ∣ (n-1)%M))).length ≤
      (divisors (n-1)).length := by
  have nd (m : Nat) : (divisors m).Nodup := List.nodup_range.filter _
  apply List.Nodup.length_le_of_subset ((nd M).filter _)
  intro d hd
  obtain ⟨hM,hr⟩ := List.mem_filter.mp hd
  obtain ⟨pos,dvd⟩ := divisor_spec hM
  have divides : d ∣ n-1 := by
    calc
      d ∣ (n-1)%M + M*((n-1)/M) :=
        Nat.dvd_add (of_decide_eq_true hr) (Nat.dvd_mul_right_of_dvd dvd _)
      _ = n-1 := Nat.mod_add_div _ _
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) divides)),
    decide_eq_true ⟨pos,divides⟩⟩

end A116473Rows
