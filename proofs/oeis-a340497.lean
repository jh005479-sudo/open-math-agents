import OMAStatements.S_oeis_a340497

/-!
# First appearances in the Sigrist–Sloane XOR sequence

We prove the 2021 generating-function conjecture for A340494 at every
index. Its restriction to the even integers is the registered A340497
problem. The formal problem statement is due to @rantech-za (PR #115031).

An earlier proof for the powers of two appears in Left to Solve PR #175635
(https://github.com/lefttosolve2/open-math-agents/pull/175635), with its
A340498 research plan recorded by @saberwatchmanga. It gives the same
dyadic departure quotas and their balance. The present development reaches
the full coefficient formula using translation of the previously unvisited
upper half, a binary recursion and an exact link to the sequence definition.

For L = 2^k, the walk stays in [0,L) until it has used exactly
L - hole(k,x) steps out of each x. Those directed edges form a balanced
graph. At each nonzero vertex, the last edge leads to a lower rank.
Consequently the walk can stall only after exhausting every quota, at zero.
Its next step lands at L. The higher half is fresh and its trajectory is
then the XOR translate of the original walk up to the next exit.

Counting the unused edges gives the first index of L. Translation gives
the first index of L+x for x<L. The proposed generating-function
coefficients satisfy the same identities, including the one-based offset.

Further questions from the A340488 source are addressed by zero_most and
zero_leads_on_visit (Sloane's frequency conjecture), density (the lower
bound for every value in the first 4^k terms), and periodic_delays
(Sigrist's periodicity conjecture for successive visits). The latter follows
because every small integer has already received enough visits in a sufficiently
large block before the walk enters its translated copy.
-/

namespace XorMasks

/-- Distance to the nearer endpoint of the dyadic block. -/
def mid (k x : ℕ) := min x (2^k-1-x)

private def dyad (n : ℕ) := if n = 0 then 0 else 2^n.log2

def hole (k x : ℕ) := dyad (mid k x)

def rank (k x : ℕ) := 2*mid k x + if x=0 then 0 else 1

private theorem log_bounds {n : ℕ} (hn : n ≠ 0) :
    2^n.log2 ≤ n ∧ n < 2^n.log2 * 2 := by
  simpa [pow_succ] using (Nat.log2_eq_iff hn).mp (rfl : n.log2 = n.log2)

private theorem dyad_block {e n : ℕ} (ha : 2^e ≤ n) (hb : n < 2^e * 2) :
    dyad n = 2^e := by
  have hn : n ≠ 0 := by have := Nat.two_pow_pos e; omega
  have hl := (Nat.log2_eq_iff (k := e) hn).mpr ⟨ha, by simpa [pow_succ] using hb⟩
  simp [dyad, hn, hl]

private theorem dyad_le (n : ℕ) : dyad n ≤ n := by
  by_cases h : n = 0
  · simp [h, dyad]
  · simpa [dyad, h] using (log_bounds h).1

private theorem reflected {k x : ℕ} (hx : x < 2^k) :
    x ^^^ (2^k-1) = 2^k-1-x := by
  have H := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNatLT x hx))
  simpa only [BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_not,
    BitVec.toNat_ofNatLT] using H

private theorem cancel (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem reorder (a b c : ℕ) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  rw [Nat.xor_assoc, Nat.xor_comm b c, ← Nat.xor_assoc]

private theorem mid_refl {k x : ℕ} (hx : x<2^k) : mid k (2^k-1-x) = mid k x := by
  unfold mid
  have h : 2^k-1-(2^k-1-x) = x := by omega
  simp [h, min_comm]

private theorem mid_low {k x : ℕ} (hx : x<2^k) : mid (k+1) x = x := by
  simp only [mid, pow_succ]
  exact min_eq_left (by omega)

private theorem mid_high {k x : ℕ} (ha : 2^k ≤ x) (hb : x<2^(k+1)) :
    mid (k+1) x = 2^(k+1)-1-x := by
  simp only [mid, pow_succ] at *
  exact min_eq_right (by omega)

private theorem mid_lt_half {k x : ℕ} (hx : x < 2^(k+1)) : mid (k+1) x < 2^k := by
  by_cases H : x < 2^k
  · rwa [mid_low H]
  · rw [mid_high (by omega) hx, pow_succ]; omega

private theorem mid_small_xor {k x q : ℕ} (hx : x<2^(k+1)) (hq : q<2^k) :
    mid (k+1) (x ^^^ q) = mid (k+1) x ^^^ q := by
  by_cases H : x<2^k
  · rw [mid_low H, mid_low (Nat.xor_lt_two_pow H hq)]
  · let M := 2^(k+1)-1
    have hlow : M-x<2^k := by dsimp [M]; rw [pow_succ]; omega
    have hh := Nat.xor_lt_two_pow hlow hq
    have hq' : q < 2^(k+1) := by rw [pow_succ]; omega
    have hfull := Nat.xor_lt_two_pow hx hq'
    have hflip : (M-x) ^^^ q = M-(x ^^^ q) := by
      change (2^(k+1)-1-x) ^^^ q = 2^(k+1)-1-(x ^^^ q)
      rw [← reflected hx, ← reflected hfull, reorder]
    rw [← mid_refl hfull, ← hflip, mid_low hh, mid_high (by omega) hx]

private theorem sum_low (k : ℕ) :
    ∑ x ∈ Finset.range (2^k), dyad x = ∑ j ∈ Finset.range k, 4^j := by
  induction k with
  | zero => simp [dyad]
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    calc
      ∑ x ∈ Finset.range (2^k), dyad (2^k+x) = ∑ _x ∈ Finset.range (2^k), 2^k := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [Finset.mem_range] at hx
        exact dyad_block (by omega) (by omega)
      _ = 4^k := by simp [← mul_pow]

theorem sum_holes (k : ℕ) :
    ∑ x ∈ Finset.range (2^(k+1)), hole (k+1) x = 2*(∑ j ∈ Finset.range k, 4^j) := by
  rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
  have hlow : ∑ x ∈ Finset.range (2^k), hole (k+1) x = ∑ x ∈ Finset.range (2^k), dyad x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [hole, mid_low (Finset.mem_range.mp hx)]
  have hhigh : ∑ x ∈ Finset.range (2^k), hole (k+1) (2^k+x) =
      ∑ x ∈ Finset.range (2^k), dyad (2^k-1-x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hh := Finset.mem_range.mp hx
    rw [hole, mid_high (by omega) (by rw [pow_succ]; omega), pow_succ]
    congr 1
    omega
  rw [hlow, hhigh, Finset.sum_range_reflect, sum_low]
  omega

private theorem div_leading {n : ℕ} (hn : n ≠ 0) :
    n / 2^n.log2 = 1 := by
  have H := log_bounds hn
  apply Nat.div_eq_of_lt_le <;> omega

private theorem small_preserves {n q : ℕ} (hq : q < dyad n) :
    dyad (n ^^^ q) = dyad n := by
  by_cases hn : n = 0
  · simp [hn, dyad] at hq
  have hd : dyad n = 2^n.log2 := by simp [dyad, hn]
  rw [hd] at hq ⊢
  have H : (n ^^^ q) / 2^n.log2 = 1 := by
    rw [Nat.xor_div_two_pow, div_leading hn, Nat.div_eq_of_lt hq, Nat.xor_zero]
  have hh := (Nat.div_eq_iff (Nat.two_pow_pos n.log2)).mp H
  apply dyad_block <;> omega

private theorem toggle_drops {n : ℕ} (hn : n ≠ 0) :
    n ^^^ dyad n < n := by
  have Hd : dyad n = 2^n.log2 := by simp [dyad, hn]
  have hh : (n ^^^ 2^n.log2) / 2^n.log2 = 0 := by
    rw [Nat.xor_div_two_pow, div_leading hn, Nat.div_self (Nat.two_pow_pos _), Nat.xor_self]
  have hl : n ^^^ 2^n.log2 < 2^n.log2 := by
    have h0 : (n ^^^ 2^n.log2) / 2^n.log2 < 1 := by omega
    simpa only [one_mul] using (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n.log2)).mp h0
  rw [Hd]
  exact lt_of_lt_of_le hl (log_bounds hn).1

private theorem mid_terminal {k x q : ℕ} (hx : x < 2^(k+1)) (hq : q < 2^k) :
    mid (k+1) (x ^^^ (2^(k+1)-1-q)) = mid (k+1) x ^^^ q := by
  have hq' : q < 2^(k+1) := by rw [pow_succ]; omega
  rw [← reflected hq', ← Nat.xor_assoc, reflected (Nat.xor_lt_two_pow hx hq'),
    mid_refl (Nat.xor_lt_two_pow hx hq'), mid_small_xor hx hq]

private theorem omitted_equal {k x y : ℕ} (hx : x < 2^k) (hy : y < 2^k)
    (h : 2^k-hole k x ≤ x ^^^ y) : hole k y = hole k x := by
  cases k with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hx hy; rw [hx, hy]
  | succ k =>
    let q := 2^(k+1)-1-(x ^^^ y)
    have hj := Nat.xor_lt_two_pow hx hy
    have H : q < hole (k+1) x := by dsimp [q]; omega
    have Hq : q < 2^k := lt_trans H (lt_of_le_of_lt (dyad_le _) (mid_lt_half hx))
    have Hr : 2^(k+1)-1-q = x ^^^ y := by dsimp [q]; omega
    have He := mid_terminal hx Hq
    rw [Hr, cancel] at He
    rw [hole, He]
    exact small_preserves H

/-- The omissions occur in symmetric pairs of directed edges. -/
theorem used_symm {k x y : ℕ} (hx : x<2^k) (hy : y<2^k) :
    (x ^^^ y) < 2^k-hole k x ↔ (x ^^^ y) < 2^k-hole k y := by
  constructor
  · intro h
    by_contra! hn
    rw [Nat.xor_comm] at hn
    rw [omitted_equal hy hx hn] at h
    rw [Nat.xor_comm] at hn
    omega
  · intro h
    by_contra! hn
    rw [omitted_equal hx hy hn] at h
    omega

theorem pred_count {k x : ℕ} (hx : x<2^k) :
    ((Finset.range (2^k)).filter (fun y => (y ^^^ x) < 2^k-hole k y)).card =
      2^k-hole k x := by
  conv_rhs => rw [← Finset.card_range (2^k-hole k x)]
  apply Finset.card_bij' (fun y _ => x ^^^ y) (fun j _ => x ^^^ j)
  · intro y hy
    obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
    rw [Nat.xor_comm] at he
    exact Finset.mem_range.mpr ((used_symm hx (Finset.mem_range.mp hy)).mpr he)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have hjfull : j < 2^k := by omega
    have hxy := Nat.xor_lt_two_pow hx hjfull
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxy, ?_⟩
    rw [Nat.xor_comm (x ^^^ j) x]
    apply (used_symm hx hxy).mp
    rwa [cancel]
  · intro _ _; exact cancel _ _
  · intro _ _; exact cancel _ _

/-- The last prescribed edge strictly descends toward zero. -/
theorem last_rank {k x : ℕ} (hx : x<2^k) (hn : x≠0) :
    rank k (x ^^^ (2^k-hole k x-1)) < rank k x := by
  cases k with
  | zero => simp_all
  | succ k =>
    by_cases hm : mid (k+1) x = 0
    · have ht : x=2^(k+1)-1 := by unfold mid at hm; rw [min_eq_zero] at hm; omega
      have hh : hole (k+1) x = 0 := by simp [hole, dyad, hm]
      have hz : x ^^^ (2^(k+1)-hole (k+1) x-1) = 0 := by
        rw [hh, Nat.sub_zero, ← ht, Nat.xor_self]
      simp [rank, hz, hn, mid]
    · have hh : hole (k+1) x < 2^k := lt_of_le_of_lt (dyad_le _) (mid_lt_half hx)
      have he := mid_terminal hx hh
      have heq : 2^(k+1)-1-hole (k+1) x = 2^(k+1)-hole (k+1) x-1 := by omega
      rw [heq] at he
      have hlt : mid (k+1) (x ^^^ (2^(k+1)-hole (k+1) x-1)) < mid (k+1) x := by
        rw [he]; exact toggle_drops hm
      unfold rank
      split <;> omega

theorem hole_lt {k x : ℕ} (hx : x < 2^k) : hole k x < 2^k :=
  lt_of_le_of_lt ((dyad_le _).trans (min_le_left _ _)) hx

@[simp] theorem hole_zero (k : ℕ) : hole k 0 = 0 := by
  simp [hole, mid, dyad]

end XorMasks

namespace XorWalk

structure State where
  pos : ℕ
  count : ℕ → ℕ

def mark (x y : ℕ) : ℕ := if x=y then 1 else 0

theorem mark_self (x : ℕ) : mark x x = 1 := by simp [mark]

theorem mark_ne {x y : ℕ} (h : x≠y) : mark x y=0 := by simp [mark,h]

def bump (c : ℕ → ℕ) (x y : ℕ) := c y + mark x y

def step (s : State) : State := ⟨s.pos ^^^ s.count s.pos, bump s.count s.pos⟩

def walk : ℕ → State
  | 0 => ⟨0,fun _ => 0⟩
  | t+1 => step (walk t)

theorem cancel (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem edge_eq (x y j : ℕ) : x ^^^ y = j ↔ x ^^^ j = y := by
  constructor <;> intro h <;> rw [← h, cancel]

def incoming (L : ℕ) (c : ℕ → ℕ) (y : ℕ) : Finset ℕ :=
  (Finset.range L).filter fun x => x ^^^ y < c x

theorem in_iff (L : ℕ) (c : ℕ → ℕ) (x y : ℕ) : x ∈ incoming L c y ↔ x<L ∧ x^^^y<c x := by
  exact Finset.mem_filter.trans (and_congr_left fun _ => Finset.mem_range)

theorem incoming_bump (L : ℕ) (c : ℕ → ℕ) (x y : ℕ) (hx : x < L) :
    (incoming L (bump c x) y).card = (incoming L c y).card +
      mark (x ^^^ c x) y := by
  classical
  by_cases e : x ^^^ c x = y
  · have he := (edge_eq x y _).mpr e
    have h : incoming L (bump c x) y = insert x (incoming L c y) := by
      apply Finset.ext
      intro z
      simp only [Finset.mem_insert, in_iff]
      by_cases hz : x = z
      · subst z; simp [bump, mark_self, hx, he]
      · simp [bump, mark_ne hz, Ne.symm hz]
    rw [h, Finset.card_insert_of_notMem, e, mark_self]
    simp [incoming, he]
  · have he : x ^^^ y ≠ c x := fun h => e ((edge_eq _ _ _).mp h)
    have h : incoming L (bump c x) y = incoming L c y := by
      apply Finset.ext
      intro z
      simp only [in_iff]
      by_cases hz : x = z
      · subst z
        simp only [bump, mark_self]
        omega
      · simp [bump, mark_ne hz]
    simp [h, mark_ne e]

def total (L : ℕ) (c : ℕ → ℕ) := ∑ i ∈ Finset.range L, c i

theorem total_bump (L : ℕ) (c : ℕ → ℕ) {x : ℕ} (hx : x < L) :
    total L (bump c x) = total L c + 1 := by
  simp [total, bump, mark, Finset.sum_add_distrib, Finset.sum_ite_eq, hx]

/-- The cursor accounts for the difference between incoming and outgoing used edges. -/
structure Admissible (L : ℕ) (cap : ℕ → ℕ) (s : State) : Prop where
  inside : s.pos < L
  bound : ∀ x < L, s.count x ≤ cap x
  balance : ∀ y < L, s.count y + (mark s.pos y) =
    (incoming L s.count y).card + (mark 0 y)

theorem admissible_start {L : ℕ} (hL : 0 < L) (cap : ℕ → ℕ) :
    Admissible L cap (walk 0) := by
  refine ⟨hL, by intro x hx; exact Nat.zero_le _, ?_⟩
  intro y hy
  simp [walk, incoming]

theorem Admissible.move {k : ℕ} {cap : ℕ → ℕ} {s : State}
    (a : Admissible (2^k) cap s) (hcap : ∀ x < 2^k, cap x ≤ 2^k)
    (h : s.count s.pos < cap s.pos) : Admissible (2^k) cap (step s) := by
  refine ⟨Nat.xor_lt_two_pow a.inside (lt_of_lt_of_le h (hcap _ a.inside)), ?_, ?_⟩
  · intro x hx
    have hx' := a.bound x hx
    by_cases he : s.pos = x
    · subst x; simp [step, bump, mark_self]; omega
    · simp [step, bump, mark_ne he, hx']
  · intro y hy
    have old := a.balance y hy
    simp only [step, incoming_bump _ _ _ _ a.inside, bump]
    omega

theorem incoming_mono {L : ℕ} {c d : ℕ → ℕ} (h : ∀ x < L, c x ≤ d x) (y : ℕ) :
    incoming L c y ⊆ incoming L d y := by
  intro x hx
  simp only [incoming, Finset.mem_filter, Finset.mem_range] at hx ⊢
  exact ⟨hx.1,lt_of_lt_of_le hx.2 (h _ hx.1)⟩

structure Quotas (k : ℕ) (cap rank : ℕ → ℕ) : Prop where
  pos : ∀ x < 2^k, 0 < cap x
  max : ∀ x < 2^k, cap x ≤ 2^k
  balanced : ∀ x < 2^k, (incoming (2^k) cap x).card = cap x
  last : ∀ x < 2^k, x ≠ 0 → rank (x ^^^ (cap x-1)) < rank x

/-- If the cursor has exhausted its quota, balance and descent force every quota to be exhausted. -/
theorem Admissible.stalled {k : ℕ} {cap rank : ℕ → ℕ} {s : State}
    (a : Admissible (2^k) cap s) (Q : Quotas k cap rank)
    (h : cap s.pos ≤ s.count s.pos) : s.pos = 0 ∧ ∀ x < 2^k, s.count x = cap x := by
  have hp : s.pos = 0 := by
    have inc := Finset.card_le_card (incoming_mono a.bound s.pos)
    rw [Q.balanced _ a.inside] at inc
    have b := a.balance _ a.inside
    by_contra hn
    rw [mark_self, mark_ne (Ne.symm hn)] at b
    omega
  refine ⟨hp, ?_⟩
  have closed (y : ℕ) (hy : y < 2^k) : s.count y = (incoming (2^k) s.count y).card := by
    have b := a.balance y hy
    rw [hp] at b
    omega
  intro x hx
  induction x using (measure rank).wf.induction with
  | h x ih =>
    by_cases hzero : x = 0
    · subst x; rw [← hp]; exact Nat.le_antisymm (a.bound _ a.inside) h
    by_contra hne
    have short := lt_of_le_of_ne (a.bound x hx) hne
    let y := x ^^^ (cap x-1)
    have hpos := Q.pos x hx
    have hmax := Q.max x hx
    have hy : y < 2^k := Nat.xor_lt_two_pow hx (by omega)
    have edge : x ^^^ y = cap x-1 := cancel _ _
    have smaller := Q.last x hx hzero
    have filled : s.count y = cap y := ih y smaller hy
    have sub := incoming_mono a.bound y
    have strict : incoming (2^k) s.count y ⊂ incoming (2^k) cap y := by
      apply (Finset.ssubset_iff_of_subset sub).mpr
      refine ⟨x, ?_, ?_⟩ <;>
        simp only [incoming, Finset.mem_filter, Finset.mem_range, edge] <;> omega
    have contra := Finset.card_lt_card strict
    rw [← closed y hy, Q.balanced y hy, filled] at contra
    exact lt_irrefl _ contra

end XorWalk

namespace XorWalk

theorem total_congr {L : ℕ} {c d : ℕ → ℕ} (h : ∀ x<L, c x = d x) :
    total L c = total L d :=
  Finset.sum_congr rfl fun x hx => h x (Finset.mem_range.mp hx)

theorem total_mono {L : ℕ} {c d : ℕ → ℕ} (h : ∀ x<L, c x ≤ d x) :
    total L c ≤ total L d :=
  Finset.sum_le_sum fun x hx => h x (Finset.mem_range.mp hx)

theorem before_end {k : ℕ} {cap rank : ℕ → ℕ} (Q : Quotas k cap rank)
    (t : ℕ) (ht : t ≤ total (2^k) cap) :
    Admissible (2^k) cap (walk t) ∧ total (2^k) (walk t).count = t := by
  induction t with
  | zero => exact ⟨admissible_start (Nat.two_pow_pos k) cap, by simp [walk,total]⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have more : (walk t).count (walk t).pos < cap (walk t).pos := by
      by_contra! h
      have filled := total_congr (a.stalled Q h).2
      omega
    exact ⟨a.move Q.max more, (total_bump _ _ a.inside).trans (by rw [b])⟩

theorem at_end {k : ℕ} {cap rank : ℕ → ℕ} (Q : Quotas k cap rank) :
    let t := total (2^k) cap
    (walk t).pos = 0 ∧ ∀ x<2^k, (walk t).count x = cap x := by
  dsimp only
  let t := total (2^k) cap
  obtain ⟨a,b⟩ := before_end Q t (le_refl _)
  apply a.stalled Q
  by_contra! h
  have a' := a.move Q.max h
  have v := total_mono a'.bound
  change total (2^k) (bump (walk t).count (walk t).pos) ≤ t at v
  rw [total_bump _ _ a.inside, b] at v
  omega

theorem occurs_iff (t x : ℕ) :
    0 < (walk t).count x ↔ ∃ i<t, (walk i).pos = x := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    change 0 < (walk t).count x + mark (walk t).pos x ↔ _
    by_cases he : (walk t).pos = x
    · rw [he, mark_self]; simp only [Nat.zero_lt_succ, true_iff]
      exact ⟨t, by omega, he⟩
    · simp only [mark_ne he, Nat.add_zero, ih]
      constructor
      · rintro ⟨i,hi,eq⟩; exact ⟨i,by omega,eq⟩
      · rintro ⟨i,hi,eq⟩
        have ine : i ≠ t := by
          intro h
          exact he (h ▸ eq)
        exact ⟨i,by omega,eq⟩

theorem exits {k : ℕ} {cap rank : ℕ → ℕ} (Q : Quotas k cap rank) (h0 : cap 0=2^k) :
    (walk (total (2^k) cap + 1)).pos = 2^k := by
  obtain ⟨at0,counts⟩ := at_end Q
  change _ ^^^ _ = _
  rw [at0, Nat.zero_xor, counts 0 (Nat.two_pow_pos k), h0]

theorem seen_in_block {k : ℕ} {cap rank : ℕ → ℕ} (Q : Quotas k cap rank) {x : ℕ}
    (hx : x<2^k) : ∃ i<total (2^k) cap, (walk i).pos=x := by
  apply (occurs_iff _ _).mp
  rw [(at_end Q).2 x hx]
  exact Q.pos x hx

end XorWalk

namespace XorWalk

theorem set_high {k x : ℕ} (hx : x<2^k) : 2^k ^^^ x = 2^k+x := by
  have h := Nat.mod_add_div (2^k ^^^ x) (2^k)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.mod_self,
    Nat.mod_eq_of_lt hx, Nat.div_self (Nat.two_pow_pos _), Nat.div_eq_of_lt hx,
    Nat.zero_xor, Nat.xor_zero, Nat.mul_one] at h
  omega

theorem shifted_mark (L a b : ℕ) : mark (L^^^a) (L^^^b) = mark a b := by
  by_cases h : a=b
  · subst b; rw [mark_self,mark_self]
  · have h' : L^^^a ≠ L^^^b := by
      intro eq; have h'' := congrArg (fun z => L^^^z) eq
      simp only [cancel] at h''
      exact h h''
    rw [mark_ne h, mark_ne h']

/-- The untouched upper half follows the original trajectory with its high bit set. -/
theorem shifted {k : ℕ} {cap rank : ℕ → ℕ} (Q : Quotas k cap rank) (h0 : cap 0=2^k)
    (j : ℕ) (hj : j ≤ total (2^k) cap) :
    let U := total (2^k) cap + 1
    (walk (U+j)).pos = 2^k ^^^ (walk j).pos ∧
    ∀ x<2^k, (walk (U+j)).count (2^k ^^^ x) = (walk j).count x := by
  dsimp only
  induction j with
  | zero =>
    simp only [Nat.add_zero]
    refine ⟨by simpa [walk] using exits Q h0, ?_⟩
    intro x hx
    change (walk (total (2^k) cap + 1)).count (2^k ^^^ x) = 0
    by_contra! hn
    obtain ⟨i,hi,he⟩ := (occurs_iff (total (2^k) cap + 1) (2^k ^^^ x)).mp (by omega)
    have small := (before_end Q i (by omega)).1.inside
    rw [he, set_high hx] at small
    omega
  | succ j ih =>
    obtain ⟨cursor,counts⟩ := ih (by omega)
    have low := (before_end Q j (by omega)).1.inside
    refine ⟨?_, ?_⟩
    · change (walk (total (2^k) cap+1+j)).pos ^^^ (walk (total (2^k) cap+1+j)).count (walk (total (2^k) cap+1+j)).pos = 2^k ^^^ ((walk j).pos ^^^ (walk j).count (walk j).pos)
      rw [cursor, counts _ low, Nat.xor_assoc]
    · intro x hx
      change bump (walk (total (2^k) cap+1+j)).count (walk (total (2^k) cap+1+j)).pos (2^k ^^^ x) = bump (walk j).count (walk j).pos x
      unfold bump
      rw [counts _ hx, cursor, shifted_mark]

def FirstAt (x t : ℕ) : Prop := (walk t).pos=x ∧ ∀ j<t, (walk j).pos≠x

theorem shift_first {k x t : ℕ} {cap rank : ℕ → ℕ} (Q : Quotas k cap rank)
    (h0 : cap 0=2^k) (hx : x<2^k) (atX : FirstAt x t) :
    FirstAt (2^k+x) (total (2^k) cap+1+t) := by
  let U := total (2^k) cap+1
  have ht : t ≤ total (2^k) cap := by
    obtain ⟨i,hi,hit⟩ := seen_in_block Q hx
    by_contra! gt
    exact atX.2 i (by omega) hit
  constructor
  · rw [(shifted Q h0 t ht).1, atX.1, set_high hx]
  · intro j hj equal
    by_cases h : j<U
    · have inside := (before_end Q j (by dsimp [U] at h; omega)).1.inside
      omega
    · let n := j-U
      have h' : j=U+n := by dsimp [n]; omega
      have hn : n<t := by change j<U+t at hj; omega
      change (walk j).pos = 2^k+x at equal
      rw [h', (shifted Q h0 n (by omega)).1, ← set_high hx] at equal
      have back := congrArg (fun z => 2^k ^^^ z) equal
      simp only [cancel] at back
      exact atX.2 n hn back

end XorWalk

namespace XorWalk

def quota (k x : ℕ) := 2^k - XorMasks.hole k x

theorem block_quota (k : ℕ) : Quotas k (quota k) (XorMasks.rank k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; exact Nat.sub_pos_of_lt (XorMasks.hole_lt hx)
  · intro x hx; exact Nat.sub_le _ _
  · intro x hx; exact XorMasks.pred_count hx
  · intro x hx nz; exact XorMasks.last_rank hx nz

theorem quota_zero (k : ℕ) : quota k 0 = 2^k := by simp [quota,XorMasks.hole_zero]

theorem block_time (k : ℕ) :
    total (2^k) (quota k)+1 = 2^(2*k)+1-2*(∑ j ∈ Finset.range (k-1),4^j) := by
  have h : total (2^k) (quota k) + (∑ x ∈ Finset.range (2^k), XorMasks.hole k x) =
      2^k * 2^k := by
    unfold total
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ Finset.range (2^k), 2^k := by
        apply Finset.sum_congr rfl
        intro x hx
        exact Nat.sub_add_cancel (XorMasks.hole_lt (Finset.mem_range.mp hx)).le
      _ = _ := by simp
  rw [← pow_add, ← two_mul] at h
  cases k with
  | zero => simp [total,quota]
  | succ k =>
    rw [XorMasks.sum_holes] at h
    simp only [Nat.add_one_sub_one]
    omega

end XorWalk

namespace XorWalk
open OMA.S_oeis_a340497

/-- The cursor positions strictly before time t, in their original order. -/
def history : ℕ → List ℕ
  | 0 => []
  | t+1 => history t ++ [(walk t).pos]

theorem history_length (t : ℕ) : (history t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [history,ih]

theorem history_count (t x : ℕ) : (history t).count x = (walk t).count x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((history t) ++ [(walk t).pos]).count x = bump (walk t).count (walk t).pos x
    rw [List.count_append, ih]
    by_cases h : (walk t).pos = x
    · simp [h,bump,mark_self]
    · simp [bump,mark_ne h,h]

theorem get_last (t p : ℕ) : ((history t)++[p]).getD t 0 = p := by
  rw [List.getD_append_right _ _ _ _ (le_of_eq (history_length t)), history_length]
  simp

theorem agree_list (t : ℕ) : xPrefix (t+1) = (history t) ++ [(walk t).pos] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [xPrefix, ih]
    simp only [get_last, List.take_left' (history_length t), history_count]
    rfl

theorem agree (t : ℕ) : x (t+1) = (walk t).pos := by
  unfold x
  rw [agree_list, Nat.add_sub_cancel]
  exact get_last t _

end XorWalk

namespace XorCoeff

open OMA.S_oeis_a340497

private def term (m t : ℕ) : ℤ := (g (t+1)-g t)*((m / 2^t : ℕ) : ℤ)

private theorem term_zero {m t : ℕ} (h : m < 2^t) : term m t = 0 := by
  simp [term, Nat.div_eq_of_lt h]

private theorem trunc (m k : ℕ) (h : m < 2^(k+1)) :
    gfCoeff m = 1+2*(m:ℤ) + ∑ t ∈ Finset.Icc 1 k, term m t := by
  unfold gfCoeff
  change _ + (∑ t ∈ Finset.Icc 1 m, term m t) = _ + _
  congr 1
  by_cases hc : m ≤ k
  · apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hc)
    intro t ht he
    simp only [Finset.mem_Icc] at ht he
    have hj : t < 2^t := Nat.lt_two_pow_self
    apply term_zero; omega
  · symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega))
    intro t ht he
    simp only [Finset.mem_Icc] at ht he
    apply term_zero
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

private theorem term_add {k t : ℕ} (ht : t ≤ k) (x : ℕ) :
    term (2^k+x) t = term (2^k) t + term x t := by
  simp only [term, Nat.add_div_of_dvd_right (pow_dvd_pow 2 ht), Nat.cast_add, mul_add]

theorem coeff_zero : gfCoeff 0 = 1 := by simp [gfCoeff]

theorem coeff_add {k x : ℕ} (hx : x < 2^k) :
    gfCoeff (2^k+x) = gfCoeff (2^k)+gfCoeff x-1 := by
  have hp := Nat.two_pow_pos k
  have h : 2^k+x < 2^(k+1) := by rw [pow_succ]; omega
  rw [trunc _ k h, trunc _ k (by rw [pow_succ]; omega), trunc _ k (by rw [pow_succ]; omega)]
  have he : ∑ t ∈ Finset.Icc 1 k, term (2^k+x) t =
      (∑ t ∈ Finset.Icc 1 k, term (2^k) t) + ∑ t ∈ Finset.Icc 1 k, term x t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t ht => term_add (Finset.mem_Icc.mp ht).2 _
  rw [he, Nat.cast_add]; ring

private theorem power_rec (k : ℕ) :
    gfCoeff (2^(k+1)) = 2*gfCoeff (2^k)-1+(g (k+2)-g (k+1)) := by
  have hp := Nat.two_pow_pos k
  have hpp := Nat.two_pow_pos (k+1)
  rw [trunc _ (k+1) (by rw [pow_succ 2 (k+1)]; omega),
    trunc _ k (by rw [pow_succ]; omega)]
  have hI : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp)]
  have he : ∑ t ∈ Finset.Icc 1 k, term (2^(k+1)) t =
      2*(∑ t ∈ Finset.Icc 1 k, term (2^k) t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [pow_succ, Nat.mul_two, term_add (Finset.mem_Icc.mp ht).2]
    ring
  rw [he]
  have top : term (2^(k+1)) (k+1) = g (k+2)-g (k+1) := by simp [term, hpp]
  rw [top, pow_succ, Nat.cast_mul]; norm_num; ring

private theorem diff_rec (k : ℕ) :
    g (k+4)-g (k+3) = 4*(g (k+3)-g (k+2))+5 := by
  induction k with
  | zero => norm_num [g]
  | succ k ih =>
    change g (k+5)-g (k+4) = 4*(g (k+4)-g (k+3))+5
    rw [g]; linarith

private theorem diff_value (k : ℕ) :
    3*(g (k+3)-g (k+2)) = 5*((4:ℤ)^(k+1)-1) := by
  induction k with
  | zero => norm_num [g]
  | succ k ih =>
    change 3*(g (k+4)-g (k+3)) = 5*((4:ℤ)^((k+1)+1)-1)
    rw [diff_rec, pow_succ _ (k+1)]; linarith

private theorem value (k : ℕ) :
    3*gfCoeff (2^(k+1)) = 10*(4:ℤ)^k+8 := by
  induction k with
  | zero =>
    have he1 : gfCoeff 1 = 3 := by norm_num [gfCoeff, g]
    rw [power_rec]; norm_num [he1, g]
  | succ k ih =>
    rw [power_rec, pow_succ (4:ℤ)]
    have hd := diff_value k
    rw [pow_succ (4:ℤ)] at hd
    linarith

private theorem geom (k : ℕ) :
    3*(∑ j ∈ Finset.range k, (4:ℕ)^j)+1 = 4^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem coeff_pow (k : ℕ) : gfCoeff (2^k) =
    1+((2^(2*k)+1-2*(∑ j ∈ Finset.range (k-1),4^j) : ℕ) : ℤ) := by
  cases k with
  | zero => norm_num [gfCoeff, g]
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_mul, show 2^2=4 by decide]
    have hg := geom k
    have hg' : 2*(∑ j ∈ Finset.range k, (4:ℕ)^j) ≤ 4^(k+1)+1 := by rw [pow_succ]; omega
    rw [Nat.cast_sub hg', Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    have hv := value k
    have hi : (3:ℤ)*((∑ j ∈ Finset.range k, (4:ℕ)^j):ℕ)+1 = (4:ℤ)^k := by
      exact_mod_cast hg
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at *
    rw [pow_succ (4:ℤ)]
    linarith

end XorCoeff

namespace XorWalk

theorem time_large (k : ℕ) : 2^k ≤ total (2^k) (quota k) := by
  have h := total_mono (c:=fun _ => 1) (d:=quota k)
    (fun x (hx:x<2^k) => (block_quota k).pos x hx)
  simpa [total] using h

theorem incoming_bound {L m : ℕ} {c : ℕ → ℕ} (h : ∀ x<L, c x ≤ m) (y : ℕ) :
    (incoming L c y).card ≤ m := by
  calc
    _ ≤ (Finset.range m).card := by
      apply Finset.card_le_card_of_injOn (fun z => z^^^y)
      · intro x hx
        obtain ⟨xl,xd⟩ := (in_iff _ _ _ _).mp hx
        exact Finset.mem_range.mpr (lt_of_lt_of_le xd (h x xl))
      · intro x hx z hz eq
        have back := congrArg (fun a => a^^^y) eq
        simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using back
    _ = _ := Finset.card_range m

/-- At every time, zero has been visited at least as often as any other value. -/
theorem zero_most (t x : ℕ) : (walk t).count x ≤ (walk t).count 0 := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    let k := t
    have tm : t ≤ total (2^k) (quota k) :=
      le_trans (Nat.lt_two_pow_self (n:=t)).le (time_large k)
    have a := (before_end (block_quota k) t tm).1
    change bump (walk t).count (walk t).pos x ≤ bump (walk t).count (walk t).pos 0
    unfold bump
    by_cases cz : (walk t).pos=0
    · rw [cz,mark_self]
      by_cases xz : x=0
      · subst x; exact le_rfl
      · rw [mark_ne (Ne.symm xz)]; have := ih x; omega
    · rw [mark_ne cz]
      by_cases cx : (walk t).pos=x
      · subst x
        have h := a.balance _ a.inside
        rw [mark_self,mark_ne (Ne.symm cz)] at h
        have bound := incoming_bound (L:=2^k) (c:=(walk t).count)
          (fun z _ => ih z) (walk t).pos
        rw [mark_self]
        omega
      · rw [mark_ne cx]; exact Nat.add_le_add_right (ih x) _

/-- When zero's counter first increases to the next value, all other counters are strictly below it. -/
theorem zero_leads_on_visit {t x : ℕ} (hit : (walk t).pos=0) (nz : x≠0) :
    (walk (t+1)).count x < (walk (t+1)).count 0 := by
  change bump (walk t).count (walk t).pos x < bump (walk t).count (walk t).pos 0
  simp only [bump,hit,mark_ne (Ne.symm nz),mark_self,Nat.add_zero]
  exact Nat.lt_succ_of_le (zero_most t x)

end XorWalk

namespace XorWalk

theorem quarter_hole (k x : ℕ) (hx : x < 2^(k+2)) : XorMasks.hole (k+2) x ≤ 2^k := by
  let m := XorMasks.mid (k+2) x
  change (if m=0 then 0 else 2^m.log2) ≤ 2^k
  split_ifs with hz
  · exact Nat.zero_le _
  · have h : m < 2^(k+1) := by
      dsimp [m,XorMasks.mid]
      rw [pow_succ _ (k+1)] at hx ⊢
      omega
    have low := (Nat.log2_lt hz).mpr h
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem min_visits (k x : ℕ) (hx : x < 2^k) : 3*2^k ≤ 4*quota k x := by
  match k with
  | 0 =>
    have z : x=0 := by simpa using hx
    simp [z,quota]
  | 1 =>
    have z : x=0 ∨ x=1 := by norm_num at hx; omega
    obtain rfl|rfl := z <;> decide
  | k+2 =>
    have h := quarter_hole k x hx
    dsimp [quota]
    rw [show 2^(k+2) = 4*2^k by rw [pow_add]; ring]
    omega

theorem counts_mono (x : ℕ) : Monotone (fun t => (walk t).count x) := by
  apply monotone_nat_of_le_succ
  intro t
  change (walk t).count x ≤ (walk t).count x + mark (walk t).pos x
  omega

/-- The first 4^k cursor positions include at least three quarters of 2^k
copies of every integer below 2^k. -/
theorem density (k x : ℕ) (hx : x<2^k) : 3*2^k ≤ 4*(walk (4^k)).count x := by
  have top : total (2^k) (quota k) ≤ 4^k := by
    have h := total_mono (d:=fun _ => 2^k) (block_quota k).max
    have eq : total (2^k) (fun _ => 2^k) = 4^k := by
      simp only [total,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      change (2:ℕ)^k*2^k=4^k
      rw [←pow_add,←two_mul,pow_mul]
      rfl
    exact h.trans_eq eq
  have h := counts_mono x top
  dsimp only at h
  rw [(at_end (block_quota k)).2 x hx] at h
  have := min_visits k x hx
  omega

end XorWalk

namespace XorWalk

def IsVisit (x r t : ℕ) : Prop := (walk t).pos=x ∧ (walk t).count x=r

theorem earlier_visit {x r : ℕ} (t : ℕ) (h : r < (walk t).count x) :
    ∃ i<t, IsVisit x r i := by
  induction t with
  | zero => simp [walk] at h
  | succ t ih =>
    change r < (walk t).count x + mark (walk t).pos x at h
    by_cases h' : r < (walk t).count x
    · obtain ⟨i,hi,v⟩ := ih h'; exact ⟨i,by omega,v⟩
    · by_cases hit : (walk t).pos=x
      · rw [hit,mark_self] at h
        exact ⟨t,by omega,hit,by omega⟩
      · rw [mark_ne hit] at h; omega

theorem distinct_times {x r t u : ℕ} (a : IsVisit x r t) (b : IsVisit x r u) : t=u := by
  have impossible {t u : ℕ} (a : IsVisit x r t) (b : IsVisit x r u) (lt : t<u) : False := by
    have h := counts_mono x (show t+1 ≤ u by omega)
    change (walk t).count x + mark (walk t).pos x ≤ (walk u).count x at h
    rw [a.1,mark_self,a.2,b.2] at h
    omega
  rcases lt_trichotomy t u with h|h|h
  · exact False.elim (impossible a b h)
  · exact h
  · exact False.elim (impossible b a h)

theorem exists_visit (x r : ℕ) : ∃ t, IsVisit x r t := by
  let k := x + 2*(r+1)
  have h := Nat.lt_two_pow_self (n:=k)
  have hx : x<2^k := by dsimp [k] at h ⊢; omega
  have low := min_visits k x hx
  have available : r < (walk (total (2^k) (quota k))).count x := by
    rw [(at_end (block_quota k)).2 x hx]
    dsimp [k] at h low
    dsimp [k]
    omega
  obtain ⟨t,_,w⟩ := earlier_visit _ available
  exact ⟨t,w⟩

noncomputable def visit (x r : ℕ) : ℕ := Classical.choose (exists_visit x r)

theorem visit_spec (x r : ℕ) : IsVisit x r (visit x r) := Classical.choose_spec (exists_visit x r)

theorem lift_visit {k x r : ℕ} (hx : x<2^k) (hr : 2*(r+1) ≤ 2^k) :
    visit (2^k+x) r = total (2^k) (quota k)+1+visit x r := by
  apply distinct_times (visit_spec _ _)
  have low := min_visits k x hx
  have available : r < (walk (total (2^k) (quota k))).count x := by
    rw [(at_end (block_quota k)).2 x hx]; omega
  obtain ⟨t,ht,w⟩ := earlier_visit _ available
  have eq := distinct_times (visit_spec x r) w
  have v := visit_spec x r
  have sh := shifted (block_quota k) (quota_zero k) (visit x r) (by omega)
  constructor
  · rw [sh.1,v.1,set_high hx]
  · rw [← set_high hx,sh.2 _ hx,v.2]

noncomputable def lag (x r : ℕ) : ℕ := visit x r - visit x 0

theorem lag_mod (r k : ℕ) (hr : 2*(r+1) ≤ 2^k) (x : ℕ) :
    lag x r = lag (x % 2^k) r := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases small : x<2^k
    · rw [Nat.mod_eq_of_lt small]
    have nz : x≠0 := by have := Nat.two_pow_pos k; omega
    let e := x.log2
    have b := (Nat.log2_eq_iff nz).mp (show x.log2=e from rfl)
    rw [pow_succ] at b
    have ke : k≤e := by
      by_contra! lt
      have h' := (Nat.log2_lt nz).mp (show x.log2<k from lt)
      omega
    have lePow : 2^k ≤ 2^e := Nat.pow_le_pow_right (by decide) ke
    let y := x-2^e
    have split : x=2^e+y := by dsimp [y]; omega
    have ey : y<2^e := by omega
    have yx : y < x := by have := Nat.two_pow_pos e; omega
    have hr' : 2*(r+1) ≤ 2^e := by omega
    have h0 : 2*(0+1) ≤ 2^e := by omega
    have reduced : lag x r = lag y r := by
      unfold lag; rw [split,lift_visit ey hr',lift_visit ey h0]
      omega
    have dvd : 2^k ∣ (2:ℕ)^e := pow_dvd_pow _ ke
    have modEq : x % 2^k = y % 2^k := by
      rw [split,Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd, Nat.zero_add, Nat.mod_mod]
    rw [reduced,ih y yx,modEq]

/-- The delay between the first and (r+1)-th visit has a power-of-two period. -/
theorem periodic_delays (r : ℕ) : ∃ k : ℕ, ∀ x : ℕ, lag (x + 2^k) r = lag x r := by
  let k := 2*(r+1)
  have h : 2*(r+1) ≤ 2^k := (Nat.lt_two_pow_self (n:=k)).le
  refine ⟨k,fun x => ?_⟩
  rw [lag_mod r k h (x+2^k),Nat.add_mod_right,←lag_mod r k h x]

end XorWalk

namespace XorWalk
open OMA.S_oeis_a340497

theorem source_counts (t a : ℕ) : (xPrefix t).count a = (walk t).count a := by
  rw [←history_count]
  cases t with
  | zero => rfl
  | succ t => rw [agree_list]; rfl

theorem source_zero_most (t a : ℕ) :
    (xPrefix t).count a ≤ (xPrefix t).count 0 := by
  simpa only [source_counts] using zero_most t a

theorem source_zero_leads {t a : ℕ} (hit : x (t+1)=0) (nz : a≠0) :
    (xPrefix (t+1)).count a < (xPrefix (t+1)).count 0 := by
  rw [agree] at hit
  simpa only [source_counts] using zero_leads_on_visit hit nz

theorem source_density (k a : ℕ) (ha : a<2^k) :
    3*2^k ≤ 4*(xPrefix (4^k)).count a := by
  rw [source_counts]
  exact density k a ha

/-- One-based position of the (r+1)-st occurrence of a; r counts prior visits. -/
noncomputable def visitIndex (a r : ℕ) := visit a r + 1

theorem source_visit (a r : ℕ) :
    1 ≤ visitIndex a r ∧ x (visitIndex a r)=a ∧
      (xPrefix (visitIndex a r - 1)).count a=r := by
  obtain ⟨hit,ct⟩ := visit_spec a r
  unfold visitIndex
  rw [agree, Nat.add_sub_cancel, source_counts]
  exact ⟨by omega,hit,ct⟩

theorem source_periodic_delays (r : ℕ) : ∃ k : ℕ, ∀ a : ℕ,
    visitIndex (a+2^k) r - visitIndex (a+2^k) 0 = visitIndex a r - visitIndex a 0 := by
  obtain ⟨k,h⟩ := periodic_delays r
  refine ⟨k, fun a => ?_⟩
  simpa only [visitIndex,Nat.add_sub_add_right,lag] using h a

end XorWalk

namespace XorWalk
open OMA.S_oeis_a340497

/-- The conjectured first index holds for every natural number. -/
theorem first_all (m : ℕ) : ∃ t, FirstAt m t ∧ ((t+1:ℕ):ℤ) = gfCoeff m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m=0
    · subst m
      refine ⟨0, ⟨rfl, by simp⟩, ?_⟩
      rw [XorCoeff.coeff_zero]
      rfl
    let k := m.log2
    have bounds := (Nat.log2_eq_iff hm).mp (show m.log2=k from rfl)
    rw [pow_succ] at bounds
    let r := m-2^k
    have pos := Nat.two_pow_pos k
    have split : m = 2^k+r := by dsimp [r]; omega
    have small : r<2^k := by omega
    have less : r < m := by omega
    obtain ⟨t,ht,co⟩ := ih r less
    have hfirst := shift_first (block_quota k) (quota_zero k) small ht
    refine ⟨total (2^k) (quota k)+1+t, by rw [split]; exact hfirst, ?_⟩
    have hp := XorCoeff.coeff_pow k
    rw [← block_time] at hp
    rw [split, XorCoeff.coeff_add small, ← co, hp]
    push_cast
    ring

end XorWalk

/-!
## First indices and repeated blocks in the suffix-XOR sequence

Rémy Sigrist defined A336033 by counting all preceding blocks ending
immediately before the current term whose XOR is zero. Its identification
with the departure counts of A340488 is due to @Squee451, who supplied
the telescoping proof in Left to Solve PR #33992. We give that bridge
explicitly to fix the indices, and then use dominance of the visits to
zero to identify each first appearance in A336033. This proves the
power-of-two spacing in A336190 and the repeated-block assertion in
A336033. The correspondence with A340488 is proved in both directions.
Sources: https://oeis.org/A336190 and https://oeis.org/A336033 .
-/

namespace XorWalk

/-- Zero-based term of the sequence that counts zero-XOR suffixes. -/
def weight (t : ℕ) := (walk t).count (walk t).pos

/-- XOR of the length-len block starting at index i. -/
def segXor (v : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | len+1 => segXor v i len ^^^ v (i+len)

theorem telescope (i len : ℕ) :
    segXor weight i len = (walk i).pos ^^^ (walk (i+len)).pos := by
  induction len with
  | zero => simp [segXor]
  | succ n ih =>
    rw [segXor, ih, Nat.xor_assoc]
    rfl

private theorem cursor_counts (t x : ℕ) :
    ((Finset.range t).filter fun i => (walk i).pos = x).card = (walk t).count x := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    change _ = (walk t).count x + mark (walk t).pos x
    rw [Finset.range_add_one,Finset.filter_insert]
    split <;> rename_i h
    · rw [Finset.card_insert_of_notMem,ih, h,mark_self]
      simp only [Finset.mem_filter,Finset.mem_range,lt_self_iff_false,false_and,not_false_eq_true]
    · simpa only [mark_ne h, Nat.add_zero] using ih

/-- The defining recursion of OEIS A336033, in zero-based coordinates. -/
def SuffixCounts (v : ℕ → ℕ) : Prop :=
  ∀ t, v t = ((Finset.range t).filter fun i => segXor v i (t-i) = 0).card

theorem weight_suffix_counts : SuffixCounts weight := by
  intro t
  rw [weight, ←cursor_counts]
  congr 1
  apply Finset.filter_congr
  intro i hi
  have le := (Finset.mem_range.mp hi).le
  rw [telescope, Nat.add_sub_of_le le, Nat.xor_eq_zero_iff]
  
private theorem seg_congr {u v : ℕ → ℕ} (i len : ℕ) (eqv : ∀ j < i+len, u j = v j) :
    segXor u i len = segXor v i len := by
  induction len with
  | zero => rfl
  | succ l ih =>
    rw [segXor, segXor, ih (fun j hj => eqv j (by omega)), eqv (i+l) (by omega)]

theorem unique_suffix_counts {v : ℕ → ℕ} (hv : SuffixCounts v) (t : ℕ) : v t = weight t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [hv,weight_suffix_counts]
    congr 1
    apply Finset.filter_congr
    intro i hi
    have le := (Finset.mem_range.mp hi).le
    rw [seg_congr i (t-i) (fun j hj => ih j (by omega))]

/-- The first term of value r occurs exactly when the cursor visits zero
for the (r+1)-st time. All preceding terms are strictly smaller. -/
theorem first_weight (r : ℕ) :
    weight (visit 0 r) = r ∧ ∀ i < visit 0 r, weight i < r := by
  obtain ⟨hit,count⟩ := visit_spec 0 r
  refine ⟨by simpa only [weight,hit] using count, ?_⟩
  intro i hi
  have z := zero_most (i+1) (walk i).pos
  change (walk i).count (walk i).pos + mark (walk i).pos (walk i).pos ≤
    (walk (i+1)).count 0 at z
  rw [mark_self] at z
  have mono := counts_mono 0 (show i+1 ≤ visit 0 r by omega)
  change (walk (i+1)).count 0 ≤ (walk (visit 0 r)).count 0 at mono
  rw [count] at mono
  unfold weight
  omega

theorem return_pow (k : ℕ) : visitIndex 0 (2^k) = total (2^k) (quota k)+1 := by
  apply congrArg (· + 1)
  apply distinct_times (visit_spec _ _)
  obtain ⟨pos, ct⟩ := at_end (block_quota k)
  exact ⟨pos,(ct 0 (Nat.two_pow_pos k)).trans (quota_zero k)⟩

private theorem geom4 (k : ℕ) :
    3*(∑ j ∈ Finset.range k, (4:ℕ)^j)+1 = 4^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,pow_succ]; omega

/-- The conjectured spacing between first indices for successive powers of two. -/
theorem first_index_pow_step (k : ℕ) :
    visitIndex 0 (2^(k+2)) = visitIndex 0 (2^(k+1)) + 10*4^k := by
  rw [return_pow,return_pow,block_time,block_time]
  have pow4 (j : ℕ) : 2^(2*j) = 4^j := by rw [pow_mul]; rfl
  rw [pow4,pow4]
  simp only [Nat.add_one_sub_one,show k+2-1 = k+1 by omega,
    Finset.sum_range_succ, pow_succ]
  have h := geom4 k
  omega


/-- For any sequence with the zero-XOR suffix recursion starting at index 1,
the first indices of values are exactly the indices of zeros in A340488. -/
theorem first_indices_eq_zeros (a : ℕ → ℕ) (ha : SuffixCounts (fun t => a (t+1))) (r : ℕ) :
    a (visitIndex 0 r) = r ∧ (∀ j, 0 < j → j < visitIndex 0 r → a j < r) ∧
    OMA.S_oeis_a340497.x (visitIndex 0 r) = 0 := by
  have fw := first_weight r
  refine ⟨(unique_suffix_counts ha (visit 0 r)).trans fw.1, ?_, (source_visit 0 r).2.1⟩
  intro j pos lt
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  unfold visitIndex at lt
  exact (unique_suffix_counts ha i) ▸ fw.2 i (by omega)

/-- For every positive k, the least index for 2^(k+1) exceeds that for 2^k
by exactly 10 * 4^(k-1), the asserted formula in OEIS A336190. -/
theorem source_first_index_recurrence (a first : ℕ → ℕ)
    (ha : SuffixCounts (fun t => a (t+1)))
    (hf : ∀ r, 0 < first r ∧ a (first r) = r ∧ ∀ j, 0 < j → j < first r → a j ≠ r)
    (k : ℕ) (hk : 0 < k) :
    first (2^(k+1)) = first (2^k) + 10*4^(k-1) := by
  have he (r : ℕ) : first r = visitIndex 0 r := by
    obtain ⟨hpos, atf, lt⟩ := hf r
    obtain ⟨atv, before, _⟩ := first_indices_eq_zeros a ha r
    rcases lt_trichotomy (first r) (visitIndex 0 r) with h|h|h
    · have := before _ hpos h
      omega
    · exact h
    · exact False.elim (lt _ (by simp [visitIndex]) h atv)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa only [he, Nat.add_one_sub_one] using first_index_pow_step k

theorem shifted_weight (k j : ℕ) (hj : j ≤ total (2^k) (quota k)) :
    weight (total (2^k) (quota k)+1+j) = weight j := by
  obtain ⟨pos,ct⟩ := shifted (block_quota k) (quota_zero k) j hj
  unfold weight
  rw [pos,ct _ (before_end (block_quota k) j hj).1.inside]

theorem zero_count_second (k j : ℕ) (hj : j ≤ total (2^k) (quota k)+1) :
    (walk (total (2^k) (quota k)+1+j)).count 0 = 2^k+1 := by
  induction j with
  | zero =>
    obtain ⟨pos,ct⟩ := at_end (block_quota k)
    change (walk (total (2^k) (quota k))).count 0 + mark (walk (total (2^k) (quota k))).pos 0 = _
    rw [pos,mark_self,ct 0 (Nat.two_pow_pos k),quota_zero]
  | succ j ih =>
    have le : j ≤ total (2^k) (quota k) := by omega
    have pos := (shifted (block_quota k) (quota_zero k) j le).1
    rw [set_high (before_end (block_quota k) j le).1.inside] at pos
    have hp := Nat.two_pow_pos k
    change (walk (total (2^k) (quota k)+1+j)).count 0 +
      mark (walk (total (2^k) (quota k)+1+j)).pos 0 = _
    rw [ih (by omega),mark_ne (by omega),Nat.add_zero]

theorem doubled_endpoint (k : ℕ) :
    weight (2*(total (2^k) (quota k)+1)) = 2^k+1 := by
  let t := total (2^k) (quota k)
  have shift := (shifted (block_quota k) (quota_zero k) t (le_refl _)).1
  have hit : (walk t).pos = 0 := (at_end (block_quota k)).1
  rw [hit,Nat.xor_zero] at shift
  have last : weight (t+1+t) = 2^k := by
    rw [shifted_weight k t (le_refl _)]
    unfold weight
    exact hit ▸ ((at_end (block_quota k)).2 0 (Nat.two_pow_pos k)).trans (quota_zero k)
  have back : (walk (t+1+t+1)).pos = 0 := by
    change (walk (t+1+t)).pos ^^^ weight (t+1+t) = 0
    rw [shift,last,Nat.xor_self]
  change weight (2*(t+1)) = _
  rw [show 2*(t+1) = t+1+t+1 by omega,weight,back]
  exact zero_count_second k (t+1) (le_refl _)


/-- The full self-copy assertion of A336033: at the first occurrence m of
a power of two, the next m terms repeat the first m, and the following
term is one larger than the power just reached. All displayed indices
are one-based, as in the sequence entry. -/
theorem source_repeated_block (a : ℕ → ℕ) (ha : SuffixCounts (fun t => a (t+1)))
    (m k : ℕ) (hm : 0 < m) (atM : a m = 2^k)
    (first : ∀ j, 0 < j → j < m → a j ≠ 2^k) :
    (∀ i, 1 ≤ i → i ≤ m → a (m+i) = a i) ∧ a (2*m+1) = 1+a m := by
  let t := total (2^k) (quota k)
  obtain ⟨atv,before,_⟩ := first_indices_eq_zeros a ha (2^k)
  have firstPos : visitIndex 0 (2^k) = t+1 := return_pow k
  rw [firstPos] at atv before
  have he : m = t+1 := by
    rcases lt_trichotomy m (t+1) with h|h|h
    · have := before m hm h
      omega
    · exact h
    · exact False.elim (first _ (by omega) h atv)
  subst m
  constructor
  · intro i hi hle
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [show t+1+(j+1) = (t+1+j)+1 by omega,unique_suffix_counts ha, unique_suffix_counts ha]
    exact shifted_weight k j (by omega)
  · rw [unique_suffix_counts ha (2*(t+1)), atM, doubled_endpoint k, Nat.add_comm]

/-- Every positive-index zero of A340488 is the first appearance of the
corresponding value of A336033, and conversely. -/
theorem source_zero_iff_first (a : ℕ → ℕ) (ha : SuffixCounts (fun t => a (t+1)))
    (t : ℕ) :
    OMA.S_oeis_a340497.x (t+1) = 0 ↔
      ∀ i < t, a (i+1) ≠ a (t+1) := by
  rw [agree]
  have fw := first_weight (weight t)
  constructor
  · intro pos i lt eqv
    have same : visit 0 (weight t) = t := distinct_times (visit_spec _ _) ⟨pos,by simp [weight,pos]⟩
    rw [same] at fw
    rw [unique_suffix_counts ha,unique_suffix_counts ha] at eqv
    exact (Nat.ne_of_lt (fw.2 i lt)) eqv
  · intro first
    have same : visit 0 (weight t) = t := by
      rcases lt_trichotomy (visit 0 (weight t)) t with h|h|h
      · apply False.elim (first _ h _)
        simpa only [unique_suffix_counts ha] using fw.1
      · exact h
      · exact False.elim ((Nat.lt_irrefl _) (fw.2 t h))
    have pos := (visit_spec 0 (weight t)).1
    rw [same] at pos
    exact pos

end XorWalk

theorem OMA.solution : type_of% @OMA.S_oeis_a340497.main := by
  intro n
  obtain ⟨t,ht,co⟩ := XorWalk.first_all (2*n)
  refine ⟨t+1, by omega, (XorWalk.agree t).trans ht.1, ?_,co⟩
  intro j hj lt
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  rw [XorWalk.agree]
  exact ht.2 i (by omega)
