import Std

/-! A finite certificate for zero-split squaring. A pretabled parent of lower
rank certifies reachability. Checking every outgoing edge certifies closure. -/
namespace ZeroSplit

def digitsFuel (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else n % b :: digitsFuel b fuel (n / b)

def digits (b n : Nat) := digitsFuel b (n.log2 + 1) n

/-- Connect the executable digits to any canonical radix expansion. -/
theorem digits_agree {b : Nat} (hb : 2 ≤ b) (D : Nat → List Nat)
    (z : D 0 = []) (step : ∀ n, 0 < n → D n = n % b :: D (n / b)) (n : Nat) :
    digits b n = D n := by
  have aux (f : Nat) : ∀ k, k < 2 ^ f → digitsFuel b f k = D k := by
    induction f with
    | zero =>
      intro k hk
      have : k = 0 := by simpa using hk
      subst k
      exact z.symm
    | succ f ih =>
      intro k hk
      by_cases h : k = 0
      · subst k; simpa [digitsFuel] using z.symm
      · rw [digitsFuel, if_neg h, step k (by omega), ih]
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2
        exact Nat.lt_of_lt_of_le (by simpa [Nat.pow_succ] using hk)
          (Nat.mul_le_mul_left (2 ^ f) hb)
  exact aux _ _ Nat.lt_log2_self

def value (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + b * value b xs

noncomputable def next (b x : Nat) : List Nat :=
  (((digits b (x^2)).splitOn 0).filter (fun run => !run.isEmpty)).map (value b)

inductive Reaches (b : Nat) : Nat → Prop
  | start : Reaches b 2
  | step {x y} : Reaches b x → y ∈ next b x → Reaches b y

structure Entry where
  key : Nat
  rank : Nat
  parent : Nat
deriving BEq, DecidableEq

inductive Tree where
  | empty
  | node (left : Tree) (entry : Entry) (right : Tree)

namespace Tree
def find : Tree → Nat → Option Entry
  | .empty, _ => none
  | .node l e r, k => if k = e.key then some e else if k < e.key then l.find k else r.find k

def entries : Tree → List Entry
  | .empty => []
  | .node l e r => l.entries ++ e :: r.entries

def every (p : Entry → Bool) : Tree → Bool
  | .empty => true
  | .node l e r => p e && every p l && every p r

theorem every_spec (p : Entry → Bool) (t : Tree) :
    t.every p = true ↔ ∀ e ∈ t.entries, p e = true := by
  induction t with
  | empty => simp [every, entries]
  | node l e r il ir =>
    simp only [every, entries, Bool.and_eq_true, il, ir, List.mem_append, List.mem_cons]
    grind

theorem find_spec (t : Tree) {k : Nat} {e : Entry} (h : t.find k = some e) :
    e ∈ t.entries ∧ e.key = k := by
  induction t with
  | empty => simp [find] at h
  | node l a r il ir =>
    simp only [find] at h
    split at h
    · cases h; simp_all [entries]
    · split at h
      · obtain ⟨mem, eq⟩ := il h; exact ⟨by simp [entries, mem],eq⟩
      · obtain ⟨mem, eq⟩ := ir h; exact ⟨by simp [entries, mem],eq⟩
end Tree

noncomputable def check (b : Nat) (t : Tree) (e : Entry) : Bool :=
  (t.find e.key == some e) &&
  (next b e.key).all (fun y => (t.find y).isSome) &&
  (e.key == 2 || match t.find e.parent with
    | none => false
    | some p => decide (p.rank < e.rank) && (next b e.parent).contains e.key)

theorem reaches_iff {b : Nat} {t : Tree} (seed : (t.find 2).isSome = true)
    (ok : t.every (check b t) = true) (x : Nat) :
    Reaches b x ↔ x ∈ t.entries.map Entry.key := by
  have good := (Tree.every_spec _ _).mp ok
  constructor
  · intro hx
    have inside {k : Nat} (h : Reaches b k) : (t.find k).isSome = true := by
      induction h with
      | start => exact seed
      | @step k j _ edge ih =>
        cases f : t.find k with
        | none => simp [f] at ih
        | some e =>
          obtain ⟨m, eq⟩ := t.find_spec f
          have h := good e m
          simp only [check, Bool.and_eq_true] at h
          exact List.all_eq_true.mp h.1.2 j (eq.symm ▸ edge)
    have s := inside hx
    cases f : t.find x with
    | none => simp [f] at s
    | some e =>
      obtain ⟨m, eq⟩ := t.find_spec f
      exact List.mem_map.mpr ⟨e, m, eq⟩
  · intro member
    obtain ⟨e, m, eq⟩ := List.mem_map.mp member
    subst x
    suffices back : ∀ (d : Nat) (a : Entry), a.rank = d → a ∈ t.entries → Reaches b a.key by
      exact back _ e rfl m
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a rd ma
      by_cases root : a.key = 2
      · rw [root]; exact Reaches.start
      have h := good a ma
      simp only [check, Bool.and_eq_true] at h
      have parent := h.2
      simp only [beq_iff_eq, Bool.or_eq_true] at parent
      have hp := parent.resolve_left root
      cases f : t.find a.parent with
      | none => simp [f] at hp
      | some p =>
        simp [f] at hp
        obtain ⟨pm, pk⟩ := t.find_spec f
        have reach := ih p.rank (rd ▸ hp.1) p rfl pm
        exact Reaches.step (pk ▸ reach) hp.2

end ZeroSplit

namespace ZeroSplit

/-- A chunk has either an end of the digit string or a separator on each side. -/
def BoundedBlock (digits run : List Nat) : Prop :=
  ∃ pre post : List Nat, digits = pre ++ run ++ post ∧ run ≠ [] ∧ 0 ∉ run ∧
    (∀ h : pre ≠ [], pre.getLast h = 0) ∧ (∀ h : post ≠ [], post.head h = 0)

private theorem cut_first {l : List Nat} (h : 0 ∈ l) :
    ∃ a d : List Nat, l = a ++ 0 :: d ∧ 0 ∉ a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases z : x = 0
    · subst x; exact ⟨[], xs, rfl, by simp⟩
    · obtain ⟨a,d,eq,nz⟩ := ih (by simpa [Ne.symm z] using h)
      exact ⟨x::a,d,by simp [eq],by simp [Ne.symm z,nz]⟩

theorem split_to_block (l run : List Nat) (mem : run ∈ l.splitOn 0) (ne : run ≠ []) :
    BoundedBlock l run := by
  by_cases zero : 0 ∈ l
  · obtain ⟨a,d,rfl,ha⟩ := cut_first zero
    rw [List.splitOn_append_cons_self_of_not_mem ha] at mem
    rcases List.mem_cons.mp mem with eq | right
    · subst run
      exact ⟨[],0 :: d,by simp,ne,ha,by simp,by simp⟩
    · obtain ⟨pre,post,eq,nz,clean,left,last⟩ := split_to_block d run right ne
      refine ⟨a ++ 0 :: pre,post,by simp [eq,List.append_assoc],nz,clean,?_,last⟩
      intro h
      cases pre with
      | nil => simp
      | cons p ps => simpa using left (by simp)
  · rw [List.splitOn_eq_singleton zero] at mem
    obtain rfl : run = l := by simpa using mem
    exact ⟨[],[],by simp,ne,zero,by simp,by simp⟩
termination_by l.length
decreasing_by
  subst_vars
  simp only [List.length_append, List.length_cons]
  omega

theorem block_to_split {l run : List Nat} (h : BoundedBlock l run) :
    run ∈ l.splitOn 0 ∧ run ≠ [] := by
  obtain ⟨pre,post,rfl,ne,nz,left,right⟩ := h
  refine ⟨?_,ne⟩
  have on_right : run ∈ (run ++ post).splitOn 0 := by
    cases post with
    | nil => simp [List.splitOn_eq_singleton nz]
    | cons x xs =>
      have : x = 0 := right (by simp)
      subst x
      rw [List.splitOn_append_cons_self_of_not_mem nz]
      simp
  by_cases empty : pre = []
  · simpa [empty] using on_right
  · have e := List.dropLast_concat_getLast empty
    rw [left empty] at e
    rw [← e, List.append_assoc, List.append_assoc]
    simp only [List.cons_append, List.nil_append, List.splitOn_append_cons_self]
    simpa [List.splitOn_append_cons_self] using
      (List.mem_append_right ((pre.dropLast).splitOn 0) on_right)

theorem next_spec (b x y : Nat) :
    y ∈ next b x ↔ ∃ run, BoundedBlock (digits b (x^2)) run ∧ value b run = y := by
  simp only [next, List.mem_map, List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨run,⟨mem,ne⟩,eq⟩; exact ⟨run,split_to_block _ _ mem ne,eq⟩
  · rintro ⟨run,h,eq⟩; exact ⟨run,block_to_split h,eq⟩

def ascending (lo : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (lo < x) && ascending x xs

private theorem ascending_spec (lo : Nat) (xs : List Nat) (h : ascending lo xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, lo < x := by
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨nd,lower⟩ := ih x h.2
    constructor
    · exact List.nodup_cons.mpr ⟨fun hx => Nat.lt_irrefl _ (lower _ hx),nd⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | hy
      · exact h.1
      · exact Nat.lt_trans h.1 (lower y hy)

theorem nodup_of_ascending (xs : List Nat) (h : ascending 0 xs = true) : xs.Nodup :=
  (ascending_spec _ _ h).1

end ZeroSplit
