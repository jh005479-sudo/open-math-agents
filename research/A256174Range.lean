import research.Boomerang.Lower210
import research.Boomerang.Lower420
import research.Boomerang.Lower462

/-!
# Three exact minimum return lengths for Wu's boomerang-fractions conjecture

Each word must start with addition. Its remaining letters are addition of
1/n or reciprocal. The lower bounds compare rational states accessible from
the two ends. The upper bounds use one reciprocal between two addition runs.
-/
namespace A256174Search

def returnsIn (n k : Nat) : Prop :=
  ∃ w : List Bool, w.head? = some true ∧ w.length = k ∧ run (Rat.divInt 1 (n : Int)) w 1 = 1

def leastReturn (n k : Nat) : Prop :=
  returnsIn n k ∧ ∀ j, returnsIn n j → k ≤ j

private def path (b : Nat) : List Bool :=
  true :: (List.replicate b true ++ [false] ++ List.replicate b true)

private theorem minimal (n b : Nat)
    (low : ∀ w : List Bool, w.length ≤ 2*b → run (Rat.divInt 1 (n : Int)) (true::w) 1 ≠ 1)
    (hit : run (Rat.divInt 1 (n : Int)) (path b) 1 = 1) : leastReturn n (2*(b+1)) := by
  constructor
  · refine ⟨path b, rfl, ?_, hit⟩
    simp [path]
    omega
  · intro j ⟨w, first, len, ret⟩
    cases w with
    | nil => simp at first
    | cons op rest =>
      have hop : op = true := by simpa using first
      subst op
      by_cases short : j < 2*(b+1)
      · have bound : rest.length ≤ 2*b := by simp at len; omega
        exact False.elim (low rest bound ret)
      · omega

theorem minimum210 : leastReturn 210 30 :=
  minimal 210 14 lower210 (by decide +kernel)

theorem minimum420 : leastReturn 420 42 :=
  minimal 420 20 lower420 (by decide +kernel)

theorem minimum462 : leastReturn 462 44 :=
  minimal 462 21 lower462 (by decide +kernel)

theorem three_minima : leastReturn 210 30 ∧ leastReturn 420 42 ∧ leastReturn 462 44 :=
  ⟨minimum210, minimum420, minimum462⟩

def primeBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31]

/-- Below 33, every other parameter has a sufficiently large prime-power divisor. -/
theorem finite_split (b : Nat) (hb : 1≤b) (upper : b≤32) :
    b=14 ∨ b=20 ∨ b=21 ∨ ∃ p e : Nat, p∈primeBases ∧ b≤p^e ∧ p^e ∣ b*(b+1) := by
  have table : ∀ i : Fin 33, i.val=0 ∨ i.val=14 ∨ i.val=20 ∨ i.val=21 ∨
      ∃ p : Fin 32, ∃ e : Fin 6, p.val∈primeBases ∧ i.val≤p.val^e.val ∧ p.val^e.val ∣ i.val*(i.val+1) :=
    by decide +kernel
  rcases table ⟨b,by omega⟩ with zero|h|h|h|⟨p,e,mem,ge,dvd⟩
  · exact False.elim (by change b=0 at zero; omega)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨p.val,e.val,mem,ge,dvd⟩))

/-- The prime-power result in upstream PR #96184 and the three minima cover b≤32. -/
theorem through32
    (prime_case : ∀ b p e : Nat, 1≤b → p∈primeBases → p^e ∣ b*(b+1) →
      b≤p^e → leastReturn (b*(b+1)) (2*(b+1)))
    (b : Nat) (hb : 1≤b) (upper : b≤32) : leastReturn (b*(b+1)) (2*(b+1)) := by
  rcases finite_split b hb upper with h|h|h|⟨p,e,mem,ge,dvd⟩
  · subst b; exact minimum210
  · subst b; exact minimum420
  · subst b; exact minimum462
  · exact prime_case b p e hb mem dvd ge

end A256174Search
