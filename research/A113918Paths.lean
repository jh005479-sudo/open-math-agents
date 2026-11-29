import research.A113918Certificate

namespace ZeroSplit

/-- The catalog formulates reachability using the first and last elements
of a list whose adjacent pairs are related. -/
theorem chain_reach_iff {b : Nat} {R : Nat → Nat → Prop}
    (edge : ∀ a z, R a z ↔ z ∈ next b a)
    (C : List Nat → Prop) (single : ∀ a, C [a])
    (pair : ∀ a z rest, C (a :: z :: rest) ↔ R a z ∧ C (z :: rest)) (x : Nat) :
    (∃ path, C path ∧ path.head? = some 2 ∧ path.getLast? = some x) ↔ Reaches b x := by
  have forward (rest : List Nat) (a : Nat) (c : C (a :: rest)) (ra : Reaches b a)
      (last : (a :: rest).getLast? = some x) : Reaches b x := by
    induction rest generalizing a with
    | nil =>
      have eq : a = x := by simpa using last
      exact eq ▸ ra
    | cons z tl ih =>
      obtain ⟨az, cz⟩ := (pair _ _ _).mp c
      exact ih z cz (.step ra ((edge _ _).mp az)) (by simpa using last)
  have append_step (rest : List Nat) (a u v : Nat) (c : C (a :: rest))
      (last : (a :: rest).getLast? = some u) (uv : R u v) : C (a :: (rest ++ [v])) := by
    induction rest generalizing a with
    | nil =>
      have : a = u := by simpa using last
      subst u; exact (pair _ _ _).mpr ⟨uv,single _⟩
    | cons z tl ih =>
      obtain ⟨az,cz⟩ := (pair _ _ _).mp c
      exact (pair _ _ _).mpr ⟨az,ih z cz (by simpa using last)⟩
  constructor
  · rintro ⟨path,c,first,last⟩
    cases path with
    | nil => simp at first
    | cons a rest =>
      have : a = 2 := by simpa using first
      subst a
      exact forward rest 2 c .start last
  · intro h
    clear forward
    induction h with
    | start => exact ⟨[2],single _,rfl,rfl⟩
    | @step u v _ uv ih =>
      obtain ⟨p,cp,first,last⟩ := ih
      cases p with
      | nil => simp at first
      | cons a rest =>
        exact ⟨a :: (rest ++ [v]),append_step _ _ _ _ cp last ((edge _ _).mpr uv),
          by simpa using first,by exact (List.getLast?_append (l := a :: rest) (l' := [v])).trans rfl⟩

/-- This is the existential relation in the upstream statement, parameterized
by the canonical digit expansion and digit evaluator. -/
def CatalogChunk (D : Nat → List Nat) (V : List Nat → Nat) (x y : Nat) : Prop :=
  ∃ run pre post : List Nat, D (x^2) = pre ++ run ++ post ∧
    run ≠ [] ∧ 0 ∉ run ∧ V run = y ∧
    (∀ h : pre ≠ [], pre.getLast h = 0) ∧ (∀ h : post ≠ [], post.head h = 0)

theorem catalog_edge {b : Nat} (hb : 2 ≤ b) (D : Nat → List Nat) (V : List Nat → Nat)
    (dz : D 0 = []) (ds : ∀ n, 0 < n → D n = n % b :: D (n / b))
    (vz : V [] = 0) (vs : ∀ a tl, V (a::tl) = a + b * V tl) (x y : Nat) :
    CatalogChunk D V x y ↔ y ∈ next b x := by
  have values (l : List Nat) : value b l = V l := by
    induction l with
    | nil => exact vz.symm
    | cons a tl ih => rw [value,vs,ih]
  rw [next_spec,digits_agree hb D dz ds]
  constructor
  · rintro ⟨run,pre,post,eq,ne,nz,ev,left,right⟩
    exact ⟨run,⟨pre,post,eq,ne,nz,left,right⟩,(values run).trans ev⟩
  · rintro ⟨run,⟨pre,post,eq,ne,nz,left,right⟩,ev⟩
    exact ⟨run,pre,post,eq,ne,nz,(values run).symm.trans ev,left,right⟩

end ZeroSplit
