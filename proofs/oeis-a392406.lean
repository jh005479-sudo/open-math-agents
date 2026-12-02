import OMAStatements.S_oeis_a392406

/-!
# Termination of runs-resistance extensions (OEIS A392406)

Frederik G. Faye asked whether every nonempty seed reaches the stopping criterion.
The Lean statement is due to @i-kacba (Left to Solve PR #110823).

At a change of symbol, record the lengths of the completed runs. The next run
has the least positive length at which appending that length changes the
resistance of this record. In an infinite trajectory the lengths must eventually
be ones and twos. The finite certificate below excludes a word of twenty such
successive lengths, for every preceding record. Thus the stopping criterion
must already have been met at some finite extension.
-/

namespace RunsCertificate

/-- The maximal constant runs of a word, recorded as a value and positive length. -/
def pushRun (a : ℤ) : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => [(a,1)]
  | (b,n)::tail => if a = b then (a,n+1)::tail else (a,1)::(b,n)::tail

def groups : List ℤ → List (ℤ × ℕ)
  | [] => []
  | a::tail => pushRun a (groups tail)

def enc (w : List ℤ) : List ℤ := (groups w).map fun p => (p.2 : ℤ)

structure Laws (r : List ℤ → ℕ) : Prop where
  peel (P : List ℤ) (hP : P ≠ []) (a : ℤ) (n : ℕ) (hn : 0 < n) :
    ∃ Q : List ℤ, Q ≠ [] ∧ (n : ℤ) ≤ Q.getLast! ∧
      ∀ tail : List ℤ, tail.head? ≠ some a →
        r (P ++ (List.replicate n a ++ tail)) = 1 + r (Q ++ enc tail)
  fresh (P : List ℤ) (hP : P ≠ []) (a b : ℤ) (s t : List ℤ)
      (ha : a < P.getLast!) (hb : b < P.getLast!)
      (he : enc (a::s) = enc (b::t)) : r (P ++ a::s) = r (P ++ b::t)
  except (P : List ℤ) (hP : P ≠ []) (a : ℤ) :
    ∃ e : ℕ, ∀ i j : ℕ, 0 < i → 0 < j → i ≠ e → j ≠ e →
      r (P ++ List.replicate i a) = r (P ++ List.replicate j a)

def GreedyWord (r : List ℤ → ℕ) (P : List ℤ) : List ℤ → Prop
  | [] => True
  | a::w => (a = 1 ∨ a = 2) ∧ r (P ++ [a]) ≠ r P ∧
      (a = 2 → r (P ++ [1]) = r P) ∧ GreedyWord r (P ++ [a]) w

theorem GreedyWord.takeInitial {r : List ℤ → ℕ} {P : List ℤ} {u v : List ℤ}
    (h : GreedyWord r P (u ++ v)) : GreedyWord r P u := by
  induction u generalizing P with
  | nil => trivial
  | cons a u ih => exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2⟩

theorem GreedyWord.dropOne {r : List ℤ → ℕ} {P : List ℤ} {a : ℤ} {w : List ℤ}
    (h : GreedyWord r P (a::w)) : GreedyWord r (P ++ [a]) w := h.2.2.2

theorem except_or {r : List ℤ → ℕ} {P : List ℤ} {a : ℤ} {e : ℕ}
    (h : ∀ i j : ℕ, 0 < i → 0 < j → i ≠ e → j ≠ e →
      r (P ++ List.replicate i a) = r (P ++ List.replicate j a))
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    i = e ∨ j = e ∨ r (P ++ List.replicate i a) = r (P ++ List.replicate j a) := by
  by_cases h₁ : i = e
  · exact Or.inl h₁
  by_cases h₂ : j = e
  · exact Or.inr (Or.inl h₂)
  exact Or.inr (Or.inr (h i j hi hj h₁ h₂))

end RunsCertificate

namespace RunsCertificate

theorem transport_step {A B C d : ℕ} (h : A = d+B) (h' : B = 1+C) :
    A = (d+1)+C := by omega

theorem transport_eq {A B x y d : ℕ} (hx : A = d+x) (hy : B = d+y) (e : x=y) :
    A=B := by omega

theorem transport_choice {A B x y d i j e : ℕ} (hx : A = d+x) (hy : B = d+y)
    (v : i=e ∨ j=e ∨ x=y) : i=e ∨ j=e ∨ A=B := by omega

end RunsCertificate

namespace RunsCertificate

private theorem conflict1111 (v1 v2 v3 v4 e0_1 : ℕ)
    (h0 : v1 ≠ v2)
    (h1 : v3 ≠ v4)
    (h2 : 1 = e0_1 ∨ 2 = e0_1 ∨ v1 = v2)
    (h3 : 1 = e0_1 ∨ 3 = e0_1 ∨ v1 = v3)
    (h4 : 1 = e0_1 ∨ 4 = e0_1 ∨ v1 = v4)
    (h5 : 2 = e0_1 ∨ 3 = e0_1 ∨ v2 = v3)
    (h6 : 2 = e0_1 ∨ 4 = e0_1 ∨ v2 = v4)
    (h7 : 3 = e0_1 ∨ 4 = e0_1 ∨ v3 = v4)
    : False := by omega

private theorem bad1111 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,1,1,1]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_1 : (r (P ++ [1])) = 0 + (r (Q0 ++ [1])) := by simp [Q0]
  have h0_2 : (r (P ++ [1,1])) = 0 + (r (Q0 ++ [1,1])) := by simp [Q0]
  have h0_3 : (r (P ++ [1,1,1])) = 0 + (r (Q0 ++ [1,1,1])) := by simp [Q0]
  have h0_4 : (r (P ++ [1,1,1,1])) = 0 + (r (Q0 ++ [1,1,1,1])) := by simp [Q0]
  have f0 : (r (P ++ [1])) ≠ (r (P ++ [1,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path1.2.1.symm
  have f1 : (r (P ++ [1,1,1])) ≠ (r (P ++ [1,1,1,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path3.2.1.symm
  obtain ⟨e0_1, rule0_1⟩ := L.except Q0 hQ0 1
  have f2_0 := transport_choice h0_1 h0_2 (except_or rule0_1 1 2 (by decide) (by decide))
  have f2_1 := transport_choice h0_1 h0_3 (except_or rule0_1 1 3 (by decide) (by decide))
  have f2_2 := transport_choice h0_1 h0_4 (except_or rule0_1 1 4 (by decide) (by decide))
  have f2_3 := transport_choice h0_2 h0_3 (except_or rule0_1 2 3 (by decide) (by decide))
  have f2_4 := transport_choice h0_2 h0_4 (except_or rule0_1 2 4 (by decide) (by decide))
  have f2_5 := transport_choice h0_3 h0_4 (except_or rule0_1 3 4 (by decide) (by decide))
  exact conflict1111 (r (P ++ [1])) (r (P ++ [1,1])) (r (P ++ [1,1,1])) (r (P ++ [1,1,1,1])) e0_1 f0 f1 f2_0 f2_1 f2_2 f2_3 f2_4 f2_5

private theorem conflict2222 (v2 v4 v6 v8 e0_2 : ℕ)
    (h0 : v2 ≠ v4)
    (h1 : v6 ≠ v8)
    (h2 : 1 = e0_2 ∨ 2 = e0_2 ∨ v2 = v4)
    (h3 : 1 = e0_2 ∨ 3 = e0_2 ∨ v2 = v6)
    (h4 : 1 = e0_2 ∨ 4 = e0_2 ∨ v2 = v8)
    (h5 : 2 = e0_2 ∨ 3 = e0_2 ∨ v4 = v6)
    (h6 : 2 = e0_2 ∨ 4 = e0_2 ∨ v4 = v8)
    (h7 : 3 = e0_2 ∨ 4 = e0_2 ∨ v6 = v8)
    : False := by omega

private theorem bad2222 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [2,2,2,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_2 : (r (P ++ [2])) = 0 + (r (Q0 ++ [2])) := by simp [Q0]
  have h0_4 : (r (P ++ [2,2])) = 0 + (r (Q0 ++ [2,2])) := by simp [Q0]
  have h0_6 : (r (P ++ [2,2,2])) = 0 + (r (Q0 ++ [2,2,2])) := by simp [Q0]
  have h0_8 : (r (P ++ [2,2,2,2])) = 0 + (r (Q0 ++ [2,2,2,2])) := by simp [Q0]
  have f0 : (r (P ++ [2])) ≠ (r (P ++ [2,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path1.2.1.symm
  have f1 : (r (P ++ [2,2,2])) ≠ (r (P ++ [2,2,2,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path3.2.1.symm
  obtain ⟨e0_2, rule0_2⟩ := L.except Q0 hQ0 2
  have f2_0 := transport_choice h0_2 h0_4 (except_or rule0_2 1 2 (by decide) (by decide))
  have f2_1 := transport_choice h0_2 h0_6 (except_or rule0_2 1 3 (by decide) (by decide))
  have f2_2 := transport_choice h0_2 h0_8 (except_or rule0_2 1 4 (by decide) (by decide))
  have f2_3 := transport_choice h0_4 h0_6 (except_or rule0_2 2 3 (by decide) (by decide))
  have f2_4 := transport_choice h0_4 h0_8 (except_or rule0_2 2 4 (by decide) (by decide))
  have f2_5 := transport_choice h0_6 h0_8 (except_or rule0_2 3 4 (by decide) (by decide))
  exact conflict2222 (r (P ++ [2])) (r (P ++ [2,2])) (r (P ++ [2,2,2])) (r (P ++ [2,2,2,2])) e0_2 f0 f1 f2_0 f2_1 f2_2 f2_3 f2_4 f2_5

private theorem conflict11122 (v5 v7 : ℕ)
    (h0 : v5 ≠ v7)
    (h1 : v5 = v7)
    : False := by omega

private theorem bad11122 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,1,1,2,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_5 : (r (P ++ [1,1,1,2])) = 0 + (r (Q0 ++ [1,1,1,2])) := by simp [Q0]
  have h0_7 : (r (P ++ [1,1,1,2,2])) = 0 + (r (Q0 ++ [1,1,1,2,2])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (1) 3 (by decide)
  have h1_5 : (r (P ++ [1,1,1,2])) = 1 + (r (Q1 ++ [1])) := transport_step h0_5 (show (r (Q0 ++ [1,1,1,2])) = 1 + (r (Q1 ++ [1])) from rule1 [2] (by decide))
  have h1_7 : (r (P ++ [1,1,1,2,2])) = 1 + (r (Q1 ++ [2])) := transport_step h0_7 (show (r (Q0 ++ [1,1,1,2,2])) = 1 + (r (Q1 ++ [2])) from rule1 [2,2] (by decide))
  have f0 : (r (P ++ [1,1,1,2])) ≠ (r (P ++ [1,1,1,2,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path4.2.1.symm
  have f1 := transport_eq h1_5 h1_7 (L.fresh Q1 hQ1 1 2 [] [] (lt_of_lt_of_le (by decide) bound1) (lt_of_lt_of_le (by decide) bound1) rfl)
  exact conflict11122 (r (P ++ [1,1,1,2])) (r (P ++ [1,1,1,2,2])) f0 f1

private theorem conflict12111 (v5 v6 : ℕ)
    (h0 : v5 ≠ v6)
    (h1 : v5 = v6)
    : False := by omega

private theorem bad12111 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,2,1,1,1]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_5 : (r (P ++ [1,2,1,1])) = 0 + (r (Q0 ++ [1,2,1,1])) := by simp [Q0]
  have h0_6 : (r (P ++ [1,2,1,1,1])) = 0 + (r (Q0 ++ [1,2,1,1,1])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (1) 1 (by decide)
  have h1_5 : (r (P ++ [1,2,1,1])) = 1 + (r (Q1 ++ [1,2])) := transport_step h0_5 (show (r (Q0 ++ [1,2,1,1])) = 1 + (r (Q1 ++ [1,2])) from rule1 [2,1,1] (by decide))
  have h1_6 : (r (P ++ [1,2,1,1,1])) = 1 + (r (Q1 ++ [1,3])) := transport_step h0_6 (show (r (Q0 ++ [1,2,1,1,1])) = 1 + (r (Q1 ++ [1,3])) from rule1 [2,1,1,1] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (1) 1 (by decide)
  have h2_5 : (r (P ++ [1,2,1,1])) = 2 + (r (Q2 ++ [1])) := transport_step h1_5 (show (r (Q1 ++ [1,2])) = 1 + (r (Q2 ++ [1])) from rule2 [2] (by decide))
  have h2_6 : (r (P ++ [1,2,1,1,1])) = 2 + (r (Q2 ++ [1])) := transport_step h1_6 (show (r (Q1 ++ [1,3])) = 1 + (r (Q2 ++ [1])) from rule2 [3] (by decide))
  have f0 : (r (P ++ [1,2,1,1])) ≠ (r (P ++ [1,2,1,1,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path4.2.1.symm
  have f1 := transport_eq h2_5 h2_6 rfl
  exact conflict12111 (r (P ++ [1,2,1,1])) (r (P ++ [1,2,1,1,1])) f0 f1

private theorem conflict12121 (v3 v4 v6 v7 e1_1 : ℕ)
    (h0 : v3 ≠ v4)
    (h1 : v6 ≠ v7)
    (h2 : 1 = e1_1 ∨ 2 = e1_1 ∨ v3 = v4)
    (h3 : 1 = e1_1 ∨ 3 = e1_1 ∨ v3 = v6)
    (h4 : 1 = e1_1 ∨ 4 = e1_1 ∨ v3 = v7)
    (h5 : 2 = e1_1 ∨ 3 = e1_1 ∨ v4 = v6)
    (h6 : 2 = e1_1 ∨ 4 = e1_1 ∨ v4 = v7)
    (h7 : 3 = e1_1 ∨ 4 = e1_1 ∨ v6 = v7)
    : False := by omega

private theorem bad12121 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,2,1,2,1]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_3 : (r (P ++ [1,2])) = 0 + (r (Q0 ++ [1,2])) := by simp [Q0]
  have h0_4 : (r (P ++ [1,2,1])) = 0 + (r (Q0 ++ [1,2,1])) := by simp [Q0]
  have h0_6 : (r (P ++ [1,2,1,2])) = 0 + (r (Q0 ++ [1,2,1,2])) := by simp [Q0]
  have h0_7 : (r (P ++ [1,2,1,2,1])) = 0 + (r (Q0 ++ [1,2,1,2,1])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (1) 1 (by decide)
  have h1_3 : (r (P ++ [1,2])) = 1 + (r (Q1 ++ [1])) := transport_step h0_3 (show (r (Q0 ++ [1,2])) = 1 + (r (Q1 ++ [1])) from rule1 [2] (by decide))
  have h1_4 : (r (P ++ [1,2,1])) = 1 + (r (Q1 ++ [1,1])) := transport_step h0_4 (show (r (Q0 ++ [1,2,1])) = 1 + (r (Q1 ++ [1,1])) from rule1 [2,1] (by decide))
  have h1_6 : (r (P ++ [1,2,1,2])) = 1 + (r (Q1 ++ [1,1,1])) := transport_step h0_6 (show (r (Q0 ++ [1,2,1,2])) = 1 + (r (Q1 ++ [1,1,1])) from rule1 [2,1,2] (by decide))
  have h1_7 : (r (P ++ [1,2,1,2,1])) = 1 + (r (Q1 ++ [1,1,1,1])) := transport_step h0_7 (show (r (Q0 ++ [1,2,1,2,1])) = 1 + (r (Q1 ++ [1,1,1,1])) from rule1 [2,1,2,1] (by decide))
  have f0 : (r (P ++ [1,2])) ≠ (r (P ++ [1,2,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path2.2.1.symm
  have f1 : (r (P ++ [1,2,1,2])) ≠ (r (P ++ [1,2,1,2,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path4.2.1.symm
  obtain ⟨e1_1, rule1_1⟩ := L.except Q1 hQ1 1
  have f2_0 := transport_choice h1_3 h1_4 (except_or rule1_1 1 2 (by decide) (by decide))
  have f2_1 := transport_choice h1_3 h1_6 (except_or rule1_1 1 3 (by decide) (by decide))
  have f2_2 := transport_choice h1_3 h1_7 (except_or rule1_1 1 4 (by decide) (by decide))
  have f2_3 := transport_choice h1_4 h1_6 (except_or rule1_1 2 3 (by decide) (by decide))
  have f2_4 := transport_choice h1_4 h1_7 (except_or rule1_1 2 4 (by decide) (by decide))
  have f2_5 := transport_choice h1_6 h1_7 (except_or rule1_1 3 4 (by decide) (by decide))
  exact conflict12121 (r (P ++ [1,2])) (r (P ++ [1,2,1])) (r (P ++ [1,2,1,2])) (r (P ++ [1,2,1,2,1])) e1_1 f0 f1 f2_0 f2_1 f2_2 f2_3 f2_4 f2_5

private theorem conflict21212 (v3 v5 v6 v8 e1_1 : ℕ)
    (h0 : v3 ≠ v5)
    (h1 : v6 ≠ v8)
    (h2 : 1 = e1_1 ∨ 2 = e1_1 ∨ v3 = v5)
    (h3 : 1 = e1_1 ∨ 3 = e1_1 ∨ v3 = v6)
    (h4 : 1 = e1_1 ∨ 4 = e1_1 ∨ v3 = v8)
    (h5 : 2 = e1_1 ∨ 3 = e1_1 ∨ v5 = v6)
    (h6 : 2 = e1_1 ∨ 4 = e1_1 ∨ v5 = v8)
    (h7 : 3 = e1_1 ∨ 4 = e1_1 ∨ v6 = v8)
    : False := by omega

private theorem bad21212 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [2,1,2,1,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_3 : (r (P ++ [2,1])) = 0 + (r (Q0 ++ [2,1])) := by simp [Q0]
  have h0_5 : (r (P ++ [2,1,2])) = 0 + (r (Q0 ++ [2,1,2])) := by simp [Q0]
  have h0_6 : (r (P ++ [2,1,2,1])) = 0 + (r (Q0 ++ [2,1,2,1])) := by simp [Q0]
  have h0_8 : (r (P ++ [2,1,2,1,2])) = 0 + (r (Q0 ++ [2,1,2,1,2])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (2) 1 (by decide)
  have h1_3 : (r (P ++ [2,1])) = 1 + (r (Q1 ++ [1])) := transport_step h0_3 (show (r (Q0 ++ [2,1])) = 1 + (r (Q1 ++ [1])) from rule1 [1] (by decide))
  have h1_5 : (r (P ++ [2,1,2])) = 1 + (r (Q1 ++ [1,1])) := transport_step h0_5 (show (r (Q0 ++ [2,1,2])) = 1 + (r (Q1 ++ [1,1])) from rule1 [1,2] (by decide))
  have h1_6 : (r (P ++ [2,1,2,1])) = 1 + (r (Q1 ++ [1,1,1])) := transport_step h0_6 (show (r (Q0 ++ [2,1,2,1])) = 1 + (r (Q1 ++ [1,1,1])) from rule1 [1,2,1] (by decide))
  have h1_8 : (r (P ++ [2,1,2,1,2])) = 1 + (r (Q1 ++ [1,1,1,1])) := transport_step h0_8 (show (r (Q0 ++ [2,1,2,1,2])) = 1 + (r (Q1 ++ [1,1,1,1])) from rule1 [1,2,1,2] (by decide))
  have f0 : (r (P ++ [2,1])) ≠ (r (P ++ [2,1,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path2.2.1.symm
  have f1 : (r (P ++ [2,1,2,1])) ≠ (r (P ++ [2,1,2,1,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path4.2.1.symm
  obtain ⟨e1_1, rule1_1⟩ := L.except Q1 hQ1 1
  have f2_0 := transport_choice h1_3 h1_5 (except_or rule1_1 1 2 (by decide) (by decide))
  have f2_1 := transport_choice h1_3 h1_6 (except_or rule1_1 1 3 (by decide) (by decide))
  have f2_2 := transport_choice h1_3 h1_8 (except_or rule1_1 1 4 (by decide) (by decide))
  have f2_3 := transport_choice h1_5 h1_6 (except_or rule1_1 2 3 (by decide) (by decide))
  have f2_4 := transport_choice h1_5 h1_8 (except_or rule1_1 2 4 (by decide) (by decide))
  have f2_5 := transport_choice h1_6 h1_8 (except_or rule1_1 3 4 (by decide) (by decide))
  exact conflict21212 (r (P ++ [2,1])) (r (P ++ [2,1,2])) (r (P ++ [2,1,2,1])) (r (P ++ [2,1,2,1,2])) e1_1 f0 f1 f2_0 f2_1 f2_2 f2_3 f2_4 f2_5

private theorem conflict21222 (v7 v9 : ℕ)
    (h0 : v7 ≠ v9)
    (h1 : v7 = v9)
    : False := by omega

private theorem bad21222 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [2,1,2,2,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_7 : (r (P ++ [2,1,2,2])) = 0 + (r (Q0 ++ [2,1,2,2])) := by simp [Q0]
  have h0_9 : (r (P ++ [2,1,2,2,2])) = 0 + (r (Q0 ++ [2,1,2,2,2])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (2) 1 (by decide)
  have h1_7 : (r (P ++ [2,1,2,2])) = 1 + (r (Q1 ++ [1,2])) := transport_step h0_7 (show (r (Q0 ++ [2,1,2,2])) = 1 + (r (Q1 ++ [1,2])) from rule1 [1,2,2] (by decide))
  have h1_9 : (r (P ++ [2,1,2,2,2])) = 1 + (r (Q1 ++ [1,3])) := transport_step h0_9 (show (r (Q0 ++ [2,1,2,2,2])) = 1 + (r (Q1 ++ [1,3])) from rule1 [1,2,2,2] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (1) 1 (by decide)
  have h2_7 : (r (P ++ [2,1,2,2])) = 2 + (r (Q2 ++ [1])) := transport_step h1_7 (show (r (Q1 ++ [1,2])) = 1 + (r (Q2 ++ [1])) from rule2 [2] (by decide))
  have h2_9 : (r (P ++ [2,1,2,2,2])) = 2 + (r (Q2 ++ [1])) := transport_step h1_9 (show (r (Q1 ++ [1,3])) = 1 + (r (Q2 ++ [1])) from rule2 [3] (by decide))
  have f0 : (r (P ++ [2,1,2,2])) ≠ (r (P ++ [2,1,2,2,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path4.2.1.symm
  have f1 := transport_eq h2_7 h2_9 rfl
  exact conflict21222 (r (P ++ [2,1,2,2])) (r (P ++ [2,1,2,2,2])) f0 f1

private theorem conflict22211 (v7 v8 : ℕ)
    (h0 : v7 ≠ v8)
    (h1 : v7 = v8)
    : False := by omega

private theorem bad22211 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [2,2,2,1,1]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_7 : (r (P ++ [2,2,2,1])) = 0 + (r (Q0 ++ [2,2,2,1])) := by simp [Q0]
  have h0_8 : (r (P ++ [2,2,2,1,1])) = 0 + (r (Q0 ++ [2,2,2,1,1])) := by simp [Q0]
  obtain ⟨Q3, hQ3, bound3, rule3⟩ := L.peel Q0 hQ0 (2) 3 (by decide)
  have h3_7 : (r (P ++ [2,2,2,1])) = 1 + (r (Q3 ++ [1])) := transport_step h0_7 (show (r (Q0 ++ [2,2,2,1])) = 1 + (r (Q3 ++ [1])) from rule3 [1] (by decide))
  have h3_8 : (r (P ++ [2,2,2,1,1])) = 1 + (r (Q3 ++ [2])) := transport_step h0_8 (show (r (Q0 ++ [2,2,2,1,1])) = 1 + (r (Q3 ++ [2])) from rule3 [1,1] (by decide))
  have f0 : (r (P ++ [2,2,2,1])) ≠ (r (P ++ [2,2,2,1,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path4.2.1.symm
  have f1 := transport_eq h3_7 h3_8 (L.fresh Q3 hQ3 1 2 [] [] (lt_of_lt_of_le (by decide) bound3) (lt_of_lt_of_le (by decide) bound3) rfl)
  exact conflict22211 (r (P ++ [2,2,2,1])) (r (P ++ [2,2,2,1,1])) f0 f1

private theorem conflict122112 (v6 v7 v8 : ℕ)
    (h0 : v6 ≠ v7)
    (h1 : v7 = v8)
    (h2 : v6 = v8)
    : False := by omega

private theorem bad122112 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,2,2,1,1,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_6 : (r (P ++ [1,2,2,1])) = 0 + (r (Q0 ++ [1,2,2,1])) := by simp [Q0]
  have h0_8 : (r (P ++ [1,2,2,1,1,1])) = 0 + (r (Q0 ++ [1,2,2,1,1,1])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (1) 1 (by decide)
  have h1_6 : (r (P ++ [1,2,2,1])) = 1 + (r (Q1 ++ [2,1])) := transport_step h0_6 (show (r (Q0 ++ [1,2,2,1])) = 1 + (r (Q1 ++ [2,1])) from rule1 [2,2,1] (by decide))
  have h1_8 : (r (P ++ [1,2,2,1,1,1])) = 1 + (r (Q1 ++ [2,3])) := transport_step h0_8 (show (r (Q0 ++ [1,2,2,1,1,1])) = 1 + (r (Q1 ++ [2,3])) from rule1 [2,2,1,1,1] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (2) 1 (by decide)
  have h2_6 : (r (P ++ [1,2,2,1])) = 2 + (r (Q2 ++ [1])) := transport_step h1_6 (show (r (Q1 ++ [2,1])) = 1 + (r (Q2 ++ [1])) from rule2 [1] (by decide))
  have h2_8 : (r (P ++ [1,2,2,1,1,1])) = 2 + (r (Q2 ++ [1])) := transport_step h1_8 (show (r (Q1 ++ [2,3])) = 1 + (r (Q2 ++ [1])) from rule2 [3] (by decide))
  have f0 : (r (P ++ [1,2,2,1])) ≠ (r (P ++ [1,2,2,1,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path4.2.1.symm
  have f1 : (r (P ++ [1,2,2,1,1])) = (r (P ++ [1,2,2,1,1,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using (path5.2.2.1 rfl).symm
  have f2 := transport_eq h2_6 h2_8 rfl
  exact conflict122112 (r (P ++ [1,2,2,1])) (r (P ++ [1,2,2,1,1])) (r (P ++ [1,2,2,1,1,1])) f0 f1 f2

private theorem conflict1211212 (v8 v10 : ℕ)
    (h0 : v8 ≠ v10)
    (h1 : v8 = v10)
    : False := by omega

private theorem bad1211212 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,2,1,1,2,1,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_8 : (r (P ++ [1,2,1,1,2,1])) = 0 + (r (Q0 ++ [1,2,1,1,2,1])) := by simp [Q0]
  have h0_10 : (r (P ++ [1,2,1,1,2,1,2])) = 0 + (r (Q0 ++ [1,2,1,1,2,1,2])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (1) 1 (by decide)
  have h1_8 : (r (P ++ [1,2,1,1,2,1])) = 1 + (r (Q1 ++ [1,2,1,1])) := transport_step h0_8 (show (r (Q0 ++ [1,2,1,1,2,1])) = 1 + (r (Q1 ++ [1,2,1,1])) from rule1 [2,1,1,2,1] (by decide))
  have h1_10 : (r (P ++ [1,2,1,1,2,1,2])) = 1 + (r (Q1 ++ [1,2,1,1,1])) := transport_step h0_10 (show (r (Q0 ++ [1,2,1,1,2,1,2])) = 1 + (r (Q1 ++ [1,2,1,1,1])) from rule1 [2,1,1,2,1,2] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (1) 1 (by decide)
  have h2_8 : (r (P ++ [1,2,1,1,2,1])) = 2 + (r (Q2 ++ [1,2])) := transport_step h1_8 (show (r (Q1 ++ [1,2,1,1])) = 1 + (r (Q2 ++ [1,2])) from rule2 [2,1,1] (by decide))
  have h2_10 : (r (P ++ [1,2,1,1,2,1,2])) = 2 + (r (Q2 ++ [1,3])) := transport_step h1_10 (show (r (Q1 ++ [1,2,1,1,1])) = 1 + (r (Q2 ++ [1,3])) from rule2 [2,1,1,1] (by decide))
  obtain ⟨Q3, hQ3, bound3, rule3⟩ := L.peel Q2 hQ2 (1) 1 (by decide)
  have h3_8 : (r (P ++ [1,2,1,1,2,1])) = 3 + (r (Q3 ++ [1])) := transport_step h2_8 (show (r (Q2 ++ [1,2])) = 1 + (r (Q3 ++ [1])) from rule3 [2] (by decide))
  have h3_10 : (r (P ++ [1,2,1,1,2,1,2])) = 3 + (r (Q3 ++ [1])) := transport_step h2_10 (show (r (Q2 ++ [1,3])) = 1 + (r (Q3 ++ [1])) from rule3 [3] (by decide))
  have f0 : (r (P ++ [1,2,1,1,2,1])) ≠ (r (P ++ [1,2,1,1,2,1,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path6.2.1.symm
  have f1 := transport_eq h3_8 h3_10 rfl
  exact conflict1211212 (r (P ++ [1,2,1,1,2,1])) (r (P ++ [1,2,1,1,2,1,2])) f0 f1

private theorem conflict2122121 (v10 v11 : ℕ)
    (h0 : v10 ≠ v11)
    (h1 : v10 = v11)
    : False := by omega

private theorem bad2122121 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [2,1,2,2,1,2,1]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_10 : (r (P ++ [2,1,2,2,1,2])) = 0 + (r (Q0 ++ [2,1,2,2,1,2])) := by simp [Q0]
  have h0_11 : (r (P ++ [2,1,2,2,1,2,1])) = 0 + (r (Q0 ++ [2,1,2,2,1,2,1])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (2) 1 (by decide)
  have h1_10 : (r (P ++ [2,1,2,2,1,2])) = 1 + (r (Q1 ++ [1,2,1,1])) := transport_step h0_10 (show (r (Q0 ++ [2,1,2,2,1,2])) = 1 + (r (Q1 ++ [1,2,1,1])) from rule1 [1,2,2,1,2] (by decide))
  have h1_11 : (r (P ++ [2,1,2,2,1,2,1])) = 1 + (r (Q1 ++ [1,2,1,1,1])) := transport_step h0_11 (show (r (Q0 ++ [2,1,2,2,1,2,1])) = 1 + (r (Q1 ++ [1,2,1,1,1])) from rule1 [1,2,2,1,2,1] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (1) 1 (by decide)
  have h2_10 : (r (P ++ [2,1,2,2,1,2])) = 2 + (r (Q2 ++ [1,2])) := transport_step h1_10 (show (r (Q1 ++ [1,2,1,1])) = 1 + (r (Q2 ++ [1,2])) from rule2 [2,1,1] (by decide))
  have h2_11 : (r (P ++ [2,1,2,2,1,2,1])) = 2 + (r (Q2 ++ [1,3])) := transport_step h1_11 (show (r (Q1 ++ [1,2,1,1,1])) = 1 + (r (Q2 ++ [1,3])) from rule2 [2,1,1,1] (by decide))
  obtain ⟨Q3, hQ3, bound3, rule3⟩ := L.peel Q2 hQ2 (1) 1 (by decide)
  have h3_10 : (r (P ++ [2,1,2,2,1,2])) = 3 + (r (Q3 ++ [1])) := transport_step h2_10 (show (r (Q2 ++ [1,2])) = 1 + (r (Q3 ++ [1])) from rule3 [2] (by decide))
  have h3_11 : (r (P ++ [2,1,2,2,1,2,1])) = 3 + (r (Q3 ++ [1])) := transport_step h2_11 (show (r (Q2 ++ [1,3])) = 1 + (r (Q3 ++ [1])) from rule3 [3] (by decide))
  have f0 : (r (P ++ [2,1,2,2,1,2])) ≠ (r (P ++ [2,1,2,2,1,2,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path6.2.1.symm
  have f1 := transport_eq h3_10 h3_11 rfl
  exact conflict2122121 (r (P ++ [2,1,2,2,1,2])) (r (P ++ [2,1,2,2,1,2,1])) f0 f1

private theorem conflict12112112 (v5 v7 v9 v11 e2_1 : ℕ)
    (h0 : v5 ≠ v7)
    (h1 : v9 ≠ v11)
    (h2 : 1 = e2_1 ∨ 2 = e2_1 ∨ v5 = v7)
    (h3 : 1 = e2_1 ∨ 3 = e2_1 ∨ v5 = v9)
    (h4 : 1 = e2_1 ∨ 4 = e2_1 ∨ v5 = v11)
    (h5 : 2 = e2_1 ∨ 3 = e2_1 ∨ v7 = v9)
    (h6 : 2 = e2_1 ∨ 4 = e2_1 ∨ v7 = v11)
    (h7 : 3 = e2_1 ∨ 4 = e2_1 ∨ v9 = v11)
    : False := by omega

private theorem bad12112112 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,2,1,1,2,1,1,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  have path7 := path6.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_5 : (r (P ++ [1,2,1,1])) = 0 + (r (Q0 ++ [1,2,1,1])) := by simp [Q0]
  have h0_7 : (r (P ++ [1,2,1,1,2])) = 0 + (r (Q0 ++ [1,2,1,1,2])) := by simp [Q0]
  have h0_9 : (r (P ++ [1,2,1,1,2,1,1])) = 0 + (r (Q0 ++ [1,2,1,1,2,1,1])) := by simp [Q0]
  have h0_11 : (r (P ++ [1,2,1,1,2,1,1,2])) = 0 + (r (Q0 ++ [1,2,1,1,2,1,1,2])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (1) 1 (by decide)
  have h1_5 : (r (P ++ [1,2,1,1])) = 1 + (r (Q1 ++ [1,2])) := transport_step h0_5 (show (r (Q0 ++ [1,2,1,1])) = 1 + (r (Q1 ++ [1,2])) from rule1 [2,1,1] (by decide))
  have h1_7 : (r (P ++ [1,2,1,1,2])) = 1 + (r (Q1 ++ [1,2,1])) := transport_step h0_7 (show (r (Q0 ++ [1,2,1,1,2])) = 1 + (r (Q1 ++ [1,2,1])) from rule1 [2,1,1,2] (by decide))
  have h1_9 : (r (P ++ [1,2,1,1,2,1,1])) = 1 + (r (Q1 ++ [1,2,1,2])) := transport_step h0_9 (show (r (Q0 ++ [1,2,1,1,2,1,1])) = 1 + (r (Q1 ++ [1,2,1,2])) from rule1 [2,1,1,2,1,1] (by decide))
  have h1_11 : (r (P ++ [1,2,1,1,2,1,1,2])) = 1 + (r (Q1 ++ [1,2,1,2,1])) := transport_step h0_11 (show (r (Q0 ++ [1,2,1,1,2,1,1,2])) = 1 + (r (Q1 ++ [1,2,1,2,1])) from rule1 [2,1,1,2,1,1,2] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (1) 1 (by decide)
  have h2_5 : (r (P ++ [1,2,1,1])) = 2 + (r (Q2 ++ [1])) := transport_step h1_5 (show (r (Q1 ++ [1,2])) = 1 + (r (Q2 ++ [1])) from rule2 [2] (by decide))
  have h2_7 : (r (P ++ [1,2,1,1,2])) = 2 + (r (Q2 ++ [1,1])) := transport_step h1_7 (show (r (Q1 ++ [1,2,1])) = 1 + (r (Q2 ++ [1,1])) from rule2 [2,1] (by decide))
  have h2_9 : (r (P ++ [1,2,1,1,2,1,1])) = 2 + (r (Q2 ++ [1,1,1])) := transport_step h1_9 (show (r (Q1 ++ [1,2,1,2])) = 1 + (r (Q2 ++ [1,1,1])) from rule2 [2,1,2] (by decide))
  have h2_11 : (r (P ++ [1,2,1,1,2,1,1,2])) = 2 + (r (Q2 ++ [1,1,1,1])) := transport_step h1_11 (show (r (Q1 ++ [1,2,1,2,1])) = 1 + (r (Q2 ++ [1,1,1,1])) from rule2 [2,1,2,1] (by decide))
  have f0 : (r (P ++ [1,2,1,1])) ≠ (r (P ++ [1,2,1,1,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path4.2.1.symm
  have f1 : (r (P ++ [1,2,1,1,2,1,1])) ≠ (r (P ++ [1,2,1,1,2,1,1,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path7.2.1.symm
  obtain ⟨e2_1, rule2_1⟩ := L.except Q2 hQ2 1
  have f2_0 := transport_choice h2_5 h2_7 (except_or rule2_1 1 2 (by decide) (by decide))
  have f2_1 := transport_choice h2_5 h2_9 (except_or rule2_1 1 3 (by decide) (by decide))
  have f2_2 := transport_choice h2_5 h2_11 (except_or rule2_1 1 4 (by decide) (by decide))
  have f2_3 := transport_choice h2_7 h2_9 (except_or rule2_1 2 3 (by decide) (by decide))
  have f2_4 := transport_choice h2_7 h2_11 (except_or rule2_1 2 4 (by decide) (by decide))
  have f2_5 := transport_choice h2_9 h2_11 (except_or rule2_1 3 4 (by decide) (by decide))
  exact conflict12112112 (r (P ++ [1,2,1,1])) (r (P ++ [1,2,1,1,2])) (r (P ++ [1,2,1,1,2,1,1])) (r (P ++ [1,2,1,1,2,1,1,2])) e2_1 f0 f1 f2_0 f2_1 f2_2 f2_3 f2_4 f2_5

private theorem conflict21221221 (v7 v8 v12 v13 e2_1 : ℕ)
    (h0 : v7 ≠ v8)
    (h1 : v12 ≠ v13)
    (h2 : 1 = e2_1 ∨ 2 = e2_1 ∨ v7 = v8)
    (h3 : 1 = e2_1 ∨ 3 = e2_1 ∨ v7 = v12)
    (h4 : 1 = e2_1 ∨ 4 = e2_1 ∨ v7 = v13)
    (h5 : 2 = e2_1 ∨ 3 = e2_1 ∨ v8 = v12)
    (h6 : 2 = e2_1 ∨ 4 = e2_1 ∨ v8 = v13)
    (h7 : 3 = e2_1 ∨ 4 = e2_1 ∨ v12 = v13)
    : False := by omega

private theorem bad21221221 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [2,1,2,2,1,2,2,1]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  have path7 := path6.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_7 : (r (P ++ [2,1,2,2])) = 0 + (r (Q0 ++ [2,1,2,2])) := by simp [Q0]
  have h0_8 : (r (P ++ [2,1,2,2,1])) = 0 + (r (Q0 ++ [2,1,2,2,1])) := by simp [Q0]
  have h0_12 : (r (P ++ [2,1,2,2,1,2,2])) = 0 + (r (Q0 ++ [2,1,2,2,1,2,2])) := by simp [Q0]
  have h0_13 : (r (P ++ [2,1,2,2,1,2,2,1])) = 0 + (r (Q0 ++ [2,1,2,2,1,2,2,1])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (2) 1 (by decide)
  have h1_7 : (r (P ++ [2,1,2,2])) = 1 + (r (Q1 ++ [1,2])) := transport_step h0_7 (show (r (Q0 ++ [2,1,2,2])) = 1 + (r (Q1 ++ [1,2])) from rule1 [1,2,2] (by decide))
  have h1_8 : (r (P ++ [2,1,2,2,1])) = 1 + (r (Q1 ++ [1,2,1])) := transport_step h0_8 (show (r (Q0 ++ [2,1,2,2,1])) = 1 + (r (Q1 ++ [1,2,1])) from rule1 [1,2,2,1] (by decide))
  have h1_12 : (r (P ++ [2,1,2,2,1,2,2])) = 1 + (r (Q1 ++ [1,2,1,2])) := transport_step h0_12 (show (r (Q0 ++ [2,1,2,2,1,2,2])) = 1 + (r (Q1 ++ [1,2,1,2])) from rule1 [1,2,2,1,2,2] (by decide))
  have h1_13 : (r (P ++ [2,1,2,2,1,2,2,1])) = 1 + (r (Q1 ++ [1,2,1,2,1])) := transport_step h0_13 (show (r (Q0 ++ [2,1,2,2,1,2,2,1])) = 1 + (r (Q1 ++ [1,2,1,2,1])) from rule1 [1,2,2,1,2,2,1] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (1) 1 (by decide)
  have h2_7 : (r (P ++ [2,1,2,2])) = 2 + (r (Q2 ++ [1])) := transport_step h1_7 (show (r (Q1 ++ [1,2])) = 1 + (r (Q2 ++ [1])) from rule2 [2] (by decide))
  have h2_8 : (r (P ++ [2,1,2,2,1])) = 2 + (r (Q2 ++ [1,1])) := transport_step h1_8 (show (r (Q1 ++ [1,2,1])) = 1 + (r (Q2 ++ [1,1])) from rule2 [2,1] (by decide))
  have h2_12 : (r (P ++ [2,1,2,2,1,2,2])) = 2 + (r (Q2 ++ [1,1,1])) := transport_step h1_12 (show (r (Q1 ++ [1,2,1,2])) = 1 + (r (Q2 ++ [1,1,1])) from rule2 [2,1,2] (by decide))
  have h2_13 : (r (P ++ [2,1,2,2,1,2,2,1])) = 2 + (r (Q2 ++ [1,1,1,1])) := transport_step h1_13 (show (r (Q1 ++ [1,2,1,2,1])) = 1 + (r (Q2 ++ [1,1,1,1])) from rule2 [2,1,2,1] (by decide))
  have f0 : (r (P ++ [2,1,2,2])) ≠ (r (P ++ [2,1,2,2,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path4.2.1.symm
  have f1 : (r (P ++ [2,1,2,2,1,2,2])) ≠ (r (P ++ [2,1,2,2,1,2,2,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path7.2.1.symm
  obtain ⟨e2_1, rule2_1⟩ := L.except Q2 hQ2 1
  have f2_0 := transport_choice h2_7 h2_8 (except_or rule2_1 1 2 (by decide) (by decide))
  have f2_1 := transport_choice h2_7 h2_12 (except_or rule2_1 1 3 (by decide) (by decide))
  have f2_2 := transport_choice h2_7 h2_13 (except_or rule2_1 1 4 (by decide) (by decide))
  have f2_3 := transport_choice h2_8 h2_12 (except_or rule2_1 2 3 (by decide) (by decide))
  have f2_4 := transport_choice h2_8 h2_13 (except_or rule2_1 2 4 (by decide) (by decide))
  have f2_5 := transport_choice h2_12 h2_13 (except_or rule2_1 3 4 (by decide) (by decide))
  exact conflict21221221 (r (P ++ [2,1,2,2])) (r (P ++ [2,1,2,2,1])) (r (P ++ [2,1,2,2,1,2,2])) (r (P ++ [2,1,2,2,1,2,2,1])) e2_1 f0 f1 f2_0 f2_1 f2_2 f2_3 f2_4 f2_5

private theorem conflict121122122 (v10 v12 v13 : ℕ)
    (h0 : v10 ≠ v12)
    (h1 : v12 = v13)
    (h2 : v10 = v13)
    : False := by omega

private theorem bad121122122 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,2,1,1,2,2,1,2,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  have path7 := path6.2.2.2
  have path8 := path7.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_10 : (r (P ++ [1,2,1,1,2,2,1])) = 0 + (r (Q0 ++ [1,2,1,1,2,2,1])) := by simp [Q0]
  have h0_13 : (r (P ++ [1,2,1,1,2,2,1,2,1])) = 0 + (r (Q0 ++ [1,2,1,1,2,2,1,2,1])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (1) 1 (by decide)
  have h1_10 : (r (P ++ [1,2,1,1,2,2,1])) = 1 + (r (Q1 ++ [1,2,2,1])) := transport_step h0_10 (show (r (Q0 ++ [1,2,1,1,2,2,1])) = 1 + (r (Q1 ++ [1,2,2,1])) from rule1 [2,1,1,2,2,1] (by decide))
  have h1_13 : (r (P ++ [1,2,1,1,2,2,1,2,1])) = 1 + (r (Q1 ++ [1,2,2,1,1,1])) := transport_step h0_13 (show (r (Q0 ++ [1,2,1,1,2,2,1,2,1])) = 1 + (r (Q1 ++ [1,2,2,1,1,1])) from rule1 [2,1,1,2,2,1,2,1] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (1) 1 (by decide)
  have h2_10 : (r (P ++ [1,2,1,1,2,2,1])) = 2 + (r (Q2 ++ [2,1])) := transport_step h1_10 (show (r (Q1 ++ [1,2,2,1])) = 1 + (r (Q2 ++ [2,1])) from rule2 [2,2,1] (by decide))
  have h2_13 : (r (P ++ [1,2,1,1,2,2,1,2,1])) = 2 + (r (Q2 ++ [2,3])) := transport_step h1_13 (show (r (Q1 ++ [1,2,2,1,1,1])) = 1 + (r (Q2 ++ [2,3])) from rule2 [2,2,1,1,1] (by decide))
  obtain ⟨Q4, hQ4, bound4, rule4⟩ := L.peel Q2 hQ2 (2) 1 (by decide)
  have h4_10 : (r (P ++ [1,2,1,1,2,2,1])) = 3 + (r (Q4 ++ [1])) := transport_step h2_10 (show (r (Q2 ++ [2,1])) = 1 + (r (Q4 ++ [1])) from rule4 [1] (by decide))
  have h4_13 : (r (P ++ [1,2,1,1,2,2,1,2,1])) = 3 + (r (Q4 ++ [1])) := transport_step h2_13 (show (r (Q2 ++ [2,3])) = 1 + (r (Q4 ++ [1])) from rule4 [3] (by decide))
  have f0 : (r (P ++ [1,2,1,1,2,2,1])) ≠ (r (P ++ [1,2,1,1,2,2,1,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path7.2.1.symm
  have f1 : (r (P ++ [1,2,1,1,2,2,1,2])) = (r (P ++ [1,2,1,1,2,2,1,2,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using (path8.2.2.1 rfl).symm
  have f2 := transport_eq h4_10 h4_13 rfl
  exact conflict121122122 (r (P ++ [1,2,1,1,2,2,1])) (r (P ++ [1,2,1,1,2,2,1,2])) (r (P ++ [1,2,1,1,2,2,1,2,1])) f0 f1 f2

private theorem conflict122111212 (v11 v13 : ℕ)
    (h0 : v11 ≠ v13)
    (h1 : v11 = v13)
    : False := by omega

private theorem bad122111212 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,2,2,1,1,1,2,1,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  have path7 := path6.2.2.2
  have path8 := path7.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_11 : (r (P ++ [1,2,2,1,1,1,2,1])) = 0 + (r (Q0 ++ [1,2,2,1,1,1,2,1])) := by simp [Q0]
  have h0_13 : (r (P ++ [1,2,2,1,1,1,2,1,2])) = 0 + (r (Q0 ++ [1,2,2,1,1,1,2,1,2])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (1) 1 (by decide)
  have h1_11 : (r (P ++ [1,2,2,1,1,1,2,1])) = 1 + (r (Q1 ++ [2,3,1,1])) := transport_step h0_11 (show (r (Q0 ++ [1,2,2,1,1,1,2,1])) = 1 + (r (Q1 ++ [2,3,1,1])) from rule1 [2,2,1,1,1,2,1] (by decide))
  have h1_13 : (r (P ++ [1,2,2,1,1,1,2,1,2])) = 1 + (r (Q1 ++ [2,3,1,1,1])) := transport_step h0_13 (show (r (Q0 ++ [1,2,2,1,1,1,2,1,2])) = 1 + (r (Q1 ++ [2,3,1,1,1])) from rule1 [2,2,1,1,1,2,1,2] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (2) 1 (by decide)
  have h2_11 : (r (P ++ [1,2,2,1,1,1,2,1])) = 2 + (r (Q2 ++ [1,2])) := transport_step h1_11 (show (r (Q1 ++ [2,3,1,1])) = 1 + (r (Q2 ++ [1,2])) from rule2 [3,1,1] (by decide))
  have h2_13 : (r (P ++ [1,2,2,1,1,1,2,1,2])) = 2 + (r (Q2 ++ [1,3])) := transport_step h1_13 (show (r (Q1 ++ [2,3,1,1,1])) = 1 + (r (Q2 ++ [1,3])) from rule2 [3,1,1,1] (by decide))
  obtain ⟨Q3, hQ3, bound3, rule3⟩ := L.peel Q2 hQ2 (1) 1 (by decide)
  have h3_11 : (r (P ++ [1,2,2,1,1,1,2,1])) = 3 + (r (Q3 ++ [1])) := transport_step h2_11 (show (r (Q2 ++ [1,2])) = 1 + (r (Q3 ++ [1])) from rule3 [2] (by decide))
  have h3_13 : (r (P ++ [1,2,2,1,1,1,2,1,2])) = 3 + (r (Q3 ++ [1])) := transport_step h2_13 (show (r (Q2 ++ [1,3])) = 1 + (r (Q3 ++ [1])) from rule3 [3] (by decide))
  have f0 : (r (P ++ [1,2,2,1,1,1,2,1])) ≠ (r (P ++ [1,2,2,1,1,1,2,1,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path8.2.1.symm
  have f1 := transport_eq h3_11 h3_13 rfl
  exact conflict122111212 (r (P ++ [1,2,2,1,1,1,2,1])) (r (P ++ [1,2,2,1,1,1,2,1,2])) f0 f1

private theorem conflict211222121 (v13 v14 : ℕ)
    (h0 : v13 ≠ v14)
    (h1 : v13 = v14)
    : False := by omega

private theorem bad211222121 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [2,1,1,2,2,2,1,2,1]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  have path7 := path6.2.2.2
  have path8 := path7.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_13 : (r (P ++ [2,1,1,2,2,2,1,2])) = 0 + (r (Q0 ++ [2,1,1,2,2,2,1,2])) := by simp [Q0]
  have h0_14 : (r (P ++ [2,1,1,2,2,2,1,2,1])) = 0 + (r (Q0 ++ [2,1,1,2,2,2,1,2,1])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (2) 1 (by decide)
  have h1_13 : (r (P ++ [2,1,1,2,2,2,1,2])) = 1 + (r (Q1 ++ [2,3,1,1])) := transport_step h0_13 (show (r (Q0 ++ [2,1,1,2,2,2,1,2])) = 1 + (r (Q1 ++ [2,3,1,1])) from rule1 [1,1,2,2,2,1,2] (by decide))
  have h1_14 : (r (P ++ [2,1,1,2,2,2,1,2,1])) = 1 + (r (Q1 ++ [2,3,1,1,1])) := transport_step h0_14 (show (r (Q0 ++ [2,1,1,2,2,2,1,2,1])) = 1 + (r (Q1 ++ [2,3,1,1,1])) from rule1 [1,1,2,2,2,1,2,1] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (2) 1 (by decide)
  have h2_13 : (r (P ++ [2,1,1,2,2,2,1,2])) = 2 + (r (Q2 ++ [1,2])) := transport_step h1_13 (show (r (Q1 ++ [2,3,1,1])) = 1 + (r (Q2 ++ [1,2])) from rule2 [3,1,1] (by decide))
  have h2_14 : (r (P ++ [2,1,1,2,2,2,1,2,1])) = 2 + (r (Q2 ++ [1,3])) := transport_step h1_14 (show (r (Q1 ++ [2,3,1,1,1])) = 1 + (r (Q2 ++ [1,3])) from rule2 [3,1,1,1] (by decide))
  obtain ⟨Q3, hQ3, bound3, rule3⟩ := L.peel Q2 hQ2 (1) 1 (by decide)
  have h3_13 : (r (P ++ [2,1,1,2,2,2,1,2])) = 3 + (r (Q3 ++ [1])) := transport_step h2_13 (show (r (Q2 ++ [1,2])) = 1 + (r (Q3 ++ [1])) from rule3 [2] (by decide))
  have h3_14 : (r (P ++ [2,1,1,2,2,2,1,2,1])) = 3 + (r (Q3 ++ [1])) := transport_step h2_14 (show (r (Q2 ++ [1,3])) = 1 + (r (Q3 ++ [1])) from rule3 [3] (by decide))
  have f0 : (r (P ++ [2,1,1,2,2,2,1,2])) ≠ (r (P ++ [2,1,1,2,2,2,1,2,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path8.2.1.symm
  have f1 := transport_eq h3_13 h3_14 rfl
  exact conflict211222121 (r (P ++ [2,1,1,2,2,2,1,2])) (r (P ++ [2,1,1,2,2,2,1,2,1])) f0 f1

private theorem conflict1221112112 (v6 v8 v10 v12 v14 e2_1 : ℕ)
    (h0 : v8 ≠ v10)
    (h1 : v12 ≠ v14)
    (h2 : v6 = v8)
    (h3 : 1 = e2_1 ∨ 2 = e2_1 ∨ v6 = v10)
    (h4 : 1 = e2_1 ∨ 3 = e2_1 ∨ v6 = v12)
    (h5 : 1 = e2_1 ∨ 4 = e2_1 ∨ v6 = v14)
    (h6 : 2 = e2_1 ∨ 3 = e2_1 ∨ v10 = v12)
    (h7 : 2 = e2_1 ∨ 4 = e2_1 ∨ v10 = v14)
    (h8 : 3 = e2_1 ∨ 4 = e2_1 ∨ v12 = v14)
    : False := by omega

private theorem bad1221112112 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,2,2,1,1,1,2,1,1,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  have path7 := path6.2.2.2
  have path8 := path7.2.2.2
  have path9 := path8.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_6 : (r (P ++ [1,2,2,1])) = 0 + (r (Q0 ++ [1,2,2,1])) := by simp [Q0]
  have h0_8 : (r (P ++ [1,2,2,1,1,1])) = 0 + (r (Q0 ++ [1,2,2,1,1,1])) := by simp [Q0]
  have h0_10 : (r (P ++ [1,2,2,1,1,1,2])) = 0 + (r (Q0 ++ [1,2,2,1,1,1,2])) := by simp [Q0]
  have h0_12 : (r (P ++ [1,2,2,1,1,1,2,1,1])) = 0 + (r (Q0 ++ [1,2,2,1,1,1,2,1,1])) := by simp [Q0]
  have h0_14 : (r (P ++ [1,2,2,1,1,1,2,1,1,2])) = 0 + (r (Q0 ++ [1,2,2,1,1,1,2,1,1,2])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (1) 1 (by decide)
  have h1_6 : (r (P ++ [1,2,2,1])) = 1 + (r (Q1 ++ [2,1])) := transport_step h0_6 (show (r (Q0 ++ [1,2,2,1])) = 1 + (r (Q1 ++ [2,1])) from rule1 [2,2,1] (by decide))
  have h1_8 : (r (P ++ [1,2,2,1,1,1])) = 1 + (r (Q1 ++ [2,3])) := transport_step h0_8 (show (r (Q0 ++ [1,2,2,1,1,1])) = 1 + (r (Q1 ++ [2,3])) from rule1 [2,2,1,1,1] (by decide))
  have h1_10 : (r (P ++ [1,2,2,1,1,1,2])) = 1 + (r (Q1 ++ [2,3,1])) := transport_step h0_10 (show (r (Q0 ++ [1,2,2,1,1,1,2])) = 1 + (r (Q1 ++ [2,3,1])) from rule1 [2,2,1,1,1,2] (by decide))
  have h1_12 : (r (P ++ [1,2,2,1,1,1,2,1,1])) = 1 + (r (Q1 ++ [2,3,1,2])) := transport_step h0_12 (show (r (Q0 ++ [1,2,2,1,1,1,2,1,1])) = 1 + (r (Q1 ++ [2,3,1,2])) from rule1 [2,2,1,1,1,2,1,1] (by decide))
  have h1_14 : (r (P ++ [1,2,2,1,1,1,2,1,1,2])) = 1 + (r (Q1 ++ [2,3,1,2,1])) := transport_step h0_14 (show (r (Q0 ++ [1,2,2,1,1,1,2,1,1,2])) = 1 + (r (Q1 ++ [2,3,1,2,1])) from rule1 [2,2,1,1,1,2,1,1,2] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (2) 1 (by decide)
  have h2_6 : (r (P ++ [1,2,2,1])) = 2 + (r (Q2 ++ [1])) := transport_step h1_6 (show (r (Q1 ++ [2,1])) = 1 + (r (Q2 ++ [1])) from rule2 [1] (by decide))
  have h2_8 : (r (P ++ [1,2,2,1,1,1])) = 2 + (r (Q2 ++ [1])) := transport_step h1_8 (show (r (Q1 ++ [2,3])) = 1 + (r (Q2 ++ [1])) from rule2 [3] (by decide))
  have h2_10 : (r (P ++ [1,2,2,1,1,1,2])) = 2 + (r (Q2 ++ [1,1])) := transport_step h1_10 (show (r (Q1 ++ [2,3,1])) = 1 + (r (Q2 ++ [1,1])) from rule2 [3,1] (by decide))
  have h2_12 : (r (P ++ [1,2,2,1,1,1,2,1,1])) = 2 + (r (Q2 ++ [1,1,1])) := transport_step h1_12 (show (r (Q1 ++ [2,3,1,2])) = 1 + (r (Q2 ++ [1,1,1])) from rule2 [3,1,2] (by decide))
  have h2_14 : (r (P ++ [1,2,2,1,1,1,2,1,1,2])) = 2 + (r (Q2 ++ [1,1,1,1])) := transport_step h1_14 (show (r (Q1 ++ [2,3,1,2,1])) = 1 + (r (Q2 ++ [1,1,1,1])) from rule2 [3,1,2,1] (by decide))
  have f0 : (r (P ++ [1,2,2,1,1,1])) ≠ (r (P ++ [1,2,2,1,1,1,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path6.2.1.symm
  have f1 : (r (P ++ [1,2,2,1,1,1,2,1,1])) ≠ (r (P ++ [1,2,2,1,1,1,2,1,1,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path9.2.1.symm
  have f2 := transport_eq h2_6 h2_8 rfl
  obtain ⟨e2_1, rule2_1⟩ := L.except Q2 hQ2 1
  have f3_0 := transport_choice h2_6 h2_10 (except_or rule2_1 1 2 (by decide) (by decide))
  have f3_1 := transport_choice h2_6 h2_12 (except_or rule2_1 1 3 (by decide) (by decide))
  have f3_2 := transport_choice h2_6 h2_14 (except_or rule2_1 1 4 (by decide) (by decide))
  have f3_3 := transport_choice h2_10 h2_12 (except_or rule2_1 2 3 (by decide) (by decide))
  have f3_4 := transport_choice h2_10 h2_14 (except_or rule2_1 2 4 (by decide) (by decide))
  have f3_5 := transport_choice h2_12 h2_14 (except_or rule2_1 3 4 (by decide) (by decide))
  exact conflict1221112112 (r (P ++ [1,2,2,1])) (r (P ++ [1,2,2,1,1,1])) (r (P ++ [1,2,2,1,1,1,2])) (r (P ++ [1,2,2,1,1,1,2,1,1])) (r (P ++ [1,2,2,1,1,1,2,1,1,2])) e2_1 f0 f1 f2 f3_0 f3_1 f3_2 f3_3 f3_4 f3_5

private theorem conflict2112112212 (v12 v13 v14 : ℕ)
    (h0 : v12 ≠ v13)
    (h1 : v13 = v14)
    (h2 : v12 = v14)
    : False := by omega

private theorem bad2112112212 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [2,1,1,2,1,1,2,2,1,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  have path7 := path6.2.2.2
  have path8 := path7.2.2.2
  have path9 := path8.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_12 : (r (P ++ [2,1,1,2,1,1,2,2])) = 0 + (r (Q0 ++ [2,1,1,2,1,1,2,2])) := by simp [Q0]
  have h0_14 : (r (P ++ [2,1,1,2,1,1,2,2,1,1])) = 0 + (r (Q0 ++ [2,1,1,2,1,1,2,2,1,1])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (2) 1 (by decide)
  have h1_12 : (r (P ++ [2,1,1,2,1,1,2,2])) = 1 + (r (Q1 ++ [2,1,2,2])) := transport_step h0_12 (show (r (Q0 ++ [2,1,1,2,1,1,2,2])) = 1 + (r (Q1 ++ [2,1,2,2])) from rule1 [1,1,2,1,1,2,2] (by decide))
  have h1_14 : (r (P ++ [2,1,1,2,1,1,2,2,1,1])) = 1 + (r (Q1 ++ [2,1,2,2,2])) := transport_step h0_14 (show (r (Q0 ++ [2,1,1,2,1,1,2,2,1,1])) = 1 + (r (Q1 ++ [2,1,2,2,2])) from rule1 [1,1,2,1,1,2,2,1,1] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (2) 1 (by decide)
  have h2_12 : (r (P ++ [2,1,1,2,1,1,2,2])) = 2 + (r (Q2 ++ [1,2])) := transport_step h1_12 (show (r (Q1 ++ [2,1,2,2])) = 1 + (r (Q2 ++ [1,2])) from rule2 [1,2,2] (by decide))
  have h2_14 : (r (P ++ [2,1,1,2,1,1,2,2,1,1])) = 2 + (r (Q2 ++ [1,3])) := transport_step h1_14 (show (r (Q1 ++ [2,1,2,2,2])) = 1 + (r (Q2 ++ [1,3])) from rule2 [1,2,2,2] (by decide))
  obtain ⟨Q3, hQ3, bound3, rule3⟩ := L.peel Q2 hQ2 (1) 1 (by decide)
  have h3_12 : (r (P ++ [2,1,1,2,1,1,2,2])) = 3 + (r (Q3 ++ [1])) := transport_step h2_12 (show (r (Q2 ++ [1,2])) = 1 + (r (Q3 ++ [1])) from rule3 [2] (by decide))
  have h3_14 : (r (P ++ [2,1,1,2,1,1,2,2,1,1])) = 3 + (r (Q3 ++ [1])) := transport_step h2_14 (show (r (Q2 ++ [1,3])) = 1 + (r (Q3 ++ [1])) from rule3 [3] (by decide))
  have f0 : (r (P ++ [2,1,1,2,1,1,2,2])) ≠ (r (P ++ [2,1,1,2,1,1,2,2,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path8.2.1.symm
  have f1 : (r (P ++ [2,1,1,2,1,1,2,2,1])) = (r (P ++ [2,1,1,2,1,1,2,2,1,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using (path9.2.2.1 rfl).symm
  have f2 := transport_eq h3_12 h3_14 rfl
  exact conflict2112112212 (r (P ++ [2,1,1,2,1,1,2,2])) (r (P ++ [2,1,1,2,1,1,2,2,1])) (r (P ++ [2,1,1,2,1,1,2,2,1,1])) f0 f1 f2

private theorem conflict2112221221 (v6 v10 v11 v15 v16 e2_1 : ℕ)
    (h0 : v10 ≠ v11)
    (h1 : v15 ≠ v16)
    (h2 : v6 = v10)
    (h3 : 1 = e2_1 ∨ 2 = e2_1 ∨ v6 = v11)
    (h4 : 1 = e2_1 ∨ 3 = e2_1 ∨ v6 = v15)
    (h5 : 1 = e2_1 ∨ 4 = e2_1 ∨ v6 = v16)
    (h6 : 2 = e2_1 ∨ 3 = e2_1 ∨ v11 = v15)
    (h7 : 2 = e2_1 ∨ 4 = e2_1 ∨ v11 = v16)
    (h8 : 3 = e2_1 ∨ 4 = e2_1 ∨ v15 = v16)
    : False := by omega

private theorem bad2112221221 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [2,1,1,2,2,2,1,2,2,1]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  have path7 := path6.2.2.2
  have path8 := path7.2.2.2
  have path9 := path8.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_6 : (r (P ++ [2,1,1,2])) = 0 + (r (Q0 ++ [2,1,1,2])) := by simp [Q0]
  have h0_10 : (r (P ++ [2,1,1,2,2,2])) = 0 + (r (Q0 ++ [2,1,1,2,2,2])) := by simp [Q0]
  have h0_11 : (r (P ++ [2,1,1,2,2,2,1])) = 0 + (r (Q0 ++ [2,1,1,2,2,2,1])) := by simp [Q0]
  have h0_15 : (r (P ++ [2,1,1,2,2,2,1,2,2])) = 0 + (r (Q0 ++ [2,1,1,2,2,2,1,2,2])) := by simp [Q0]
  have h0_16 : (r (P ++ [2,1,1,2,2,2,1,2,2,1])) = 0 + (r (Q0 ++ [2,1,1,2,2,2,1,2,2,1])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (2) 1 (by decide)
  have h1_6 : (r (P ++ [2,1,1,2])) = 1 + (r (Q1 ++ [2,1])) := transport_step h0_6 (show (r (Q0 ++ [2,1,1,2])) = 1 + (r (Q1 ++ [2,1])) from rule1 [1,1,2] (by decide))
  have h1_10 : (r (P ++ [2,1,1,2,2,2])) = 1 + (r (Q1 ++ [2,3])) := transport_step h0_10 (show (r (Q0 ++ [2,1,1,2,2,2])) = 1 + (r (Q1 ++ [2,3])) from rule1 [1,1,2,2,2] (by decide))
  have h1_11 : (r (P ++ [2,1,1,2,2,2,1])) = 1 + (r (Q1 ++ [2,3,1])) := transport_step h0_11 (show (r (Q0 ++ [2,1,1,2,2,2,1])) = 1 + (r (Q1 ++ [2,3,1])) from rule1 [1,1,2,2,2,1] (by decide))
  have h1_15 : (r (P ++ [2,1,1,2,2,2,1,2,2])) = 1 + (r (Q1 ++ [2,3,1,2])) := transport_step h0_15 (show (r (Q0 ++ [2,1,1,2,2,2,1,2,2])) = 1 + (r (Q1 ++ [2,3,1,2])) from rule1 [1,1,2,2,2,1,2,2] (by decide))
  have h1_16 : (r (P ++ [2,1,1,2,2,2,1,2,2,1])) = 1 + (r (Q1 ++ [2,3,1,2,1])) := transport_step h0_16 (show (r (Q0 ++ [2,1,1,2,2,2,1,2,2,1])) = 1 + (r (Q1 ++ [2,3,1,2,1])) from rule1 [1,1,2,2,2,1,2,2,1] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (2) 1 (by decide)
  have h2_6 : (r (P ++ [2,1,1,2])) = 2 + (r (Q2 ++ [1])) := transport_step h1_6 (show (r (Q1 ++ [2,1])) = 1 + (r (Q2 ++ [1])) from rule2 [1] (by decide))
  have h2_10 : (r (P ++ [2,1,1,2,2,2])) = 2 + (r (Q2 ++ [1])) := transport_step h1_10 (show (r (Q1 ++ [2,3])) = 1 + (r (Q2 ++ [1])) from rule2 [3] (by decide))
  have h2_11 : (r (P ++ [2,1,1,2,2,2,1])) = 2 + (r (Q2 ++ [1,1])) := transport_step h1_11 (show (r (Q1 ++ [2,3,1])) = 1 + (r (Q2 ++ [1,1])) from rule2 [3,1] (by decide))
  have h2_15 : (r (P ++ [2,1,1,2,2,2,1,2,2])) = 2 + (r (Q2 ++ [1,1,1])) := transport_step h1_15 (show (r (Q1 ++ [2,3,1,2])) = 1 + (r (Q2 ++ [1,1,1])) from rule2 [3,1,2] (by decide))
  have h2_16 : (r (P ++ [2,1,1,2,2,2,1,2,2,1])) = 2 + (r (Q2 ++ [1,1,1,1])) := transport_step h1_16 (show (r (Q1 ++ [2,3,1,2,1])) = 1 + (r (Q2 ++ [1,1,1,1])) from rule2 [3,1,2,1] (by decide))
  have f0 : (r (P ++ [2,1,1,2,2,2])) ≠ (r (P ++ [2,1,1,2,2,2,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path6.2.1.symm
  have f1 : (r (P ++ [2,1,1,2,2,2,1,2,2])) ≠ (r (P ++ [2,1,1,2,2,2,1,2,2,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path9.2.1.symm
  have f2 := transport_eq h2_6 h2_10 rfl
  obtain ⟨e2_1, rule2_1⟩ := L.except Q2 hQ2 1
  have f3_0 := transport_choice h2_6 h2_11 (except_or rule2_1 1 2 (by decide) (by decide))
  have f3_1 := transport_choice h2_6 h2_15 (except_or rule2_1 1 3 (by decide) (by decide))
  have f3_2 := transport_choice h2_6 h2_16 (except_or rule2_1 1 4 (by decide) (by decide))
  have f3_3 := transport_choice h2_11 h2_15 (except_or rule2_1 2 3 (by decide) (by decide))
  have f3_4 := transport_choice h2_11 h2_16 (except_or rule2_1 2 4 (by decide) (by decide))
  have f3_5 := transport_choice h2_15 h2_16 (except_or rule2_1 3 4 (by decide) (by decide))
  exact conflict2112221221 (r (P ++ [2,1,1,2])) (r (P ++ [2,1,1,2,2,2])) (r (P ++ [2,1,1,2,2,2,1])) (r (P ++ [2,1,1,2,2,2,1,2,2])) (r (P ++ [2,1,1,2,2,2,1,2,2,1])) e2_1 f0 f1 f2 f3_0 f3_1 f3_2 f3_3 f3_4 f3_5

private theorem conflict21112112212 (v13 v14 v15 : ℕ)
    (h0 : v13 ≠ v14)
    (h1 : v14 = v15)
    (h2 : v13 = v15)
    : False := by omega

private theorem bad21112112212 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [2,1,1,1,2,1,1,2,2,1,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  have path7 := path6.2.2.2
  have path8 := path7.2.2.2
  have path9 := path8.2.2.2
  have path10 := path9.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_13 : (r (P ++ [2,1,1,1,2,1,1,2,2])) = 0 + (r (Q0 ++ [2,1,1,1,2,1,1,2,2])) := by simp [Q0]
  have h0_15 : (r (P ++ [2,1,1,1,2,1,1,2,2,1,1])) = 0 + (r (Q0 ++ [2,1,1,1,2,1,1,2,2,1,1])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (2) 1 (by decide)
  have h1_13 : (r (P ++ [2,1,1,1,2,1,1,2,2])) = 1 + (r (Q1 ++ [3,1,2,2])) := transport_step h0_13 (show (r (Q0 ++ [2,1,1,1,2,1,1,2,2])) = 1 + (r (Q1 ++ [3,1,2,2])) from rule1 [1,1,1,2,1,1,2,2] (by decide))
  have h1_15 : (r (P ++ [2,1,1,1,2,1,1,2,2,1,1])) = 1 + (r (Q1 ++ [3,1,2,2,2])) := transport_step h0_15 (show (r (Q0 ++ [2,1,1,1,2,1,1,2,2,1,1])) = 1 + (r (Q1 ++ [3,1,2,2,2])) from rule1 [1,1,1,2,1,1,2,2,1,1] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (3) 1 (by decide)
  have h2_13 : (r (P ++ [2,1,1,1,2,1,1,2,2])) = 2 + (r (Q2 ++ [1,2])) := transport_step h1_13 (show (r (Q1 ++ [3,1,2,2])) = 1 + (r (Q2 ++ [1,2])) from rule2 [1,2,2] (by decide))
  have h2_15 : (r (P ++ [2,1,1,1,2,1,1,2,2,1,1])) = 2 + (r (Q2 ++ [1,3])) := transport_step h1_15 (show (r (Q1 ++ [3,1,2,2,2])) = 1 + (r (Q2 ++ [1,3])) from rule2 [1,2,2,2] (by decide))
  obtain ⟨Q3, hQ3, bound3, rule3⟩ := L.peel Q2 hQ2 (1) 1 (by decide)
  have h3_13 : (r (P ++ [2,1,1,1,2,1,1,2,2])) = 3 + (r (Q3 ++ [1])) := transport_step h2_13 (show (r (Q2 ++ [1,2])) = 1 + (r (Q3 ++ [1])) from rule3 [2] (by decide))
  have h3_15 : (r (P ++ [2,1,1,1,2,1,1,2,2,1,1])) = 3 + (r (Q3 ++ [1])) := transport_step h2_15 (show (r (Q2 ++ [1,3])) = 1 + (r (Q3 ++ [1])) from rule3 [3] (by decide))
  have f0 : (r (P ++ [2,1,1,1,2,1,1,2,2])) ≠ (r (P ++ [2,1,1,1,2,1,1,2,2,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path9.2.1.symm
  have f1 : (r (P ++ [2,1,1,1,2,1,1,2,2,1])) = (r (P ++ [2,1,1,1,2,1,1,2,2,1,1])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using (path10.2.2.1 rfl).symm
  have f2 := transport_eq h3_13 h3_15 rfl
  exact conflict21112112212 (r (P ++ [2,1,1,1,2,1,1,2,2])) (r (P ++ [2,1,1,1,2,1,1,2,2,1])) (r (P ++ [2,1,1,1,2,1,1,2,2,1,1])) f0 f1 f2

private theorem conflict12212112212112 (v19 v21 : ℕ)
    (h0 : v19 ≠ v21)
    (h1 : v19 = v21)
    : False := by omega

private theorem bad12212112212112 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,2,2,1,2,1,1,2,2,1,2,1,1,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  have path7 := path6.2.2.2
  have path8 := path7.2.2.2
  have path9 := path8.2.2.2
  have path10 := path9.2.2.2
  have path11 := path10.2.2.2
  have path12 := path11.2.2.2
  have path13 := path12.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_19 : (r (P ++ [1,2,2,1,2,1,1,2,2,1,2,1,1])) = 0 + (r (Q0 ++ [1,2,2,1,2,1,1,2,2,1,2,1,1])) := by simp [Q0]
  have h0_21 : (r (P ++ [1,2,2,1,2,1,1,2,2,1,2,1,1,2])) = 0 + (r (Q0 ++ [1,2,2,1,2,1,1,2,2,1,2,1,1,2])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (1) 1 (by decide)
  have h1_19 : (r (P ++ [1,2,2,1,2,1,1,2,2,1,2,1,1])) = 1 + (r (Q1 ++ [2,1,1,2,2,1,1,2])) := transport_step h0_19 (show (r (Q0 ++ [1,2,2,1,2,1,1,2,2,1,2,1,1])) = 1 + (r (Q1 ++ [2,1,1,2,2,1,1,2])) from rule1 [2,2,1,2,1,1,2,2,1,2,1,1] (by decide))
  have h1_21 : (r (P ++ [1,2,2,1,2,1,1,2,2,1,2,1,1,2])) = 1 + (r (Q1 ++ [2,1,1,2,2,1,1,2,1])) := transport_step h0_21 (show (r (Q0 ++ [1,2,2,1,2,1,1,2,2,1,2,1,1,2])) = 1 + (r (Q1 ++ [2,1,1,2,2,1,1,2,1])) from rule1 [2,2,1,2,1,1,2,2,1,2,1,1,2] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (2) 1 (by decide)
  have h2_19 : (r (P ++ [1,2,2,1,2,1,1,2,2,1,2,1,1])) = 2 + (r (Q2 ++ [2,2,2,1])) := transport_step h1_19 (show (r (Q1 ++ [2,1,1,2,2,1,1,2])) = 1 + (r (Q2 ++ [2,2,2,1])) from rule2 [1,1,2,2,1,1,2] (by decide))
  have h2_21 : (r (P ++ [1,2,2,1,2,1,1,2,2,1,2,1,1,2])) = 2 + (r (Q2 ++ [2,2,2,1,1])) := transport_step h1_21 (show (r (Q1 ++ [2,1,1,2,2,1,1,2,1])) = 1 + (r (Q2 ++ [2,2,2,1,1])) from rule2 [1,1,2,2,1,1,2,1] (by decide))
  obtain ⟨Q5, hQ5, bound5, rule5⟩ := L.peel Q2 hQ2 (2) 3 (by decide)
  have h5_19 : (r (P ++ [1,2,2,1,2,1,1,2,2,1,2,1,1])) = 3 + (r (Q5 ++ [1])) := transport_step h2_19 (show (r (Q2 ++ [2,2,2,1])) = 1 + (r (Q5 ++ [1])) from rule5 [1] (by decide))
  have h5_21 : (r (P ++ [1,2,2,1,2,1,1,2,2,1,2,1,1,2])) = 3 + (r (Q5 ++ [2])) := transport_step h2_21 (show (r (Q2 ++ [2,2,2,1,1])) = 1 + (r (Q5 ++ [2])) from rule5 [1,1] (by decide))
  have f0 : (r (P ++ [1,2,2,1,2,1,1,2,2,1,2,1,1])) ≠ (r (P ++ [1,2,2,1,2,1,1,2,2,1,2,1,1,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path13.2.1.symm
  have f1 := transport_eq h5_19 h5_21 (L.fresh Q5 hQ5 1 2 [] [] (lt_of_lt_of_le (by decide) bound5) (lt_of_lt_of_le (by decide) bound5) rfl)
  exact conflict12212112212112 (r (P ++ [1,2,2,1,2,1,1,2,2,1,2,1,1])) (r (P ++ [1,2,2,1,2,1,1,2,2,1,2,1,1,2])) f0 f1

private theorem conflict122212112212112 (v21 v23 : ℕ)
    (h0 : v21 ≠ v23)
    (h1 : v21 = v23)
    : False := by omega

private theorem bad122212112212112 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,2,2,2,1,2,1,1,2,2,1,2,1,1,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  have path7 := path6.2.2.2
  have path8 := path7.2.2.2
  have path9 := path8.2.2.2
  have path10 := path9.2.2.2
  have path11 := path10.2.2.2
  have path12 := path11.2.2.2
  have path13 := path12.2.2.2
  have path14 := path13.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_21 : (r (P ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1])) = 0 + (r (Q0 ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1])) := by simp [Q0]
  have h0_23 : (r (P ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1,2])) = 0 + (r (Q0 ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1,2])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (1) 1 (by decide)
  have h1_21 : (r (P ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1])) = 1 + (r (Q1 ++ [3,1,1,2,2,1,1,2])) := transport_step h0_21 (show (r (Q0 ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1])) = 1 + (r (Q1 ++ [3,1,1,2,2,1,1,2])) from rule1 [2,2,2,1,2,1,1,2,2,1,2,1,1] (by decide))
  have h1_23 : (r (P ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1,2])) = 1 + (r (Q1 ++ [3,1,1,2,2,1,1,2,1])) := transport_step h0_23 (show (r (Q0 ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1,2])) = 1 + (r (Q1 ++ [3,1,1,2,2,1,1,2,1])) from rule1 [2,2,2,1,2,1,1,2,2,1,2,1,1,2] (by decide))
  obtain ⟨Q3, hQ3, bound3, rule3⟩ := L.peel Q1 hQ1 (3) 1 (by decide)
  have h3_21 : (r (P ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1])) = 2 + (r (Q3 ++ [2,2,2,1])) := transport_step h1_21 (show (r (Q1 ++ [3,1,1,2,2,1,1,2])) = 1 + (r (Q3 ++ [2,2,2,1])) from rule3 [1,1,2,2,1,1,2] (by decide))
  have h3_23 : (r (P ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1,2])) = 2 + (r (Q3 ++ [2,2,2,1,1])) := transport_step h1_23 (show (r (Q1 ++ [3,1,1,2,2,1,1,2,1])) = 1 + (r (Q3 ++ [2,2,2,1,1])) from rule3 [1,1,2,2,1,1,2,1] (by decide))
  obtain ⟨Q6, hQ6, bound6, rule6⟩ := L.peel Q3 hQ3 (2) 3 (by decide)
  have h6_21 : (r (P ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1])) = 3 + (r (Q6 ++ [1])) := transport_step h3_21 (show (r (Q3 ++ [2,2,2,1])) = 1 + (r (Q6 ++ [1])) from rule6 [1] (by decide))
  have h6_23 : (r (P ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1,2])) = 3 + (r (Q6 ++ [2])) := transport_step h3_23 (show (r (Q3 ++ [2,2,2,1,1])) = 1 + (r (Q6 ++ [2])) from rule6 [1,1] (by decide))
  have f0 : (r (P ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1])) ≠ (r (P ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path14.2.1.symm
  have f1 := transport_eq h6_21 h6_23 (L.fresh Q6 hQ6 1 2 [] [] (lt_of_lt_of_le (by decide) bound6) (lt_of_lt_of_le (by decide) bound6) rfl)
  exact conflict122212112212112 (r (P ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1])) (r (P ++ [1,2,2,2,1,2,1,1,2,2,1,2,1,1,2])) f0 f1

private theorem conflict1211221211221112 (v19 v21 v23 : ℕ)
    (h0 : v21 ≠ v23)
    (h1 : v19 = v21)
    (h2 : v19 = v23)
    : False := by omega

private theorem bad1211221211221112 (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (hw : GreedyWord r P [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2]) : False := by
  have path1 := hw.2.2.2
  have path2 := path1.2.2.2
  have path3 := path2.2.2.2
  have path4 := path3.2.2.2
  have path5 := path4.2.2.2
  have path6 := path5.2.2.2
  have path7 := path6.2.2.2
  have path8 := path7.2.2.2
  have path9 := path8.2.2.2
  have path10 := path9.2.2.2
  have path11 := path10.2.2.2
  have path12 := path11.2.2.2
  have path13 := path12.2.2.2
  have path14 := path13.2.2.2
  have path15 := path14.2.2.2
  let Q0 : List ℤ := P ++ []
  have hQ0 : Q0 ≠ [] := by simp [Q0, hP]
  have h0_19 : (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1])) = 0 + (r (Q0 ++ [1,2,1,1,2,2,1,2,1,1,2,2,1])) := by simp [Q0]
  have h0_21 : (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1])) = 0 + (r (Q0 ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1])) := by simp [Q0]
  have h0_23 : (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2])) = 0 + (r (Q0 ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2])) := by simp [Q0]
  obtain ⟨Q1, hQ1, bound1, rule1⟩ := L.peel Q0 hQ0 (1) 1 (by decide)
  have h1_19 : (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1])) = 1 + (r (Q1 ++ [1,2,2,1,1,2,2,1])) := transport_step h0_19 (show (r (Q0 ++ [1,2,1,1,2,2,1,2,1,1,2,2,1])) = 1 + (r (Q1 ++ [1,2,2,1,1,2,2,1])) from rule1 [2,1,1,2,2,1,2,1,1,2,2,1] (by decide))
  have h1_21 : (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1])) = 1 + (r (Q1 ++ [1,2,2,1,1,2,2,3])) := transport_step h0_21 (show (r (Q0 ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1])) = 1 + (r (Q1 ++ [1,2,2,1,1,2,2,3])) from rule1 [2,1,1,2,2,1,2,1,1,2,2,1,1,1] (by decide))
  have h1_23 : (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2])) = 1 + (r (Q1 ++ [1,2,2,1,1,2,2,3,1])) := transport_step h0_23 (show (r (Q0 ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2])) = 1 + (r (Q1 ++ [1,2,2,1,1,2,2,3,1])) from rule1 [2,1,1,2,2,1,2,1,1,2,2,1,1,1,2] (by decide))
  obtain ⟨Q2, hQ2, bound2, rule2⟩ := L.peel Q1 hQ1 (1) 1 (by decide)
  have h2_19 : (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1])) = 2 + (r (Q2 ++ [2,2,2,1])) := transport_step h1_19 (show (r (Q1 ++ [1,2,2,1,1,2,2,1])) = 1 + (r (Q2 ++ [2,2,2,1])) from rule2 [2,2,1,1,2,2,1] (by decide))
  have h2_21 : (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1])) = 2 + (r (Q2 ++ [2,2,2,1])) := transport_step h1_21 (show (r (Q1 ++ [1,2,2,1,1,2,2,3])) = 1 + (r (Q2 ++ [2,2,2,1])) from rule2 [2,2,1,1,2,2,3] (by decide))
  have h2_23 : (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2])) = 2 + (r (Q2 ++ [2,2,2,1,1])) := transport_step h1_23 (show (r (Q1 ++ [1,2,2,1,1,2,2,3,1])) = 1 + (r (Q2 ++ [2,2,2,1,1])) from rule2 [2,2,1,1,2,2,3,1] (by decide))
  obtain ⟨Q6, hQ6, bound6, rule6⟩ := L.peel Q2 hQ2 (2) 3 (by decide)
  have h6_19 : (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1])) = 3 + (r (Q6 ++ [1])) := transport_step h2_19 (show (r (Q2 ++ [2,2,2,1])) = 1 + (r (Q6 ++ [1])) from rule6 [1] (by decide))
  have h6_23 : (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2])) = 3 + (r (Q6 ++ [2])) := transport_step h2_23 (show (r (Q2 ++ [2,2,2,1,1])) = 1 + (r (Q6 ++ [2])) from rule6 [1,1] (by decide))
  have f0 : (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1])) ≠ (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2])) := by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using path15.2.1.symm
  have f1 := transport_eq h2_19 h2_21 rfl
  have f2 := transport_eq h6_19 h6_23 (L.fresh Q6 hQ6 1 2 [] [] (lt_of_lt_of_le (by decide) bound6) (lt_of_lt_of_le (by decide) bound6) rfl)
  exact conflict1211221211221112 (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1])) (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1])) (r (P ++ [1,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2])) f0 f1 f2

def forbidden : List (List ℤ) := [[1,1,1,1],[2,2,2,2],[1,1,1,2,2],[1,2,1,1,1],[1,2,1,2,1],[2,1,2,1,2],[2,1,2,2,2],[2,2,2,1,1],[1,2,2,1,1,2],[1,2,1,1,2,1,2],[2,1,2,2,1,2,1],[1,2,1,1,2,1,1,2],[2,1,2,2,1,2,2,1],[1,2,1,1,2,2,1,2,2],[1,2,2,1,1,1,2,1,2],[2,1,1,2,2,2,1,2,1],[1,2,2,1,1,1,2,1,1,2],[2,1,1,2,1,1,2,2,1,2],[2,1,1,2,2,2,1,2,2,1],[2,1,1,1,2,1,1,2,2,1,2],[1,2,2,1,2,1,1,2,2,1,2,1,1,2],[1,2,2,2,1,2,1,1,2,2,1,2,1,1,2],[1,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2]]

theorem forbidden_not_greedy (r : List ℤ → ℕ) (L : Laws r) (P : List ℤ) (hP : P ≠ [])
    (w : List ℤ) (hw : w ∈ forbidden) : ¬ GreedyWord r P w := by
  simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bad1111 r L P hP
  · exact bad2222 r L P hP
  · exact bad11122 r L P hP
  · exact bad12111 r L P hP
  · exact bad12121 r L P hP
  · exact bad21212 r L P hP
  · exact bad21222 r L P hP
  · exact bad22211 r L P hP
  · exact bad122112 r L P hP
  · exact bad1211212 r L P hP
  · exact bad2122121 r L P hP
  · exact bad12112112 r L P hP
  · exact bad21221221 r L P hP
  · exact bad121122122 r L P hP
  · exact bad122111212 r L P hP
  · exact bad211222121 r L P hP
  · exact bad1221112112 r L P hP
  · exact bad2112112212 r L P hP
  · exact bad2112221221 r L P hP
  · exact bad21112112212 r L P hP
  · exact bad12212112212112 r L P hP
  · exact bad122212112212112 r L P hP
  · exact bad1211221211221112 r L P hP

end RunsCertificate

namespace RunsCertificate

/-- Build words from their tails, discarding an extension as soon as it begins
with a certified forbidden factor. -/
private def possible : ℕ → List (List ℤ)
  | 0 => [[]]
  | n+1 => (possible n).flatMap fun tail =>
      ([[1], [2]] : List (List ℤ)).map (fun h => h ++ tail) |>.filter
        (fun w => !(forbidden.any fun bad => bad.isPrefixOf w))

private theorem greedy_possible (r : List ℤ → ℕ) (L : Laws r)
    (P w : List ℤ) (hP : P ≠ []) (h : GreedyWord r P w) :
    w ∈ possible w.length := by
  induction w generalizing P with
  | nil => exact List.Mem.head _
  | cons a w ih =>
    have ha := h.1
    have ht := h.2.2.2
    have tailmem := ih (P ++ [a]) (by simp) ht
    rw [List.length_cons, possible, List.mem_flatMap]
    refine ⟨w,tailmem,?_⟩
    rw [List.mem_filter]
    constructor
    · rcases ha with rfl | rfl <;> simp
    · simp only [Bool.not_eq_true', List.any_eq_false, List.isPrefixOf_iff_prefix]
      intro bad hb hf
      obtain ⟨suffix, hs⟩ := hf
      have gg : GreedyWord r P (bad ++ suffix) := hs.symm ▸ h
      exact forbidden_not_greedy r L P hP bad hb gg.takeInitial

-- Enumerate one layer at a time, preserving the order of possible.
private def layer1 : List (List ℤ) := [[1],[2]]
private theorem atLayer1 : possible 1 = layer1 := by
  decide
private def layer2 : List (List ℤ) := [[1,1],[2,1],[1,2],[2,2]]
private theorem atLayer2 : possible 2 = layer2 := by
  rw [possible, atLayer1]
  decide
private def layer3 : List (List ℤ) := [[1,1,1],[2,1,1],[1,2,1],[2,2,1],[1,1,2],[2,1,2],[1,2,2],[2,2,2]]
private theorem atLayer3 : possible 3 = layer3 := by
  rw [possible, atLayer2]
  decide
private def layer4 : List (List ℤ) := [[2,1,1,1],[1,2,1,1],[2,2,1,1],[1,1,2,1],[2,1,2,1],[1,2,2,1],[2,2,2,1],[1,1,1,2],[2,1,1,2],[1,2,1,2],[2,2,1,2],[1,1,2,2],[2,1,2,2],[1,2,2,2]]
private theorem atLayer4 : possible 4 = layer4 := by
  rw [possible, atLayer3]
  decide
private def layer5 : List (List ℤ) := [[2,2,1,1,1],[1,1,2,1,1],[2,1,2,1,1],[1,2,2,1,1],[1,1,1,2,1],[2,1,1,2,1],[2,2,1,2,1],[1,1,2,2,1],[2,1,2,2,1],[1,2,2,2,1],[2,1,1,1,2],[1,2,1,1,2],[2,2,1,1,2],[1,1,2,1,2],[1,2,2,1,2],[2,2,2,1,2],[2,1,1,2,2],[1,2,1,2,2],[2,2,1,2,2],[1,1,2,2,2]]
private theorem atLayer5 : possible 5 = layer5 := by
  rw [possible, atLayer4]
  decide
private def layer6 : List (List ℤ) := [[1,2,2,1,1,1],[1,1,1,2,1,1],[2,1,1,2,1,1],[2,2,1,2,1,1],[1,1,2,2,1,1],[2,1,2,2,1,1],[2,1,1,1,2,1],[1,2,1,1,2,1],[2,2,1,1,2,1],[1,2,2,1,2,1],[2,2,2,1,2,1],[2,1,1,2,2,1],[1,2,1,2,2,1],[2,2,1,2,2,1],[1,1,2,2,2,1],[2,2,1,1,1,2],[1,1,2,1,1,2],[2,1,2,1,1,2],[1,1,1,2,1,2],[2,1,1,2,1,2],[1,1,2,2,1,2],[2,1,2,2,1,2],[1,2,2,2,1,2],[1,2,1,1,2,2],[2,2,1,1,2,2],[1,1,2,1,2,2],[1,2,2,1,2,2],[2,2,2,1,2,2],[2,1,1,2,2,2]]
private theorem atLayer6 : possible 6 = layer6 := by
  rw [possible, atLayer5]
  decide
private def layer7 : List (List ℤ) := [[1,1,2,2,1,1,1],[2,1,2,2,1,1,1],[2,1,1,1,2,1,1],[1,2,1,1,2,1,1],[2,2,1,1,2,1,1],[1,2,2,1,2,1,1],[2,2,2,1,2,1,1],[2,1,1,2,2,1,1],[1,2,1,2,2,1,1],[2,2,1,2,2,1,1],[2,2,1,1,1,2,1],[1,1,2,1,1,2,1],[2,1,2,1,1,2,1],[1,1,2,2,1,2,1],[1,2,2,2,1,2,1],[1,2,1,1,2,2,1],[2,2,1,1,2,2,1],[1,1,2,1,2,2,1],[1,2,2,1,2,2,1],[2,2,2,1,2,2,1],[2,1,1,2,2,2,1],[1,2,2,1,1,1,2],[1,1,1,2,1,1,2],[2,1,1,2,1,1,2],[2,2,1,2,1,1,2],[2,1,1,1,2,1,2],[2,2,1,1,2,1,2],[2,1,1,2,2,1,2],[1,2,1,2,2,1,2],[2,2,1,2,2,1,2],[1,1,2,2,2,1,2],[1,1,2,1,1,2,2],[2,1,2,1,1,2,2],[1,1,1,2,1,2,2],[2,1,1,2,1,2,2],[1,1,2,2,1,2,2],[2,1,2,2,1,2,2],[1,2,2,2,1,2,2],[1,2,1,1,2,2,2],[2,2,1,1,2,2,2]]
private theorem atLayer7 : possible 7 = layer7 := by
  rw [possible, atLayer6]
  decide
private def layer8 : List (List ℤ) := [[2,1,1,2,2,1,1,1],[1,2,1,2,2,1,1,1],[2,2,1,2,2,1,1,1],[2,2,1,1,1,2,1,1],[1,1,2,1,1,2,1,1],[2,1,2,1,1,2,1,1],[1,1,2,2,1,2,1,1],[1,2,2,2,1,2,1,1],[1,2,1,1,2,2,1,1],[2,2,1,1,2,2,1,1],[1,1,2,1,2,2,1,1],[1,2,2,1,2,2,1,1],[2,2,2,1,2,2,1,1],[1,2,2,1,1,1,2,1],[1,1,1,2,1,1,2,1],[2,1,1,2,1,1,2,1],[2,2,1,2,1,1,2,1],[2,1,1,2,2,1,2,1],[1,1,2,2,2,1,2,1],[1,1,2,1,1,2,2,1],[2,1,2,1,1,2,2,1],[1,1,1,2,1,2,2,1],[2,1,1,2,1,2,2,1],[1,1,2,2,1,2,2,1],[1,2,2,2,1,2,2,1],[1,2,1,1,2,2,2,1],[2,2,1,1,2,2,2,1],[1,1,2,2,1,1,1,2],[2,1,2,2,1,1,1,2],[2,1,1,1,2,1,1,2],[2,2,1,1,2,1,1,2],[1,2,2,1,2,1,1,2],[2,2,2,1,2,1,1,2],[2,2,1,1,1,2,1,2],[1,2,1,1,2,2,1,2],[2,2,1,1,2,2,1,2],[1,1,2,1,2,2,1,2],[1,2,2,1,2,2,1,2],[2,2,2,1,2,2,1,2],[2,1,1,2,2,2,1,2],[1,1,1,2,1,1,2,2],[2,1,1,2,1,1,2,2],[2,2,1,2,1,1,2,2],[2,1,1,1,2,1,2,2],[2,2,1,1,2,1,2,2],[2,1,1,2,2,1,2,2],[1,2,1,2,2,1,2,2],[2,2,1,2,2,1,2,2],[1,1,2,2,2,1,2,2],[1,1,2,1,1,2,2,2],[2,1,2,1,1,2,2,2]]
private theorem atLayer8 : possible 8 = layer8 := by
  rw [possible, atLayer7]
  decide
private def layer9 : List (List ℤ) := [[1,2,1,1,2,2,1,1,1],[2,2,1,1,2,2,1,1,1],[1,1,2,1,2,2,1,1,1],[1,2,2,1,2,2,1,1,1],[2,2,2,1,2,2,1,1,1],[1,2,2,1,1,1,2,1,1],[1,1,1,2,1,1,2,1,1],[2,1,1,2,1,1,2,1,1],[2,2,1,2,1,1,2,1,1],[2,1,1,2,2,1,2,1,1],[1,1,2,2,2,1,2,1,1],[1,1,2,1,1,2,2,1,1],[2,1,2,1,1,2,2,1,1],[1,1,1,2,1,2,2,1,1],[2,1,1,2,1,2,2,1,1],[1,1,2,2,1,2,2,1,1],[1,2,2,2,1,2,2,1,1],[1,1,2,2,1,1,1,2,1],[2,1,2,2,1,1,1,2,1],[2,1,1,1,2,1,1,2,1],[2,2,1,1,2,1,1,2,1],[1,2,2,1,2,1,1,2,1],[2,2,2,1,2,1,1,2,1],[1,2,1,1,2,2,1,2,1],[2,2,1,1,2,2,1,2,1],[1,1,1,2,1,1,2,2,1],[2,1,1,2,1,1,2,2,1],[2,2,1,2,1,1,2,2,1],[2,1,1,1,2,1,2,2,1],[2,2,1,1,2,1,2,2,1],[2,1,1,2,2,1,2,2,1],[1,1,2,2,2,1,2,2,1],[1,1,2,1,1,2,2,2,1],[2,1,2,1,1,2,2,2,1],[2,1,1,2,2,1,1,1,2],[1,2,1,2,2,1,1,1,2],[2,2,1,2,2,1,1,1,2],[2,2,1,1,1,2,1,1,2],[1,1,2,2,1,2,1,1,2],[1,2,2,2,1,2,1,1,2],[1,1,2,1,1,2,2,1,2],[2,1,2,1,1,2,2,1,2],[1,1,1,2,1,2,2,1,2],[2,1,1,2,1,2,2,1,2],[1,1,2,2,1,2,2,1,2],[1,2,2,2,1,2,2,1,2],[1,2,1,1,2,2,2,1,2],[2,2,1,1,2,2,2,1,2],[2,1,1,1,2,1,1,2,2],[2,2,1,1,2,1,1,2,2],[1,2,2,1,2,1,1,2,2],[2,2,2,1,2,1,1,2,2],[2,2,1,1,1,2,1,2,2],[2,2,1,1,2,2,1,2,2],[1,1,2,1,2,2,1,2,2],[1,2,2,1,2,2,1,2,2],[2,2,2,1,2,2,1,2,2],[2,1,1,2,2,2,1,2,2],[1,1,1,2,1,1,2,2,2],[2,1,1,2,1,1,2,2,2],[2,2,1,2,1,1,2,2,2]]
private theorem atLayer9 : possible 9 = layer9 := by
  rw [possible, atLayer8]
  decide
private def layer10 : List (List ℤ) := [[1,1,2,1,1,2,2,1,1,1],[2,1,2,1,1,2,2,1,1,1],[1,1,1,2,1,2,2,1,1,1],[2,1,1,2,1,2,2,1,1,1],[1,1,2,2,1,2,2,1,1,1],[1,2,2,2,1,2,2,1,1,1],[1,1,2,2,1,1,1,2,1,1],[2,1,2,2,1,1,1,2,1,1],[2,1,1,1,2,1,1,2,1,1],[2,2,1,1,2,1,1,2,1,1],[1,2,2,1,2,1,1,2,1,1],[2,2,2,1,2,1,1,2,1,1],[1,2,1,1,2,2,1,2,1,1],[2,2,1,1,2,2,1,2,1,1],[1,1,1,2,1,1,2,2,1,1],[2,1,1,2,1,1,2,2,1,1],[2,2,1,2,1,1,2,2,1,1],[2,1,1,1,2,1,2,2,1,1],[2,2,1,1,2,1,2,2,1,1],[2,1,1,2,2,1,2,2,1,1],[1,1,2,2,2,1,2,2,1,1],[2,1,1,2,2,1,1,1,2,1],[1,2,1,2,2,1,1,1,2,1],[2,2,1,2,2,1,1,1,2,1],[2,2,1,1,1,2,1,1,2,1],[1,1,2,2,1,2,1,1,2,1],[1,2,2,2,1,2,1,1,2,1],[1,1,2,1,1,2,2,1,2,1],[2,1,2,1,1,2,2,1,2,1],[2,1,1,1,2,1,1,2,2,1],[2,2,1,1,2,1,1,2,2,1],[1,2,2,1,2,1,1,2,2,1],[2,2,2,1,2,1,1,2,2,1],[2,2,1,1,1,2,1,2,2,1],[2,2,1,1,2,2,1,2,2,1],[1,1,1,2,1,1,2,2,2,1],[2,1,1,2,1,1,2,2,2,1],[2,2,1,2,1,1,2,2,2,1],[1,2,1,1,2,2,1,1,1,2],[2,2,1,1,2,2,1,1,1,2],[1,1,2,1,2,2,1,1,1,2],[1,2,2,1,2,2,1,1,1,2],[2,2,2,1,2,2,1,1,1,2],[2,1,1,2,2,1,2,1,1,2],[1,1,2,2,2,1,2,1,1,2],[1,1,1,2,1,1,2,2,1,2],[2,2,1,2,1,1,2,2,1,2],[2,1,1,1,2,1,2,2,1,2],[2,2,1,1,2,1,2,2,1,2],[2,1,1,2,2,1,2,2,1,2],[1,1,2,2,2,1,2,2,1,2],[1,1,2,1,1,2,2,2,1,2],[2,1,2,1,1,2,2,2,1,2],[2,2,1,1,1,2,1,1,2,2],[1,1,2,2,1,2,1,1,2,2],[1,2,2,2,1,2,1,1,2,2],[1,1,1,2,1,2,2,1,2,2],[2,1,1,2,1,2,2,1,2,2],[1,1,2,2,1,2,2,1,2,2],[1,2,2,2,1,2,2,1,2,2],[1,2,1,1,2,2,2,1,2,2],[2,2,1,1,2,2,2,1,2,2],[2,1,1,1,2,1,1,2,2,2],[2,2,1,1,2,1,1,2,2,2],[1,2,2,1,2,1,1,2,2,2],[2,2,2,1,2,1,1,2,2,2]]
private theorem atLayer10 : possible 10 = layer10 := by
  rw [possible, atLayer9]
  decide
private def layer11 : List (List ℤ) := [[1,1,1,2,1,1,2,2,1,1,1],[2,1,1,2,1,1,2,2,1,1,1],[2,2,1,2,1,1,2,2,1,1,1],[2,1,1,1,2,1,2,2,1,1,1],[2,2,1,1,2,1,2,2,1,1,1],[2,1,1,2,2,1,2,2,1,1,1],[1,1,2,2,2,1,2,2,1,1,1],[2,1,1,2,2,1,1,1,2,1,1],[1,2,1,2,2,1,1,1,2,1,1],[2,2,1,2,2,1,1,1,2,1,1],[2,2,1,1,1,2,1,1,2,1,1],[1,1,2,2,1,2,1,1,2,1,1],[1,2,2,2,1,2,1,1,2,1,1],[1,1,2,1,1,2,2,1,2,1,1],[2,1,2,1,1,2,2,1,2,1,1],[2,1,1,1,2,1,1,2,2,1,1],[2,2,1,1,2,1,1,2,2,1,1],[1,2,2,1,2,1,1,2,2,1,1],[2,2,2,1,2,1,1,2,2,1,1],[2,2,1,1,1,2,1,2,2,1,1],[2,2,1,1,2,2,1,2,2,1,1],[1,2,1,1,2,2,1,1,1,2,1],[2,2,1,1,2,2,1,1,1,2,1],[1,1,2,1,2,2,1,1,1,2,1],[1,2,2,1,2,2,1,1,1,2,1],[2,2,2,1,2,2,1,1,1,2,1],[2,1,1,2,2,1,2,1,1,2,1],[1,1,2,2,2,1,2,1,1,2,1],[1,1,1,2,1,1,2,2,1,2,1],[2,2,1,2,1,1,2,2,1,2,1],[2,2,1,1,1,2,1,1,2,2,1],[1,1,2,2,1,2,1,1,2,2,1],[1,2,2,2,1,2,1,1,2,2,1],[2,1,1,1,2,1,1,2,2,2,1],[2,2,1,1,2,1,1,2,2,2,1],[1,2,2,1,2,1,1,2,2,2,1],[2,2,2,1,2,1,1,2,2,2,1],[1,1,2,1,1,2,2,1,1,1,2],[2,1,2,1,1,2,2,1,1,1,2],[1,1,1,2,1,2,2,1,1,1,2],[2,1,1,2,1,2,2,1,1,1,2],[1,1,2,2,1,2,2,1,1,1,2],[1,2,2,2,1,2,2,1,1,1,2],[1,2,1,1,2,2,1,2,1,1,2],[2,2,1,1,2,2,1,2,1,1,2],[1,2,2,1,2,1,1,2,2,1,2],[2,2,2,1,2,1,1,2,2,1,2],[2,2,1,1,1,2,1,2,2,1,2],[2,2,1,1,2,2,1,2,2,1,2],[1,1,1,2,1,1,2,2,2,1,2],[2,1,1,2,1,1,2,2,2,1,2],[2,2,1,2,1,1,2,2,2,1,2],[2,1,1,2,2,1,2,1,1,2,2],[1,1,2,2,2,1,2,1,1,2,2],[2,1,1,1,2,1,2,2,1,2,2],[2,2,1,1,2,1,2,2,1,2,2],[2,1,1,2,2,1,2,2,1,2,2],[1,1,2,2,2,1,2,2,1,2,2],[1,1,2,1,1,2,2,2,1,2,2],[2,1,2,1,1,2,2,2,1,2,2],[2,2,1,1,1,2,1,1,2,2,2],[1,1,2,2,1,2,1,1,2,2,2],[1,2,2,2,1,2,1,1,2,2,2]]
private theorem atLayer11 : possible 11 = layer11 := by
  rw [possible, atLayer10]
  decide
private def layer12 : List (List ℤ) := [[2,1,1,1,2,1,1,2,2,1,1,1],[2,2,1,1,2,1,1,2,2,1,1,1],[1,2,2,1,2,1,1,2,2,1,1,1],[2,2,2,1,2,1,1,2,2,1,1,1],[2,2,1,1,1,2,1,2,2,1,1,1],[2,2,1,1,2,2,1,2,2,1,1,1],[1,2,1,1,2,2,1,1,1,2,1,1],[2,2,1,1,2,2,1,1,1,2,1,1],[1,1,2,1,2,2,1,1,1,2,1,1],[1,2,2,1,2,2,1,1,1,2,1,1],[2,2,2,1,2,2,1,1,1,2,1,1],[2,1,1,2,2,1,2,1,1,2,1,1],[1,1,2,2,2,1,2,1,1,2,1,1],[1,1,1,2,1,1,2,2,1,2,1,1],[2,2,1,2,1,1,2,2,1,2,1,1],[2,2,1,1,1,2,1,1,2,2,1,1],[1,1,2,2,1,2,1,1,2,2,1,1],[1,2,2,2,1,2,1,1,2,2,1,1],[1,1,2,1,1,2,2,1,1,1,2,1],[2,1,2,1,1,2,2,1,1,1,2,1],[1,1,1,2,1,2,2,1,1,1,2,1],[2,1,1,2,1,2,2,1,1,1,2,1],[1,1,2,2,1,2,2,1,1,1,2,1],[1,2,2,2,1,2,2,1,1,1,2,1],[1,2,1,1,2,2,1,2,1,1,2,1],[2,2,1,1,2,2,1,2,1,1,2,1],[1,2,2,1,2,1,1,2,2,1,2,1],[2,2,2,1,2,1,1,2,2,1,2,1],[2,1,1,2,2,1,2,1,1,2,2,1],[1,1,2,2,2,1,2,1,1,2,2,1],[2,2,1,1,1,2,1,1,2,2,2,1],[1,1,2,2,1,2,1,1,2,2,2,1],[1,2,2,2,1,2,1,1,2,2,2,1],[1,1,1,2,1,1,2,2,1,1,1,2],[2,1,1,2,1,1,2,2,1,1,1,2],[2,2,1,2,1,1,2,2,1,1,1,2],[2,1,1,1,2,1,2,2,1,1,1,2],[2,2,1,1,2,1,2,2,1,1,1,2],[2,1,1,2,2,1,2,2,1,1,1,2],[1,1,2,2,2,1,2,2,1,1,1,2],[1,1,2,1,1,2,2,1,2,1,1,2],[2,1,2,1,1,2,2,1,2,1,1,2],[1,1,2,2,1,2,1,1,2,2,1,2],[1,2,2,2,1,2,1,1,2,2,1,2],[2,1,1,1,2,1,1,2,2,2,1,2],[2,2,1,1,2,1,1,2,2,2,1,2],[1,2,2,1,2,1,1,2,2,2,1,2],[2,2,2,1,2,1,1,2,2,2,1,2],[1,2,1,1,2,2,1,2,1,1,2,2],[2,2,1,1,2,2,1,2,1,1,2,2],[2,2,1,1,1,2,1,2,2,1,2,2],[2,2,1,1,2,2,1,2,2,1,2,2],[1,1,1,2,1,1,2,2,2,1,2,2],[2,1,1,2,1,1,2,2,2,1,2,2],[2,2,1,2,1,1,2,2,2,1,2,2],[2,1,1,2,2,1,2,1,1,2,2,2],[1,1,2,2,2,1,2,1,1,2,2,2]]
private theorem atLayer12 : possible 12 = layer12 := by
  rw [possible, atLayer11]
  decide
private def layer13 : List (List ℤ) := [[2,2,1,1,1,2,1,1,2,2,1,1,1],[1,1,2,2,1,2,1,1,2,2,1,1,1],[1,2,2,2,1,2,1,1,2,2,1,1,1],[1,1,2,1,1,2,2,1,1,1,2,1,1],[2,1,2,1,1,2,2,1,1,1,2,1,1],[1,1,1,2,1,2,2,1,1,1,2,1,1],[2,1,1,2,1,2,2,1,1,1,2,1,1],[1,1,2,2,1,2,2,1,1,1,2,1,1],[1,2,2,2,1,2,2,1,1,1,2,1,1],[1,2,1,1,2,2,1,2,1,1,2,1,1],[2,2,1,1,2,2,1,2,1,1,2,1,1],[1,2,2,1,2,1,1,2,2,1,2,1,1],[2,2,2,1,2,1,1,2,2,1,2,1,1],[2,1,1,2,2,1,2,1,1,2,2,1,1],[1,1,2,2,2,1,2,1,1,2,2,1,1],[1,1,1,2,1,1,2,2,1,1,1,2,1],[2,1,1,2,1,1,2,2,1,1,1,2,1],[2,2,1,2,1,1,2,2,1,1,1,2,1],[2,1,1,1,2,1,2,2,1,1,1,2,1],[2,2,1,1,2,1,2,2,1,1,1,2,1],[2,1,1,2,2,1,2,2,1,1,1,2,1],[1,1,2,2,2,1,2,2,1,1,1,2,1],[1,1,2,1,1,2,2,1,2,1,1,2,1],[2,1,2,1,1,2,2,1,2,1,1,2,1],[1,1,2,2,1,2,1,1,2,2,1,2,1],[1,2,2,2,1,2,1,1,2,2,1,2,1],[1,2,1,1,2,2,1,2,1,1,2,2,1],[2,2,1,1,2,2,1,2,1,1,2,2,1],[2,1,1,2,2,1,2,1,1,2,2,2,1],[1,1,2,2,2,1,2,1,1,2,2,2,1],[2,1,1,1,2,1,1,2,2,1,1,1,2],[2,2,1,1,2,1,1,2,2,1,1,1,2],[1,2,2,1,2,1,1,2,2,1,1,1,2],[2,2,2,1,2,1,1,2,2,1,1,1,2],[2,2,1,1,1,2,1,2,2,1,1,1,2],[2,2,1,1,2,2,1,2,2,1,1,1,2],[1,1,1,2,1,1,2,2,1,2,1,1,2],[2,2,1,2,1,1,2,2,1,2,1,1,2],[2,1,1,2,2,1,2,1,1,2,2,1,2],[1,1,2,2,2,1,2,1,1,2,2,1,2],[2,2,1,1,1,2,1,1,2,2,2,1,2],[1,1,2,2,1,2,1,1,2,2,2,1,2],[1,2,2,2,1,2,1,1,2,2,2,1,2],[1,1,2,1,1,2,2,1,2,1,1,2,2],[2,1,2,1,1,2,2,1,2,1,1,2,2],[2,1,1,1,2,1,1,2,2,2,1,2,2],[2,2,1,1,2,1,1,2,2,2,1,2,2],[1,2,2,1,2,1,1,2,2,2,1,2,2],[2,2,2,1,2,1,1,2,2,2,1,2,2],[1,2,1,1,2,2,1,2,1,1,2,2,2],[2,2,1,1,2,2,1,2,1,1,2,2,2]]
private theorem atLayer13 : possible 13 = layer13 := by
  rw [possible, atLayer12]
  decide
private def layer14 : List (List ℤ) := [[2,1,1,2,2,1,2,1,1,2,2,1,1,1],[1,1,2,2,2,1,2,1,1,2,2,1,1,1],[1,1,1,2,1,1,2,2,1,1,1,2,1,1],[2,1,1,2,1,1,2,2,1,1,1,2,1,1],[2,2,1,2,1,1,2,2,1,1,1,2,1,1],[2,1,1,1,2,1,2,2,1,1,1,2,1,1],[2,2,1,1,2,1,2,2,1,1,1,2,1,1],[2,1,1,2,2,1,2,2,1,1,1,2,1,1],[1,1,2,2,2,1,2,2,1,1,1,2,1,1],[1,1,2,1,1,2,2,1,2,1,1,2,1,1],[2,1,2,1,1,2,2,1,2,1,1,2,1,1],[1,1,2,2,1,2,1,1,2,2,1,2,1,1],[1,2,2,2,1,2,1,1,2,2,1,2,1,1],[1,2,1,1,2,2,1,2,1,1,2,2,1,1],[2,2,1,1,2,2,1,2,1,1,2,2,1,1],[2,1,1,1,2,1,1,2,2,1,1,1,2,1],[2,2,1,1,2,1,1,2,2,1,1,1,2,1],[1,2,2,1,2,1,1,2,2,1,1,1,2,1],[2,2,2,1,2,1,1,2,2,1,1,1,2,1],[2,2,1,1,1,2,1,2,2,1,1,1,2,1],[2,2,1,1,2,2,1,2,2,1,1,1,2,1],[1,1,1,2,1,1,2,2,1,2,1,1,2,1],[2,2,1,2,1,1,2,2,1,2,1,1,2,1],[2,1,1,2,2,1,2,1,1,2,2,1,2,1],[1,1,2,2,2,1,2,1,1,2,2,1,2,1],[1,1,2,1,1,2,2,1,2,1,1,2,2,1],[2,1,2,1,1,2,2,1,2,1,1,2,2,1],[1,2,1,1,2,2,1,2,1,1,2,2,2,1],[2,2,1,1,2,2,1,2,1,1,2,2,2,1],[2,2,1,1,1,2,1,1,2,2,1,1,1,2],[1,1,2,2,1,2,1,1,2,2,1,1,1,2],[1,2,2,2,1,2,1,1,2,2,1,1,1,2],[2,2,2,1,2,1,1,2,2,1,2,1,1,2],[1,2,1,1,2,2,1,2,1,1,2,2,1,2],[2,2,1,1,2,2,1,2,1,1,2,2,1,2],[2,1,1,2,2,1,2,1,1,2,2,2,1,2],[1,1,2,2,2,1,2,1,1,2,2,2,1,2],[1,1,1,2,1,1,2,2,1,2,1,1,2,2],[2,2,1,2,1,1,2,2,1,2,1,1,2,2],[2,2,1,1,1,2,1,1,2,2,2,1,2,2],[1,1,2,2,1,2,1,1,2,2,2,1,2,2],[1,2,2,2,1,2,1,1,2,2,2,1,2,2],[1,1,2,1,1,2,2,1,2,1,1,2,2,2],[2,1,2,1,1,2,2,1,2,1,1,2,2,2]]
private theorem atLayer14 : possible 14 = layer14 := by
  rw [possible, atLayer13]
  decide
private def layer15 : List (List ℤ) := [[1,2,1,1,2,2,1,2,1,1,2,2,1,1,1],[2,2,1,1,2,2,1,2,1,1,2,2,1,1,1],[2,1,1,1,2,1,1,2,2,1,1,1,2,1,1],[2,2,1,1,2,1,1,2,2,1,1,1,2,1,1],[1,2,2,1,2,1,1,2,2,1,1,1,2,1,1],[2,2,2,1,2,1,1,2,2,1,1,1,2,1,1],[2,2,1,1,1,2,1,2,2,1,1,1,2,1,1],[2,2,1,1,2,2,1,2,2,1,1,1,2,1,1],[1,1,1,2,1,1,2,2,1,2,1,1,2,1,1],[2,2,1,2,1,1,2,2,1,2,1,1,2,1,1],[2,1,1,2,2,1,2,1,1,2,2,1,2,1,1],[1,1,2,2,2,1,2,1,1,2,2,1,2,1,1],[1,1,2,1,1,2,2,1,2,1,1,2,2,1,1],[2,1,2,1,1,2,2,1,2,1,1,2,2,1,1],[2,2,1,1,1,2,1,1,2,2,1,1,1,2,1],[1,1,2,2,1,2,1,1,2,2,1,1,1,2,1],[1,2,2,2,1,2,1,1,2,2,1,1,1,2,1],[2,2,2,1,2,1,1,2,2,1,2,1,1,2,1],[1,2,1,1,2,2,1,2,1,1,2,2,1,2,1],[2,2,1,1,2,2,1,2,1,1,2,2,1,2,1],[1,1,1,2,1,1,2,2,1,2,1,1,2,2,1],[2,2,1,2,1,1,2,2,1,2,1,1,2,2,1],[1,1,2,1,1,2,2,1,2,1,1,2,2,2,1],[2,1,2,1,1,2,2,1,2,1,1,2,2,2,1],[2,1,1,2,2,1,2,1,1,2,2,1,1,1,2],[1,1,2,2,2,1,2,1,1,2,2,1,1,1,2],[1,1,2,1,1,2,2,1,2,1,1,2,2,1,2],[2,1,2,1,1,2,2,1,2,1,1,2,2,1,2],[1,2,1,1,2,2,1,2,1,1,2,2,2,1,2],[2,2,1,1,2,2,1,2,1,1,2,2,2,1,2],[2,2,2,1,2,1,1,2,2,1,2,1,1,2,2],[2,1,1,2,2,1,2,1,1,2,2,2,1,2,2],[1,1,2,2,2,1,2,1,1,2,2,2,1,2,2],[1,1,1,2,1,1,2,2,1,2,1,1,2,2,2],[2,2,1,2,1,1,2,2,1,2,1,1,2,2,2]]
private theorem atLayer15 : possible 15 = layer15 := by
  rw [possible, atLayer14]
  decide
private def layer16 : List (List ℤ) := [[1,1,2,1,1,2,2,1,2,1,1,2,2,1,1,1],[2,1,2,1,1,2,2,1,2,1,1,2,2,1,1,1],[2,2,1,1,1,2,1,1,2,2,1,1,1,2,1,1],[1,1,2,2,1,2,1,1,2,2,1,1,1,2,1,1],[1,2,2,2,1,2,1,1,2,2,1,1,1,2,1,1],[2,2,2,1,2,1,1,2,2,1,2,1,1,2,1,1],[1,2,1,1,2,2,1,2,1,1,2,2,1,2,1,1],[2,2,1,1,2,2,1,2,1,1,2,2,1,2,1,1],[1,1,1,2,1,1,2,2,1,2,1,1,2,2,1,1],[2,2,1,2,1,1,2,2,1,2,1,1,2,2,1,1],[2,1,1,2,2,1,2,1,1,2,2,1,1,1,2,1],[1,1,2,2,2,1,2,1,1,2,2,1,1,1,2,1],[1,1,2,1,1,2,2,1,2,1,1,2,2,1,2,1],[2,1,2,1,1,2,2,1,2,1,1,2,2,1,2,1],[2,2,2,1,2,1,1,2,2,1,2,1,1,2,2,1],[1,1,1,2,1,1,2,2,1,2,1,1,2,2,2,1],[2,2,1,2,1,1,2,2,1,2,1,1,2,2,2,1],[2,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2],[1,1,1,2,1,1,2,2,1,2,1,1,2,2,1,2],[2,2,1,2,1,1,2,2,1,2,1,1,2,2,1,2],[1,1,2,1,1,2,2,1,2,1,1,2,2,2,1,2],[2,1,2,1,1,2,2,1,2,1,1,2,2,2,1,2],[1,2,1,1,2,2,1,2,1,1,2,2,2,1,2,2],[2,2,1,1,2,2,1,2,1,1,2,2,2,1,2,2],[2,2,2,1,2,1,1,2,2,1,2,1,1,2,2,2]]
private theorem atLayer16 : possible 16 = layer16 := by
  rw [possible, atLayer15]
  decide
private def layer17 : List (List ℤ) := [[1,1,1,2,1,1,2,2,1,2,1,1,2,2,1,1,1],[2,2,1,2,1,1,2,2,1,2,1,1,2,2,1,1,1],[2,1,1,2,2,1,2,1,1,2,2,1,1,1,2,1,1],[1,1,2,2,2,1,2,1,1,2,2,1,1,1,2,1,1],[1,1,2,1,1,2,2,1,2,1,1,2,2,1,2,1,1],[2,1,2,1,1,2,2,1,2,1,1,2,2,1,2,1,1],[2,2,2,1,2,1,1,2,2,1,2,1,1,2,2,1,1],[2,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2,1],[1,1,1,2,1,1,2,2,1,2,1,1,2,2,1,2,1],[2,2,1,2,1,1,2,2,1,2,1,1,2,2,1,2,1],[2,2,2,1,2,1,1,2,2,1,2,1,1,2,2,2,1],[2,2,2,1,2,1,1,2,2,1,2,1,1,2,2,1,2],[1,1,1,2,1,1,2,2,1,2,1,1,2,2,2,1,2],[2,2,1,2,1,1,2,2,1,2,1,1,2,2,2,1,2],[1,1,2,1,1,2,2,1,2,1,1,2,2,2,1,2,2],[2,1,2,1,1,2,2,1,2,1,1,2,2,2,1,2,2]]
private theorem atLayer17 : possible 17 = layer17 := by
  rw [possible, atLayer16]
  decide
private def layer18 : List (List ℤ) := [[2,2,2,1,2,1,1,2,2,1,2,1,1,2,2,1,1,1],[2,2,1,1,2,2,1,2,1,1,2,2,1,1,1,2,1,1],[1,1,1,2,1,1,2,2,1,2,1,1,2,2,1,2,1,1],[2,2,1,2,1,1,2,2,1,2,1,1,2,2,1,2,1,1],[2,2,2,1,2,1,1,2,2,1,2,1,1,2,2,1,2,1],[2,2,2,1,2,1,1,2,2,1,2,1,1,2,2,2,1,2],[1,1,1,2,1,1,2,2,1,2,1,1,2,2,2,1,2,2],[2,2,1,2,1,1,2,2,1,2,1,1,2,2,2,1,2,2]]
private theorem atLayer18 : possible 18 = layer18 := by
  rw [possible, atLayer17]
  decide
private def layer19 : List (List ℤ) := [[2,2,2,1,2,1,1,2,2,1,2,1,1,2,2,1,2,1,1],[2,2,2,1,2,1,1,2,2,1,2,1,1,2,2,2,1,2,2]]
private theorem atLayer19 : possible 19 = layer19 := by
  rw [possible, atLayer18]
  decide
private def layer20 : List (List ℤ) := []
private theorem atLayer20 : possible 20 = layer20 := by
  rw [possible, atLayer19]
  decide
private theorem exhausted : possible 20 = [] := atLayer20

theorem no_twenty (r : List ℤ → ℕ) (L : Laws r) (P w : List ℤ) (hP : P ≠ [])
    (h20 : w.length = 20) (h : GreedyWord r P w) : False := by
  have q := greedy_possible r L P w hP h
  simp only [h20,exhausted,List.not_mem_nil] at q

end RunsCertificate

namespace RunsCertificate
open List

structure Recursion (r : List ℤ → ℕ) : Prop where
  one (a : ℤ) : r [a] = 0
  step (w : List ℤ) (h : 1 < w.length) : r w = 1 + r (enc w)

theorem groups_cons_start (a : ℤ) (t : List ℤ) :
    ∃ k zs, groups (a::t) = (a,k+1)::zs := by
  cases h : groups t with
  | nil => exact ⟨0, [], by simp [groups, h, pushRun]⟩
  | cons z zs =>
    rcases z with ⟨b,k⟩
    by_cases hab : a = b
    · exact ⟨k,zs,by simp [groups, h, pushRun, hab]⟩
    · exact ⟨0,(b,k)::zs,by simp [groups, h, pushRun, hab]⟩

theorem groups_append_sep (p t : List ℤ)
    (hsep : ∀ a, p.getLast? = some a → t.head? ≠ some a) :
    groups (p ++ t) = groups p ++ groups t := by
  induction p with
  | nil => simp [groups]
  | cons a p ih =>
    cases p with
    | nil =>
      cases t with
      | nil => simp [groups]
      | cons b t =>
        obtain ⟨k,zs,h⟩ := groups_cons_start b t
        have hne : a ≠ b := by
          intro he; subst b
          exact hsep a (by simp) (by simp)
        change pushRun a (groups (b::t)) = _ ++ groups (b::t)
        rw [h]
        simp [groups,pushRun,hne]
    | cons b p =>
      have hx := ih (by intro x h; exact hsep x (by simpa using h))
      obtain ⟨k,zs,h⟩ := groups_cons_start b p
      change pushRun a (groups ((b::p) ++ t)) = pushRun a (groups (b::p)) ++ _
      rw [hx, h]
      by_cases ha : a = b <;> simp [pushRun,ha]

theorem enc_append_sep (p t : List ℤ)
    (hsep : ∀ a, p.getLast? = some a → t.head? ≠ some a) :
    enc (p ++ t) = enc p ++ enc t := by
  simp [enc,groups_append_sep p t hsep]

theorem enc_replicate (a : ℤ) (n : ℕ) :
    enc (replicate (n + 1) a) = [((n+1:ℕ):ℤ)] := by
  have h (k : ℕ) : groups (replicate (k+1) a) = [(a,k+1)] := by
    induction k with
    | zero => simp [groups,pushRun]
    | succ k ih =>
      rw [replicate_succ,groups,ih]
      simp [pushRun]
  simp [enc,h]

theorem tailSplit (p : List ℤ) (a : ℤ) :
    ∃ u k, p = u ++ replicate k a ∧ u.getLast? ≠ some a := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨[],0,by simp⟩
  | append_singleton p b ih =>
    by_cases hb : b = a
    · subst b
      obtain ⟨u,k,hk,h⟩ := ih
      exact ⟨u,k+1,by rw [hk,replicate_succ',append_assoc],h⟩
    · exact ⟨p++[b],0,by simp [hb]⟩

theorem enc_tailSplit {p u : List ℤ} {k n : ℕ} {a : ℤ}
    (hp : p = u ++ replicate k a) (hu : u.getLast? ≠ some a) (hn : 0 < n) :
    enc (p ++ replicate n a) = enc u ++ [((k+n:ℕ):ℤ)] := by
  subst p
  rw [append_assoc,← replicate_add]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.add_pos_right k hn))
  rw [hm,enc_append_sep,enc_replicate]
  intro b h
  simpa [replicate_succ] using (fun hab : a=b => hu (hab ▸ h))

theorem r_append_distinct {r : List ℤ → ℕ} (R : Recursion r)
    {p : List ℤ} (hp : p ≠ []) {a b : ℤ}
    (ha : p.getLast? ≠ some a) (hb : p.getLast? ≠ some b) :
    r (p ++ [a]) = r (p ++ [b]) := by
  have hlen := List.length_pos_iff.mpr hp
  rw [R.step _ (by simp; omega),R.step (p++[b]) (by simp; omega)]
  rw [enc_append_sep,enc_append_sep]
  · simp [enc,groups,pushRun]
  · intro x hx h; simp at h; subst x; exact hb hx
  · intro x hx h; simp at h; subst x; exact ha hx

end RunsCertificate

namespace RunsCertificate
open List
open OMA.S_oeis_a392406

theorem groups_ne_nil {s : List ℤ} (h : s ≠ []) : groups s ≠ [] := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil h
  obtain ⟨k,zs,h⟩ := groups_cons_start a t
  simp [h]

theorem enc_ne_nil {s : List ℤ} (h : s ≠ []) : enc s ≠ [] := by
  simpa [enc] using groups_ne_nil h

theorem registered_enc (s : List ℤ) : runLengths s = enc s := by
  induction hlen : s.length using Nat.strong_induction_on generalizing s with
  | h n ind =>
    cases s using List.reverseRecOn with
    | nil => rfl
    | append_singleton p a _ =>
      obtain ⟨u,k,hp,hu⟩ := tailSplit p a
      rw [hp,List.append_assoc,← List.replicate_succ'] at hlen ⊢
      have hlu : u.length < n := by simp at hlen; omega
      have hi := ind u.length hlu u rfl
      have hs : ∀ x, u.getLast? = some x → (replicate (k+1) a).head? ≠ some x := by
        intro x hx
        simp [replicate_succ]; rintro rfl; exact hu hx
      have hblock : (replicate (k+1) a).splitBy (· == ·) = [replicate (k+1) a] :=
        List.splitBy_of_isChain (by simp) (List.isChain_replicate_of_rel _ (by simp))
      rw [enc_append_sep u _ hs,enc_replicate,← hi]
      unfold runLengths
      rw [List.splitBy_append, List.map_append, hblock]
      · simp
      · intro x hx y hy
        apply beq_eq_false_iff_ne.mpr
        intro he; subst y
        exact hs x hx hy

theorem rec_r : Recursion resistance where
  one a := by rw [resistance]; simp
  step w hw := by conv_lhs => rw [resistance, if_pos hw, registered_enc]

theorem derives_laws {r : List ℤ → ℕ} (R : Recursion r) : Laws r where
  peel P hP a n hn := by
    obtain ⟨u,k,hp,hu⟩ := tailSplit P a
    let Q := enc u ++ [((k+n:ℕ):ℤ)]
    have eqQ : enc (P++replicate n a) = Q := enc_tailSplit hp hu hn
    refine ⟨Q,by simp [Q],by simp [Q],?_⟩
    intro t ht
    have hlen := List.length_pos_iff.mpr hP
    rw [← append_assoc, R.step _ (by simp; omega), enc_append_sep, eqQ]
    intro b hb
    cases n <;> simp_all [replicate_succ',append_assoc]
  fresh P hP a b s t ha hb he := by
    have hlen := List.length_pos_iff.mpr hP
    rw [R.step _ (by simp; omega), R.step (P++b::t) (by simp; omega),
      enc_append_sep, enc_append_sep, he]
    all_goals intro z hz hz'; simp at hz'; subst z
    · exact (ne_of_lt hb) (by simp [List.getLast!_eq_getLast?_getD,hz])
    · exact (ne_of_lt ha) (by simp [List.getLast!_eq_getLast?_getD,hz])
  except P hP a := by
    obtain ⟨u,k,hp,hu⟩ := tailSplit P a
    refine ⟨(enc u).getLast!.toNat-k, ?_⟩
    intro i j hi hj hei hej
    have hlen := List.length_pos_iff.mpr hP
    rw [R.step _ (by simp; omega), R.step (P++replicate j a) (by simp; omega),
      enc_tailSplit hp hu hi, enc_tailSplit hp hu hj]
    congr 1
    by_cases he : enc u = []
    · simp [he, R.one]
    have aux (t : ℕ) (ht : t ≠ (enc u).getLast!.toNat-k) :
        (enc u).getLast? ≠ some ((k+t:ℕ):ℤ) := by
      intro hx
      have hr : (enc u).getLast! = ((k+t:ℕ):ℤ) := by simp [List.getLast!_eq_getLast?_getD,hx]
      omega
    exact r_append_distinct R he (aux i hei) (aux j hej)

end RunsCertificate

namespace RunsCertificate
open List

def Move (r : List ℤ → ℕ) (p : List ℤ) (j : ℕ) : Prop :=
  0 < j ∧ r (p ++ [(j:ℤ)]) ≠ r p ∧
    ∀ i : ℕ, 0 < i → i < j → r (p ++ [(i:ℤ)]) = r p

theorem big_move_last {r : List ℤ → ℕ} (R : Recursion r)
    {p : List ℤ} (hp : p ≠ []) {j : ℕ} (hj : Move r p j) (big : 2 < j) :
    p.getLast? = some (j:ℤ) := by
  by_contra hn
  by_cases h : p.getLast? = some 1
  · have h₂ : p.getLast? ≠ some 2 := by simp [h]
    have he := r_append_distinct R hp hn h₂
    exact hj.2.1 (he.trans (hj.2.2 2 (by decide) big))
  · have he := r_append_distinct R hp hn h
    exact hj.2.1 (he.trans (hj.2.2 1 (by decide) (by omega)))

def nextWord (j : ℕ → ℕ) (i : ℕ) : ℕ → List ℤ
  | 0 => []
  | k+1 => (j i:ℤ) :: nextWord j (i+1) k

@[simp] theorem nextWord_length (j : ℕ → ℕ) (i k : ℕ) :
    (nextWord j i k).length = k := by
  induction k generalizing i <;> simp [nextWord, *]

theorem no_infinite_moves {r : List ℤ → ℕ} (R : Recursion r) (L : Laws r)
    (no20 : ∀ P w : List ℤ, P ≠ [] → w.length = 20 → GreedyWord r P w → False)
    (P : ℕ → List ℤ) (j : ℕ → ℕ) (hp : ∀ i, P i ≠ [])
    (ha : ∀ i, P (i+1) = P i ++ [(j i:ℤ)]) (hm : ∀ i, Move r (P i) (j i)) : False := by
  have small : ∃ i, j i ≤ 2 := by
    by_contra! h
    have hj : ∀ i, j i = j 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        have he := big_move_last R (hp (i+1)) (hm (i+1)) (h (i+1))
        rw [ha] at he
        simp at he
        omega
    have heq (i : ℕ) : P i = P 0 ++ replicate i (j 0:ℤ) := by
      induction i with
      | zero => simp
      | succ i ih => rw [ha,ih,hj i,replicate_succ',append_assoc]
    obtain ⟨e,he⟩ := L.except (P 0) (hp 0) (j 0:ℤ)
    have ch := (hm (e+1)).2.1
    rw [← ha, heq (e+1+1),heq (e+1)] at ch
    exact ch (he _ _ (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t,ht⟩ := small
  have hs (k : ℕ) : j (t+k) ≤ 2 := by
    induction k with
    | zero => simpa using ht
    | succ k ih =>
      change j (t+k+1) ≤ 2
      by_contra! h
      have he := big_move_last R (hp (t+k+1)) (hm (t+k+1)) h
      rw [ha] at he
      have hsame : j (t+k) = j (t+k+1) := by simpa using he
      exact (not_le_of_gt h) (hsame ▸ ih)
  have walk (i n : ℕ) (h : t ≤ i) : GreedyWord r (P i) (nextWord j i n) := by
    induction n generalizing i with
    | zero => trivial
    | succ n ih =>
      have hix : t + (i-t) = i := by omega
      have hi : j i ≤ 2 := by simpa only [hix] using hs (i-t)
      have hj := hm i
      have hpos := hj.1
      refine ⟨by omega,hj.2.1,?_,?_⟩
      · intro he
        exact hj.2.2 1 (by decide) (by omega)
      · rw [← ha]
        exact ih (i+1) (by omega)
  exact no20 _ _ (hp t) (nextWord_length j t 20) (walk t 20 le_rfl)

end RunsCertificate

namespace RunsCertificate
open OMA.S_oeis_a392406 List

def Alive (s : List ℤ) : Prop := ∀ n : ℕ, ¬ stoppingCriterion (extend^[n] s)

theorem Alive.iter {s : List ℤ} (h : Alive s) (k : ℕ) : Alive (extend^[k] s) := by
  intro n
  simpa only [Function.iterate_add_apply] using h (n+k)

def FirstChangeThm : Prop := ∀ (s : List ℤ) (x : ℤ), 1 < s.length →
    x = (resistance s : ℤ) → Alive s →
    ∃ m : ℕ, 0 < m ∧ resistance (s ++ replicate m x) ≠ resistance s ∧
      (∀ i < m, resistance (s ++ replicate i x) = resistance s) ∧
        extend^[m] s = s ++ replicate m x

def Boundary := {s : List ℤ // 1 < s.length ∧
  s.getLast? ≠ some (resistance s : ℤ) ∧ Alive s}

theorem moved_boundary {s : List ℤ} (hl : 1 < s.length) (hs : Alive s)
    {m : ℕ} (hm : 0 < m) (hc : resistance (s ++ replicate m (resistance s : ℤ)) ≠ resistance s)
    (hit : extend^[m] s = s ++ replicate m (resistance s : ℤ)) :
    ∃ b : Boundary, b.val = s ++ replicate m (resistance s : ℤ) := by
  have hlast : (s ++ replicate m (resistance s : ℤ)).getLast? = some (resistance s : ℤ) := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp [replicate_succ']
  refine ⟨⟨_, by simp; omega, ?_, hit ▸ hs.iter m⟩, rfl⟩
  rw [hlast]
  simpa using (Ne.symm hc)

theorem enc_new_block {s : List ℤ} {x : ℤ} (hs : s.getLast? ≠ some x)
    {j : ℕ} (hj : 0 < j) : enc (s ++ replicate j x) = enc s ++ [(j:ℤ)] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [enc_append_sep, enc_replicate]
  intro a ha
  simp [replicate_succ]
  intro h; subst a; exact hs ha

theorem advance (first : FirstChangeThm) (b : Boundary) :
    ∃ (b' : Boundary) (j : ℕ), enc b'.val = enc b.val ++ [(j:ℤ)] ∧
      Move resistance (enc b.val) j := by
  let s := b.val
  have hl : 1 < s.length := b.property.1
  have ha : Alive s := b.property.2.2
  have hlast : s.getLast? ≠ some (resistance s : ℤ) := b.property.2.1
  obtain ⟨m,hm,hc,hmin,hit⟩ := first s _ hl rfl ha
  obtain ⟨b',hb'⟩ := moved_boundary hl ha hm hc hit
  have key (j : ℕ) (hj : 0 < j) :
      resistance (s ++ replicate j (resistance s : ℤ)) =
        1 + resistance (enc s ++ [(j:ℤ)]) := by
    rw [rec_r.step _ (by simp; omega),enc_new_block hlast hj]
  refine ⟨b',m,?_,hm,?_,?_⟩
  · rw [hb',enc_new_block hlast hm]
  · change resistance (enc s ++ [(m:ℤ)]) ≠ resistance (enc s)
    rw [key m hm, rec_r.step s hl] at hc
    omega
  · intro i hi him
    have h := hmin i him
    rw [key i hi, rec_r.step s hl] at h
    exact Nat.add_left_cancel h

theorem ends (first : FirstChangeThm)
    (no20 : ∀ P w : List ℤ, P ≠ [] → w.length = 20 → GreedyWord resistance P w → False)
    (seed : List ℤ) (hne : seed ≠ []) : ∃ k, stoppingCriterion (extend^[k] seed) := by
  by_contra! h
  have alive : Alive seed := h
  let s := extend seed
  have hs : 1 < s.length := by
    have hl := List.length_pos_iff.mpr hne
    simp [s,extend]; omega
  have ha : Alive s := by simpa [s] using alive.iter 1
  obtain ⟨m,hm,hc,_,hit⟩ := first s _ hs rfl ha
  obtain ⟨b,hb⟩ := moved_boundary hs ha hm hc hit
  classical
  choose next size henc hsize using advance first
  let path (i : ℕ) : Boundary := next^[i] b
  have step (i : ℕ) : path (i+1) = next (path i) := Function.iterate_succ_apply' _ _ _
  apply no_infinite_moves rec_r (derives_laws rec_r) no20
    (fun i => enc (path i).val) (fun i => size (path i))
  · intro i
    apply enc_ne_nil
    have hl := (path i).property.1
    intro he; simp [he] at hl
  · intro i
    rw [step]
    exact henc (path i)
  · intro i
    exact hsize (path i)

end RunsCertificate

namespace RunsCertificate

open List OMA.S_oeis_a392406

private theorem repeat_until_change (s : List ℤ) (x : ℤ) (hx : x = (resistance s : ℤ))
    (n : ℕ) (h : ∀ i < n, resistance (s ++ replicate i x) = resistance s) :
    extend^[n] s = s ++ replicate n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => h i (by omega))]
    simp [extend, h n (by omega), ← hx, replicate_succ', append_assoc]

/-- Unless an iterate already meets the stopping criterion, repeating the next
symbol encounters a first change of resistance. This includes the case where
the current final symbol and the next symbol coincide. -/
theorem first_change (s : List ℤ) (x : ℤ) (hlen : 1 < s.length)
    (hx : x = (resistance s : ℤ))
    (hnever : ∀ n : ℕ, ¬ stoppingCriterion (extend^[n] s)) :
    ∃ m : ℕ, 0 < m ∧ resistance (s ++ replicate m x) ≠ resistance s ∧
      (∀ i < m, resistance (s ++ replicate i x) = resistance s) ∧
      extend^[m] s = s ++ replicate m x := by
  classical
  have hc : ∃ i : ℕ, resistance (s ++ replicate i x) ≠ resistance s := by
    by_contra! he
    obtain ⟨u,k,hs,hu⟩ := tailSplit s x
    have stop (n : ℕ) (hn : 0 < n)
        (hl : (enc u ++ [((k+n:ℕ):ℤ)]).length = 1 ∨
          ∃ p : List ℤ, ∃ a b : ℤ, enc u ++ [((k+n:ℕ):ℤ)] = p ++ [a,b] ∧ a < b) :
        False := by
      apply hnever n
      rw [repeat_until_change s x hx n (fun i _ => he i)]
      refine ⟨by simp; omega, ?_, ?_⟩
      · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [he]
        simp [replicate_succ', hx]
      · rw [registered_enc, enc_tailSplit hs hu hn]
        exact hl
    rcases eq_nil_or_concat' (enc u) with hnil | ⟨p,a,ha⟩
    · exact stop 1 (by decide) (Or.inl (by simp [hnil]))
    · apply stop (a.toNat+1) (by omega)
      exact Or.inr ⟨p,a,((k + (a.toNat+1) : ℕ) : ℤ),by simp [ha,append_assoc],by omega⟩
  let m := Nat.find hc
  have hm : resistance (s ++ replicate m x) ≠ resistance s := Nat.find_spec hc
  have hmpos : 0 < m := by
    by_contra! hm0
    have : m = 0 := by omega
    simp [this] at hm
  have prev (i : ℕ) (hi : i < m) : resistance (s ++ replicate i x) = resistance s :=
    not_not.mp (Nat.find_min hc hi)
  exact ⟨m,hmpos,hm,prev,repeat_until_change s x hx m prev⟩

end RunsCertificate

theorem OMA.solution : type_of% @OMA.S_oeis_a392406.main :=
  RunsCertificate.ends RunsCertificate.first_change
    (RunsCertificate.no_twenty OMA.S_oeis_a392406.resistance
      (RunsCertificate.derives_laws RunsCertificate.rec_r))
