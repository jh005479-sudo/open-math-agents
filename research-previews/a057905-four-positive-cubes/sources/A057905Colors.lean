import A057905TreeCheck

namespace A057905Ternary

/-- A candidate Boolean map on a pair sum. No distributional or injectivity
properties of the two index functions are assumed. -/
structure ColorTable where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  low : ℕ
  high : ℕ

def label (g : ColorTable) (t : ℤ) : Bool :=
  let k := t.toNat/6561
  let i := ((g.a*k+g.b)%2147483647)%8192
  let j := ((g.c*k+g.d)%2147483647)%8192
  (g.low.testBit i) ^^ (g.high.testBit j)

def accepts (f : ℤ → Bool) : Option ℤ → Bool
  | none => true
  | some t => f t

def colorTest (g : ColorTable) (r : ℤ) (x : ℕ) : Bool :=
  accepts (label g) (smallSum r x) && accepts (fun t => !(label g t)) (minusSum r x)

/-- If one side of every possible pair gets label true and the complementary
side gets label false, equal sums across the two sides are impossible. -/
theorem no_endpoint_of_colors (cert : ∀ r : Fin 6561, representative r.val →
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g r.val x.val=true) :
    ¬ ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a^3+b^3+c^3+d^3=endpoint := by
  intro h
  obtain ⟨r,rep,t,left,right⟩ := canonical_witness (endpoint_iff.mp h)
  have hn := bucket_nonneg left
  have hm := bucket_nonneg right
  obtain ⟨x,xhit⟩ := ordered_small left (by omega)
  obtain ⟨y,yhit⟩ := ordered_small right (by omega)
  obtain ⟨g,ok⟩ := cert r rep
  have both (i : Fin 6488) : accepts (label g) (smallSum r.val i.val)=true ∧
      accepts (fun t => !(label g t)) (minusSum r.val i.val)=true := by
    simpa only [colorTest,Bool.and_eq_true] using ok i
  have pos := (both x).1
  have neg := (both y).2
  rw [xhit] at pos
  have sub : minusSum r.val y.val=some t := by simp [minusSum,yhit]
  rw [sub] at neg
  simp only [accepts] at pos neg
  simp [pos] at neg
end A057905Ternary
