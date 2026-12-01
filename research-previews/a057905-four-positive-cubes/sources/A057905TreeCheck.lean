import A057905SortedTree

namespace A057905Ternary

def smallSum (r : ℤ) (x : ℕ) : Option ℤ :=
  let y := decoded r x
  if x≤y ∧ y<6488 then
    let s := valN x + valN y
    if s≤819241142202 then some (s:ℤ) else none
  else none

theorem ordered_small {r t : ℤ} (h : t ∈ bucket r) (limit : t≤target) :
    ∃ x : Fin 6488, smallSum r x.val=some t := by
  obtain ⟨x,y,e,hm⟩ := mem_bucket.mp h
  have run (a b : Fin 6488) (order : a.val≤b.val) (eqn : F a.val+F b.val=t) :
      smallSum r a.val=some t := by
    have dec := decoded_eq eqn hm
    have cs : ((valN a.val + valN b.val : ℕ) : ℤ) = t := by
      simpa only [Nat.cast_add,cast_valN] using eqn
    have bound : valN a.val+valN b.val≤819241142202 := by
      unfold target at limit
      omega
    simp [smallSum,dec,order,b.isLt,bound,cs]
  by_cases order : x.val≤y.val
  · exact ⟨x,run x y order e⟩
  · exact ⟨y,run y x (by omega) (by simpa [add_comm] using e)⟩

theorem bucket_nonneg {r t : ℤ} (h : t ∈ bucket r) : 0≤t := by
  obtain ⟨x,y,e,_⟩ := mem_bucket.mp h
  rw [←e,←cast_valN,←cast_valN]
  positivity

def minusSum (r : ℤ) (x : ℕ) : Option ℤ := (smallSum (target-r) x).map (target-·)

def regionClear (r : ℤ) (h : ℕ) : Bool :=
  separated (2^(h+1)) (orderedTree (smallSum r) h 0) (orderedTree (minusSum r) h 0)

attribute [local irreducible] orderedTree separated smallSum

/-- All 6,488 possible indices lie in the dyadic interval of height 13. -/
theorem no_endpoint_of_tree (cert : ∀ r : Fin 6561, representative r.val → regionClear r.val 13=true) :
    ¬ ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a^3+b^3+c^3+d^3=endpoint := by
  intro h
  obtain ⟨r,rep,t,left,right⟩ := canonical_witness (endpoint_iff.mp h)
  have hn := bucket_nonneg left
  have hm := bucket_nonneg right
  obtain ⟨x,xhit⟩ := ordered_small left (by omega)
  obtain ⟨y,yhit⟩ := ordered_small right (by omega)
  have xlim : x.val<0+2^13 := by have := x.isLt; norm_num; omega
  have ylim : y.val<0+2^13 := by have := y.isLt; norm_num; omega
  have beq : minusSum r.val y.val=some t := by simp [minusSum,yhit]
  obtain ⟨_,ordL,memL⟩ := tree_spec (smallSum r.val) 13 0
  obtain ⟨_,ordR,memR⟩ := tree_spec (minusSum r.val) 13 0
  exact separated_sound (n:=2^(13+1)) ordL ordR (cert r rep) t (memL _ _ (by omega) xlim xhit)
      (memR _ _ (by omega) ylim beq)
end A057905Ternary
