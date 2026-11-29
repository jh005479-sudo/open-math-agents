import Std

/-!
# An exponential family of square-product subsets

Write n = d a² with d > 1 squarefree and a positive. The next integer with the
same squarefree part is d(a+1)². Between the endpoints take the central value
c = da(a+1) and the pairs (a(da+s),(a+1)(da+s)) for 1 ≤ s < d. The first
entries lie strictly below c, the second strictly above it. For any odd number
of pairs, their union together with c has product in the square class of n.
The choice of pairs with indices 2 through d−1 is arbitrary; index 1 fixes
parity. This gives at least 2^(d−2) distinct subsets counted in A305677.

The kernel proof gives a distinct set of integers for each mask, without
assuming d squarefree: least_endpoint uses squarefreeness, in the form
d ∣ r² → d ∣ r, to identify the right endpoint with A072905(n). The one-pair construction
appears in project PR #106135. The result here counts combinations of pairs.
https://oeis.org/A305677
https://github.com/lefttosolve2/open-math-agents/pull/106135
-/
namespace A305677Counting

private def chosen (d k : Nat) :=
  (List.range' 2 (d-2)).filter fun s => k.testBit (s-2)

private theorem mem_chosen {s d k : Nat} :
    s ∈ chosen d k ↔ 2 ≤ s ∧ s < d ∧ k.testBit (s-2) = true := by
  simp only [chosen, List.mem_filter, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,h⟩
    exact ⟨by omega,by omega,h⟩
  · rintro ⟨lo,hi,h⟩
    exact ⟨⟨s-2,by omega,by omega⟩,h⟩

private def indices (d k : Nat) : List Nat :=
  if (chosen d k).length % 2 = 0 then 1::chosen d k else chosen d k

private theorem odd_indices (d k : Nat) : (indices d k).length % 2 = 1 := by
  by_cases h : (chosen d k).length % 2 = 0
  · rw [indices,if_pos h,List.length_cons]
    omega
  · rw [indices,if_neg h]
    omega

private theorem mem_indices {s d k : Nat} (lo : 2 ≤ s) :
    s ∈ indices d k ↔ s < d ∧ k.testBit (s-2) = true := by
  unfold indices
  split <;> simp [mem_chosen,lo,show s ≠ 1 by omega]

private theorem index_bounds {s d k : Nat} (hd : 1 < d) (hs : s ∈ indices d k) :
    0 < s ∧ s < d := by
  by_cases lo : 2 ≤ s
  · exact ⟨by omega,((mem_indices lo).mp hs).1⟩
  · unfold indices at hs
    split at hs <;> simp [mem_chosen] at hs <;> omega

private theorem unique_indices (d k : Nat) : (indices d k).Nodup := by
  have h : (chosen d k).Nodup := List.Pairwise.filter _ List.nodup_range'
  unfold indices
  split
  · exact List.nodup_cons.mpr ⟨fun h => by have := (mem_chosen.mp h).1;omega,h⟩
  · exact h

private def lo (d a s : Nat) := a*(d*a+s)
private def hi (d a s : Nat) := (a+1)*(d*a+s)
private def mid (d a : Nat) := d*a*(a+1)

private theorem locations {d a s : Nat} (ha : 0 < a) (hs : 0 < s) (lt : s < d) :
    d*a^2 < lo d a s ∧ lo d a s < mid d a ∧ mid d a < hi d a s ∧ hi d a s < d*(a+1)^2 := by
  have l : d*a<d*a+s := by omega
  have r : d*a+s<d*(a+1) := by rw [Nat.mul_succ]; omega
  have h₁ := Nat.mul_lt_mul_of_pos_left l ha
  have h₂ := Nat.mul_lt_mul_of_pos_left r ha
  have h₃ := Nat.mul_lt_mul_of_pos_left l (Nat.succ_pos a)
  have h₄ := Nat.mul_lt_mul_of_pos_left r (Nat.succ_pos a)
  simpa only [lo,hi,mid,Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))

/-- The explicit square-product subset, listed in two disjoint blocks. -/
def subset (d a k : Nat) : List Nat :=
  (indices d k).map (lo d a) ++ mid d a :: (indices d k).map (hi d a)

private theorem paired_product (d a : Nat) (L : List Nat) :
    (L.map (lo d a)).prod * (L.map (hi d a)).prod =
      (a*(a+1))^L.length * ((L.map (fun s => d*a+s)).prod)^2 := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ _ L.length,Nat.mul_pow]
    rw [show lo d a s * (L.map (lo d a)).prod * (hi d a s * (L.map (hi d a)).prod) =
          lo d a s * hi d a s * ((L.map (lo d a)).prod * (L.map (hi d a)).prod) by ac_rfl, ih]
    unfold lo hi
    simp only [Nat.mul_pow,Nat.pow_two]
    ac_rfl

theorem square_product (d a k : Nat) : ∃ z, d*a^2 * (subset d a k).prod = z^2 := by
  let L := indices d k
  let t := L.length/2
  have odd := odd_indices d k
  have size : L.length = t+t+1 := by dsimp [t,L]; omega
  refine ⟨d*a*(a*(a+1))^(t+1)*(L.map (fun s => d*a+s)).prod,?_⟩
  change d*a^2 * (L.map (lo d a) ++ mid d a :: L.map (hi d a)).prod = _
  rw [List.prod_append_nat, List.prod_cons, show (L.map (lo d a)).prod * (mid d a * (L.map (hi d a)).prod) =
      mid d a * ((L.map (lo d a)).prod * (L.map (hi d a)).prod) by ac_rfl, paired_product, size,
      Nat.pow_succ (a*(a+1)) (t+t), Nat.pow_add (a*(a+1)) t t, Nat.pow_succ (a*(a+1)) t]
  simp only [mid,Nat.pow_two]
  ac_rfl

private theorem lower_inj {d a s t : Nat} (ha : 0 < a) (h : lo d a s = lo d a t) : s=t :=
  Nat.add_left_cancel (Nat.mul_left_cancel ha h)

private theorem upper_inj {d a s t : Nat} (h : hi d a s = hi d a t) : s=t :=
  Nat.add_left_cancel (Nat.mul_left_cancel (Nat.succ_pos a) h)

private theorem where_lower {d a k x : Nat} (hd : 1 < d) (ha : 0 < a)
    (h : x ∈ (indices d k).map (lo d a)) : d*a^2 < x ∧ x < mid d a := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  have b := index_bounds hd hs
  have q := locations ha b.1 b.2
  exact ⟨q.1,q.2.1⟩

private theorem where_upper {d a k x : Nat} (hd : 1 < d) (ha : 0 < a)
    (h : x ∈ (indices d k).map (hi d a)) : mid d a < x ∧ x < d*(a+1)^2 := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  have b := index_bounds hd hs
  exact (locations ha b.1 b.2).2.2

theorem valid_subset {d a : Nat} (hd : 1 < d) (ha : 0 < a) (k : Nat) :
    (subset d a k).Nodup ∧ ∀ x ∈ subset d a k, d*a^2 < x ∧ x < d*(a+1)^2 := by
  have pivot := locations (d:=d) (s:=1) ha (by decide) hd
  have midBounds : d*a^2 < mid d a ∧ mid d a < d*(a+1)^2 := by omega
  have hL : ((indices d k).map (lo d a)).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (lower_inj ha eq)) (unique_indices d k)
  have hR : ((indices d k).map (hi d a)).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (upper_inj eq)) (unique_indices d k)
  refine ⟨List.nodup_append.mpr ⟨hL, List.nodup_cons.mpr ⟨?_, hR⟩, ?_⟩, ?_⟩
  · intro hm
    exact (Nat.lt_irrefl _) (where_upper hd ha hm).1
  · intro x hx y hy eq
    have h := (where_lower hd ha hx).2
    rcases List.mem_cons.mp hy with rfl | h'
    · omega
    · have := (where_upper hd ha h').1
      omega
  · intro x hx
    rcases List.mem_append.mp hx with l | r
    · have := where_lower hd ha l
      omega
    · rcases List.mem_cons.mp r with rfl | u
      · exact midBounds
      · have := where_upper hd ha u
        omega

private theorem decode {d a k i : Nat} (hd : 1 < d) (ha : 0 < a) (lt : i < d-2) :
    lo d a (i+2) ∈ subset d a k ↔ k.testBit i = true := by
  have b : i+2 < d := by omega
  have l := (locations (s:=i+2) ha (by omega) b).2.1
  constructor
  · intro hx
    rcases List.mem_append.mp hx with left | right
    · obtain ⟨s, hs, eq⟩ := List.mem_map.mp left
      have h := lower_inj ha eq
      subst s
      simpa using ((mem_indices (by omega)).mp hs).2
    · rcases List.mem_cons.mp right with h | h
      · omega
      · have := (where_upper hd ha h).1
        omega
  · intro bit
    apply List.mem_append.mpr
    apply Or.inl
    apply List.mem_map_of_mem
    apply (mem_indices (by omega)).mpr
    exact ⟨b,by simpa using bit⟩

/-- Distinct masks yield distinct underlying sets, even when order is ignored.
Together with valid_subset and square_product this supplies 2^(d-2) witnesses. -/
theorem recover_mask {d a j k : Nat} (hd : 1 < d) (ha : 0 < a)
    (hj : j < 2^(d-2)) (hk : k < 2^(d-2))
    (same : ∀ x, x ∈ subset d a j ↔ x ∈ subset d a k) : j = k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases small : i < d-2
  · have h := same (lo d a (i+2))
    rw [decode hd ha small,decode hd ha small] at h
    cases u : j.testBit i <;> cases v : k.testBit i <;> simp_all
  · have le := Nat.pow_le_pow_right (n:=2) (by decide) (show d-2 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj le),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk le)]

/-- There are 2^(d−2) pairwise different underlying sets in the interval,
each with distinct elements and square product after multiplication by n. -/
theorem counting_family {d a : Nat} (hd : 1 < d) (ha : 0 < a) :
    ∃ family : List (List Nat), family.length = 2^(d-2) ∧
      family.Pairwise (fun u v => ¬ (∀ x, x ∈ u ↔ x ∈ v)) ∧
      ∀ S ∈ family, S.Nodup ∧ (∀ x ∈ S, d*a^2 < x ∧ x < d*(a+1)^2) ∧
        ∃ z, d*a^2*S.prod = z^2 := by
  let size := 2^(d-2)
  let masks := List.finRange size
  refine ⟨masks.map (fun j => subset d a j.val), ?_, ?_, ?_⟩
  · simp [masks,size]
  · have nodup : masks.Nodup := List.nodup_finRange _
    apply List.Pairwise.map _ _ nodup
    intro j k ne same
    exact ne (Fin.ext (recover_mask hd ha j.isLt k.isLt same))
  · intro S hS
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hS
    have h := valid_subset hd ha i.val
    exact ⟨h.1,h.2,square_product d a _⟩

/-- The next integer sharing the square class of d a² is d(a+1)².
The divisibility hypothesis is the squarefree radical property. -/
theorem least_endpoint {d a : Nat} (hd : 0 < d) (ha : 0 < a)
    (radical : ∀ r, d ∣ r^2 → d ∣ r) :
    (d*a^2 < d*(a+1)^2 ∧ ∃ s, (d*a^2)*(d*(a+1)^2) = s^2) ∧
    ∀ k, d*a^2 < k → (∃ r, d*a^2*k = r^2) → d*(a+1)^2 ≤ k := by
  constructor
  · refine ⟨Nat.mul_lt_mul_of_pos_left ?_ hd, d*a*(a+1), ?_⟩
    · simp only [Nat.pow_two,Nat.succ_mul,Nat.mul_succ]; omega
    · simp only [Nat.pow_two]; ac_rfl
  · rintro k above ⟨r,hr⟩
    have ar : a ∣ r := (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
      ⟨d*k,by rw [← hr]; ac_rfl⟩
    obtain ⟨v,rfl⟩ := ar
    have eq : d*k = v^2 := Nat.mul_left_cancel (Nat.pow_pos (n:=2) ha) (by
      calc a^2*(d*k) = d*a^2*k := by ac_rfl
           _ = (a*v)^2 := hr
           _ = a^2*v^2 := Nat.mul_pow _ _ _)
    obtain ⟨j,rfl⟩ := radical v ⟨k,eq.symm⟩
    have kj : k = d*j^2 := Nat.mul_left_cancel hd (by
      calc d*k = (d*j)^2 := eq
           _ = d*(d*j^2) := by simp only [Nat.pow_two]; ac_rfl)
    rw [kj] at above ⊢
    have more : a < j := by
      apply Classical.byContradiction
      intro h
      have q := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (show j ≤ a by omega) 2)
      omega
    exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left more 2)

end A305677Counting
