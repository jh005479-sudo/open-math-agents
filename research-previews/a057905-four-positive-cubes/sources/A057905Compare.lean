import A057905Buckets

namespace A057905Ternary

/-- Linear merge test on two ascending lists. Equal heads witness an intersection. -/
def avoids : List ℤ → List ℤ → Bool
  | [], _ => true
  | _::_, [] => true
  | x::xs, y::ys =>
      if x<y then avoids xs (y::ys)
      else if y<x then avoids (x::xs) ys
      else false
termination_by xs ys => xs.length+ys.length

theorem avoids_sound (xs ys : List ℤ) (hx : xs.Pairwise (·≤·))
    (hy : ys.Pairwise (·≤·)) (ok : avoids xs ys=true) :
    ∀ a ∈ xs, a ∉ ys := by
  match xs,ys with
  | [],_ => simp
  | _::_,[] => simp
  | x::xs,y::ys =>
    rw [avoids] at ok
    obtain ⟨x_min,xt⟩ := List.pairwise_cons.mp hx
    obtain ⟨y_min,yt⟩ := List.pairwise_cons.mp hy
    split at ok
    next lt =>
      have tail := avoids_sound xs (y::ys) xt hy ok
      intro a ha ha'
      rcases List.mem_cons.mp ha with rfl|ht
      · rcases List.mem_cons.mp ha' with e|h
        · omega
        · have := y_min _ h
          omega
      · exact tail a ht ha'
    next =>
      split at ok
      next lt =>
        have tail := avoids_sound (x::xs) ys hx yt ok
        intro a ha ha'
        rcases List.mem_cons.mp ha' with rfl|ht
        · rcases List.mem_cons.mp ha with e|h
          · omega
          · have := x_min _ h
            omega
        · exact tail a ha ht
      next => cases ok
termination_by xs.length+ys.length

def sorted (xs : List ℤ) : List ℤ := xs.mergeSort (fun x y => decide (x≤y))

theorem sorted_order (xs : List ℤ) : (sorted xs).Pairwise (·≤·) :=
  List.pairwise_mergeSort' (·≤·) xs

theorem mem_sorted {x : ℤ} {xs : List ℤ} : x ∈ sorted xs ↔ x ∈ xs :=
  (List.mergeSort_perm _ _).mem_iff

def compatibleFree (r : ℤ) : Bool :=
  avoids (sorted (bucket r)) (sorted ((bucket (target-r)).map (target-·)))

theorem no_endpoint_of_buckets
    (certified : ∀ r : Fin 6561, compatibleFree r.val=true) :
    ¬ ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a^3+b^3+c^3+d^3=endpoint := by
  intro h
  obtain ⟨r,t,ht,hs⟩ := endpoint_iff.mp h
  apply avoids_sound _ _ (sorted_order _) (sorted_order _) (certified r) t (mem_sorted.mpr ht)
  apply mem_sorted.mpr
  exact List.mem_map.mpr ⟨target-t,hs,by simp⟩

end A057905Ternary
