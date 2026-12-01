import A057905InverseTable

namespace A057905Ternary

def decoded (r : ℤ) (x : ℕ) : ℕ :=
  tableInverse (((r-(valN x : ℤ))%6561).toNat)

theorem decoded_eq {r t : ℤ} {x y : Fin 6488}
    (s : F x.val + F y.val=t) (hm : t ≡ r [ZMOD 6561]) : decoded r x.val=y.val := by
  have congr : (valN y.val : ℤ) ≡ r-(valN x.val:ℤ) [ZMOD 6561] := by
    rw [cast_valN,cast_valN]
    rw [←s] at hm
    simpa using hm.sub_right (F x.val)
  change (valN y.val : ℤ)%6561=(r-(valN x.val:ℤ))%6561 at congr
  unfold decoded
  rw [←congr]
  have cv : ((valN y.val:ℤ)%6561) = ((valN y.val % 6561:ℕ):ℤ) := by exact_mod_cast rfl
  rw [cv,Int.toNat_natCast]
  exact lookup_checked y

def fastSum (r : ℤ) (x : ℕ) : ℤ := (valN x + valN (decoded r x) : ℕ)

/-- The range is a superset. An index recovered beyond the cube bound is harmless. -/
theorem recovered {r t : ℤ} (h : t ∈ bucket r) : ∃ x : Fin 6488, fastSum r x.val=t := by
  obtain ⟨x,y,eqn,hm⟩ := mem_bucket.mp h
  refine ⟨x,?_⟩
  simp only [fastSum,decoded_eq eqn hm,Nat.cast_add,cast_valN]
  exact eqn

/-- A structural two-pointer comparison. Fuel bounds the linear number of removals. -/
def separated : ℕ → List ℤ → List ℤ → Bool
  | _, [], _ | _, _, [] => true
  | 0, _::_, _::_ => false
  | n+1, x::xs, y::ys =>
    if x<y then separated n xs (y::ys)
    else if y<x then separated n (x::xs) ys
    else false

theorem separated_sound {n : ℕ} {xs ys : List ℤ} (hx : xs.Pairwise (·≤·))
    (hy : ys.Pairwise (·≤·)) (ok : separated n xs ys=true) :
    ∀ a ∈ xs, a ∉ ys := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp_all [separated]
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases ys with
      | nil => simp
      | cons y ys =>
        rw [separated] at ok
        obtain ⟨xmin,xt⟩ := List.pairwise_cons.mp hx
        obtain ⟨ymin,yt⟩ := List.pairwise_cons.mp hy
        intro a ha ha'
        split at ok
        next lt =>
          rcases List.mem_cons.mp ha with rfl|ht
          · rcases List.mem_cons.mp ha' with e|h
            · omega
            · have := ymin _ h
              omega
          · exact ih xt hy ok a ht ha'
        next =>
          split at ok
          next lt =>
            rcases List.mem_cons.mp ha' with rfl|ht
            · rcases List.mem_cons.mp ha with e|h
              · omega
              · have := xmin _ h
                omega
            · exact ih hx yt ok a ha ht
          next => cases ok

def leftValues (r : ℤ) (xs : List ℕ) : List ℤ := xs.map (fastSum r)
def rightValues (r : ℤ) (xs : List ℕ) : List ℤ := xs.map (fun x => target-fastSum (target-r) x)

def checkLists (xs ys : List ℤ) : Bool :=
  separated (xs.length+ys.length) (sorted xs) (sorted ys)

theorem checkLists_sound {xs ys : List ℤ} (ok : checkLists xs ys=true) :
    ∀ a ∈ xs, a ∉ ys := by
  intro a hx hy
  exact separated_sound (sorted_order xs) (sorted_order ys) ok a (mem_sorted.mpr hx) (mem_sorted.mpr hy)

theorem no_endpoint_of_fast
    (cert : ∀ r : Fin 6561, checkLists (leftValues r.val (List.range 6488))
      (rightValues r.val (List.range 6488)) = true) :
    ¬ ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a^3+b^3+c^3+d^3=endpoint := by
  intro h
  obtain ⟨r,t,ht,hs⟩ := endpoint_iff.mp h
  obtain ⟨x,ex⟩ := recovered ht
  obtain ⟨y,ey⟩ := recovered hs
  apply checkLists_sound (cert r) t
  · exact List.mem_map.mpr ⟨x.val,List.mem_range.mpr x.isLt,ex⟩
  · exact List.mem_map.mpr ⟨y.val,List.mem_range.mpr y.isLt,by simp [ey]⟩
end A057905Ternary
