import A057905FastBuckets

namespace A057905Ternary

def representative (r : ℕ) : Prop := r≤378 ∨ (757≤r ∧ r≤3658)

theorem transport_bucket {t r s : ℤ} (mem : t ∈ bucket r) (congr : r ≡ s [ZMOD 6561]) :
    t ∈ bucket s := by
  obtain ⟨x,y,e,h⟩ := mem_bucket.mp mem
  exact mem_bucket.mpr ⟨x,y,e,h.trans congr⟩

theorem canonical_witness
    (h : ∃ r : Fin 6561, ∃ t ∈ bucket r.val, target-t ∈ bucket (target-r.val)) :
    ∃ r : Fin 6561, representative r.val ∧ ∃ t ∈ bucket r.val, target-t ∈ bucket (target-r.val) := by
  obtain ⟨r,t,left,right⟩ := h
  by_cases chosen : representative r.val
  · exact ⟨r,chosen,t,left,right⟩
  have rlim := r.isLt
  let s : ℤ := (target-r.val)%6561
  have slo : 0 ≤ s := Int.emod_nonneg _ (by decide)
  have shi : s<6561 := Int.emod_lt_of_pos _ (by decide)
  have seq : (s.toNat : ℤ)=s := Int.toNat_of_nonneg slo
  have refl : (target-(r.val:ℤ)) ≡ s [ZMOD 6561] := by simp [s,Int.ModEq]
  have base : (target-(r.val:ℤ)) ≡ (756-(r.val:ℤ)) [ZMOD 6561] :=
    (show target ≡ 756 [ZMOD 6561] by decide).sub_right _
  have smod : s=(756-(r.val:ℤ))%6561 := base
  have ss : representative s.toNat := by
    unfold representative at chosen ⊢
    omega
  refine ⟨⟨s.toNat,by omega⟩,ss,target-t,?_,?_⟩
  · change target-t ∈ bucket (s.toNat:ℤ)
    rw [seq]
    exact transport_bucket right refl
  · change target-(target-t) ∈ bucket (target-(s.toNat:ℤ))
    rw [seq,sub_sub_cancel]
    apply transport_bucket left
    simpa using (Int.ModEq.rfl (a:=target)).sub refl

theorem no_endpoint_of_canonical
    (cert : ∀ r : Fin 6561, representative r.val → checkLists (leftValues r.val (List.range 6488))
      (rightValues r.val (List.range 6488)) = true) :
    ¬ ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a^3+b^3+c^3+d^3=endpoint := by
  intro h
  obtain ⟨r,hr,t,ht,hs⟩ := canonical_witness (endpoint_iff.mp h)
  obtain ⟨x,ex⟩ := recovered ht
  obtain ⟨y,ey⟩ := recovered hs
  apply checkLists_sound (cert r hr) t
  · exact List.mem_map.mpr ⟨x.val,List.mem_range.mpr x.isLt,ex⟩
  · exact List.mem_map.mpr ⟨y.val,List.mem_range.mpr y.isLt,by simp [ey]⟩
end A057905Ternary
