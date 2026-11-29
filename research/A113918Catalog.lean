import OMAStatements.S_oeis_a113918
import research.A113918Paths

namespace ZeroSplit

/-- Apply the certificate directly to the catalog's list-path definition. -/
theorem catalog_reach {b : Nat} (hb : 2 ≤ b) (x : Nat) :
    OMA.S_oeis_a113918.Reach b x ↔ Reaches b x := by
  let R := OMA.S_oeis_a113918.isChunk b
  have edge (a z : Nat) : R a z ↔ z ∈ next b a :=
    catalog_edge hb (Nat.digits b) (Nat.ofDigits b) (Nat.digits_zero b)
      (fun _ hn => Nat.digits_of_two_le_of_pos hb hn) rfl (fun _ _ => rfl) a z
  exact chain_reach_iff edge (List.IsChain R) (fun a => .singleton a)
    (fun _ _ _ => List.isChain_cons_cons) x

end ZeroSplit
