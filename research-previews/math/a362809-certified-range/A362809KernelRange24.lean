import A362809QCert24M12
import A362809RangeTransfer

namespace A362809KernelRange24
open ArithmeticFunction Finset OMA.S_oeis_a362809

theorem obstruction_excluded (v : ℕ) (hv : 0 < v) (bound : v < 10^24) (rough : v.Coprime 2310) :
    2*sigma 1 v ≠ 3*(v+1) :=
  A362809FactorSearch.ofRoot _ A362809QCert24.piece895 v hv (by omega) rough

/-- Hoft's width-one conjecture over the covered finite range. -/
theorem diagram (n : ℕ) (hn : 1 ≤ n) (bound : n < 6*10^24)
    (area : 3*(firstPart n).ncard = sigma 1 n) :
    ∀ k ∈ Icc 1 (rowLen n), (∀ j ∈ Icc 1 k, A249223 n j ≠ 0) → A249223 n k ≤ 1 :=
  A362809PublishedRange.transfer_bound (10^24) obstruction_excluded n hn bound area
end A362809KernelRange24

#print axioms A362809KernelRange24.obstruction_excluded
#print axioms A362809KernelRange24.diagram
