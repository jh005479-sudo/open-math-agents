import OMAStatements.S_mo_334899
import Mathlib

/-!
# Odd-characteristic rank of the single-cycle Cayley matrix

For permutations of n labels, a cofactor of the difference of their permutation matrices
detects whether the relative permutation is a single n-cycle. Expanding the determinant
of the two compressed matrices along complementary sets of columns gives a signed
pairing on ordered pairs of equal-size subsets of the remaining labels.

The rows of signed subset maps span every matrix unit in each exterior degree as soon
as 2 is invertible. The span contains the identity and each single-mode vacancy projector.
A signed transposition gives the two-mode recurrence; induction and diagonal expansion
then isolate the matrix units. A rectangular left inverse and the invertible signed
complement pairing give the same rank over the rationals and over every odd prime field.

Question by Sudharsan Rajendiran: https://mathoverflow.net/questions/334899
For the characteristic-zero rank background see Raz and Spieker and the matching
connectivity literature cited in https://arxiv.org/abs/1709.02311.
-/

namespace OMA.SingleCycleRank

variable {ι K : Type} [DecidableEq ι] [Field K]
abbrev Coordinates (ι K : Type) := Finset ι → Finset ι → K

def vacancy (T : Finset ι) : Coordinates ι K :=
  fun I J => if I = J ∧ Disjoint T J then 1 else 0

def exchange (i j : ι) (J : Finset ι) : Finset ι :=
  J.map (Equiv.swap i j).toEmbedding

theorem mem_exchange (i j x : ι) (J : Finset ι) :
    x ∈ exchange i j J ↔ Equiv.swap i j x ∈ J := by
  simp [exchange]

theorem exchange_fixed (i j : ι) (J : Finset ι) (h : i ∈ J ↔ j ∈ J) :
    exchange i j J = J := by
  ext x
  rw [mem_exchange]
  by_cases hi : x = i
  · simpa [hi] using h.symm
  by_cases hj : x = j
  · simpa [hj] using h
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem disjoint_exchange (i j : ι) (T J : Finset ι) (hi : i ∉ T) (hj : j ∉ T) :
    Disjoint T (exchange i j J) ↔ Disjoint T J := by
  simp only [Finset.disjoint_left, mem_exchange]
  constructor <;> intro h x hx
  all_goals
    have hxi : x ≠ i := by rintro rfl; exact hi hx
    have hxj : x ≠ j := by rintro rfl; exact hj hx
    simpa [Equiv.swap_apply_of_ne_of_ne hxi hxj] using h hx

def exchangeCol (i j : ι) (ε : Finset ι → K) (f : Coordinates ι K) : Coordinates ι K :=
  fun I J => ε J * f I (exchange i j J)

/-- Exterior transpositions fix an empty pair of modes and act by minus one on an occupied pair.
The mixed-occupation signs have no effect on this identity. -/
theorem vacancy_pair (i j : ι) (T : Finset ι) (hi : i ∉ T) (hj : j ∉ T)
    (ε : Finset ι → K) (h₀ : ∀ J, i ∉ J → j ∉ J → ε J = 1)
    (h₂ : ∀ J, i ∈ J → j ∈ J → ε J = -1) :
    (2 : K) • vacancy (insert i (insert j T)) =
      (vacancy (insert i T) + vacancy (insert j T) - vacancy T) +
      exchangeCol i j ε (vacancy (insert i T) + vacancy (insert j T) - vacancy T) := by
  funext I J
  by_cases a : i ∈ J <;> by_cases b : j ∈ J
  · have e := exchange_fixed i j J (iff_of_true a b)
    by_cases hit : I = J ∧ Disjoint T J <;> simp [vacancy,exchangeCol,e,h₂ J a b,a,b,Finset.disjoint_insert_left,hit]
  · simp [vacancy,exchangeCol,a,b,Finset.disjoint_insert_left,mem_exchange,
      disjoint_exchange i j T J hi hj]
  · simp [vacancy,exchangeCol,a,b,Finset.disjoint_insert_left,mem_exchange,
      disjoint_exchange i j T J hi hj]
  · have e := exchange_fixed i j J (iff_of_false a b)
    by_cases hit : I = J ∧ Disjoint T J <;> simp [vacancy,exchangeCol,e,h₀ J a b,a,b,Finset.disjoint_insert_left,hit] <;> ring

theorem vacancies_in_span (W : Submodule K (Coordinates ι K)) (h₂ : (2:K) ≠ 0)
    (h₀ : vacancy (∅ : Finset ι) ∈ W) (h₁ : ∀ i : ι, vacancy {i} ∈ W)
    (hs : ∀ i j : ι, i ≠ j → ∃ ε : Finset ι → K,
      (∀ J, i ∉ J → j ∉ J → ε J = 1) ∧ (∀ J, i ∈ J → j ∈ J → ε J = -1) ∧
      ∀ f ∈ W, exchangeCol i j ε f ∈ W) :
    ∀ T : Finset ι, vacancy T ∈ W := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    induction T using Finset.induction_on with
    | empty => exact h₀
    | @insert i T hi _ =>
      induction T using Finset.induction_on with
      | empty => simpa using h₁ i
      | @insert j T hj _ =>
        have hij : i ≠ j := by intro h; exact hi (by simp [h])
        have hiT : i ∉ T := fun h => hi (Finset.mem_insert_of_mem h)
        obtain ⟨ε,e₀,e₂,hs'⟩ := hs i j hij
        have wa : vacancy (insert i T) ∈ W := ih _ (by
          rw [Finset.insert_comm]; exact Finset.ssubset_insert (by simp [hij.symm,hj]))
        have wb : vacancy (insert j T) ∈ W := ih _ (Finset.ssubset_insert hi)
        have wc : vacancy T ∈ W := ih _ ((Finset.ssubset_insert hj).trans (Finset.ssubset_insert hi))
        have wd := W.sub_mem (W.add_mem wa wb) wc
        have we := W.add_mem wd (hs' _ wd)
        rw [← vacancy_pair i j T hiT hj ε e₀ e₂] at we
        simpa [smul_smul,h₂] using W.smul_mem (2:K)⁻¹ we

end OMA.SingleCycleRank

namespace OMA.SingleCycleRank
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

def point (A B : Finset ι) : Coordinates ι K :=
  fun I J => if I = A ∧ J = B then 1 else 0

theorem diagonal_expansion (A : Finset ι) :
    vacancy (K := K) Aᶜ = ∑ T ∈ A.powerset, point T T := by
  classical
  funext I J
  simp only [Finset.sum_apply,point,vacancy]
  by_cases hij : I = J
  · subst I
    have disj : Disjoint Aᶜ J ↔ J ⊆ A := by
      rw [disjoint_comm, Finset.disjoint_left]
      simp only [Finset.mem_compl, not_not]
      rfl
    simp [disj]
  · have z : ∀ T : Finset ι, ¬ (I = T ∧ J = T) := by
      rintro T ⟨rfl,rfl⟩; exact hij rfl
    simp [hij,z]

theorem points_on_diagonal (W : Submodule K (Coordinates ι K))
    (h : ∀ T, vacancy T ∈ W) (A : Finset ι) : point A A ∈ W := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have small : (∑ T ∈ A.powerset.erase A, point T T) ∈ W := by
      apply W.sum_mem
      intro T hT
      obtain ⟨hne,ht⟩ := Finset.mem_erase.mp hT
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp ht,hne⟩)
    have total := h Aᶜ
    rw [diagonal_expansion] at total
    have eq := Finset.sum_erase_add A.powerset (fun T => point (K:=K) T T)
      (Finset.mem_powerset.mpr (show A ⊆ A from fun _ h => h))
    rw [← eq] at total
    simpa using W.sub_mem total small

theorem transport_set {A B : Finset ι} (h : A.card = B.card) :
    ∃ σ : Equiv.Perm ι, B.map σ.toEmbedding = A := by
  classical
  let f : B ≃ A := Fintype.equivOfCardEq (by simpa using h.symm)
  let c : {x : ι // x ∉ B} ≃ {x : ι // x ∉ A} := Fintype.equivOfCardEq (by
    simp [Fintype.card_subtype_compl, h])
  let σ := (Equiv.sumCompl (· ∈ B)).symm.trans ((f.sumCongr c).trans (Equiv.sumCompl (· ∈ A)))
  refine ⟨σ, Finset.eq_of_subset_of_card_le ?_ (by simp [h])⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  simpa [σ, Equiv.sumCompl_symm_apply_of_pos hy] using (f ⟨y,hy⟩).property

theorem every_unit (W : Submodule K (Coordinates ι K))
    (hd : ∀ T, point T T ∈ W)
    (hp : ∀ σ : Equiv.Perm ι, ∃ ε : Finset ι → K, (∀ J, ε J ≠ 0) ∧
      ∀ f ∈ W, (fun I J => ε J * f I (J.map σ.toEmbedding)) ∈ W)
    {A B : Finset ι} (h : A.card = B.card) : point A B ∈ W := by
  classical
  obtain ⟨σ,hσ⟩ := transport_set h
  obtain ⟨ε,hε,hp'⟩ := hp σ
  have hw := W.smul_mem (ε B)⁻¹ (hp' _ (hd A))
  have eq : (ε B)⁻¹ • (fun I J => ε J * point A A I (J.map σ.toEmbedding)) = point A B := by
    funext I J
    by_cases hj : J = B
    · subst J
      by_cases hi : I = A <;> simp [point,hi,hσ,hε]
    · have hn : J.map σ.toEmbedding ≠ A := by
        rw [← hσ]; exact fun h' => hj (Finset.map_inj.mp h')
      simp [point,hj,hn]
  exact eq ▸ hw

end OMA.SingleCycleRank

namespace OMA.SingleCycleRank
variable {α : Type} [LinearOrder α]

noncomputable def ordinalSign (k : ℕ) {A B : Finset α} (ha : A.card = k) (hb : B.card = k)
    (f : A ≃ B) : ℤˣ :=
  Equiv.Perm.sign (((A.orderIsoOfFin ha).toEquiv.trans f).trans (B.orderIsoOfFin hb).toEquiv.symm)

theorem ordinalSign_comp (k : ℕ) {A B C : Finset α} (ha : A.card = k) (hb : B.card = k)
    (hc : C.card = k) (f : A ≃ B) (g : B ≃ C) :
    ordinalSign k ha hc (f.trans g) = ordinalSign k hb hc g * ordinalSign k ha hb f := by
  unfold ordinalSign
  rw [← Equiv.Perm.sign_trans]
  congr 1
  ext i
  simp

theorem ordinalSign_self (k : ℕ) {A : Finset α} (ha : A.card = k) (f : Equiv.Perm A) :
    ordinalSign k ha ha f = Equiv.Perm.sign f := by
  exact Equiv.Perm.sign_trans_trans_symm f (A.orderIsoOfFin ha).toEquiv

def carry (σ : Equiv.Perm α) (A B : Finset α) (h : A.map σ.toEmbedding = B) : A ≃ B where
  toFun x := ⟨σ x, h ▸ Finset.mem_map_of_mem _ x.property⟩
  invFun y := ⟨σ.symm y, by
    have hy : (y : α) ∈ A.map σ.toEmbedding := h.symm ▸ y.property
    simpa using hy⟩
  left_inv _ := Subtype.ext (σ.symm_apply_apply _)
  right_inv _ := Subtype.ext (σ.apply_symm_apply _)

theorem carry_card {σ : Equiv.Perm α} {A B : Finset α} (h : A.map σ.toEmbedding = B) :
    B.card = A.card := by rw [← h,Finset.card_map]

noncomputable def orientation (σ : Equiv.Perm α) (A B : Finset α)
    (h : A.map σ.toEmbedding = B) : ℤˣ :=
  ordinalSign A.card rfl (carry_card h) (carry σ A B h)

theorem mapped_mul (σ τ : Equiv.Perm α) (A : Finset α) :
    A.map (σ*τ).toEmbedding = (A.map τ.toEmbedding).map σ.toEmbedding := by
  rw [Finset.map_map]
  rfl

theorem orientation_comp (σ τ : Equiv.Perm α) (A B C : Finset α)
    (h : A.map τ.toEmbedding = B) (j : B.map σ.toEmbedding = C) :
    orientation (σ*τ) A C ((mapped_mul σ τ A).trans (h ▸ j)) =
      orientation σ B C j * orientation τ A B h := by
  have hAC : A.map (σ*τ).toEmbedding = C := by rw [mapped_mul,h,j]
  have cp : carry (σ*τ) A C hAC = (carry τ A B h).trans (carry σ B C j) := by ext; rfl
  unfold orientation
  rw [cp, ordinalSign_comp A.card rfl (carry_card h) (carry_card hAC)]
  congr 1
  generalize_proofs
  congr 1
  exact (carry_card h).symm

variable {K : Type} [Field K]

noncomputable def signedEntry (σ : Equiv.Perm α) (I J : Finset α) : K :=
  if h : J.map σ.toEmbedding = I then (((orientation σ J I h : ℤˣ) : ℤ) : K) else 0

theorem entry_mul (σ τ : Equiv.Perm α) (I J : Finset α) :
    signedEntry (K:=K) (σ*τ) I J =
      ((((orientation τ J (J.map τ.toEmbedding) rfl : ℤˣ) : ℤ) : K)) *
      signedEntry σ I (J.map τ.toEmbedding) := by
  by_cases h : (J.map τ.toEmbedding).map σ.toEmbedding = I
  · have ht := (mapped_mul σ τ J).trans h
    simp only [signedEntry,dif_pos ht,dif_pos h,orientation_comp σ τ J (J.map τ.toEmbedding) I rfl h,
      Units.val_mul,Int.cast_mul]
    ring
  · have ht : J.map (σ*τ).toEmbedding ≠ I := by simpa only [mapped_mul] using h
    simp [signedEntry,ht,h]

end OMA.SingleCycleRank

namespace OMA.SingleCycleRank
variable {α : Type} [LinearOrder α] {K : Type} [Field K]

theorem fixes_set (σ : Equiv.Perm α) (A : Finset α) (hf : ∀ x ∈ A, σ x = x) :
    A.map σ.toEmbedding = A := by
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  simpa [hf y hy] using hy

theorem orientation_fixed (σ : Equiv.Perm α) (A : Finset α) (hf : ∀ x ∈ A, σ x = x) :
    orientation σ A A (fixes_set σ A hf) = 1 := by
  have e : carry σ A A (fixes_set σ A hf) = 1 := by
    ext x
    exact hf x x.property
  unfold orientation
  rw [ordinalSign_self,e,Equiv.Perm.sign_one]

theorem orientation_swap_both (i j : α) (A : Finset α) (hij : i ≠ j) (hi : i ∈ A) (hj : j ∈ A) :
    orientation (Equiv.swap i j) A A (exchange_fixed i j A (iff_of_true hi hj)) = -1 := by
  let u : A := ⟨i,hi⟩
  let v : A := ⟨j,hj⟩
  have e : carry (Equiv.swap i j) A A (exchange_fixed i j A (iff_of_true hi hj)) =
      Equiv.swap u v := by
    ext x
    change Equiv.swap i j x.val = (Equiv.swap u v x).val
    by_cases a : x = u
    · subst x; simp [u,v]
    by_cases b : x = v
    · subst x; simp [u,v]
    rw [Equiv.swap_apply_of_ne_of_ne a b, Equiv.swap_apply_of_ne_of_ne]
    · exact fun eq => a (Subtype.ext eq)
    · exact fun eq => b (Subtype.ext eq)
  unfold orientation
  rw [ordinalSign_self,e,Equiv.Perm.sign_swap (fun eq => hij (congrArg Subtype.val eq))]

def liftSet {m : ℕ} (A : Finset (Fin m)) : Finset (Fin (m+1)) := A.map (Fin.succEmb m)
def liftPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m+1)) :=
  Equiv.Perm.decomposeFin.symm (0,τ)

@[simp] theorem liftPerm_succ {m : ℕ} (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    liftPerm τ j.succ = (τ j).succ := by simp [liftPerm]

theorem liftSet_map {m : ℕ} (τ : Equiv.Perm (Fin m)) (J : Finset (Fin m)) :
    (liftSet J).map (liftPerm τ).toEmbedding = liftSet (J.map τ.toEmbedding) := by
  unfold liftSet
  rw [Finset.map_map,Finset.map_map]
  congr 1

noncomputable def compressed {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) : Coordinates (Fin m) K :=
  fun I J => signedEntry σ (liftSet I) (liftSet J)
noncomputable def rowSpan (m : ℕ) (K : Type) [Field K] : Submodule K (Coordinates (Fin m) K) :=
  Submodule.span K (Set.range compressed)

noncomputable def weight {m : ℕ} (τ : Equiv.Perm (Fin m)) (J : Finset (Fin m)) : K :=
  (((orientation (liftPerm τ) (liftSet J) (liftSet (J.map τ.toEmbedding)) (liftSet_map τ J) : ℤˣ) : ℤ) : K)

theorem weight_ne_zero {m : ℕ} (τ : Equiv.Perm (Fin m)) (J : Finset (Fin m)) : weight (K:=K) τ J ≠ 0 :=
  ((orientation (liftPerm τ) (liftSet J) (liftSet (J.map τ.toEmbedding)) (liftSet_map τ J)).isUnit.map
    (Int.castRingHom K)).ne_zero

theorem compressed_mul {m : ℕ} (σ : Equiv.Perm (Fin (m+1))) (τ : Equiv.Perm (Fin m)) (I J : Finset (Fin m)) :
    compressed (K:=K) (σ * liftPerm τ) I J = weight τ J * compressed σ I (J.map τ.toEmbedding) := by
  unfold compressed weight
  rw [entry_mul]
  generalize_proofs
  simp only [liftSet_map]

theorem rowSpan_stable {m : ℕ} (τ : Equiv.Perm (Fin m)) (f : Coordinates (Fin m) K) (hf : f ∈ rowSpan m K) :
    (fun I J => weight τ J * f I (J.map τ.toEmbedding)) ∈ rowSpan m K := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨σ,rfl⟩ := hf
    have e : (fun I J => weight τ J * compressed (K:=K) σ I (J.map τ.toEmbedding)) =
        compressed (σ * liftPerm τ) := by funext I J; exact (compressed_mul σ τ I J).symm
    rw [e]
    exact Submodule.subset_span ⟨_,rfl⟩
  | zero =>
    convert (rowSpan m K).zero_mem using 1
    ext I J
    simp
  | add x y _ _ hx hy =>
    convert (rowSpan m K).add_mem hx hy using 1
    ext I J
    simp [mul_add]
  | smul a x _ hx =>
    convert (rowSpan m K).smul_mem a hx using 1
    ext I J
    simp [smul_eq_mul,mul_left_comm]

end OMA.SingleCycleRank

namespace OMA.SingleCycleRank
variable {m : ℕ} {K : Type} [Field K]

theorem liftSet_inj {I J : Finset (Fin m)} : liftSet I = liftSet J ↔ I = J :=
  Finset.map_inj

@[simp] theorem mem_liftSet (x : Fin m) (J : Finset (Fin m)) :
    x.succ ∈ liftSet J ↔ x ∈ J := by simp [liftSet]

@[simp] theorem zero_not_mem_liftSet (J : Finset (Fin m)) :
    (0 : Fin (m+1)) ∉ liftSet J := by simp [liftSet]

theorem signedEntry_fixed {α : Type} [LinearOrder α] (σ : Equiv.Perm α) (I J : Finset α)
    (h : ∀ x ∈ J, σ x = x) : signedEntry (K:=K) σ I J = if I = J then 1 else 0 := by
  have eq := fixes_set σ J h
  by_cases same : I = J
  · subst I; simp [signedEntry,eq,orientation_fixed σ J h]
  · simp [signedEntry,eq,same,Ne.symm same]

theorem compressed_one : compressed (K:=K) (1 : Equiv.Perm (Fin (m+1))) = vacancy ∅ := by
  funext I J
  unfold compressed
  rw [signedEntry_fixed (1 : Equiv.Perm (Fin (m+1))) _ _ (fun _ _ => rfl)]
  simp [vacancy,liftSet_inj]

theorem compressed_hole (i : Fin m) : compressed (K:=K) (Equiv.swap i.succ 0) = vacancy {i} := by
  funext I J
  by_cases hi : i ∈ J
  · have zero_mem : (0 : Fin (m+1)) ∈ (liftSet J).map (Equiv.swap i.succ 0).toEmbedding := by
      exact Finset.mem_map.mpr ⟨i.succ,(mem_liftSet i J).mpr hi,Equiv.swap_apply_left _ _⟩
    have ne : (liftSet J).map (Equiv.swap i.succ 0).toEmbedding ≠ liftSet I := by
      intro h; rw [h] at zero_mem; exact zero_not_mem_liftSet _ zero_mem
    simp [compressed,signedEntry,ne,vacancy,hi]
  · have hf : ∀ x ∈ liftSet J, Equiv.swap i.succ 0 x = x := by
      intro x hx; apply Equiv.swap_apply_of_ne_of_ne <;> rintro rfl
      · exact hi ((mem_liftSet _ _).mp hx)
      · exact zero_not_mem_liftSet _ hx
    simp [compressed,signedEntry_fixed _ _ _ hf,vacancy,hi,liftSet_inj]

theorem lift_swap (i j : Fin m) : liftPerm (Equiv.swap i j) = Equiv.swap i.succ j.succ := by
  ext x
  refine Fin.cases ?_ (fun a => ?_) x
  · simp [liftPerm,Equiv.swap_apply_def,Ne.symm (Fin.succ_ne_zero i),Ne.symm (Fin.succ_ne_zero j)]
  · by_cases h : a = i
    · subst a; simp
    by_cases g : a = j
    · subst a; simp
    simp [Equiv.swap_apply_def,h,g]

theorem weight_swap_fixed (i j : Fin m) (J : Finset (Fin m)) (h : i ∈ J ↔ j ∈ J) :
    weight (K:=K) (Equiv.swap i j) J =
      (((orientation (Equiv.swap i.succ j.succ) (liftSet J) (liftSet J)
        (exchange_fixed _ _ _ (by simpa using h)) : ℤˣ) : ℤ) : K) := by
  have e : J.map (Equiv.swap i j).toEmbedding = J := exchange_fixed i j J h
  unfold weight
  simp only [e,lift_swap]

theorem swap_weight_empty (i j : Fin m) (J : Finset (Fin m)) (hi : i ∉ J) (hj : j ∉ J) :
    weight (K:=K) (Equiv.swap i j) J = 1 := by
  rw [weight_swap_fixed i j J (iff_of_false hi hj)]
  have hf : ∀ x ∈ liftSet J, Equiv.swap i.succ j.succ x = x := by
    intro x hx; apply Equiv.swap_apply_of_ne_of_ne <;> rintro rfl
    · exact hi ((mem_liftSet _ _).mp hx)
    · exact hj ((mem_liftSet _ _).mp hx)
  simp only [orientation_fixed _ _ hf,Units.val_one,Int.cast_one]

theorem swap_weight_full (i j : Fin m) (J : Finset (Fin m)) (hij : i ≠ j) (hi : i ∈ J) (hj : j ∈ J) :
    weight (K:=K) (Equiv.swap i j) J = -1 := by
  rw [weight_swap_fixed i j J (iff_of_true hi hj)]
  rw [orientation_swap_both _ _ _ (by simpa using hij) ((mem_liftSet _ _).mpr hi) ((mem_liftSet _ _).mpr hj)]
  simp

/-- The signed partial-permutation matrices span every elementary matrix on each exterior degree. -/
theorem compressed_spans (h₂ : (2 : K) ≠ 0) {A B : Finset (Fin m)} (h : A.card = B.card) :
    point A B ∈ rowSpan m K := by
  apply every_unit _ _ _ h
  · apply points_on_diagonal
    apply vacancies_in_span _ h₂
    · rw [← compressed_one]; exact Submodule.subset_span ⟨_, rfl⟩
    · intro i; rw [← compressed_hole]; exact Submodule.subset_span ⟨_, rfl⟩
    · intro i j hij
      exact ⟨weight (Equiv.swap i j),swap_weight_empty i j,fun J => swap_weight_full i j J hij,
        rowSpan_stable (Equiv.swap i j)⟩
  · intro τ
    exact ⟨weight τ,weight_ne_zero τ,rowSpan_stable τ⟩

end OMA.SingleCycleRank

namespace OMA.SingleCycleRank
variable {m : ℕ} {K : Type} [Field K]
abbrev Pairs (m : ℕ) := {p : Finset (Fin m) × Finset (Fin m) // p.1.card = p.2.card}

noncomputable def features (m : ℕ) (K : Type) [Field K] :
    Matrix (Equiv.Perm (Fin (m+1))) (Pairs m) K := fun σ p => compressed σ p.val.1 p.val.2

def restrictRows : Coordinates (Fin m) K →ₗ[K] (Pairs m → K) where
  toFun f := fun p => f p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restricted_in_span {f : Coordinates (Fin m) K} (hf : f ∈ rowSpan m K) :
    restrictRows f ∈ Submodule.span K (Set.range (features m K).row) := by
  have h : restrictRows f ∈ (rowSpan m K).map restrictRows := Submodule.mem_map_of_mem hf
  change restrictRows f ∈ (Submodule.span K (Set.range compressed)).map restrictRows at h
  rw [Submodule.map_span,← Set.range_comp] at h
  exact h

theorem feature_left_inverse (h₂ : (2 : K) ≠ 0) :
    ∃ X : Matrix (Pairs m) (Equiv.Perm (Fin (m+1))) K, X * features m K = 1 := by
  classical
  have make_row (p : Pairs m) : ∃ v, (features m K).vecMulLinear v =
      (1 : Matrix (Pairs m) (Pairs m) K) p := by
    have h := restricted_in_span (compressed_spans h₂ p.property)
    rw [← range_vecMulLinear] at h
    have eq : restrictRows (point (K:=K) p.val.1 p.val.2) = (1 : Matrix (Pairs m) (Pairs m) K) p := by
      ext q
      change (if q.val.1 = p.val.1 ∧ q.val.2 = p.val.2 then 1 else 0) = _
      by_cases e : p = q
      · subst q; simp
      · have ne : ¬(q.val.1 = p.val.1 ∧ q.val.2 = p.val.2) := fun a => e (Subtype.ext (Prod.ext a.1 a.2)).symm
        simp [ne,e]
    rw [eq] at h
    exact h
  choose v hv using make_row
  exact ⟨v,funext fun p => hv p⟩

theorem feature_rank (h₂ : (2 : K) ≠ 0) : (features m K).rank = Fintype.card (Pairs m) := by
  classical
  obtain ⟨X,hX⟩ := feature_left_inverse (m:=m) h₂
  exact le_antisymm (Matrix.rank_le_card_width _) (by
    simpa only [hX, Matrix.rank_one] using Matrix.rank_mul_le_right X (features m K))

theorem left_inverse_sandwich {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : Matrix ι κ K) (X : Matrix κ ι K) (hX : X * F = 1)
    (C : Matrix κ κ K) (u : IsUnit C) : (F * C * F.transpose).rank = Fintype.card κ := by
  have ht : F.transpose * X.transpose = 1 := by rw [← Matrix.transpose_mul,hX, Matrix.transpose_one]
  have recover : X * (F * C * F.transpose) * X.transpose = C := by
    calc X * (F * C * F.transpose) * X.transpose = (X * F) * C * (F.transpose * X.transpose) := by simp only [Matrix.mul_assoc]
         _ = C := by rw [hX,ht,one_mul,mul_one]
  have hc : C.rank = Fintype.card κ := by obtain ⟨c,rfl⟩ := u; exact Matrix.rank_unit c
  apply le_antisymm
  · calc (F * C * F.transpose).rank ≤ (F * C).rank := Matrix.rank_mul_le_left _ _
         _ ≤ F.rank := Matrix.rank_mul_le_left _ _
         _ ≤ Fintype.card κ := F.rank_le_card_width
  · calc Fintype.card κ = C.rank := hc.symm
         _ = (X * (F * C * F.transpose) * X.transpose).rank := congrArg Matrix.rank recover.symm
         _ ≤ (X * (F * C * F.transpose)).rank := Matrix.rank_mul_le_left _ _
         _ ≤ (F * C * F.transpose).rank := Matrix.rank_mul_le_right _ _

theorem sandwich_rank (h₂ : (2 : K) ≠ 0) (C : Matrix (Pairs m) (Pairs m) K)
    (u : IsUnit C) : (features m K * C * (features m K).transpose).rank = Fintype.card (Pairs m) := by
  obtain ⟨X,hX⟩ := feature_left_inverse (m:=m) h₂
  exact left_inverse_sandwich _ X hX C u

end OMA.SingleCycleRank

namespace OMA.SingleCycleRank
open Equiv Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K]

def lap (σ : Perm n) (K : Type) [Field K] : Matrix n n K := 1 - σ.permMatrix K

theorem perm_entry (σ : Perm n) (i j : n) : σ.permMatrix K i j = if σ i = j then 1 else 0 := by
  simp [Perm.permMatrix,PEquiv.toMatrix_apply,eq_comm]

theorem invariant_kernel (σ : Perm n) (v : n → K) (hv : ∀ i, v (σ i) = v i) :
    (lap σ K).mulVec v = 0 := by
  rw [lap,sub_mulVec,one_mulVec,permMatrix_mulVec]
  exact sub_eq_zero.mpr (funext fun x => (hv x).symm)

theorem lap_det (σ : Perm n) (i : n) : (lap σ K).det = 0 := by
  exact det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    (invariant_kernel σ (fun _ => (1:K)) (fun _ => rfl)) (i:=i) (one_mem _)

theorem cycle_criterion [Nontrivial n] (σ : Perm n) :
    (σ.IsCycle ∧ σ.support.card = Fintype.card n) ↔ ∀ x y, σ.SameCycle x y := by
  classical
  constructor
  · rintro ⟨hc,hs⟩
    have e : σ.support = Finset.univ := Finset.eq_univ_of_card _ hs
    have mov (x : n) : σ x ≠ x := Perm.mem_support.mp (e ▸ Finset.mem_univ x)
    exact fun x y => hc.sameCycle (mov x) (mov y)
  · intro h
    have mov (x : n) : σ x ≠ x := by
      obtain ⟨y,hy⟩ := exists_ne x
      exact fun he => hy ((h x y).eq_of_left he).symm
    have e : σ.support = Finset.univ := Finset.eq_univ_of_forall fun x => Perm.mem_support.mpr (mov x)
    obtain ⟨x⟩ := ‹Nontrivial n›.to_nonempty
    exact ⟨⟨x,mov x,fun {y} _ => h x y⟩,by rw [e,Finset.card_univ]⟩

theorem adj_outside_orbit (σ : Perm n) (i j x : n) (hx : ¬σ.SameCycle i x) :
    (lap σ K).adjugate i j = 0 := by
  classical
  let v : n → K := fun y => if σ.SameCycle y x then 1 else 0
  have hv : ∀ y, v (σ y) = v y := by simp [v,Perm.sameCycle_apply_left]
  have vi : v i = 0 := by simp [v,hx]
  have vx : v x = 1 := by simp [v,Perm.SameCycle.rfl]
  rw [adjugate_apply]
  apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v:=v) (i:=x)
  · rw [updateRow_mulVec,invariant_kernel _ _ hv,single_dotProduct,one_mul,vi]
    ext y; by_cases hy : y = j <;> simp [Function.update,hy]
  · rw [vx]; exact one_mem _

theorem constant_on_cycle (σ : Perm n) {V : Type} (f : n → V) (h : ∀ x, f (σ x) = f x)
    {i j : n} (hc : σ.SameCycle i j) : f i = f j := by
  obtain ⟨k,rfl⟩ := hc.exists_nat_pow_eq
  clear hc
  induction k with
  | zero => simp
  | succ k ih => simpa [pow_succ',Perm.mul_apply,h] using ih

theorem adj_eq_on_cycles (σ : Perm n) (a b i j : n) (hi : σ.SameCycle a i) (hj : σ.SameCycle b j) :
    (lap σ K).adjugate a b = (lap σ K).adjugate i j := by
  let A := lap σ K
  have ld : A * A.adjugate = 0 := by rw [mul_adjugate,lap_det σ a,zero_smul]
  have rd : A.adjugate * A = 0 := by rw [adjugate_mul,lap_det σ a,zero_smul]
  change (1 - σ.permMatrix K) * A.adjugate = 0 at ld
  change A.adjugate * (1 - σ.permMatrix K) = 0 at rd
  rw [sub_mul,one_mul,sub_eq_zero,PEquiv.toMatrix_toPEquiv_mul] at ld
  rw [mul_sub,mul_one,sub_eq_zero,PEquiv.mul_toMatrix_toPEquiv] at rd
  apply Eq.trans (constant_on_cycle σ (fun x => A.adjugate x b) (fun x => congrFun (congrFun ld x) b |>.symm) hi)
  apply constant_on_cycle σ (A.adjugate i) _ hj
  intro x
  simpa using congrFun (congrFun rd i) (σ x)

end OMA.SingleCycleRank

namespace OMA.SingleCycleRank
open Equiv Matrix
variable {m : ℕ} {K : Type} [Field K]

theorem rotate_minor_det (m : ℕ) :
    ((lap (finRotate (m+1)) K).submatrix Fin.succ Fin.succ).det = 1 := by
  let r := finRotate (m+1)
  have diff (i j : Fin m) (h : j ≤ i) : r i.succ ≠ j.succ := by
    intro eq
    have val := congrArg Fin.val eq
    change (r i.succ).val = j.val+1 at val
    simp only [r,coe_finRotate,Fin.val_succ] at val
    split at val <;> omega
  have ut : ((lap r K).submatrix Fin.succ Fin.succ).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [lap,Matrix.one_apply,ne_of_gt h,diff i j h.le,submatrix_apply]
  rw [det_of_isUpperTriangular ut]
  simp [lap,diff,submatrix_apply]

theorem rotate_adjugate (m : ℕ) (hm : 2 ≤ m+1) : (lap (finRotate (m+1)) K).adjugate = fun _ _ => 1 := by
  let r := finRotate (m+1)
  have : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.mpr hm
  have allcy : ∀ x y, r.SameCycle x y := (cycle_criterion r).mp
    ⟨isCycle_finRotate_of_le hm,by simp [r,support_finRotate_of_le hm]⟩
  have h00 : (lap r K).adjugate 0 0 = 1 := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simpa [Fin.succAbove_zero] using rotate_minor_det (K:=K) m
  ext i j
  exact (adj_eq_on_cycles r i j 0 0 (allcy _ _) (allcy _ _)).trans h00

theorem lap_conjugate {n : Type} [Fintype n] [DecidableEq n] (g s : Equiv.Perm n) :
    lap (s * g * s⁻¹) K = (lap g K).submatrix s.symm s.symm := by
  ext i j
  simp only [lap,Matrix.sub_apply,submatrix_apply,perm_entry,Perm.mul_apply,Perm.inv_def,Matrix.one_apply]
  simp [Equiv.apply_eq_iff_eq_symm_apply]

theorem full_adjugate (g : Perm (Fin (m+1))) (hm : 2 ≤ m+1)
    (h : g.IsCycle ∧ g.support.card = m+1) : (lap g K).adjugate = fun _ _ => 1 := by
  have hc : IsConj (finRotate (m+1)) g := Perm.isConj_of_cycleType_eq (by
    rw [cycleType_finRotate_of_le hm,h.1.cycleType,h.2])
  obtain ⟨s,hs⟩ := isConj_iff.mp hc
  rw [← hs,lap_conjugate,adjugate_submatrix_equiv_self,rotate_adjugate m hm]
  rfl

theorem other_adjugate (g : Perm (Fin (m+1))) (hm : 2 ≤ m+1)
    (h : ¬(g.IsCycle ∧ g.support.card = m+1)) : (lap g K).adjugate = 0 := by
  classical
  have : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.mpr hm
  have bad : ¬∀ x y, g.SameCycle x y := by
    intro good; exact h (by simpa using (cycle_criterion g).mpr good)
  push Not at bad
  obtain ⟨a,b,hab⟩ := bad
  ext i j
  by_cases hia : g.SameCycle i a
  · exact adj_outside_orbit g i j b (fun hib => hab (hia.symm.trans hib))
  · exact adj_outside_orbit g i j a hia

end OMA.SingleCycleRank

namespace OMA.SingleCycleRank
open Matrix Equiv
variable {m : ℕ} {K : Type} [Field K]

theorem perm_adjugate {n : Type} [DecidableEq n] [Fintype n] (s : Perm n) :
    (s.permMatrix K).adjugate = (((Perm.sign s : ℤˣ) : ℤ) : K) • s⁻¹.permMatrix K := by
  have h : s⁻¹.permMatrix K * s.permMatrix K = 1 := by rw [← permMatrix_mul]; simp
  calc (s.permMatrix K).adjugate = (s⁻¹.permMatrix K * s.permMatrix K) * (s.permMatrix K).adjugate := by rw [h,one_mul]
       _ = _ := by rw [Matrix.mul_assoc,mul_adjugate,det_permutation,Matrix.mul_smul,Matrix.mul_one]

/-- Delete the distinguished coordinate from both rows and columns. The column convention
for this matrix is that input j maps to output s j. -/
def block (s : Perm (Fin (m+1))) (K : Type) [Field K] : Matrix (Fin m) (Fin m) K :=
  (s.permMatrix K).transpose.submatrix Fin.succ Fin.succ

theorem signed_cofactor (s t : Perm (Fin (m+1))) (hm : 2 ≤ m+1) :
    (block s K - block t K).det =
      (((Perm.sign s : ℤˣ) : ℤ) : K) * OMA.S_mo_334899.adj (m+1) K s t := by
  classical
  let g := s⁻¹ * t
  let D := s.permMatrix K - t.permMatrix K
  have hD : D = lap g K * s.permMatrix K := by
    simp [D,lap,sub_mul,← permMatrix_mul,g]
  have d00 : (block s K - block t K).det = D.adjugate 0 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    change _ = (-1:K) ^ ((0:Fin (m+1)).val + (0:Fin (m+1)).val) * _
    simp only [Fin.val_zero, add_zero,pow_zero,one_mul,Fin.succAbove_zero]
    exact det_transpose (D.submatrix Fin.succ Fin.succ)
  rw [d00,hD,adjugate_mul_distrib,perm_adjugate,Matrix.smul_mul]
  by_cases hc : g.IsCycle ∧ g.support.card = m+1
  · let U : Matrix (Fin (m+1)) (Fin (m+1)) K := fun _ _ => 1
    have ha : (lap g K).adjugate = U := full_adjugate g hm hc
    have hu : s⁻¹.permMatrix K * U = U := PEquiv.toMatrix_toPEquiv_mul s⁻¹ U
    have ha' : OMA.S_mo_334899.adj (m+1) K s t = 1 := by
      change (if g.IsCycle ∧ g.support.card = m+1 then (1 : K) else 0) = 1
      exact if_pos hc
    rw [ha,hu,ha']
    rfl
  · rw [other_adjugate g hm hc,Matrix.mul_zero,smul_zero]
    simp [OMA.S_mo_334899.adj,show ¬((s⁻¹*t).IsCycle ∧ (s⁻¹*t).support.card=m+1) from hc]

end OMA.SingleCycleRank

namespace OMA.SingleCycleRank
open Equiv
variable {m : ℕ}
abbrev Modes (m : ℕ) := Finset (Fin m)
abbrev MatchPair (s t : Perm (Fin (m+1))) (p : Pairs m) :=
  (liftSet p.val.2).map s.toEmbedding = liftSet p.val.1 ∧
  (liftSet p.val.2ᶜ).map t.toEmbedding = liftSet p.val.1ᶜ

noncomputable def unsucc (A : Modes m) : liftSet A ≃ A := (Finset.equivMap (Fin.succEmb m) A).symm
theorem unsucc_succ (A : Modes m) (x : liftSet A) : (unsucc A x).val.succ = x.val :=
  congrArg Subtype.val ((Finset.equivMap (Fin.succEmb m) A).apply_symm_apply x)

noncomputable def partition (A : Modes m) : liftSet A ⊕ liftSet Aᶜ ≃ Fin m :=
  (((unsucc A).sumCongr ((unsucc Aᶜ).trans (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)))).trans
    (Equiv.sumCompl (· ∈ A)))

theorem partition_left (A : Modes m) (x : liftSet A) : (partition A (Sum.inl x)).succ = x.val := by
  exact unsucc_succ A x
theorem partition_right (A : Modes m) (x : liftSet Aᶜ) : (partition A (Sum.inr x)).succ = x.val := by
  exact unsucc_succ Aᶜ x

noncomputable def chart (A : Modes m) (k l : ℕ) (ha : (liftSet A).card = k)
    (hc : (liftSet Aᶜ).card = l) : Fin k ⊕ Fin l ≃ Fin m :=
  (((liftSet A).orderIsoOfFin ha).toEquiv.sumCongr ((liftSet Aᶜ).orderIsoOfFin hc).toEquiv).trans (partition A)

noncomputable def shuffle (p : Pairs m) : ℤˣ :=
  let I := p.val.1
  let J := p.val.2
  let cJ := chart J (liftSet J).card (liftSet Jᶜ).card rfl rfl
  let cI := chart I (liftSet J).card (liftSet Jᶜ).card
    (by simpa [liftSet,I,J] using p.property) (by simp [liftSet,I,J,Finset.card_compl,p.property])
  Perm.sign (cJ.symm.trans cI)

noncomputable def glue (s t : Perm (Fin (m+1))) (p : Pairs m) (hp : MatchPair s t p) : Perm (Fin m) :=
  let I := p.val.1
  let J := p.val.2
  (partition J).symm.trans (((carry s _ _ hp.1).sumCongr (carry t _ _ hp.2)).trans (partition I))

theorem glue_left (s t : Perm (Fin (m+1))) (p : Pairs m) (hp : MatchPair s t p) (x : Fin m) (hx : x ∈ p.val.2) :
    (glue s t p hp x).succ = s x.succ := by
  let u : liftSet p.val.2 := ⟨x.succ,(mem_liftSet _ _).mpr hx⟩
  have e : partition p.val.2 (Sum.inl u) = x := Fin.succ_inj.mp (partition_left _ u)
  change ((partition p.val.1) _).succ = _
  conv_lhs => rw [← e]
  simp only [Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]
  exact partition_left _ _

theorem glue_right (s t : Perm (Fin (m+1))) (p : Pairs m) (hp : MatchPair s t p) (x : Fin m) (hx : x ∉ p.val.2) :
    (glue s t p hp x).succ = t x.succ := by
  let u : liftSet p.val.2ᶜ := ⟨x.succ,(mem_liftSet _ _).mpr (Finset.mem_compl.mpr hx)⟩
  have e : partition p.val.2 (Sum.inr u) = x := Fin.succ_inj.mp (partition_right _ u)
  change ((partition p.val.1) _).succ = _
  conv_lhs => rw [← e]
  simp only [Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]
  exact partition_right _ _

theorem glue_sign (s t : Perm (Fin (m+1))) (p : Pairs m) (hp : MatchPair s t p) :
    Perm.sign (glue s t p hp) =
      orientation s _ _ hp.1 * orientation t _ _ hp.2 * shuffle p := by
  let I := p.val.1
  let J := p.val.2
  let k := (liftSet J).card
  let l := (liftSet Jᶜ).card
  let ik : (liftSet I).card = k := carry_card hp.1
  let il : (liftSet Iᶜ).card = l := carry_card hp.2
  let cj := chart J k l rfl rfl
  let ci := chart I k l ik il
  let a : Perm (Fin k) := (((liftSet J).orderIsoOfFin rfl).toEquiv.trans (carry s _ _ hp.1)).trans
    ((liftSet I).orderIsoOfFin ik).toEquiv.symm
  let b : Perm (Fin l) := (((liftSet Jᶜ).orderIsoOfFin rfl).toEquiv.trans (carry t _ _ hp.2)).trans
    ((liftSet Iᶜ).orderIsoOfFin il).toEquiv.symm
  have e : glue s t p hp = cj.symm.trans ((a.sumCongr b).trans ci) := by
    apply Equiv.ext
    intro x
    obtain ⟨y,rfl⟩ := cj.surjective x
    change glue s t p hp (cj y) = ci ((a.sumCongr b) (cj.symm (cj y)))
    rw [Equiv.symm_apply_apply]
    cases y <;> simp [glue,cj,ci,chart,a,b,I,J]
  rw [e,Perm.sign_trans_trans,Perm.sign_sumCongr]
  rfl

end OMA.SingleCycleRank

namespace OMA.SingleCycleRank
open Equiv
variable {m : ℕ}
abbrev Coloring (m : ℕ) := Perm (Fin m) × Modes m
abbrev Agrees (s t : Perm (Fin (m+1))) (a : Coloring m) :=
  (∀ j ∈ a.2, (a.1 j).succ = s j.succ) ∧ (∀ j ∉ a.2, (a.1 j).succ = t j.succ)

def indexOf (a : Coloring m) : Pairs m := ⟨⟨a.2.map a.1.toEmbedding,a.2⟩,Finset.card_map _⟩

theorem map_lift_agree (s : Perm (Fin (m+1))) (π : Perm (Fin m)) (J : Modes m)
    (h : ∀ j ∈ J, (π j).succ = s j.succ) :
    (liftSet J).map s.toEmbedding = liftSet (J.map π.toEmbedding) := by
  unfold liftSet
  rw [Finset.map_map,Finset.map_map]
  simp only [Finset.map_eq_image]
  apply Finset.image_congr
  intro j hj
  exact (h j hj).symm

theorem map_compl_modes (π : Perm (Fin m)) (J : Modes m) :
    Jᶜ.map π.toEmbedding = (J.map π.toEmbedding)ᶜ := by ext x; simp

theorem match_index (s t : Perm (Fin (m+1))) (a : Coloring m) (ha : Agrees s t a) :
    MatchPair s t (indexOf a) := by
  exact ⟨map_lift_agree s a.1 _ ha.1,
    (map_lift_agree t a.1 a.2ᶜ (fun j hj => ha.2 j (Finset.mem_compl.mp hj))).trans
      (congrArg liftSet (map_compl_modes a.1 a.2))⟩

noncomputable def colorEquiv (s t : Perm (Fin (m+1))) :
    {a : Coloring m // Agrees s t a} ≃ {p : Pairs m // MatchPair s t p} where
  toFun a := ⟨indexOf a.val,match_index s t a.val a.property⟩
  invFun p := ⟨(glue s t p.val p.property,p.val.val.2),
    glue_left s t p.val p.property,glue_right s t p.val p.property⟩
  left_inv a := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply Equiv.ext
    intro j
    apply Fin.succ_inj.mp
    by_cases hj : j ∈ a.val.2
    · exact (glue_left s t (indexOf a.val) (match_index s t a.val a.property) j hj).trans (a.property.1 _ hj).symm
    · exact (glue_right s t (indexOf a.val) (match_index s t a.val a.property) j hj).trans (a.property.2 _ hj).symm
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    let π := glue s t p.val p.property
    change p.val.val.2.map π.toEmbedding = p.val.val.1
    apply liftSet_inj.mp
    exact (map_lift_agree s π _ (glue_left s t p.val p.property)).symm.trans p.property.1

end OMA.SingleCycleRank

namespace OMA.SingleCycleRank
open Equiv Matrix
variable {m : ℕ} {K : Type} [Field K]

theorem block_entry (s : Perm (Fin (m+1))) (i j : Fin m) :
    block s K i j = if i.succ = s j.succ then 1 else 0 := by
  change s.permMatrix K j.succ i.succ = _
  rw [perm_entry]
  by_cases h : s j.succ = i.succ
  · rw [if_pos h,if_pos h.symm]
  · rw [if_neg h,if_neg (Ne.symm h)]

noncomputable def colorWeight (a : Coloring m) : K :=
  (((Perm.sign a.1 : ℤˣ) : ℤ) : K) * (-1) ^ a.2ᶜ.card

theorem sum_valid {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (f : α → K) :
    (∑ a, if P a then f a else 0) = ∑ a : {x // P x}, f a.val := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

theorem det_colorings (s t : Perm (Fin (m+1))) :
    (block s K - block t K).det = ∑ a : {a : Coloring m // Agrees s t a}, colorWeight a.val := by
  classical
  rw [← sum_valid, Fintype.sum_prod_type]
  rw [det_apply']
  apply Finset.sum_congr rfl
  intro π _
  simp only [Matrix.sub_apply,sub_eq_add_neg]
  rw [Fintype.prod_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.prod_neg]
  simp only [block_entry,Finset.prod_boole,Finset.mem_compl]
  by_cases hs : ∀ j ∈ J, (π j).succ = s j.succ <;> by_cases ht : ∀ j ∉ J, (π j).succ = t j.succ
  all_goals simp [Agrees,hs,ht,colorWeight] <;> split_ifs <;> first | assumption | contradiction | rfl | grind

def compPair (p : Pairs m) : Pairs m :=
  ⟨(p.val.1ᶜ,p.val.2ᶜ),by simp [Finset.card_compl,p.property]⟩

def compPerm (m : ℕ) : Perm (Pairs m) where
  toFun := compPair
  invFun := compPair
  left_inv p := by apply Subtype.ext; simp [compPair]
  right_inv p := by apply Subtype.ext; simp [compPair]

noncomputable def coefficient (p : Pairs m) : K :=
  (-1)^p.val.2ᶜ.card * (((shuffle p : ℤˣ) : ℤ) : K)

theorem coef_unit (p : Pairs m) : IsUnit (coefficient (K:=K) p) :=
  ((isUnit_one.neg).pow _).mul ((shuffle p).isUnit.map (Int.castRingHom K))

theorem mixed_expansion (s t : Perm (Fin (m+1))) :
    (block s K - block t K).det =
    ∑ p, coefficient (K:=K) p * features m K s p * features m K t (compPair p) := by
  classical
  rw [det_colorings]
  let term : Pairs m → K := fun p => coefficient p * features m K s p * features m K t (compPair p)
  have vanish (p : Pairs m) (h : ¬MatchPair s t p) : term p = 0 := by
    by_cases hs : (liftSet p.val.2).map s.toEmbedding = liftSet p.val.1
    · have ht : (liftSet p.val.2ᶜ).map t.toEmbedding ≠ liftSet p.val.1ᶜ := fun e => h ⟨hs,e⟩
      simp [term,features,compressed,signedEntry,compPair,ht]
    · simp [term,features,compressed,signedEntry,hs]
  have remove : (∑ p : {p : Pairs m // MatchPair s t p}, term p) = ∑ p, term p := by
    rw [← sum_valid]
    exact Finset.sum_congr rfl fun p _ => by by_cases hp : MatchPair s t p <;> simp [hp,vanish]
  change _ = ∑ p, term p
  rw [← remove]
  symm
  apply Fintype.sum_equiv (colorEquiv s t).symm
  intro p
  let a := p.val
  have hs := p.property.1
  have ht := p.property.2
  change term a = (((Perm.sign (glue s t p.val p.property) : ℤˣ) : ℤ) : K) * (-1)^a.val.2ᶜ.card
  have fs : features m K s p.val = (((orientation s _ _ hs : ℤˣ) : ℤ) : K) := dif_pos hs
  have ft : features m K t (compPair p.val) = (((orientation t _ _ ht : ℤˣ) : ℤ) : K) := dif_pos ht
  unfold term
  dsimp only [a]
  rw [glue_sign,fs,ft]
  simp only [coefficient,Units.val_mul,Int.cast_mul]
  ring

end OMA.SingleCycleRank

namespace OMA.SingleCycleRank
open Equiv Matrix
variable {m : ℕ} {K : Type} [Field K]

noncomputable def coupling (m : ℕ) (K : Type) [Field K] : Matrix (Pairs m) (Pairs m) K :=
  Matrix.diagonal coefficient * (compPerm m).permMatrix K

theorem coupling_unit : IsUnit (coupling m K) := by
  rw [isUnit_iff_isUnit_det,coupling,det_mul,det_diagonal,det_permutation]
  exact (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (coef_unit i).ne_zero))).mul ((Perm.sign (compPerm m)).isUnit.map (Int.castRingHom K))

noncomputable def rowSign (m : ℕ) (K : Type) [Field K] :
    Matrix (Perm (Fin (m+1))) (Perm (Fin (m+1))) K :=
  Matrix.diagonal (fun s => (((Perm.sign s : ℤˣ) : ℤ) : K))

theorem factorization (hm : 2 ≤ m+1) :
    rowSign m K * OMA.S_mo_334899.adj (m+1) K =
      (features m K * coupling m K) * (features m K).transpose := by
  classical
  rw [Matrix.mul_assoc, coupling,Matrix.mul_assoc,PEquiv.toMatrix_toPEquiv_mul]
  ext s t
  rw [rowSign,Matrix.diagonal_mul,← signed_cofactor s t hm,mixed_expansion,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [Matrix.diagonal_mul]
  change coefficient p * features m K s p * features m K t (compPair p) =
    features m K s p * (coefficient p * features m K t (compPair p))
  ring

theorem adjacency_rank (hm : 2 ≤ m+1) (h₂ : (2 : K) ≠ 0) :
    (OMA.S_mo_334899.adj (m+1) K).rank = Fintype.card (Pairs m) := by
  have hu : IsUnit (rowSign m K).det := by
    rw [rowSign,det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun s _ => ((Perm.sign s).isUnit.map (Int.castRingHom K)).ne_zero))
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det (rowSign m K) _ hu, factorization hm]
  exact sandwich_rank h₂ _ coupling_unit

/-- Pair the chosen inputs with the unchosen outputs in a disjoint second copy. -/
def pairSubset (m : ℕ) : Pairs m ≃ {S : Finset (Fin m ⊕ Fin m) // S.card = m} where
  toFun p := ⟨p.val.1.disjSum p.val.2ᶜ,by
    rw [Finset.card_disjSum,p.property,Finset.card_add_card_compl,Fintype.card_fin]⟩
  invFun S := ⟨(S.val.toLeft,S.val.toRightᶜ),by
    have h := (Finset.card_toLeft_add_card_toRight (u:=S.val)).trans S.property
    simp only [Finset.card_compl,Fintype.card_fin]
    omega⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv S := by apply Subtype.ext; simp [Finset.toLeft_disjSum_toRight]

theorem pairs_card (m : ℕ) : Fintype.card (Pairs m) = (2*m).choose m := by
  rw [Fintype.card_congr (pairSubset m),Fintype.card_finset_len]
  simp [two_mul]

theorem odd_field_rank (hm : 2 ≤ m+1) (h₂ : (2 : K) ≠ 0) :
    (OMA.S_mo_334899.adj (m+1) K).rank = (2*m).choose m :=
  (adjacency_rank hm h₂).trans (pairs_card m)

end OMA.SingleCycleRank

theorem OMA.solution : type_of% @OMA.S_mo_334899.main := by
  intro n p hn hp hodd
  have : Fact p.Prime := ⟨hp⟩
  have h₂ : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by simpa only [ZMod.ringChar_zmod_n] using hodd)
  cases n with
  | zero => omega
  | succ m => rw [OMA.SingleCycleRank.adjacency_rank hn h₂,OMA.SingleCycleRank.adjacency_rank hn (by norm_num : (2:ℚ) ≠ 0)]
