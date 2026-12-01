import OMAStatements.S_mo_501537
import Mathlib

/-!
# Bounding group order from the number of subgroups

Can two nonisomorphic, nonabelian finite simple groups have the same number N of subgroups? This reduction proves that each candidate has order at most (N-3)^2. Thus, at any fixed N, only finitely many multiplication tables need examination. It also proves that a proper group embedding strictly increases the subgroup count. In particular, the count distinguishes all alternating groups A_n, n >= 2. The reduction leaves the equal-order table pairs and the different-order pairs without an embedding in either direction.

For the order bound, use the Chermak-Delgado measure |H| |C_G(H)|. The relative index inequalities give m(H)m(K) <= m(H intersect K)m(H join K). A maximizer M of largest cardinality is normal: its join with any conjugate still maximizes, so that conjugate equals M. In a nonabelian simple group the center is trivial, and M is trivial or the entire group, in either case giving maximum |G|. Therefore |H|^2 <= |G| for every abelian H. This standard measure argument is formalized here. See Ben Brewster and Elizabeth Wilcox, Some groups with computable Chermak-Delgado lattices, Theorem 2.3. https://doi.org/10.1017/S0004972712000196

If M is the maximum element order then M^2 <= |G|. Every nonidentity element belongs to a nontrivial cyclic proper subgroup. Group elements by the cyclic subgroup they generate. There are at most N-2 nonempty fibers, each of size at most M-1. Thus M^2-1 <= |G|-1 <= (M-1)(N-2), giving M <= N-3 and then |G| <= (N-3)^2. Equal counts and an embedding force isomorphism for any two finite groups. Extending even permutations along the natural inclusion of finite sets proves the alternating-family assertion.

As an independent data check, LMFDB returned 141 groups with simple=True, abelian=False, all_subgroups_known=True. Their published subgroup counts were pairwise distinct. The file checks the list length and lack of repetitions in Lean. The correspondence of each input count to its group comes from the database. For example A_8 and PSL(3,4) both have order 20160, with 48337 and 44877 subgroups respectively. This is a check of the returned rows, not a completeness claim for all groups through their largest order. Data query: https://www.lmfdb.org/api/gps_groups/?simple=True&abelian=False&all_subgroups_known=True&_fields=label,order,number_subgroups,tex_name

Source question: https://mathoverflow.net/questions/501537
-/

namespace MO501537

open Subgroup
variable {G : Type*} [Group G]

private noncomputable def measure (H : Subgroup G) : ℕ :=
  Nat.card H * Nat.card (centralizer (H : Set G))

theorem card_times_rel {H K : Subgroup G} (h : H ≤ K) :
    Nat.card H * H.relIndex K = Nat.card K := by
  have e := relIndex_mul_relIndex (⊥ : Subgroup G) H K bot_le h
  simpa only [relIndex_bot_left] using e

theorem centralizer_join (H K : Subgroup G) :
    centralizer ((H ⊔ K : Subgroup G) : Set G) = centralizer (H : Set G) ⊓ centralizer (K : Set G) := by
  apply le_antisymm (le_inf (centralizer_le (show H ≤ H ⊔ K from le_sup_left))
    (centralizer_le (show K ≤ H ⊔ K from le_sup_right)))
  apply le_centralizer_iff.mpr
  exact sup_le (le_centralizer_iff.mp inf_le_left) (le_centralizer_iff.mp inf_le_right)

variable [Finite G]

theorem subgroup_product_bound (H K : Subgroup G) :
    Nat.card H * Nat.card K ≤ Nat.card (H ⊓ K : Subgroup G) * Nat.card (H ⊔ K : Subgroup G) := by
  have e := card_times_rel (H := H ⊓ K) (K := K) inf_le_right
  rw [inf_relIndex_right] at e
  have b := relIndex_le_of_le_right (H := H) (K := K) (L := H ⊔ K) le_sup_right (by unfold relIndex Subgroup.index; exact Nat.card_pos.ne')
  have f := card_times_rel (H := H) (K := H ⊔ K) le_sup_left
  calc
    _ = Nat.card (H ⊓ K : Subgroup G) * (Nat.card H * H.relIndex K) := by rw [← e]; ring
    _ ≤ Nat.card (H ⊓ K : Subgroup G) * (Nat.card H * H.relIndex (H ⊔ K)) := by gcongr
    _ = _ := by rw [f]

theorem measure_product (H K : Subgroup G) :
    measure H * measure K ≤ measure (H ⊓ K) * measure (H ⊔ K) := by
  have h := subgroup_product_bound H K
  have l := subgroup_product_bound (centralizer (H : Set G)) (centralizer (K : Set G))
  rw [← centralizer_join] at l
  have leC : centralizer (H : Set G) ⊔ centralizer (K : Set G) ≤ centralizer ((H ⊓ K : Subgroup G) : Set G) :=
    sup_le (centralizer_le (show H ⊓ K ≤ H from inf_le_left)) (centralizer_le (show H ⊓ K ≤ K from inf_le_right))
  have c := l.trans (Nat.mul_le_mul_left _ (card_le_of_le leC))
  unfold measure
  calc
    _ = (Nat.card H * Nat.card K) * (Nat.card (centralizer (H : Set G)) * Nat.card (centralizer (K : Set G))) := by ring
    _ ≤ _ := Nat.mul_le_mul h c
    _ = _ := by ring

theorem measure_map (e : G ≃* G) (H : Subgroup G) :
    measure H ≤ measure (H.map e.toMonoidHom) := by
  unfold measure
  rw [card_map_of_injective e.injective]
  apply Nat.mul_le_mul_left
  have h := card_le_of_le (map_centralizer_le_centralizer_image (H : Set G) e.toMonoidHom)
  rw [card_map_of_injective e.injective] at h
  exact h

theorem exists_dominating_normal :
    ∃ M : Subgroup G, M.Normal ∧ ∀ H : Subgroup G, measure H ≤ measure M := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  obtain ⟨T, _, hT⟩ := Finset.exists_max_image Finset.univ (measure (G := G)) Finset.univ_nonempty
  have ht (A : Subgroup G) : measure A ≤ measure T := hT A (Finset.mem_univ _)
  let F := Finset.univ.filter fun A : Subgroup G => measure A = measure T
  have mem (A : Subgroup G) : A ∈ F ↔ measure A = measure T := by simp [F]
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image F (fun A => Nat.card A) ⟨T,(mem T).2 rfl⟩
  have hm := (mem M).1 hM
  refine ⟨M, normal_iff_map_conj_eq.mpr ?_, fun A => (ht A).trans hm.ge⟩
  intro g
  let V := M.map (MulAut.conj g).toMonoidHom
  have hv : measure V = measure T := le_antisymm (ht V) (hm.ge.trans (measure_map (MulAut.conj g) M))
  have hsup : measure (M ⊔ V) = measure T := by
    apply le_antisymm (ht _)
    have b := measure_product M V
    rw [hm,hv] at b
    have d := b.trans (Nat.mul_le_mul_right _ (ht (M ⊓ V)))
    have hp : 0 < measure T := Nat.mul_pos Nat.card_pos Nat.card_pos
    exact Nat.le_of_mul_le_mul_left d hp
  have eq := eq_of_le_of_card_ge (H := M) (K := M ⊔ V) le_sup_left (hmax _ ((mem _).2 hsup))
  have vle : V ≤ M := le_sup_right.trans eq.ge
  exact eq_of_le_of_card_ge vle (by change Nat.card M ≤ Nat.card (M.map (MulAut.conj g).toMonoidHom); rw [card_map_of_injective (MulAut.conj g).injective])

theorem simple_measure_bound [IsSimpleGroup G] (hn : ¬ ∀ x y : G, x*y=y*x) (H : Subgroup G) :
    measure H ≤ Nat.card G := by
  obtain ⟨M,hN,hM⟩ := exists_dominating_normal (G := G)
  specialize hM H
  rcases hN.eq_bot_or_eq_top with h|h
  · rw [h] at hM
    unfold measure at hM
    rw [Subgroup.card_bot,one_mul] at hM
    exact hM.trans (card_le_card_group _)
  · have hc : center G = ⊥ := by
      rcases (inferInstance : (center G).Normal).eq_bot_or_eq_top with he|he
      · exact he
      · exact False.elim (hn fun x y => by
          have hy : y ∈ center G := he ▸ mem_top _
          exact (mem_center_iff.mp hy x))
    simpa [h,measure,centralizer_univ,hc,Subgroup.card_top] using hM

theorem abelian_square_bound [IsSimpleGroup G] (hn : ¬ ∀ x y : G, x*y=y*x)
    (H : Subgroup G) [IsMulCommutative H] : (Nat.card H)^2 ≤ Nat.card G := by
  rw [pow_two]
  exact (Nat.mul_le_mul_left _ (card_le_of_le H.le_centralizer)).trans (simple_measure_bound hn H)
end MO501537

namespace MO501537
open Subgroup

theorem quadratic_cover {m t n : ℕ} (hm : 2 ≤ m) (hs : m^2 ≤ t)
    (hc : t-1 ≤ (m-1)*(n-2)) : t ≤ (n-3)^2 := by
  obtain ⟨u,hu⟩ : ∃ u, m=u+2 := ⟨m-2,by omega⟩
  have ht : 0 < t := by nlinarith
  have hn : 3 ≤ n := by
    by_contra! h
    rw [show n-2=0 by omega,mul_zero] at hc
    have : t ≤ 1 := by omega
    nlinarith
  obtain ⟨v,hv⟩ : ∃ v, n=v+3 := ⟨n-3,by omega⟩
  subst m; subst n
  rw [show u+2-1=u+1 by omega,show v+3-2=v+1 by omega] at hc
  rw [show v+3-3=v by omega]
  have H : t ≤ (u+1)*(v+1)+1 := by omega
  have hmul : (u+1)*(u+3) ≤ (u+1)*(v+1) := by nlinarith
  have huv := Nat.le_of_mul_le_mul_left hmul (by omega)
  nlinarith [Nat.mul_le_mul_right (v+1) (show u+2 ≤ v by omega)]

theorem zpowers_proper {G : Type*} [Group G] (hn : ¬ ∀ x y : G, x*y=y*x) (g : G) :
    zpowers g ≠ ⊤ := by
  intro h
  have hi : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,h⟩
  let _ := hi
  exact hn fun x y => mul_comm' x y

theorem square_order_bound {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hn : ¬ ∀ x y : G, x*y=y*x) : Nat.card G ≤ (Nat.card (Subgroup G)-3)^2 := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Subgroup G)
  obtain ⟨g,_,hg⟩ := Finset.exists_max_image Finset.univ (orderOf (G := G)) Finset.univ_nonempty
  have hm (x : G) : orderOf x ≤ orderOf g := hg x (Finset.mem_univ _)
  obtain ⟨z,hz⟩ := exists_ne (1:G)
  have h2 : 2 ≤ orderOf g := by
    have he := orderOf_pos z
    have hz' : orderOf z ≠ 1 := fun h => hz (orderOf_eq_one_iff.mp h)
    have := hm z
    omega
  have hs := abelian_square_bound hn (zpowers g)
  rw [Nat.card_zpowers] at hs
  let s : Finset G := Finset.univ.erase 1
  let f : G → Subgroup G := zpowers
  have count := Finset.card_le_mul_card_image (f := f) s (orderOf g-1) (by
    intro H hH
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hH
    let c : Finset G := ((zpowers x : Subgroup G) : Set G).toFinset
    have hsub : s.filter (fun y => f y = f x) ⊆ c.erase 1 := by
      intro y hy
      obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
      have hmem : y ∈ f x := he ▸ mem_zpowers y
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Set.mem_toFinset.mpr hmem⟩
    have hc : c.card = orderOf x := by
      change ((zpowers x : Subgroup G) : Set G).toFinset.card = _
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      exact Nat.card_zpowers x
    have hi : (1:G) ∈ c := Set.mem_toFinset.mpr (one_mem _)
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hi,hc]; exact Nat.sub_le_sub_right (hm x) 1))
  have sub : s.image f ⊆ (Finset.univ.erase (⊤ : Subgroup G)).erase ⊥ := by
    intro H hH
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hH
    have hx1 := (Finset.mem_erase.mp hx).1
    have hb : f x ≠ ⊥ := by
      intro e
      have hx' : x ∈ f x := mem_zpowers x
      rw [e,mem_bot] at hx'
      exact hx1 hx'
    simp [hb, f, zpowers_proper hn x] at *
  have hcount : (s.image f).card ≤ Nat.card (Subgroup G)-2 := by
    have htop : (⊥ : Subgroup G) ≠ ⊤ := bot_ne_top
    have hmem : (⊥ : Subgroup G) ∈ Finset.univ.erase (⊤ : Subgroup G) := by simp [htop]
    simpa only [Finset.card_erase_of_mem hmem,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Nat.sub_sub, ← Nat.card_eq_fintype_card] using Finset.card_le_card sub
  have hst : s.card = Nat.card G-1 := by simp [s, Nat.card_eq_fintype_card]
  rw [hst] at count
  exact quadratic_cover h2 hs (count.trans (Nat.mul_le_mul_left _ hcount))
end MO501537

namespace MO501537
open OMA.S_mo_501537
theorem subgroup_count_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    numSubgroups G = numSubgroups H := Nat.card_congr e.mapSubgroup.toEquiv

theorem strict_embedding {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H) (hi : Function.Injective f) (hs : ¬ Function.Surjective f) :
    numSubgroups G < numSubgroups H := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let _ := Fintype.ofFinite (Subgroup H)
  unfold numSubgroups
  simp only [Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_of_notMem (Subgroup.map f) (Subgroup.map_injective hi) (b := ⊤)
  rintro ⟨K,hK⟩
  apply hs
  apply MonoidHom.range_eq_top.mp
  exact top_unique (hK ▸ K.map_le_range f)

theorem iso_of_injection {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (he : numSubgroups G = numSubgroups H) (f : G →* H) (hf : Function.Injective f) :
    Nonempty (G ≃* H) := by
  have hs : Function.Surjective f := by
    by_contra hn
    exact (strict_embedding f hf hn).ne he
  exact ⟨MulEquiv.ofBijective f ⟨hf,hs⟩⟩

theorem noncomm_for_equiv {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (h : ¬ ∀ a b : H, a*b=b*a) : ¬ ∀ a b : G, a*b=b*a := by
  intro hc
  apply h
  intro a b
  simpa using congrArg e (hc (e.symm a) (e.symm b))
end MO501537

namespace OMA.R_mo_501537_R1
open OMA.S_mo_501537 MO501537

/-- A copy of the first n indices on which a multiplication table can be placed. -/
private def TablePoints (n : ℕ) := Fin n

private instance table_finite (n : ℕ) : Finite (TablePoints n) := inferInstanceAs (Finite (Fin n))

/-- Equal-order pairs, tested on explicit finite carriers bounded by the count. -/
def H1 : Prop :=
  ∀ N n m : ℕ, n ≤ (N-3)^2 → m ≤ (N-3)^2 → n=m →
  ∀ [Group (TablePoints n)] [Group (TablePoints m)] [IsSimpleGroup (TablePoints n)] [IsSimpleGroup (TablePoints m)],
    (¬ ∀ x y : TablePoints n, x*y=y*x) → (¬ ∀ x y : TablePoints m, x*y=y*x) →
    numSubgroups (TablePoints n) = N → numSubgroups (TablePoints m) = N → Nonempty (TablePoints n ≃* TablePoints m)

/-- Distinct-order pairs on bounded carriers for which neither group embeds in the other. -/
def H2 : Prop :=
  ∀ N n m : ℕ, n ≤ (N-3)^2 → m ≤ (N-3)^2 → n ≠ m →
  ∀ [Group (TablePoints n)] [Group (TablePoints m)] [IsSimpleGroup (TablePoints n)] [IsSimpleGroup (TablePoints m)],
    (¬ ∀ x y : TablePoints n, x*y=y*x) → (¬ ∀ x y : TablePoints m, x*y=y*x) →
    (¬ ∃ f : TablePoints n →* TablePoints m, Function.Injective f) → (¬ ∃ f : TablePoints m →* TablePoints n, Function.Injective f) →
    numSubgroups (TablePoints n) = N → numSubgroups (TablePoints m) = N → False

theorem main : H1 → H2 → type_of% @OMA.S_mo_501537.main := by
  intro h₁ h₂ G H _ _ _ _ _ _ hg hh he
  classical
  let n := Nat.card G
  let m := Nat.card H
  let N := numSubgroups G
  let q : TablePoints n ≃ G := (Finite.equivFin G).symm
  let r : TablePoints m ≃ H := (Finite.equivFin H).symm
  let _ : Group (TablePoints n) := q.group
  let _ : Group (TablePoints m) := r.group
  let e : TablePoints n ≃* G := q.mulEquiv
  let f : TablePoints m ≃* H := r.mulEquiv
  let _ := e.isSimpleGroup
  let _ := f.isSimpleGroup
  have hn : n ≤ (N-3)^2 := square_order_bound hg
  have hm : m ≤ (N-3)^2 := by
    change Nat.card H ≤ (numSubgroups G-3)^2
    rw [he]
    exact square_order_bound hh
  have hG := noncomm_for_equiv e hg
  have hH := noncomm_for_equiv f hh
  have hc : numSubgroups (TablePoints n) = N := subgroup_count_congr e
  have hd : numSubgroups (TablePoints m) = N := (subgroup_count_congr f).trans he.symm
  suffices Hiso : Nonempty (TablePoints n ≃* TablePoints m) by
    obtain ⟨i⟩ := Hiso
    exact ⟨(e.symm.trans i).trans f⟩
  by_cases hx : n=m
  · exact h₁ N n m hn hm hx hG hH hc hd
  by_cases hnm : ∃ i : TablePoints n →* TablePoints m, Function.Injective i
  · obtain ⟨i,hi⟩ := hnm
    exact iso_of_injection (hc.trans hd.symm) i hi
  by_cases hmn : ∃ i : TablePoints m →* TablePoints n, Function.Injective i
  · obtain ⟨i,hi⟩ := hmn
    exact (iso_of_injection (hd.trans hc.symm) i hi).map MulEquiv.symm
  exact False.elim (h₂ N n m hn hm hx hG hH hnm hmn hc hd)
end OMA.R_mo_501537_R1

namespace MO501537
open OMA.S_mo_501537 Equiv

theorem alternating_strict {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    numSubgroups (alternatingGroup (Fin n)) < numSubgroups (alternatingGroup (Fin m)) := by
  classical
  let i : Fin n ↪ Fin m := Fin.castLEEmb hnm.le
  let s := Finset.univ.map i
  have hy (x : Fin n) : i x ∈ s := Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩
  let e : Fin n ≃ s := Equiv.ofBijective (fun x => (⟨i x,hy x⟩ : s)) (by
    constructor
    · intro x y h; exact i.injective (congrArg Subtype.val h)
    · intro y; obtain ⟨x,_,hx⟩ := Finset.mem_map.mp y.2; exact ⟨x,Subtype.ext hx⟩)
  let f := (alternatingGroup.ofSubtype s).comp e.altCongrHom.toMonoidHom
  apply strict_embedding f (alternatingGroup.ofSubtype_injective.comp e.altCongrHom.injective)
  intro hs
  have hc := Nat.card_le_card_of_surjective f hs
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hn' := two_mul_nat_card_alternatingGroup (α := Fin n)
  have hm' := two_mul_nat_card_alternatingGroup (α := Fin m)
  simp only [Nat.card_perm, Nat.card_fin] at hn' hm'
  have h := Nat.factorial_lt_of_lt (by omega : 0 < n) hnm
  omega

theorem alternating_rigidity {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (he : numSubgroups (alternatingGroup (Fin n)) = numSubgroups (alternatingGroup (Fin m))) :
    n = m := by
  rcases lt_trichotomy n m with h|h|h
  · exact False.elim ((alternating_strict hn h).ne he)
  · exact h
  · exact False.elim ((alternating_strict hm h).ne he.symm)
end MO501537

namespace MO501537

/-- LMFDB database row IDs and their reported subgroup counts, ordered by count. -/
private def sample : List (ℕ × ℕ) :=
  [(156605, 59), (529484, 179), (155199, 386), (149512, 501), (542866, 620),
    (527172, 942), (533048, 2420), (538294, 2912), (540040, 3455), (144899, 3786),
    (542444, 5150), (544804, 5286), (542451, 5915), (541928, 6374), (158761, 8651),
    (543431, 9559), (527488, 10040), (528944, 15413), (147359, 17295), (533131, 17731),
    (538210, 22328), (540018, 25462), (542517, 31373), (538300, 36129), (543059, 43254),
    (531235, 44877), (537691, 45649), (143049, 48337), (541839, 48837), (542344, 73945),
    (528966, 79602), (527088, 82368), (527196, 91144), (141761, 158485), (531105, 176087),
    (527621, 179308), (537830, 190904), (530646, 203705), (159855, 214871), (533077, 247355),
    (538333, 341323), (541835, 343307), (538409, 345809), (537696, 360787), (542457, 374718),
    (541911, 396865), (537788, 433087), (541276, 451547), (141940, 508402), (542717, 523864),
    (542994, 622753), (544800, 708273), (527192, 858318), (528098, 875849), (527087, 926727),
    (153245, 941627), (544350, 976309), (529477, 993836), (528376, 1002196), (532858, 1029026),
    (537687, 1058074), (530872, 1067610), (156731, 1104344), (529500, 1459423), (532950, 2121405),
    (537833, 2358508), (530725, 2363395), (538444, 2400847), (542988, 2437446), (533025, 2782197),
    (537952, 2797912), (542334, 2976428), (538396, 3165793), (541317, 3176404), (541935, 3639825),
    (538311, 3660521), (540015, 3828967), (542441, 4039570), (160209, 4045873), (532831, 4191262),
    (527195, 4299342), (542595, 4592205), (541922, 4689027), (527122, 5238080), (529110, 5963410),
    (527498, 6034634), (544089, 6089368), (544676, 6202608), (141960, 6469142), (543543, 6861844),
    (541920, 6864058), (544364, 7477357), (542921, 8078097), (542901, 8283985), (528776, 9485080),
    (544825, 9620239), (532829, 9966538), (538209, 10009764), (527183, 10699089), (541304, 10928951),
    (528779, 11094174), (530644, 11099764), (528976, 12239253), (527467, 13798153), (528967, 14349857),
    (537693, 14359764), (529475, 14547006), (532839, 15464200), (533081, 16883841), (532868, 16912595),
    (136318, 17318406), (537947, 17512008), (530731, 19534897), (538130, 19754734), (537810, 21258120),
    (541109, 23317754), (537821, 24215179), (528681, 25308805), (532941, 25513057), (542450, 25742756),
    (532963, 26654969), (541090, 29208545), (538193, 29260182), (541478, 31121818), (538295, 31392809),
    (538220, 32162734), (538404, 34518902), (542516, 36079702), (541414, 36775824), (541077, 37499825),
    (542429, 41242044), (541443, 41254699), (540035, 41425561), (543583, 41817066), (539982, 43150433),
    (541081, 53592325), (541918, 61936141), (542985, 76122509), (543054, 78076325), (142927, 81711572),
    (153246, 149985646)]

/- This checks the supplied numbers. Their correspondence to actual groups is from LMFDB. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sample_injective : (sample.map Prod.snd).Nodup := by decide

set_option maxRecDepth 8192 in
theorem sample_size : sample.length = 141 := by decide
end MO501537
