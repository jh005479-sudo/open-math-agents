/- Source: @thehalvo’s five published Lean snippets on the MO 163306 public desk, note 732315 and its replies. -/
import OMAStatements.S_mo_163306

namespace Verret

universe u

variable {P : Type u} [Group P]

variable (n : ℕ)

def torsionGenerated (S : Subgroup P) : Subgroup P :=
  Subgroup.closure {x | x ∈ S ∧ x ^ n = 1}

private theorem torsion_le (S : Subgroup P) : torsionGenerated n S ≤ S :=
  (Subgroup.closure_le S).2 fun _ h => h.1

private theorem torsion_mono {S T : Subgroup P} (h : S ≤ T) : torsionGenerated n S ≤ torsionGenerated n T :=
  Subgroup.closure_mono fun _ hx => ⟨h hx.1, hx.2⟩

private theorem card_torsion_isomorphic {S T : Subgroup P} (e : S ≃* T) :
    Nat.card (torsionGenerated n S) = Nat.card (torsionGenerated n T) := by
  let core (G : Type u) [Group G] := Subgroup.closure {x : G | x ^ n = 1}
  have map_subtype (H : Subgroup P) : (core H).map H.subtype = torsionGenerated n H := by
    rw [show core H = Subgroup.closure {x : H | x ^ n = 1} from rfl,
      MonoidHom.map_closure, torsionGenerated]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, congrArg Subtype.val hy⟩
    · rintro ⟨hx, hsq⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hsq, rfl⟩
  have map_equiv : (core S).map e.toMonoidHom = core T := by
    rw [show core S = Subgroup.closure {x : S | x ^ n = 1} from rfl,
      MonoidHom.map_closure]
    change Subgroup.closure _ = Subgroup.closure _
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change e y ^ n = 1
      rw [← map_pow, show y ^ n = 1 from hy, map_one]
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change e.symm x ^ n = 1
      rw [← map_pow, show x ^ n = 1 from hx, map_one]
  have hcard (H : Subgroup P) : Nat.card (core H) = Nat.card (torsionGenerated n H) :=
    Nat.card_congr (((core H).equivMapOfInjective H.subtype H.subtype_injective).trans
      (MulEquiv.subgroupCongr (map_subtype H))).toEquiv
  exact (hcard S).symm.trans ((Nat.card_congr ((e.subgroupMap (core S)).trans
    (MulEquiv.subgroupCongr map_equiv)).toEquiv).trans (hcard T))

private def twoCosets (B : Subgroup P) (d : P)
    (hn : d ∈ Subgroup.normalizer (B : Set P)) (hdd : d * d ∈ B) : Subgroup P where
  carrier := {x | x ∈ B ∨ x * d ∈ B}
  one_mem' := Or.inl B.one_mem
  mul_mem' {x y} hx hy := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (B.mul_mem hx hy)
    · exact Or.inr (by simpa [mul_assoc] using B.mul_mem hx hy)
    · apply Or.inr
      convert B.mul_mem hx ((Subgroup.mem_normalizer_iff''.mp hn y).mp hy) using 1
      group
    · apply Or.inl
      convert B.mul_mem (B.mul_mem hx ((Subgroup.mem_normalizer_iff''.mp hn (y * d)).mp hy))
        (B.inv_mem hdd) using 1
      group
  inv_mem' {x} hx := by
    rcases hx with hx | hx
    · exact Or.inl (B.inv_mem hx)
    · apply Or.inr
      convert B.mul_mem ((Subgroup.mem_normalizer_iff.mp hn _).mp (B.inv_mem hx)) hdd
        using 1
      group

private theorem torsion_double [Finite P] (M S : Subgroup P) [M.Normal] {d : P}
    (hd : d ∈ S) (hout : d ∉ M) (hdd : d * d ∈ M) (hpow : d ^ n = 1)
    (hcosets : ∀ x : P, x ^ n = 1 → x ∈ M ∨ x * d ∈ M)
    (htranslate : ∀ x : P, x ^ n = 1 → (x * d) ^ n = 1) :
    Nat.card (torsionGenerated n S) = 2 * Nat.card (torsionGenerated n (M ⊓ S)) := by
  let B := torsionGenerated n (M ⊓ S)
  let T := torsionGenerated n S
  have hBT : B ≤ T := torsion_mono n inf_le_right
  have hdT : d ∈ T := Subgroup.subset_closure ⟨hd, hpow⟩
  have hdB : d ∉ B := fun h => hout ((torsion_le n _ h).1)
  have hnorm : S ≤ Subgroup.normalizer (B : Set P) := by
    apply Subgroup.le_normalizer_closure_iff.mpr
    rintro s hs x ⟨⟨hxm, hxs⟩, hx⟩
    refine Subgroup.subset_closure ⟨⟨Subgroup.Normal.conj_mem inferInstance x hxm s,
      S.mul_mem (S.mul_mem hs hxs) (S.inv_mem hs)⟩, ?_⟩
    change (MulAut.conj s x) ^ n = 1
    rw [← map_pow, hx, map_one]
  have hddB : d * d ∈ B :=
    Subgroup.subset_closure ⟨⟨hdd, S.mul_mem hd hd⟩, htranslate d hpow⟩
  have hcover : T ≤ twoCosets B d (hnorm hd) hddB := by
    apply (Subgroup.closure_le _).2
    rintro x ⟨hxs, hx⟩
    rcases hcosets x hx with h | h
    · exact Or.inl (Subgroup.subset_closure ⟨⟨h, hxs⟩, hx⟩)
    · exact Or.inr (Subgroup.subset_closure ⟨⟨h, S.mul_mem hxs hd⟩, htranslate x hx⟩)
  have hidx : B.relIndex T = 2 := Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
    ⟨d, hdT, hdB, fun x hx => (hcover hx).symm⟩
  have hcBT := Subgroup.relIndex_mul_relIndex ⊥ B T bot_le hBT
  simpa [Subgroup.relIndex_bot_left, hidx, Nat.mul_comm] using hcBT.symm

theorem torsion_translation_obstruction [Finite P] {ι : Type*} (M N : Subgroup P)
    [M.Normal] (H : ι → Subgroup P) (hsub : ∀ i, N ≤ H i) (hcover : ∀ x : P, ∃ i, x ∈ H i)
    (hinter : ∀ x : P, (∀ i, x ∈ H i) → x ∈ N) (ek : M ≃* N)
    (eh : ∀ i j, Nonempty (H i ≃* H j)) {d : P} (hd : d ∈ N) (hout : d ∉ M)
    (hdd : d * d ∈ M) (hpow : d ^ n = 1)
    (hcosets : ∀ x : P, x ^ n = 1 → x ∈ M ∨ x * d ∈ M)
    (htranslate : ∀ x : P, x ^ n = 1 → (x * d) ^ n = 1) : False := by
  let B := torsionGenerated n (M ⊓ N)
  let T := torsionGenerated n M
  let D (i : ι) := torsionGenerated n (M ⊓ H i)
  have hBT : B ≤ T := torsion_mono n inf_le_left
  have hBN : B ≤ N := (torsion_le n _).trans inf_le_right
  have hcard : Nat.card T = 2 * Nat.card B :=
    (card_torsion_isomorphic n ek).trans (torsion_double n M N hd hout hdd hpow hcosets htranslate)
  have hsize (i j : ι) : Nat.card (D i) = Nat.card (D j) := by
    obtain ⟨e⟩ := eh i j
    have h := card_torsion_isomorphic n e
    rw [torsion_double n M (H i) (hsub i hd) hout hdd hpow hcosets htranslate,
      torsion_double n M (H j) (hsub j hd) hout hdd hpow hcosets htranslate] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hidx : B.relIndex T = 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B))
    have h := Subgroup.relIndex_mul_relIndex ⊥ B T bot_le hBT
    simpa [Subgroup.relIndex_bot_left, hcard, Nat.mul_comm] using h
  obtain ⟨a, _, _, ha⟩ := Subgroup.relIndex_eq_two_iff_exists_notMem_and.mp hidx
  obtain ⟨i, hai⟩ := hcover a
  have hTi : T ≤ H i := by
    intro b hb
    rcases ha b hb with h | h
    · simpa using (H i).mul_mem (hsub i (hBN h)) ((H i).inv_mem hai)
    · exact hsub i (hBN h)
  have hDT (j : ι) : D j ≤ T := torsion_mono n inf_le_left
  have heqi : D i = T := by
    apply le_antisymm (hDT i)
    apply (Subgroup.closure_le _).2
    rintro x ⟨hxm, hx⟩
    exact Subgroup.subset_closure ⟨⟨hxm, hTi (Subgroup.subset_closure ⟨hxm, hx⟩)⟩, hx⟩
  have heq (j : ι) : D j = T :=
    Subgroup.eq_of_le_of_card_ge (hDT j) (heqi ▸ (hsize i j).le)
  have hTN : T ≤ N := fun x hx => hinter x fun j =>
    (torsion_le n (M ⊓ H j) (show x ∈ D j from heq j ▸ hx)).2
  have hTB : T ≤ B := by
    apply (Subgroup.closure_le _).2
    rintro x ⟨hxm, hx⟩
    exact Subgroup.subset_closure ⟨⟨hxm, hTN (Subgroup.subset_closure ⟨hxm, hx⟩)⟩, hx⟩
  rw [le_antisymm hBT hTB, Subgroup.relIndex_self] at hidx
  contradiction

end Verret

namespace Verret

open scoped commutatorElement

variable {P : Type*} [Group P]

end Verret

namespace VerretPower

open scoped commutatorElement

variable {G : Type*} [Group G]

theorem square_commutes (a b : G) (central : ∀ z : G, Commute ⁅b,a⁆ z)
    (invol : ⁅b,a⁆^2=1) : Commute (b^2) a := by
  let c := ⁅b,a⁆
  have cs : c*c=1 := by simpa [c,pow_two] using invol
  have ba : b*a=c*(a*b) := by dsimp [c,commutatorElement_def]; group
  have cb : c*b=b*c := (central b).eq
  have ca : c*a=a*c := (central a).eq
  change b^2*a=a*b^2
  calc b^2*a = b*(b*a) := by simp [pow_two,mul_assoc]
         _ = b*(c*(a*b)) := by rw [ba]
         _ = c*((b*a)*b) := by rw [←mul_assoc,←cb]; group
         _ = c*(c*(a*b)*b) := by rw [ba]
         _ = (c*c)*(a*b^2) := by simp [pow_two,mul_assoc]
         _ = a*b^2 := by rw [cs,one_mul]

theorem fourth_power (a b : G) (central : ∀ z : G, Commute ⁅b,a⁆ z)
    (invol : ⁅b,a⁆^2=1) : (a*b)^4=a^4*b^4 := by
  let c := ⁅b,a⁆
  have cs : c*c=1 := by simpa [c,pow_two] using invol
  have ba : b*a=c*(a*b) := by dsimp [c,commutatorElement_def]; group
  have cb : c*b=b*c := (central b).eq
  have ca : c*a=a*c := (central a).eq
  have bba := square_commutes a b central invol
  have ab2 : (a*b)^2 = c*(a^2*b^2) := by
    calc (a*b)^2 = a*(b*a)*b := by simp [pow_two,mul_assoc]
         _ = a*(c*(a*b))*b := by rw [ba]
         _ = c*(a^2*b^2) := by rw [←mul_assoc a,←ca]; simp [pow_two,mul_assoc]
  calc (a*b)^4 = ((a*b)^2)^2 := by group
       _ = c^2*(a^2*b^2)^2 := by rw [ab2,(central _).mul_pow]
       _ = a^4*b^4 := by rw [invol,one_mul,(bba.symm.pow_left 2).mul_pow]; group

theorem four_divides_power (a b : G) (central : ∀ z : G, Commute ⁅b,a⁆ z)
    (invol : ⁅b,a⁆^2=1) {n : ℕ} (dn : 4 ∣ n) (ha : a^n=1) (hb : b^n=1) :
    (a*b)^n=1 := by
  obtain ⟨k,rfl⟩:=dn
  have step := square_commutes a b central invol
  have bba : Commute (b^4) (a^4) := by
    simpa only [←pow_mul] using ((step.pow_left 2).pow_right 4)
  rw [pow_mul,fourth_power a b central invol,bba.symm.mul_pow,←pow_mul,←pow_mul,ha,hb,one_mul]

theorem square_commutator (t x : G) (h : ⁅t,x⁆^2=1) : ⁅t^2,x⁆=⁅t,⁅t,x⁆⁆ := by
  have selfinv : ⁅t,x⁆=⁅t,x⁆⁻¹ := by rw [eq_inv_iff_mul_eq_one]; simpa [pow_two] using h
  rw [pow_two,commutatorElement_mul_left_eq_conj_mul]
  conv_lhs => rhs; rw [selfinv]
  rfl

end VerretPower

/- The choice of a smallest cyclic-generator lift, and the translation obstruction, follow thehalvo’s public proof on the Verret problem desk. -/
namespace VerretPower
open scoped commutatorElement

theorem split_with_involutions {P : Type*} [Group P] [Finite P]
    (M N : Subgroup P) [M.Normal] [N.Normal] (hp : IsPGroup 2 P)
    (central : ∀ t x z : P, Commute ⁅t^2,x⁆ z) (invol : ∀ t x : P, ⁅t^2,x⁆^2=1) (ek : M ≃* N)
    (ec : P ⧸ M ≃* (Multiplicative (ZMod 4))) (ev : P ⧸ N ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
    (eh : ∀ G H : Subgroup P, N < G → G < ⊤ → N < H → H < ⊤ → Nonempty (G ≃* H)) :
    ∃ t x : P, (ec ((QuotientGroup.mk' M) t))^2 ≠ 1 ∧ t^4=1 ∧ x^2=1 ∧
      (x*t^2)^2≠1 ∧ (x*t^2)^4=1 := by
  classical
  let f := ec.toMonoidHom.comp (QuotientGroup.mk' M)
  let q := ev.toMonoidHom.comp (QuotientGroup.mk' N)
  have hf : Function.Surjective f := ec.surjective.comp (QuotientGroup.mk'_surjective M)
  have hq : Function.Surjective q := ev.surjective.comp (QuotientGroup.mk'_surjective N)
  have hfk : f.ker = M := by simp [f]
  have hqk : q.ker = N := by simp [q]
  have hfm (x : P) : x ∈ M ↔ f x = 1 := by rw [← hfk]; rfl
  have hqn (x : P) : x ∈ N ↔ q x = 1 := by rw [← hqk]; rfl
  let character : Fin 3 → (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →* Multiplicative (ZMod 2) :=
    ![MonoidHom.fst _ _, MonoidHom.snd _ _, MonoidHom.fst _ _ * MonoidHom.snd _ _]
  let H (i : Fin 3) := ((character i).comp q).ker
  have hmem (i : Fin 3) (x : P) : x ∈ H i ↔ character i (q x) = 1 := Iff.rfl
  have hsub (i : Fin 3) : N ≤ H i := fun x hx => (hmem i x).mpr (by rw [(hqn x).mp hx, map_one])
  have hlt (i : Fin 3) : N < H i := by
    apply lt_of_le_of_ne (hsub i)
    obtain ⟨v, hv, hi⟩ := (show ∀ j, ∃ v : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)), v ≠ 1 ∧ character j v = 1 by decide) i
    obtain ⟨x, hx⟩ := hq v
    intro he
    have hxH : x ∈ H i := (hmem i x).mpr (hx ▸ hi)
    exact hv (hx ▸ (hqn x).mp (he ▸ hxH))
  have htop (i : Fin 3) : H i < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    obtain ⟨v, hv⟩ := (show ∀ j, ∃ v : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)), character j v ≠ 1 by decide) i
    obtain ⟨x, hx⟩ := hq v
    intro he
    exact hv (hx ▸ (hmem i x).mp (he ▸ Subgroup.mem_top x))
  have hcover (x : P) : ∃ i, x ∈ H i :=
    (show ∀ v : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)), ∃ i, character i v = 1 by decide) (q x)
  have hinter (x : P) (hall : ∀ i, x ∈ H i) : x ∈ N :=
    (hqn x).mpr ((show ∀ v : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)), (∀ i, character i v = 1) → v = 1 by decide) (q x) hall)
  let feasible (k : ℕ) := ∃ t : P, f t ^ 2 ≠ 1 ∧ t ^ (2 ^ k) = 1
  have hex : ∃ k, feasible k := by
    obtain ⟨v, hv⟩ : ∃ v : (Multiplicative (ZMod 4)), v ^ 2 ≠ 1 := by decide
    obtain ⟨t, ht⟩ := hf v
    obtain ⟨k, hk⟩ := (isPGroup_iff_pow_pow_eq_one.mp hp) t
    exact ⟨k, t, ht ▸ hv, hk⟩
  have hmin := Nat.find_spec hex
  obtain ⟨t, ht, htp⟩ := hmin
  cases hfind : Nat.find hex with
  | zero =>
    rw [hfind] at htp
    have ht1 : t = 1 := by simpa using htp
    simp [ht1] at ht
  | succ k =>
    let n := 2 ^ k
    have hk : k < Nat.find hex := by omega
    have hsmall (x : P) (hx : x ^ n = 1) : f x ^ 2 = 1 := by
      by_contra h
      exact Nat.find_min hex hk ⟨x, h, hx⟩
    let d := t ^ 2
    have hdN : d ∈ N := (hqn d).mpr (by
      rw [show d = t ^ 2 from rfl, map_pow]
      exact (show ∀ v : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)), v ^ 2 = 1 by decide) (q t))
    have hdM : d ∉ M := fun h => ht (by simpa [d] using (hfm d).mp h)
    have hdd : d * d ∈ M := (hfm _).mpr (by
      rw [← pow_two, show d = t ^ 2 from rfl, map_pow, map_pow]
      exact (show ∀ v : (Multiplicative (ZMod 4)), (v ^ 2) ^ 2 = 1 by decide) (f t))
    have hdn : d ^ n = 1 := by
      change (t ^ 2) ^ (2 ^ k) = 1
      rw [← pow_mul]
      rw [hfind, pow_succ'] at htp
      exact htp
    have not_all : ¬(∀ x : P, x^n=1 → (x*d)^n=1) := by
      intro hall
      apply Verret.torsion_translation_obstruction n M N H hsub hcover hinter ek
        (fun i j => eh _ _ (hlt i) (htop i) (hlt j) (htop j)) hdN hdM hdd hdn
      · intro x hx
        rw [hfm, hfm, map_mul, show d = t ^ 2 from rfl, map_pow]
        exact (show ∀ a b : (Multiplicative (ZMod 4)), a ^ 2 = 1 → b ^ 2 ≠ 1 → a = 1 ∨ a * b ^ 2 = 1 by decide)
          (f x) (f t) (hsmall x hx) ht
      · exact hall
    push Not at not_all
    obtain ⟨x,hx,fail⟩:=not_all
    have small : k < 2 := by
      by_contra! large
      have div4 : 4 ∣ n := by
        change 2^2 ∣ 2^k
        exact pow_dvd_pow 2 large
      exact fail (four_divides_power x d (central t x) (invol t x) div4 hx hdn)
    cases k with
    | zero =>
      have x1 : x=1 := by simpa [n] using hx
      have d1 : d=1 := by simpa [n] using hdn
      simp [x1,d1] at fail
    | succ k =>
      have k0 : k=0 := by omega
      subst k
      have t4 : t^4=1 := by rw [hfind] at htp; exact htp
      have x2 : x^2=1 := hx
      have d2 : (t^2)^2=1 := hdn
      refine ⟨t,x,ht,t4,x2,fail,?_⟩
      apply four_divides_power x (t^2) (central t x) (invol t x) (dvd_refl 4)
      · calc x^4 = (x^2)^2 := by group
             _ = 1 := by rw [x2,one_pow]
      · calc (t^2)^4 = ((t^2)^2)^2 := by group
             _ = 1 := by rw [d2,one_pow]

theorem class_three_split {P : Type*} [Group P] [Finite P]
    (M N : Subgroup P) [M.Normal] [N.Normal] (hp : IsPGroup 2 P)
    (central : ∀ a b c z : P, Commute ⁅a,⁅b,c⁆⁆ z) (invol : ∀ a b : P, ⁅a,b⁆^2=1) (ek : M ≃* N)
    (ec : P ⧸ M ≃* (Multiplicative (ZMod 4))) (ev : P ⧸ N ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
    (eh : ∀ G H : Subgroup P, N < G → G < ⊤ → N < H → H < ⊤ → Nonempty (G ≃* H)) :
    ∃ t x : P, (ec ((QuotientGroup.mk' M) t))^2 ≠ 1 ∧ t^4=1 ∧ x^2=1 ∧
      (x*t^2)^2≠1 ∧ (x*t^2)^4=1 ∧ ⁅t,⁅t,x⁆⁆ ≠ 1 := by
  have central' (t x z : P) : Commute ⁅t^2,x⁆ z := by
    rw [square_commutator t x (invol t x)]
    exact central t t x z
  obtain ⟨t,x,gen,t4,x2,bad,g4⟩:=split_with_involutions M N hp central' (fun t x => invol (t^2) x) ek ec ev eh
  refine ⟨t,x,gen,t4,x2,bad,g4,?_⟩
  rw [←square_commutator t x (invol t x)]
  intro heq
  have h := commutatorElement_eq_one_iff_commute.mp heq
  apply bad
  rw [h.symm.mul_pow,x2,one_mul,←pow_mul]
  exact t4

end VerretPower

#print axioms VerretPower.square_commutes
#print axioms VerretPower.fourth_power
#print axioms VerretPower.four_divides_power
#print axioms VerretPower.square_commutator
#print axioms VerretPower.split_with_involutions
#print axioms VerretPower.class_three_split
