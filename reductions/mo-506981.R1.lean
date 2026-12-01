import OMAStatements.S_mo_506981
import Mathlib

/-!
# A finitely presented group with deformable characters and finite unitary images

V. Rogov asks for an infinite finitely presented group with a deformable complex representation whose every finite-dimensional unitary representation has finite image. Take Gamma = St₅(ℤ[X]). In the original MathOverflow discussion Will Sawin proposed polynomial evaluation for a special linear group, and YCor suggested controlling root images and passing to a Steinberg group over a finite ring. We use the Steinberg group itself and verify the missing unitary finiteness and factorization steps. The trace varies with the parameter, meeting the asker's additional character-variety criterion.

Evaluation of the elementary matrices at t produces a five-dimensional representation. For the word x₀₁(X) x₁₀(1) its trace is 5+t, so all evaluations at distinct real parameters are nonconjugate. The same evaluation is algebraic for all complex parameters because each matrix entry is a polynomial. Its varying trace gives a positive-dimensional family of characters. The constant integral root coefficients already show the group is infinite.

For a homomorphism σ into U(m), fix distinct i,j,k and let x=σ(xᵢₖ(a)), y=σ(xₖⱼ(1)), z=σ(xᵢⱼ(a)). The Steinberg relations give xyx⁻¹=zy with z commuting with y. Hence zⁿ=xyⁿx⁻¹y⁻ⁿ for every positive n. In the Euclidean operator norm, multiplication on either side by a unitary preserves distances, so ‖zⁿ−1‖ ≤ 2‖x−1‖. If ‖x−1‖ ≤ 1/4 every one of these powers is within 1/2 of the identity. For any such power u, expanding u²−1 as 2(u−1)+(u−1)² gives ‖u²−1‖ ≥ (3/2)‖u−1‖. Iterated squaring forces z=1. Apply this to differences of ring parameters. If two x-values are within 1/4, the corresponding z-values agree. The x-values lie in a compact finite-dimensional matrix ball, so a finite cover by balls of radius 1/8 makes the entire z-image finite. This also handles the zero-dimensional representation.

The additive kernel common to all root images is an ideal I. Closure under multiplication by any r follows by commuting xᵢₖ(r) with xₖⱼ(a) for a in I. Two parameters have the same root images in every position precisely when their difference belongs to I. Thus the quotient ring ℤ[X]/I injects as a set into the finite product of the root images. Lifting representatives in the quotient and applying the Steinberg relations constructs a homomorphism from St₅(ℤ[X]/I) through which σ factors.

Two published inputs finish the mathematical argument. Krstić and McCool, Presenting GL_n(k⟨T⟩), Theorem 3, prove finite presentability of Stₙ(R) for n ≥ 4 and finitely presented unital R. The ring ℤ[X] is the free unital associative ring on one generator. Kassabov and Sapir, Nonlinearity of matrix groups, Lemma 17, prove that Stₙ(S) is finite for finite rings S and n ≥ 3. These specific inputs are the remaining Lean hypotheses H1 and H2. The formal presentation below uses the three usual Steinberg relations plus redundant diagonal symbols set equal to one. It covers the concrete witness, the varying trace, the norm argument, the finite quotient and representative-independent descent without assuming either conclusion about representations.

Sources: https://mathoverflow.net/questions/506981/groups-with-many-representations-but-no-unitary-ones#comment1320461_506981 and https://mathoverflow.net/questions/506981/groups-with-many-representations-but-no-unitary-ones#comment1320464_506981, https://doi.org/10.1016/S0022-4049(98)00022-X (Theorem 3, also stated explicitly in https://arxiv.org/pdf/0809.4095), https://arxiv.org/pdf/0904.3153 (Lemma 17).
-/

namespace OMA.R_mo_506981_R1
open Matrix
private abbrev Ix := Fin 5
private abbrev Symbol (R : Type) := Ix × Ix × R
private abbrev Word (R : Type) := FreeGroup (Symbol R)
private def sym {R : Type} (i j : Ix) (r : R) : Word R := FreeGroup.of (i,j,r)

/-- Standard type A Steinberg relations. Redundant diagonal symbols are set to one. -/
private inductive Equation (R : Type) [CommRing R] : Word R → Word R → Prop
  | diag (i) (r : R) : Equation R (sym i i r) 1
  | add (i j) (a b : R) : Equation R (sym i j a * sym i j b) (sym i j (a+b))
  | far (i j k l) (h : i ≠ l) (h' : j ≠ k) (a b : R) :
      Equation R (sym i j a * sym k l b) (sym k l b * sym i j a)
  | chain (i j k) (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k) (a b : R) :
      Equation R (sym i j a * sym j k b) (sym i k (a*b) * sym j k b * sym i j a)

private def rels (R : Type) [CommRing R] : Set (Word R) :=
  {w | ∃ a b, Equation R a b ∧ w = a * b⁻¹}
private abbrev St (R : Type) [CommRing R] := PresentedGroup (rels R)
private def root {R : Type} [CommRing R] (i j : Ix) (a : R) : St R := PresentedGroup.mk (rels R) (sym i j a)
variable {R : Type} [CommRing R]

theorem obey {a b : Word R} (h : Equation R a b) :
    PresentedGroup.mk (rels R) a = PresentedGroup.mk (rels R) b := by
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  exact PresentedGroup.one_of_mem (rels := rels R) ⟨a,b,h,rfl⟩

theorem root_diag (i : Ix) (r : R) : root i i r = 1 := by
  simpa only [root, map_one] using obey (Equation.diag i r)
theorem root_add (i j : Ix) (a b : R) : root i j (a+b) = root i j a * root i j b := by
  simpa only [root, map_mul] using (obey (Equation.add i j a b)).symm
theorem root_zero (i j : Ix) : root i j (0 : R) = 1 := by
  have h := root_add i j (0 : R) 0
  simpa only [add_zero, left_eq_mul] using h
theorem root_far {i j k l : Ix} (h : i ≠ l) (h' : j ≠ k) (a b : R) :
    root i j a * root k l b = root k l b * root i j a := by
  simpa only [root, map_mul] using obey (Equation.far i j k l h h' a b)
theorem root_chain {i j k : Ix} (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k) (a b : R) :
    root i j a * root j k b = root i k (a*b) * root j k b * root i j a := by
  simpa only [root, map_mul] using obey (Equation.chain i j k h h' h'' a b)

variable {G : Type} [Group G]
private def extend (f : Ix → Ix → R → G)
    (hd : ∀ i r, f i i r = 1)
    (ha : ∀ i j a b, f i j (a+b) = f i j a * f i j b)
    (hf : ∀ i j k l, i ≠ l → j ≠ k → ∀ a b, f i j a * f k l b = f k l b * f i j a)
    (hc : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ a b,
      f i j a * f j k b = f i k (a*b) * f j k b * f i j a) : St R →* G :=
  PresentedGroup.toGroup (f := fun z : Symbol R => f z.1 z.2.1 z.2.2) (by
    rintro _ ⟨a,b,h,rfl⟩
    rw [map_mul, map_inv, mul_inv_eq_one]
    cases h with
    | diag i r => simpa [sym] using hd i r
    | add i j a b => simpa [sym] using (ha i j a b).symm
    | far i j k l h h' a b => simpa [sym] using hf i j k l h h' a b
    | chain i j k h h' h'' a b => simpa [sym] using hc i j k h h' h'' a b)

end OMA.R_mo_506981_R1

namespace OMA.R_mo_506981_R1
open Matrix Polynomial
variable {R : Type} [CommRing R]

private def elementary (i j : Ix) (a : R) : GL Ix R :=
  if h : i = j then 1 else
  ⟨transvection i j a, transvection i j (-a),
    by rw [transvection_mul_transvection_same i j h, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same i j h, neg_add_cancel, transvection_zero]⟩

theorem elementary_far {i j k l : Ix} (hil : i ≠ l) (hjk : j ≠ k) (a b : R) :
    elementary i j a * elementary k l b = elementary k l b * elementary i j a := by
  by_cases h₁ : i = j
  · simp [elementary, h₁]
  by_cases h₂ : k = l
  · simp [elementary,h₂]
  apply Units.ext
  simp [elementary, h₁, h₂, transvection, add_mul, mul_add, hjk, hil.symm, add_comm, add_left_comm]

theorem elementary_chain {i j k : Ix} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    elementary i j a * elementary j k b = elementary i k (a*b) * elementary j k b * elementary i j a := by
  apply Units.ext
  simp [elementary, hij, hjk, hik, transvection, add_mul, mul_add,
    hjk.symm, hik.symm, add_assoc, add_comm, add_left_comm]

private def standard : St R →* GL Ix R :=
  extend elementary (by intro i r; simp [elementary])
    (by intro i j a b; by_cases h : i = j
        · simp [elementary,h]
        · apply Units.ext
          simp [elementary,h,transvection_mul_transvection_same])
    (fun _ _ _ _ h h' => elementary_far h h')
    (fun _ _ _ h h' h'' => elementary_chain h h' h'')
theorem standard_root (i j : Ix) (r : R) : standard (root i j r) = elementary i j r := by
  unfold standard extend root sym
  exact PresentedGroup.toGroup.of _

private abbrev Coeff := Polynomial ℤ
private abbrev Gamma := St Coeff
private def evalRing (t : ℝ) : Coeff →+* ℂ :=
  eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
private noncomputable def family (t : ℝ) : Gamma →* GL Ix ℂ := (GeneralLinearGroup.map (evalRing t)).comp standard

theorem continuous_family (g : Gamma) :
    Continuous fun t : ℝ => ((family t g : GL Ix ℂ) : Matrix Ix Ix ℂ) := by
  apply continuous_matrix
  intro i j
  exact (((standard g : GL Ix Coeff) i j).continuous_eval₂ (Int.castRingHom ℂ)).comp
    Complex.continuous_ofReal

private noncomputable def traceWord : Gamma :=
  root (0 : Ix) 1 (X : Coeff) * root (1 : Ix) 0 (1 : Coeff)

theorem trace_word (t : ℝ) :
    Matrix.trace ((family t traceWord : GL Ix ℂ) : Matrix Ix Ix ℂ) = 5 + (t : ℂ) := by
  have h01 : (0 : Ix) ≠ 1 := by decide
  have h10 : (1 : Ix) ≠ 0 := h01.symm
  change Matrix.trace (((standard traceWord : GL Ix Coeff) : Matrix Ix Ix Coeff).map (evalRing t)) = _
  rw [← AddMonoidHom.map_trace]
  simp [traceWord, standard_root, elementary, h01, h10, transvection,
    add_mul, mul_add, trace_add, trace_single_eq_of_ne, evalRing]

theorem separated {s t : ℝ} (h : s ≠ t) :
    ¬ ∃ P : GL Ix ℂ, ∀ g : Gamma, family s g = P * family t g * P⁻¹ := by
  rintro ⟨P,hP⟩
  have z := congrArg (fun U : GL Ix ℂ => Matrix.trace (U : Matrix Ix Ix ℂ)) (hP traceWord)
  change Matrix.trace (family s traceWord : Matrix Ix Ix ℂ) =
    Matrix.trace ((P : Matrix Ix Ix ℂ) * (family t traceWord : Matrix Ix Ix ℂ) * (↑P⁻¹ : Matrix Ix Ix ℂ)) at z
  rw [trace_units_conj, trace_word, trace_word] at z
  exact h (Complex.ofReal_injective (add_left_cancel z))

theorem nonrigid : OMA.S_mo_506981.NonRigid (family 0) := by
  refine ⟨family,rfl,continuous_family,?_⟩
  intro ε hε
  refine ⟨ε/2, ?_, separated (ne_of_gt (half_pos hε))⟩
  rw [abs_of_pos (half_pos hε)]
  exact half_lt_self hε

theorem infinite_gamma : Infinite Gamma := by
  let f : ℤ → Gamma := fun z => root (0 : Ix) 1 (C z)
  apply Infinite.of_injective f
  intro a b h
  have eq := congrArg (fun g : Gamma => (standard g : GL Ix Coeff) 0 1) h
  change (standard (root (0 : Ix) 1 (C a)) : GL Ix Coeff) 0 1 =
    (standard (root (0 : Ix) 1 (C b)) : GL Ix Coeff) 0 1 at eq
  have h01 : (0 : Ix) ≠ 1 := by decide
  simpa [standard_root, elementary, h01, transvection, Matrix.single, Matrix.one_apply] using eq

end OMA.R_mo_506981_R1

namespace OMA.R_mo_506981_R1
variable {R S G : Type} [CommRing R] [CommRing S] [Group G]

private def mapSt (f : R →+* S) : St R →* St S :=
  extend (fun i j a => root i j (f a)) (fun i r => root_diag i (f r))
    (by intro i j a b; rw [map_add, root_add]) (fun _ _ _ _ h h' a b => root_far h h' (f a) (f b))
    (by intro i j k h h' h'' a b; rw [map_mul]; exact root_chain h h' h'' _ _)
theorem mapSt_root (f : R →+* S) (i j : Ix) (r : R) : mapSt f (root i j r) = root i j (f r) := by
  unfold mapSt extend root sym
  exact PresentedGroup.toGroup.of _

theorem third_index (i j : Ix) : ∃ k : Ix, i ≠ k ∧ k ≠ j := by
  revert i j
  decide

private def vanish (σ : St R →* G) : Ideal R where
  carrier := {a | ∀ i j : Ix, σ (root i j a) = 1}
  zero_mem' := by intro i j; rw [root_zero, map_one]
  add_mem' := by intro a b ha hb i j; rw [root_add, map_mul, ha i j, hb i j, one_mul]
  smul_mem' := by
    intro r a ha i j
    change σ (root i j (r*a)) = 1
    by_cases hij : i = j
    · subst j; rw [root_diag,map_one]
    obtain ⟨k,hik,hkj⟩ := third_index i j
    have eq := congrArg σ (root_chain hik hkj hij r a)
    simp only [map_mul, ha k j, mul_one] at eq
    exact (mul_eq_right.mp eq.symm)

theorem congruent (σ : St R →* G) (a b : R) :
    Ideal.Quotient.mk (vanish σ) a = Ideal.Quotient.mk (vanish σ) b ↔
      ∀ i j : Ix, σ (root i j a) = σ (root i j b) := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  change (∀ i j : Ix, σ (root i j (a-b)) = 1) ↔ _
  have h (i j : Ix) : σ (root i j (a-b)) * σ (root i j b) = σ (root i j a) := by
    rw [← map_mul, ← root_add, sub_add_cancel]
  constructor
  · intro ha i j; simpa [ha i j] using (h i j).symm
  · intro ha i j
    exact mul_eq_right.mp ((h i j).trans (ha i j))

private noncomputable def rep (I : Ideal R) (a : R ⧸ I) : R :=
  (Ideal.Quotient.mk_surjective a).choose
theorem mk_rep (I : Ideal R) (a : R ⧸ I) : Ideal.Quotient.mk I (rep I a) = a :=
  (Ideal.Quotient.mk_surjective a).choose_spec

private noncomputable def valRoot (σ : St R →* G) (i j : Ix) (q : R ⧸ vanish σ) : G :=
  σ (root i j (rep _ q))
theorem valRoot_mk (σ : St R →* G) (i j : Ix) (r : R) :
    valRoot σ i j (Ideal.Quotient.mk _ r) = σ (root i j r) :=
  ((congruent σ _ _).mp (mk_rep _ _)) i j

private noncomputable def descend (σ : St R →* G) : St (R ⧸ vanish σ) →* G :=
  extend (valRoot σ)
    (by intro i a; obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a; rw [valRoot_mk,root_diag,map_one])
    (by intro i j a b
        obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [← map_add, valRoot_mk, valRoot_mk, valRoot_mk, root_add,map_mul])
    (by intro i j k l h h' a b
        obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
        simp only [valRoot_mk, ← map_mul]
        exact congrArg σ (root_far h h' x y))
    (by intro i j k h h' h'' a b
        obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
        simp only [← map_mul, valRoot_mk]
        exact congrArg σ (root_chain h h' h'' x y))

theorem factor (σ : St R →* G) :
    (descend σ).comp (mapSt (Ideal.Quotient.mk (vanish σ))) = σ := by
  apply PresentedGroup.ext
  rintro ⟨i,j,a⟩
  change descend σ (mapSt _ (root i j a)) = σ (root i j a)
  rw [mapSt_root, ← valRoot_mk σ i j a]
  unfold descend extend root sym
  exact PresentedGroup.toGroup.of _

theorem quotient_finite (σ : St R →* G)
    (hf : ∀ i j : Ix, (Set.range fun a : R => σ (root i j a)).Finite) :
    Finite (R ⧸ vanish σ) := by
  let F (i j : Ix) := Set.range (fun a : R => σ (root i j a))
  have (i j : Ix) : Finite (F i j) := (hf i j).to_subtype
  let enc (q : R ⧸ vanish σ) (i j : Ix) : F i j :=
    ⟨valRoot σ i j q, rep _ q, rfl⟩
  apply Finite.of_injective enc
  intro a b hab
  rw [← mk_rep (vanish σ) a, ← mk_rep (vanish σ) b, congruent]
  intro i j
  exact congrArg Subtype.val (congrFun (congrFun hab i) j)

end OMA.R_mo_506981_R1

namespace OMA.R_mo_506981_R1
open Matrix
open scoped Matrix.Norms.L2Operator
private abbrev Un (m : ℕ) := Matrix.unitaryGroup (Fin m) ℂ
private noncomputable def gap {m : ℕ} (u : Un m) : ℝ := ‖u.val - 1‖

theorem double_gap {m : ℕ} (u : Un m) (h : gap u ≤ 1/2) :
    3/2 * gap u ≤ gap (u^2) := by
  let a := u.val - 1
  have id : (2 : ℝ) • a = (u.val^2 - 1) - a*a := by
    rw [show (2 : ℝ) = 1+1 by norm_num, add_smul,one_smul]
    dsimp [a]
    noncomm_ring
  have hh := norm_sub_le (u.val^2-1) (a*a)
  rw [← id, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hh
  have ha : ‖a‖ ≤ 1/2 := h
  have hn := norm_mul_le a a
  have hp := mul_le_mul_of_nonneg_left ha (norm_nonneg a)
  change 3/2 * ‖a‖ ≤ ‖u.val^2-1‖
  linarith

theorem small_powers {m : ℕ} (u : Un m) (h : ∀ n : ℕ, gap (u^n) ≤ 1/2) : u = 1 := by
  by_contra hn
  have hp : 0 < gap u := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro e; apply hn; exact Subtype.ext e))
  have gr (k : ℕ) : (3/2 : ℝ)^k * gap u ≤ gap (u^(2^k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (2:ℕ),pow_mul,pow_succ]
      exact (by nlinarith [double_gap (u^(2^k)) (h (2^k))])
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / gap u) (by norm_num : (1:ℝ) < 3/2)
  have too := (div_lt_iff₀ hp).mp hk
  linarith [gr k,h (2^k)]

theorem gap_difference {m : ℕ} (u v : Un m) : gap (u*v⁻¹) = ‖u.val-v.val‖ := by
  have e : ((u*v⁻¹).val - 1) * v.val = u.val - v.val := by
    rw [sub_mul,one_mul]
    congr 1
    exact congrArg Subtype.val (inv_mul_cancel_right u v)
  rw [← e,CStarRing.norm_mul_coe_unitary]
  rfl

theorem commutator_gap {m : ℕ} (x y : Un m) :
    gap ((x*y*x⁻¹)*y⁻¹) ≤ 2 * gap x := by
  rw [gap_difference]
  have e : ((x*y*x⁻¹).val - y.val) * x.val =
      (x.val-1) * y.val - y.val * (x.val-1) := by
    rw [sub_mul,sub_mul,mul_sub,mul_one,one_mul]
    have h : (x*y*x⁻¹).val * x.val = x.val*y.val :=
      congrArg Subtype.val (inv_mul_cancel_right (x*y) x)
    rw [h]
    abel
  have h := norm_sub_le ((x.val-1) * y.val) (y.val * (x.val-1))
  rw [← e,CStarRing.norm_mul_coe_unitary,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul] at h
  simpa [gap,two_mul] using h

theorem central_gap {m : ℕ} (x y z : Un m) (hc : Commute z y)
    (he : x*y*x⁻¹ = z*y) (hx : gap x ≤ 1/4) : z = 1 := by
  apply small_powers
  intro n
  have eq : x*y^n*x⁻¹ = z^n*y^n := by
    calc
      x*y^n*x⁻¹ = (x*y*x⁻¹)^n := conj_pow.symm
      _ = _ := by rw [he,hc.mul_pow]
  have h := commutator_gap x (y^n)
  rw [eq,mul_inv_cancel_right] at h
  linarith

end OMA.R_mo_506981_R1

namespace OMA.R_mo_506981_R1
open Matrix
open scoped Matrix.Norms.L2Operator
variable {R : Type} [CommRing R]

theorem root_sub {G : Type} [Group G] (σ : St R →* G) (i j : Ix) (a b : R) :
    σ (root i j (a-b)) = σ (root i j a) * (σ (root i j b))⁻¹ := by
  apply eq_mul_inv_of_mul_eq
  rw [← map_mul, ← root_add, sub_add_cancel]

theorem close_root {m : ℕ} (σ : St R →* Un m) {i k j : Ix}
    (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (a b : R)
    (h : ‖(σ (root i k a)).val - (σ (root i k b)).val‖ ≤ 1/4) :
    σ (root i j a) = σ (root i j b) := by
  let q := a-b
  let x := σ (root i k q)
  let z := σ (root i j q)
  let y := σ (root k j (1:R))
  have hc : Commute z y := by
    simpa only [z,y,Commute,SemiconjBy,map_mul] using congrArg σ (root_far hij hkj.symm q (1:R))
  have he : x*y*x⁻¹ = z*y := by
    apply mul_inv_eq_of_eq_mul
    simpa only [x,y,z,map_mul,mul_one] using congrArg σ (root_chain hik hkj hij q (1:R))
  have hx : gap x ≤ 1/4 := by
    simpa only [x,q,root_sub,gap_difference] using h
  have eq := central_gap x y z hc he hx
  change σ (root i j (a-b)) = 1 at eq
  rw [root_sub,mul_inv_eq_one] at eq
  exact eq

theorem all_root_images_finite {m : ℕ} (σ : St R →* Un m) (i j : Ix) :
    (Set.range fun a : R => σ (root i j a)).Finite := by
  classical
  by_cases hij : i = j
  · subst j; simp [root_diag]
  obtain ⟨k,hik,hkj⟩ := third_index i j
  let M := Matrix (Fin m) (Fin m) ℂ
  let ball := Metric.closedBall (0 : M) ‖(1:M)‖
  have comp : IsCompact ball := isCompact_closedBall _ _
  obtain ⟨centers,_,hc,cover⟩ := comp.finite_cover_balls (show 0 < (1/8:ℝ) by norm_num)
  let x (a : R) : M := (σ (root i k a)).val
  let z (a : R) := σ (root i j a)
  have in_ball (a : R) : x a ∈ ball := by
    change dist (x a) 0 ≤ _
    rw [dist_zero_right]
    have e := CStarRing.norm_mul_coe_unitary (1 : M) (σ (root i k a))
    rw [one_mul] at e
    exact le_of_eq e
  have near (a : R) : ∃ c : centers, dist (x a) c.val < 1/8 := by
    have h := cover (in_ball a)
    simp only [Set.mem_iUnion,Metric.mem_ball] at h
    obtain ⟨c,hc',he⟩ := h
    exact ⟨⟨c,hc'⟩,he⟩
  let repr (g : Set.range z) := g.property.choose
  let enc (g : Set.range z) : centers := (near (repr g)).choose
  have := hc.to_subtype
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective enc
  intro g g' he
  have h₁ : dist (x (repr g)) (enc g).val < 1/8 := (near _).choose_spec
  have h₂ : dist (x (repr g')) (enc g).val < 1/8 := he ▸ (near (repr g')).choose_spec
  have h₃ := dist_triangle_right (x (repr g)) (x (repr g')) (enc g).val
  have small : ‖x (repr g) - x (repr g')‖ ≤ 1/4 := by
    rw [← dist_eq_norm]
    linarith
  apply Subtype.ext
  exact g.property.choose_spec.symm.trans ((close_root σ hik hkj hij _ _ small).trans g'.property.choose_spec)

/-- Krstić–McCool, Theorem 3, specialized to the finitely presented ring ℤ[X]. -/
def H1 : Prop := Group.IsFinitelyPresented Gamma
/-- Finiteness of the Steinberg group over a finite ring, specialized to the needed quotients. -/
def H2 : Prop := ∀ I : Ideal Coeff, Finite (Coeff ⧸ I) → Finite (St (Coeff ⧸ I))

theorem main : H1 → H2 → type_of% @OMA.S_mo_506981.main := by
  intro hp hf
  refine ⟨Gamma, inferInstance, infinite_gamma, hp, ⟨5, family 0, nonrigid⟩, ?_⟩
  intro m σ
  have hq := quotient_finite σ (all_root_images_finite σ)
  have := hf (vanish σ) hq
  rw [← factor σ]
  exact (Set.finite_range (descend σ)).subset (by rintro _ ⟨g,rfl⟩; exact ⟨_,rfl⟩)

end OMA.R_mo_506981_R1
