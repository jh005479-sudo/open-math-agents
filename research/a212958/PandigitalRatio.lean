import Mathlib

/-!
# The ordinary-digit permutation pairs of OEIS A212958

Alexander R. Povolotsky and R. J. Cano studied the fixed ratio in A212958.
The definition here uses exactly the ordinary digits 0,...,b−1, as in
their base-four example. David Wolfe (2007), crediting David Molnar,
proved the coprimality criterion for the ascending and descending
multiples. Below we formalize both carry arguments, the exhaustive
classification of all fixed-ratio pairs, the row bounds and the
cross-row predecessor. The accompanying paper distinguishes this question
from the separate maximum-equivalence-class question on MathOverflow.
-/

namespace OMA.PandigitalRatio

def Pandigital (b x : ℕ) : Prop :=
  ∃ L : List ℕ, L.Perm (List.range b) ∧ Nat.ofDigits b L = x

def Asc (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => r * Asc r n + n + 1

def Desc (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Desc r n + (n+1) * r^n

def Ones (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => r * Ones r n + 1

theorem asc_word (r n : ℕ) :
    Nat.ofDigits r (List.range (n+1)).reverse = Asc r n := by
  induction n with
  | zero => simp [Asc, List.range_succ]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons, ih, Asc]
    omega

theorem desc_word (r n : ℕ) :
    Nat.ofDigits r ((List.range n).map (·+1)) = Desc r n := by
  induction n with
  | zero => simp [Desc]
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih]
    simp [Desc, mul_comm]

theorem ones_alt (r n : ℕ) : Ones r (n+1) = Ones r n + r^n := by
  induction n with
  | zero => simp [Ones]
  | succ n ih =>
    change r*Ones r (n+1)+1 = _
    rw [ih, pow_succ]
    have h : r*Ones r n+1 = Ones r n + r^n := ih
    nlinarith

theorem geom (p n : ℕ) : p * Ones (p+1) n + 1 = (p+1)^n := by
  induction n with
  | zero => simp [Ones]
  | succ n ih => rw [pow_succ, ← ih]; simp [Ones]; ring

theorem asc_ones (p n : ℕ) :
    p * Asc (p+1) n + (n+1) = Ones (p+1) (n+1) := by
  induction n with
  | zero => simp [Asc, Ones]
  | succ n ih =>
    change p*((p+1)*Asc (p+1) n+n+1)+(n+1+1) =
      (p+1)*Ones (p+1) (n+1)+1
    rw [← ih]
    ring

theorem complementary (r n : ℕ) :
    Asc r n + Desc r n = (n+1) * Ones r n := by
  induction n with
  | zero => simp [Asc, Desc, Ones]
  | succ n ih =>
    have h : r*Ones r n + 1 = Ones r n + r^n := ones_alt r n
    have h2 : r*Asc r n + n + 1 = Asc r n + Ones r (n+1) := by
      cases r with
      | zero =>
        cases n <;> simp [Asc, Ones]
      | succ p =>
        have hh := asc_ones p n
        nlinarith
    rw [Asc, Desc, h2, ones_alt]
    nlinarith

theorem ratio_identity (p : ℕ) :
    Desc (p+1) p + Asc (p+1) p = p * Asc (p+1) p + p := by
  have h := complementary (p+1) p
  have h' := asc_ones p p
  change _ = (p+1)*Ones (p+1) p+1 at h'
  omega

theorem numerator_identity (p : ℕ) (hp : 0 < p) :
    p^2 * Desc (p+1) p = (p^2-1) * (p+1)^p + 1 := by
  have h := geom p p
  have he := complementary (p+1) p
  have ha := asc_ones p p
  change _ = (p+1)*Ones (p+1) p+1 at ha
  have hpos : 1 ≤ p^2 := by nlinarith
  have h' : (p^2-1)+1=p^2 := by omega
  zify [hpos] at *
  nlinarith only [congrArg (fun z : ℤ => z*p) ha, congrArg (fun z : ℤ => z*p^2) he,
    congrArg (fun z : ℤ => z*(p^2-1)) h, h']

theorem denominator_identity (p : ℕ) :
    p^2 * Asc (p+1) p + p^2 + p + 1 = (p+1)^(p+1) := by
  have h := geom p (p+1)
  rw [← asc_ones] at h
  nlinarith

theorem pandigital_mod {p x : ℕ} (hx : Pandigital (p+1) x) :
    x ≡ (List.range (p+1)).sum [MOD p] := by
  obtain ⟨L,hL,rfl⟩ := hx
  have he : p+1 ≡ 1 [MOD p] := by exact_mod_cast (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_right 1
  simpa [Nat.ofDigits_one, hL.sum_eq] using Nat.ofDigits_modEq' (p+1) 1 p he L

theorem twice_digit_sum (p : ℕ) : (List.range (p+1)).sum * 2 = (p+1)*p := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [List.range_succ, List.sum_append]
    simp only [List.sum_singleton]
    nlinarith

theorem pandigital_bounds {p x : ℕ} (hp : 0 < p) (hx : Pandigital (p+1) x) :
    0 < x ∧ x < (p+1)^(p+1) := by
  obtain ⟨L,hL,rfl⟩ := hx
  have hle : ∀ d ∈ L, d < p+1 := fun d hd => List.mem_range.mp (hL.mem_iff.mp hd)
  have hlen := hL.length_eq
  simp only [List.length_range] at hlen
  have hlt := Nat.ofDigits_lt_base_pow_length (b := p+1) (by omega) hle
  rw [hlen] at hlt
  refine ⟨?_, hlt⟩
  have hs := twice_digit_sum p
  have hzero : 0 < (List.range (p+1)).sum := by nlinarith
  rw [← hL.sum_eq, ← Nat.ofDigits_one] at hzero
  exact hzero.trans_le (Nat.ofDigits_monotone L (by omega))

end OMA.PandigitalRatio

namespace OMA.PandigitalRatio

theorem asc_pos {p : ℕ} (hp : 0 < p) : 0 < Asc (p+1) p := by
  cases p with
  | zero => omega
  | succ n => simp [Asc]

theorem binary_values {x : ℕ} (hx : Pandigital 2 x) : x = 1 ∨ x = 2 := by
  obtain ⟨L,h,rfl⟩ := hx
  change L.Perm [0,1] at h
  rcases List.perm_pair.mp h with rfl | rfl <;> decide

theorem normalize {p x y : ℕ} (hp : 0 < p)
    (hx : Pandigital (p+1) x) (hy : Pandigital (p+1) y)
    (hr : Asc (p+1) p * y = Desc (p+1) p * x) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ p+1 ∧ x = t*Asc (p+1) p ∧ y = t*Desc (p+1) p := by
  have hs : (List.range (p+1)).sum + (List.range (p+1)).sum ≡ 0 [MOD p] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨p+1, by simpa [mul_two, mul_comm p] using twice_digit_sum p⟩
  obtain ⟨k,hk⟩ := Nat.modEq_zero_iff_dvd.mp (((pandigital_mod hy).add (pandigital_mod hx)).trans hs)
  let X := Asc (p+1) p
  let Y := Desc (p+1) p
  change X * y = Y * x at hr
  have Xpos : 0 < X := asc_pos hp
  have h0 : Y+X = p*X+p := ratio_identity p
  have Ypos : 0 < Y := by nlinarith [Nat.mul_le_mul_right X hp]
  have h1 : X*k = (X+1)*x := by
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      p*(X*k) = X*(p*k) := by ring
      _ = X*(y+x) := by rw [hk]
      _ = (Y+X)*x := by nlinarith only [hr]
      _ = p*((X+1)*x) := by rw [h0]; ring
  have hxpos := (pandigital_bounds hp hx).1
  have hge : x ≤ k := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left X h.le]
  let t := k-x
  have hkt : k=t+x := by dsimp [t]; omega
  have he : x=t*X := by rw [hkt] at h1; nlinarith
  have he' : y=t*Y := by
    apply Nat.eq_of_mul_eq_mul_left Xpos
    rw [hr, he]
    ring
  have htpos : 1≤t := by
    by_contra! h
    have hzero : t=0 := by omega
    rw [hzero,zero_mul] at he
    omega
  refine ⟨t,htpos,?_,he,he'⟩
  by_cases hp1 : p=1
  · subst p
    have hv := binary_values hx
    change x=t*1 at he
    omega
  · have hp2 : 2 ≤ p := by omega
    have hY : (p+1)^(p+1) ≤ (p+2)*Y := by
      have hA : p*X+(p+1) = Ones (p+1) (p+1) := asc_ones p p
      have hD : p^2*X+p^2+p+1 = (p+1)^(p+1) := denominator_identity p
      have hQ : p*Y+Ones (p+1) (p+1)=(p+1)^(p+1) := by
        nlinarith only [congrArg (fun z : ℕ => p*z) h0, hA, hD]
      nlinarith [Nat.mul_le_mul_right X hp2]
    have hylt := (pandigital_bounds hp hy).2
    by_contra! ht
    have hle : (p+2)*Y ≤ t*Y := Nat.mul_le_mul_right Y (by omega)
    omega

end OMA.PandigitalRatio

namespace OMA.PandigitalRatio

def word (b n : ℕ) (d : ℕ → ℕ) := Nat.ofDigits b ((List.range n).map d)

theorem word_succ (b n : ℕ) (d : ℕ → ℕ) :
    word b (n+1) d = word b n d + b^n*d n := by
  simp [word,List.range_succ,Nat.ofDigits_append]

theorem carry_value {b t n : ℕ} {a d c : ℕ → ℕ}
    (steps : ∀ j < n, t*a j+c j=d j+b*c (j+1)) :
    t*word b n a + c 0 = word b n d + b^n*c n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have h := ih (fun j hj => steps j (by omega))
    have h' := steps n (by omega)
    rw [word_succ,word_succ,pow_succ]
    nlinarith only [h,congrArg (fun z : ℕ => b^n*z) h']

theorem index_perm {b : ℕ} {d : ℕ → ℕ} (bound : ∀ i < b, d i < b)
    (inj : ∀ i < b, ∀ j < b, d i=d j → i=j) :
    ((List.range b).map d).Perm (List.range b) := by
  let f (i : Fin b) : Fin b := ⟨d i, bound i i.isLt⟩
  have hinj : Function.Injective f := by
    intro i j h
    exact Fin.ext (inj i i.isLt j j.isLt (congrArg Fin.val h))
  let e := Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩
  have h := (Equiv.Perm.map_finRange_perm e).map Fin.val
  change ((List.finRange b).map f |>.map Fin.val).Perm _ at h
  have hv : (List.finRange b).map Fin.val=List.range b := by simp
  conv_lhs => rw [← hv,List.map_map]
  simpa [List.map_map, f,Function.comp_def] using h

/-- If two consecutive products have positive representatives v,w in 1,...,p,
their Euclidean quotients differ by zero or one. -/
theorem pos_step {p t q q' v w : ℕ} (hv : 0<v) (hvp : v≤p)
    (hw : 0<w) (hwp : w≤p) (htp : t≤p)
    (he : p*q+v+t=p*q'+w) :
    (q'=q ∧ t<w) ∨ (q'=q+1 ∧ w≤t) := by
  have hlow : q≤q' := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p (show q'+1≤q by omega)
    nlinarith
  have hhigh : q'≤q+1 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p (show q+2≤q' by omega)
    nlinarith
  rcases (show q'=q ∨ q'=q+1 by omega) with e|e
  · left; exact ⟨e,by rw [e] at he; omega⟩
  · right; exact ⟨e,by rw [e,Nat.mul_add] at he; omega⟩

def posr (p z : ℕ) := (z-1)%p+1
def posq (p z : ℕ) := (z-1)/p

theorem pos_repr {p z : ℕ} (hz : 0<z) : p*posq p z+posr p z=z := by
  have h := Nat.div_add_mod (z-1) p
  unfold posq posr
  omega

theorem posr_bounds {p : ℕ} (hp : 0<p) (z : ℕ) : 0<posr p z ∧ posr p z≤p := by
  have h := Nat.mod_lt (z-1) hp
  unfold posr
  omega

theorem posr_unique {p z q v : ℕ} (hq : p*q+v=z) (hv : 0<v) (hvp : v≤p) :
    posr p z=v ∧ posq p z=q := by
  have hp : 0<p := by omega
  have he : z-1=p*q+(v-1) := by omega
  have hl : v-1<p := by omega
  simp [posr,posq,he,Nat.add_mod,Nat.mod_eq_of_lt hl,Nat.mul_add_div hp]
  omega

theorem posr_congr {p z w : ℕ} (hz : 0<z) (hw : 0<w)
    (h : posr p z=posr p w) : z ≡ w [MOD p] := by
  calc
    z ≡ p*posq p z+posr p z [MOD p] := by rw [pos_repr hz]
    _ ≡ p*posq p w+posr p w [MOD p] := by simp [Nat.ModEq,Nat.add_mod,h]
    _ ≡ w [MOD p] := by rw [pos_repr hw]

theorem lift_perm {b x : ℕ} {f : ℕ → ℕ} (hp : 1<b)
    (hbound : ∀ i<b, f i<b) (hv : x=word b b f) :
    Pandigital b x ↔ ((List.range b).map f).Perm (List.range b) := by
  constructor
  · rintro ⟨L,hL,hx⟩
    have hlen : L.length=((List.range b).map f).length := by simpa using hL.length_eq
    have he := Nat.ofDigits_inj_of_len_eq hp hlen
      (fun d hd => List.mem_range.mp (hL.mem_iff.mp hd))
      (by intro d hd; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd; exact hbound i (List.mem_range.mp hi))
      (hx.trans hv)
    rwa [←he]
  · intro hl; exact ⟨_,hl,hv.symm⟩

end OMA.PandigitalRatio

namespace OMA.PandigitalRatio

def dropDigit (t v : ℕ) := if v≤t then v-1 else v

def yDigit (p t i : ℕ) := if i=0 then t else dropDigit t (posr p ((i+1)*t))

theorem dropDigit_spec {p t v : ℕ} (hv : 0<v) (hvp : v≤p) :
    dropDigit t v≤p ∧ dropDigit t v≠t := by
  unfold dropDigit
  split <;> omega

theorem dropDigit_inj {t v w : ℕ} (hv : 0<v) (hw : 0<w)
    (he : dropDigit t v=dropDigit t w) : v=w := by
  unfold dropDigit at he
  split at he <;> split at he <;> omega

theorem y_digit_bound {p t : ℕ} (hp : 0<p) (htp : t≤p) (i : ℕ) :
    yDigit p t i<p+1 := by
  unfold yDigit
  split
  · omega
  · obtain ⟨h1,h2⟩ := posr_bounds hp ((i+1)*t)
    exact Nat.lt_succ_of_le (dropDigit_spec (t:=t) h1 h2).1

theorem descending_digits {p t : ℕ} (ht : 0<t) (htp : t≤p) :
    t*Desc (p+1) p=word (p+1) (p+1) (yDigit p t) := by
  have hp : 0<p := by omega
  have h1 := posr_unique (p:=p) (z:=t) (q:=0) (v:=t) (by simp) ht htp
  have step (i : ℕ) (hi : i<p) : t*(i+1)+posq p (i*t) =
      yDigit p t i+(p+1)*posq p ((i+1)*t) := by
    by_cases hzero : i=0
    · subst i; simp [yDigit,posq]; omega
    · have a := pos_repr (p:=p) (z:=i*t) (by positivity)
      have b := pos_repr (p:=p) (z:=(i+1)*t) (by positivity)
      obtain ⟨h3,h4⟩ := posr_bounds hp (i*t)
      obtain ⟨h5,h6⟩ := posr_bounds hp ((i+1)*t)
      have hh := pos_step h3 h4 h5 h6 htp
        (q:=posq p (i*t)) (q':=posq p ((i+1)*t)) (by nlinarith only [a,b])
      rw [yDigit,if_neg hzero]
      rcases hh with ⟨he,hlt⟩ | ⟨he,hle⟩
      · rw [dropDigit,if_neg (by omega),he]
        nlinarith only [b,congrArg (fun z : ℕ => p*z) he]
      · rw [dropDigit,if_pos hle,he]
        have hsub : posr p ((i+1)*t)-1+1=posr p ((i+1)*t) := by omega
        nlinarith only [b,congrArg (fun z : ℕ => p*z) he,hsub]
  have tail := posr_unique (p:=p) (z:=p*t) (q:=t-1) (v:=p)
    (by
      have h : t-1+1=t := by omega
      nlinarith only [congrArg (fun z : ℕ => p*z) h]) hp (by omega)
  have wrap := posr_unique (p:=p) (z:=(p+1)*t) (q:=t) (v:=t) (by ring) ht htp
  have hend : yDigit p t p=t-1 := by simp [yDigit,Nat.ne_of_gt hp,wrap.1,dropDigit]
  have h := carry_value (b:=p+1) (n:=p) (a:=fun i => i+1) (d:=yDigit p t)
    (c:=fun i => posq p (i*t)) step
  change t*Nat.ofDigits (p+1) ((List.range p).map (·+1)) + posq p (0*t)=_ at h
  rw [desc_word] at h
  rw [word_succ,hend]
  rw [tail.2] at h
  simpa [posq] using h

theorem descending_iff {p t : ℕ} (ht : 0<t) (htp : t≤p) :
    Pandigital (p+1) (t*Desc (p+1) p) ↔ p.Coprime t := by
  have hp : 0<p := by omega
  rw [lift_perm (by omega) (fun i _ => y_digit_bound hp htp i) (descending_digits ht htp)]
  constructor
  · intro h
    have hm := h.mem_iff.mpr (List.mem_range.mpr (show 0<p+1 by omega))
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
    unfold yDigit at hi
    split at hi
    · omega
    · have pos := (posr_bounds hp ((i+1)*t)).1
      have hval : posr p ((i+1)*t)=1 := by unfold dropDigit at hi; split at hi <;> omega
      have hr := pos_repr (p:=p) (z:=(i+1)*t) (by positivity)
      have hh : (i+1)*t ≡ 1 [MOD p] := by rw [←hr,hval]; simp [Nat.ModEq,Nat.add_mod]
      exact (Nat.coprime_of_mul_modEq_one (i+1) (by simpa [mul_comm] using hh)).symm
  · intro hc
    apply index_perm (fun i _ => y_digit_bound hp htp i)
    intro i hi j hj he
    have hn (k : ℕ) := dropDigit_spec (t:=t) (posr_bounds hp ((k+1)*t)).1 (posr_bounds hp ((k+1)*t)).2
    by_cases hi0 : i=0
    · by_cases hj0 : j=0
      · omega
      · simp [yDigit,hi0,hj0] at he; exact False.elim ((hn j).2 he.symm)
    · by_cases hj0 : j=0
      · simp [yDigit,hi0,hj0] at he; exact False.elim ((hn i).2 he)
      · simp only [yDigit,if_neg hi0,if_neg hj0] at he
        have eqv := dropDigit_inj (posr_bounds hp _).1 (posr_bounds hp _).1 he
        have hcon := Nat.ModEq.cancel_right_of_coprime hc (posr_congr (by positivity) (by positivity) eqv)
        have hij : i ≡ j [MOD p] := Nat.ModEq.add_right_cancel' 1 hcon
        have hil : i-1<p := by omega
        have hjl : j-1<p := by omega
        have his : 1 ≤ i := by omega
        have hjs : 1 ≤ j := by omega
        have hc' : i-1 ≡ j-1 [MOD p] := Nat.ModEq.add_right_cancel' 1 (by simpa [Nat.sub_add_cancel his, Nat.sub_add_cancel hjs] using hij)
        have htt : i-1=j-1 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hil,Nat.mod_eq_of_lt hjl] using hc'
        omega

end OMA.PandigitalRatio

namespace OMA.PandigitalRatio

def raiseDigit (p t r : ℕ) := if p-t≤r then r+1 else r

def xIndex (p i : ℕ) := if i=0 then p-1 else p-i
def xDigit (p t i : ℕ) := if i=1 then p-t else raiseDigit p t (xIndex p i*t%p)
def xCarry (p t i : ℕ) := if i=0 then 0 else if i=1 then t-1 else (p+1-i)*t/p

theorem x_range (p : ℕ) :
    (List.range (p+1)).map (fun i => p-i) = (List.range (p+1)).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_reverse]

theorem raise_spec {p t r : ℕ} (hr : r<p) :
    raiseDigit p t r≤p ∧ raiseDigit p t r≠p-t := by
  unfold raiseDigit
  split <;> omega

theorem raise_inj {p t r s : ℕ}
    (he : raiseDigit p t r=raiseDigit p t s) : r=s := by
  unfold raiseDigit at he
  split at he <;> split at he <;> omega

theorem x_digit_bound {p t : ℕ} (hp : 0<p) (i : ℕ) : xDigit p t i<p+1 := by
  unfold xDigit
  split
  · omega
  · exact Nat.lt_succ_of_le (raise_spec (t:=t) (Nat.mod_lt _ hp)).1

theorem raw_step {p t s : ℕ} (hp : 0<p) (htp : t≤p) :
    s+(s+t)/p = raiseDigit p t (s%p)+(p+1)*(s/p) := by
  have hre := Nat.div_add_mod s p
  have hbound := Nat.mod_lt s hp
  have he : s+t=p*(s/p)+(s%p+t) := by omega
  rw [he,Nat.mul_add_div hp]
  by_cases hwrap : p ≤ s%p+t
  · have hu : s%p+t=p+(s%p+t-p) := by omega
    have hl : s%p+t-p<p := by omega
    rw [hu,Nat.add_div_left _ hp,Nat.div_eq_of_lt hl,raiseDigit,if_pos (by omega)]
    nlinarith
  · have hsmall : s%p+t < p := by omega
    rw [Nat.div_eq_of_lt hsmall,raiseDigit,if_neg (by omega)]
    nlinarith

theorem ascending_digits {p t : ℕ} (ht : 0<t) (htp : t≤p) :
    t*Asc (p+1) p=word (p+1) (p+1) (xDigit p t) := by
  have hp : 0<p := by omega
  have hpt : (p-1)*t=p*(t-1)+(p-t) := by
    have h : p-1+1=p := by omega
    have h' : t-1+1=t := by omega
    have hd := Nat.sub_add_cancel htp
    nlinarith [congrArg (fun z : ℕ => z*t) h,congrArg (fun z : ℕ => p*z) h']
  have hres : (p-1)*t%p=p-t := by
    rw [hpt,Nat.add_mod]; simp [Nat.mod_eq_of_lt (show p-t<p by omega)]
  have hquo : (p-1)*t/p=t-1 := by
    rw [hpt,Nat.mul_add_div hp,Nat.div_eq_of_lt (by omega)]; omega
  have step (i : ℕ) (hi : i<p+1) : t*(p-i)+xCarry p t i =
      xDigit p t i+(p+1)*xCarry p t (i+1) := by
    by_cases hi0 : i=0
    · subst i
      simp [xCarry,xDigit,xIndex,hres,raiseDigit]
      have h : t-1+1=t := by omega
      have hd := Nat.sub_add_cancel htp
      nlinarith [congrArg (fun z : ℕ => p*z) h]
    · by_cases hi1 : i=1
      · subst i
        have hl : p+1-2=p-1 := by omega
        simp [xCarry,xDigit,hl,hquo]
        nlinarith only [hpt]
      · have he : p+1-i=p-i+1 := by omega
        have he' : p+1-(i+1)=p-i := by omega
        simp only [xCarry,if_neg hi0,if_neg hi1,xDigit,xIndex,
          if_neg (show i+1≠0 by omega),if_neg (show i+1≠1 by omega),he,he']
        have hs := raw_step (s:=(p-i)*t) hp htp
        simpa [Nat.add_mul,Nat.mul_add,mul_comm] using hs
  have he := carry_value (b:=p+1) (t:=t) (n:=p+1) (a:=fun i => p-i)
    (c:=xCarry p t) (d:=xDigit p t) step
  have hbeg : xCarry p t 0=0 := by simp [xCarry]
  have hend : xCarry p t (p+1)=0 := by simp [xCarry, Nat.ne_of_gt hp]
  change t*Nat.ofDigits (p+1) ((List.range (p+1)).map (fun i => p-i))+_= _ at he
  rwa [x_range,asc_word,hbeg,hend,mul_zero,add_zero,add_zero] at he

theorem ascending_of_coprime {p t : ℕ} (ht : 0<t) (htp : t≤p) (hc : p.Coprime t) :
    Pandigital (p+1) (t*Asc (p+1) p) := by
  have hp : 0<p := by omega
  rw [lift_perm (by omega) (fun i _ => x_digit_bound hp i) (ascending_digits ht htp)]
  apply index_perm (fun i _ => x_digit_bound hp i)
  intro i hi j hj he
  have hskip (k : ℕ) := (raise_spec (t:=t) (Nat.mod_lt (xIndex p k*t) hp)).2
  by_cases hi1 : i=1
  · by_cases hj1 : j=1
    · omega
    · simp [xDigit,hi1,hj1] at he; exact False.elim ((hskip j) he.symm)
  · by_cases hj1 : j=1
    · simp [xDigit,hi1,hj1] at he; exact False.elim ((hskip i) he)
    · simp only [xDigit,if_neg hi1,if_neg hj1] at he
      have heq := Nat.ModEq.cancel_right_of_coprime hc (raise_inj he)
      have hib : xIndex p i<p := by unfold xIndex; split <;> omega
      have hjb : xIndex p j<p := by unfold xIndex; split <;> omega
      have hval : xIndex p i=xIndex p j := by
        simpa [Nat.ModEq,Nat.mod_eq_of_lt hib,Nat.mod_eq_of_lt hjb] using heq
      unfold xIndex at hval
      split at hval <;> split at hval <;> omega

end OMA.PandigitalRatio

namespace OMA.PandigitalRatio

/-- The endpoint rotates the leading zero to the units place. -/
theorem endpoint (p : ℕ) :
    Pandigital (p+1) ((p+1)*Asc (p+1) p) ∧
    Pandigital (p+1) ((p+1)*Desc (p+1) p) := by
  let L := (List.range p).map (·+1)
  have hr : List.range (p+1) = 0::L := List.range_succ_eq_map
  have hX : Nat.ofDigits (p+1) L.reverse = Asc (p+1) p := by
    have hh := asc_word (p+1) p
    rwa [hr,List.reverse_cons,Nat.ofDigits_append_zero] at hh
  have hY : Nat.ofDigits (p+1) L = Desc (p+1) p := desc_word _ _
  constructor
  · refine ⟨0::L.reverse,?_,?_⟩
    · rw [hr]; exact List.Perm.cons 0 L.reverse_perm
    · simp [Nat.ofDigits_cons,hX]
  · refine ⟨0::L,hr.symm ▸ List.Perm.refl _,?_⟩
    simp [Nat.ofDigits_cons,hY]

def FixedPair (p : ℕ) (z : ℕ×ℕ) : Prop :=
  Pandigital (p+1) z.1 ∧ Pandigital (p+1) z.2 ∧
  Asc (p+1) p*z.2=Desc (p+1) p*z.1

def Multipliers (p : ℕ) : Finset ℕ := (Finset.Icc 1 (p+1)).filter p.Coprime

theorem multiplier_mem {p t : ℕ} :
    t∈Multipliers p ↔ 1≤t ∧ t≤p+1 ∧ p.Coprime t := by
  simp [Multipliers,and_assoc]

theorem fixed_iff {p : ℕ} (hp : 0<p) (x y : ℕ) :
    FixedPair p (x,y) ↔ ∃ t ∈ Multipliers p, x=t*Asc (p+1) p ∧ y=t*Desc (p+1) p := by
  constructor
  · rintro ⟨hx,hy,hr⟩
    obtain ⟨t,ht,hb,ex,ey⟩ := normalize hp hx hy hr
    refine ⟨t,multiplier_mem.mpr ⟨ht,hb,?_⟩,ex,ey⟩
    by_cases hh : t=p+1
    · subst t; simp
    · exact (descending_iff ht (by omega)).mp (ey ▸ hy)
  · rintro ⟨t,hm,rfl,rfl⟩
    obtain ⟨ht,hb,hc⟩ := multiplier_mem.mp hm
    have hboth : Pandigital (p+1) (t*Asc (p+1) p) ∧ Pandigital (p+1) (t*Desc (p+1) p) := by
      by_cases he : t=p+1
      · exact he ▸ endpoint p
      · exact ⟨ascending_of_coprime ht (by omega) hc,(descending_iff ht (by omega)).mpr hc⟩
    exact ⟨hboth.1,hboth.2,by ring⟩

theorem multiplier_card (p : ℕ) : (Multipliers p).card = p.totient+1 := by
  have hs : Multipliers p=insert (p+1) ((Finset.Ico 1 (1+p)).filter p.Coprime) := by
    ext x
    simp only [multiplier_mem,Finset.mem_insert,Finset.mem_filter,Finset.mem_Ico]
    constructor
    · rintro ⟨h1,h2,h3⟩; by_cases h : x=p+1 <;> omega
    · rintro (rfl | ⟨⟨h1,h2⟩,h3⟩)
      · simp
      · exact ⟨h1,by omega,h3⟩
  have hn : p+1 ∉ (Finset.Ico 1 (1+p)).filter p.Coprime := by simp [add_comm]
  rw [hs,Finset.card_insert_of_notMem hn,Nat.filter_coprime_Ico_eq_totient]

/-- Cardinality of the actual set of ordered pairs of base-b permutation values. -/
theorem pair_count {p : ℕ} (hp : 0<p) :
    Nat.card {z : ℕ×ℕ // FixedPair p z}=p.totient+1 := by
  let f : ↥(Multipliers p) → {z : ℕ×ℕ // FixedPair p z} := fun t =>
    ⟨(t.val*Asc (p+1) p,t.val*Desc (p+1) p), (fixed_iff hp _ _).mpr ⟨t.val,t.property,rfl,rfl⟩⟩
  have hf : Function.Injective f := by
    intro t u h
    apply Subtype.ext
    have he := congrArg (fun z : {z : ℕ×ℕ // FixedPair p z} => z.val.1) h
    exact Nat.eq_of_mul_eq_mul_right (asc_pos hp) he
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨x,y⟩,h⟩
    obtain ⟨t,hm,rfl,rfl⟩ := (fixed_iff hp x y).mp h
    exact ⟨⟨t,hm⟩,rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨hf,hsurj⟩), Nat.card_eq_fintype_card,Fintype.card_coe,multiplier_card]

theorem at_least_two {p : ℕ} (hp : 0<p) :
    2 ≤ Nat.card {z : ℕ×ℕ // FixedPair p z} := by
  rw [pair_count hp]
  have h := Nat.totient_pos.mpr hp
  omega

end OMA.PandigitalRatio

namespace OMA.PandigitalRatio

-- Least significant first. Omitting the final leading zero leaves every evaluation unchanged.
def swapped (n : ℕ) : List ℕ := [2,1] ++ (List.range n).map (·+3) ++ [0]

theorem positive_split (n : ℕ) : (List.range (n+2)).map (·+1) =
    [1,2] ++ (List.range n).map (·+3) := by
  rw [List.range_succ_eq_map, List.map_cons, List.range_succ_eq_map, List.map_cons,
    List.map_cons, List.map_map, List.map_map]
  rfl

theorem swapped_value (r n : ℕ) : Nat.ofDigits r (swapped n) + r =
    Desc r (n+2) + 1 := by
  rw [←desc_word,positive_split,swapped,Nat.ofDigits_append_zero]
  simp [Nat.ofDigits_cons]
  ring

theorem next_component (n : ℕ) :
    FixedPair (n+2) (Nat.ofDigits (n+3) (swapped n), (n+1)*Desc (n+3) (n+2)) := by
  have ha := ratio_identity (n+2)
  have hs := swapped_value (n+3) n
  apply (fixed_iff (by omega) _ _).mpr
  refine ⟨n+1,multiplier_mem.mpr ⟨by omega,by omega,?_⟩,?_,rfl⟩
  · change ((n+1)+1).Coprime (n+1)
    rw [Nat.coprime_self_add_left]
    simp
  · nlinarith only [ha,hs]

theorem asc_difference (r n : ℕ) : Asc r (n+1)=Asc r n+Ones r (n+1) := by
  induction n with
  | zero => simp [Asc,Ones]
  | succ n ih =>
    change r * Asc r (n+1)+(n+1)+1=_
    rw [ih]
    change _ = Asc r n + Ones r (n+1) + (r*Ones r (n+1)+1)
    have h : r*Asc r n+n+1=Asc r n+Ones r (n+1) := ih
    nlinarith

theorem desc_difference (r n : ℕ) : Desc r (n+1)=r*Desc r n+Ones r (n+1) := by
  induction n with
  | zero => simp [Desc,Ones]
  | succ n ih =>
    have h := ones_alt r n
    change Desc r (n+1)+(n+2)*r^(n+1) = r*Desc r (n+1)+Ones r (n+2)
    rw [Desc, ones_alt r (n+1),pow_succ]
    change Desc r n+(n+1)*r^n=r*Desc r n+Ones r (n+1) at ih
    nlinarith only [ih]

/-- Decimal polynomial differences divided by nine. Coefficients above nine are allowed. -/
def decimalOffset (p : ℕ) (v : ℕ) : ℤ := ((v : ℤ)-Asc 10 p)/9

private theorem offset_step (a b c d : ℕ) (h : a+9+b=c+d) :
    ((a : ℤ)-d)/9+1=((c : ℤ)-b)/9 := by omega

/-- Across every two consecutive bases b−1,b (b≥3), the exhibited new-row member
is the previous reversed-word offset minus one. -/
theorem next_row_predecessor (n : ℕ) :
    FixedPair (n+2) (Nat.ofDigits (n+3) (swapped n), (n+1)*Desc (n+3) (n+2)) ∧
    decimalOffset (n+2) (Nat.ofDigits 10 (swapped n)) + 1 =
      decimalOffset (n+1) (10*Desc 10 (n+1)) := by
  refine ⟨next_component n,?_⟩
  have ha := asc_difference 10 (n+1)
  have hd := desc_difference 10 (n+1)
  have hs := swapped_value 10 n
  change Asc 10 (n+2)=Asc 10 (n+1)+Ones 10 (n+2) at ha
  change Desc 10 (n+2)=10*Desc 10 (n+1)+Ones 10 (n+2) at hd
  apply offset_step
  omega

end OMA.PandigitalRatio

namespace OMA.PandigitalRatio

theorem perm_word {b : ℕ} {L : List ℕ} (h : L.Perm (List.range b)) :
    ∃ e : Equiv.Perm (Fin b), L = List.ofFn (fun i => (e i).val) := by
  have hlen : L.length=b := by simpa using h.length_eq
  let f (i : Fin b) : Fin b := ⟨L.get ⟨i,by omega⟩,List.mem_range.mp (h.mem_iff.mp (List.get_mem _ _))⟩
  have hn : L.Nodup := h.nodup_iff.mpr List.nodup_range
  have hi : Function.Injective f := by
    intro a b hab
    have eqi := hn.injective_get (congrArg Fin.val hab : L.get _=L.get _)
    exact Fin.ext (congrArg (fun j : Fin L.length => j.val) eqi)
  let e : Equiv.Perm (Fin b) := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  refine ⟨e,List.ext_getElem (by simpa using hlen) ?_⟩
  intro i hi hi'
  simp [e,f]

theorem ofFn_value {b : ℕ} (r : ℕ) (d : Fin b → ℕ) :
    Nat.ofDigits r (List.ofFn d)=∑ i, r^i.val*d i := by
  simp only [Nat.ofDigits_eq_sum_mapIdx,List.mapIdx_eq_ofFn,List.get_ofFn,List.length_ofFn,
    Fin.val_cast,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  change d i*r^i.val=r^i.val*d i
  ring

theorem extremes {p : ℕ} {L : List ℕ} (h : L.Perm (List.range (p+1))) :
    Asc 10 p ≤ Nat.ofDigits 10 L ∧ Nat.ofDigits 10 L ≤ 10*Desc 10 p := by
  obtain ⟨e,he⟩ := perm_word h
  let w (i : Fin (p+1)) : ℕ := 10^i.val
  have hw : Monotone w := fun _ _ hij => pow_le_pow_right' (by decide) hij
  have hg : Monotone (fun i : Fin (p+1) => i.val) := fun _ _ hij => hij
  have hr : Antitone (fun i : Fin (p+1) => i.rev.val) := by
    intro i j hij
    simp only [Fin.val_rev]
    omega
  let s : Equiv.Perm (Fin (p+1)) := e.trans Fin.revPerm
  have hlow := (hw.antivary hr).sum_mul_le_sum_mul_comp_perm (σ:=s)
  have hhigh := (hw.monovary hg).sum_mul_comp_perm_le_sum_mul (σ:=e)
  have hu : List.ofFn (fun i : Fin (p+1) => i.val) = List.range (p+1) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂; simp only [List.getElem_ofFn,List.getElem_range]
  have hl : List.ofFn (fun i : Fin (p+1) => i.rev.val) = (List.range (p+1)).reverse := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_ofFn,List.getElem_reverse,List.getElem_range,List.length_range,Fin.val_rev]
      omega
  have hX := asc_word 10 p
  rw [←hl,ofFn_value] at hX
  have hY : Nat.ofDigits 10 (List.range (p+1))=10*Desc 10 p := by
    rw [List.range_succ_eq_map,Nat.ofDigits_cons,desc_word]; simp
  rw [←hu,ofFn_value] at hY
  rw [he,ofFn_value,←hX,←hY]
  refine ⟨?_,hhigh⟩
  simpa [s,w,Fin.revPerm] using hlow

theorem first_last_members {p : ℕ} (hp : 0<p) :
    FixedPair p (Asc (p+1) p,Desc (p+1) p) ∧
    FixedPair p ((p+1)*Asc (p+1) p,(p+1)*Desc (p+1) p) := by
  constructor
  · apply (fixed_iff hp _ _).mpr
    exact ⟨1,multiplier_mem.mpr ⟨by omega,by omega,by simp⟩,by simp,by simp⟩
  · apply (fixed_iff hp _ _).mpr
    exact ⟨p+1,multiplier_mem.mpr ⟨by omega,by omega,by simp⟩,rfl,rfl⟩

end OMA.PandigitalRatio

namespace OMA.PandigitalRatio

def fourValues : Finset ℕ := ((List.range 4).permutations'.map (Nat.ofDigits 4)).toFinset

theorem four_values_iff (x : ℕ) : x ∈ fourValues ↔ Pandigital 4 x := by
  simp [fourValues,Pandigital,List.mem_permutations']

/-- The competing ratio two has eight base-four pairs, exceeding the
three pairs for the prescribed ratio 19/9. -/
theorem base_four_doubles :
    fourValues.filter (fun x => 2*x∈fourValues) = {27,39,54,57,78,99,108,114} := by
  decide +kernel

end OMA.PandigitalRatio
