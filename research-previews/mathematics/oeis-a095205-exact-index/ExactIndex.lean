import OMAStatements.S_oeis_a095205

/-!
# Exact index and first repeated digit of OEIS A095205

The catalogue fixes the sequence at offset zero. This file proves the unique index
of 1023456789, the full sorted block of ten-digit pandigitals and the first
appearance of a repeated digit. See the accompanying README for the last-exit
certificate, numerical table and credit for the earlier upper-bound proofs.
-/

namespace DecimalWalk
open OMA.S_oeis_a095205

def width (l : List ℕ) := (l.flatMap decDigits).length
def profile (s : ℕ) (i : Fin 10) := (s+9-i.val)/10

theorem digit_bound {k i : ℕ} (h : i∈decDigits k) : i<10 := by
  by_cases zero : k=0
  · simp [decDigits,zero] at h
    omega
  · exact Nat.digits_lt_base (by decide) (by simpa [decDigits,zero] using h)

private theorem sum_counts (w : List ℕ) (h : ∀ i∈w,i<10) : (∑ i : Fin 10,w.count i.val)=w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have hx : x<10 := h x (by simp)
    have sum := ih (fun i hi => h i (by simp [hi]))
    simp only [List.count_cons,Finset.sum_add_distrib,sum,List.length_cons]
    have one : (∑ i : Fin 10, if x=i.val then 1 else 0 : ℕ)=1 := by
      simpa only [Fin.ext_iff] using
        (show (∑ i : Fin 10, if (⟨x,hx⟩ : Fin 10)=i then 1 else 0 : ℕ)=1 by simp)
    simpa only [beq_iff_eq,one]

theorem counts_sum (l : List ℕ) : (∑ i : Fin 10,freq l i.val)=width l := by
  apply sum_counts
  intro i hi
  obtain ⟨k,_,hm⟩ := List.mem_flatMap.mp hi
  exact digit_bound hm

theorem flat_profile {l : List ℕ} (good : Allowed l) (i : Fin 10) : freq l i=profile (width l) i := by
  have upper (j : Fin 10) : freq l j ≤ freq l i + (if j < i then 1 else 0) := by
    rcases lt_trichotomy j i with lt|rfl|gt
    · simpa [lt] using (good j i lt (by have := i.isLt;omega)).2
    · simp
    · simpa [if_neg gt.not_gt] using (good i j gt (by have := j.isLt;omega)).1
  have lower (j : Fin 10) : freq l i ≤ freq l j+(if i < j then 1 else 0) := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · simpa [lt] using (good i j lt (by have := j.isLt;omega)).2
    · simp
    · simpa [if_neg gt.not_gt] using (good j i gt (by have := i.isLt;omega)).1
  have before : ∀ i : Fin 10, (∑ j : Fin 10, if j < i then 1 else 0 : ℕ)=i.val := by decide
  have after : ∀ i : Fin 10, (∑ j : Fin 10, if i < j then 1 else 0 : ℕ)=9-i.val := by decide
  have up := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => upper j)
  have lo := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => lower j)
  simp only [Finset.sum_add_distrib,counts_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    before,after,smul_eq_mul] at up lo
  unfold profile
  have := i.isLt
  omega

theorem profile_iff (l : List ℕ) :
    Allowed l ↔ ∀ i : Fin 10,freq l i=profile (width l) i := by
  refine ⟨fun h => flat_profile h,?_⟩
  intro h i j lt hj
  have hi := h ⟨i,by omega⟩
  have hh := h ⟨j,by omega⟩
  dsimp [profile] at hi hh
  omega

def multiplicity (r d : ℕ) (i : Fin 10) := profile (r+d) i-profile r i

theorem classifies {l : List ℕ} (good : Allowed l) (k : ℕ) :
    Allowed (l++[k]) ↔ ∀ i : Fin 10, (decDigits k).count i.val =
      multiplicity (width l%10) (decDigits k).length i := by
  have advance : width (l++[k])=width l+(decDigits k).length := by simp [width,List.flatMap_append]
  rw [profile_iff]
  apply forall_congr'
  intro i
  have add : freq (l++[k]) i=freq l i+(decDigits k).count i.val := by simp [freq,List.flatMap_append]
  rw [advance,add,flat_profile good]
  simp only [multiplicity,profile]
  have hi := i.isLt
  omega

end DecimalWalk

namespace LastExit

variable {V : Type} [Fintype V] [DecidableEq V]
def tick (x y : V) : ℕ := if x=y then 1 else 0
def addOne (v : V → ℕ) (x : V) := fun j => v j + tick x j
def countTo (f : V → ℕ → V) (i j : V) (n : ℕ) := ∑ k∈Finset.range n,tick (f i k) j
def incoming (f : V → ℕ → V) (u : V → ℕ) (j : V) := ∑ i,countTo f i j (u i)

def walk (f : V → ℕ → V) (start : V) : ℕ → V × (V → ℕ)
  | 0 => (start,fun _ => 0)
  | n+1 =>
    let (r,u) := walk f start n
    (f r (u r),addOne u r)

theorem count_succ (f : V → ℕ → V) (i j : V) (n : ℕ) :
    countTo f i j (n+1)=countTo f i j n+tick (f i n) j := by simp [countTo,Finset.sum_range_succ]

theorem count_mono (f : V → ℕ → V) (i j : V) : Monotone (countTo f i j) :=
  monotone_nat_of_le_succ (fun n => by rw [count_succ];omega)

theorem flow_mono (f : V → ℕ → V) {u C : V → ℕ} (le : ∀ i,u i ≤ C i) (j : V) :
    incoming f u j ≤ incoming f C j :=
  Finset.sum_le_sum (fun i _ => count_mono f i j (le i))

theorem flow_add (f : V → ℕ → V) (u : V → ℕ) (s j : V) :
    incoming f (addOne u s) j=incoming f u j + tick (f s (u s)) j := by
  unfold incoming
  have eq (i : V) : countTo f i j (addOne u s i) =
      countTo f i j (u i)+(if i=s then tick (f s (u s)) j else 0) := by
    by_cases e : i=s
    · subst i; simp [addOne,tick,count_succ]
    · simp [addOne,tick,e,Ne.symm e]
  simp [eq,Finset.sum_add_distrib]

theorem balance (f : V → ℕ → V) (s : V) (n : ℕ) (j : V) :
    (walk f s n).2 j+tick (walk f s n).1 j =
    incoming f (walk f s n).2 j+tick s j := by
  induction n with
  | zero => simp [walk,incoming,countTo]
  | succ n ih =>
    change addOne (walk f s n).2 (walk f s n).1 j+tick (f (walk f s n).1 ((walk f s n).2 (walk f s n).1)) j=
      incoming f (addOne (walk f s n).2 (walk f s n).1) j+tick s j
    rw [flow_add]
    dsimp only [addOne]
    omega

theorem departures (f : V → ℕ → V) (s : V) (n : ℕ) : ∑ j,(walk f s n).2 j=n := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    change (∑ j,((walk f s n).2 j + tick (walk f s n).1 j))=n+1
    simp [Finset.sum_add_distrib,ih,tick]

theorem strict_inflow (f : V → ℕ → V) {u C : V → ℕ} (le : ∀ i,u i ≤ C i)
    {i : V} (hi : u i<C i) :
    incoming f u (f i (C i-1)) < incoming f C (f i (C i-1)) := by
  let j := f i (C i-1)
  have z : C i-1+1=C i := by omega
  have h : countTo f i j (u i) < countTo f i j (C i) := by
    have sm := count_mono f i j (show u i ≤ C i-1 by omega)
    have large := count_succ f i j (C i-1)
    rw [z] at large
    have self : tick (f i (C i-1)) j=1 := by simp [j,tick]
    rw [self] at large
    omega
  exact Finset.sum_lt_sum (fun k _ => count_mono f k j (le k)) ⟨i,Finset.mem_univ _,h⟩

/-- The prescribed departure quotas are exactly attainable if their imbalance
matches one walk and their last exits descend to its specified endpoint. -/
theorem certificate (f : V → ℕ → V) (s t : V) (C : V → ℕ) (order : V → ℕ)
    (flow : ∀ j, C j+tick t j=incoming f C j+tick s j)
    (tree : ∀ j, j≠t → 0<C j → order (f j (C j-1))<order j) :
    let N := ∑ j,C j
    (walk f s N).1=t ∧ (walk f s N).2=C ∧
    ∀ n<N,(walk f s n).2 (walk f s n).1<C (walk f s n).1 := by
  let R := walk f s
  let N := ∑ j,C j
  have progress (n : ℕ) (le : ∀ j,(R n).2 j ≤ C j) (early : n<N) :
      (R n).2 (R n).1<C (R n).1 := by
    let r := (R n).1
    let u := (R n).2
    change u r<C r
    by_contra! exhausted
    have hit : u r=C r := Nat.le_antisymm (le r) exhausted
    have eq (j : V) : u j+tick r j=incoming f u j+tick s j := balance f s n j
    have endAt : r=t := by
      by_contra no
      have one := eq r
      have two := flow r
      have three := flow_mono f le r
      change incoming f u r ≤ _ at three
      simp [tick,Ne.symm no] at one two
      omega
    have all (k : ℕ) : ∀ j, order j=k → u j=C j := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro j jk
        by_contra ne
        have less : u j<C j := lt_of_le_of_ne (le j) ne
        have nt : j≠t := by rintro rfl; rw [←endAt] at ne; exact ne hit
        let v := f j (C j-1)
        have desc : order v<k := jk ▸ tree j nt (by omega)
        have reached := ih _ desc v rfl
        have i1 := eq v
        have i2 := flow v
        have strict := strict_inflow f le less
        change incoming f u v < incoming f C v at strict
        rw [endAt] at i1
        omega
    have total : n=N := by
      rw [←departures f s n]
      exact Finset.sum_congr rfl (fun j _ => all _ j rfl)
    omega
  have bounded (n : ℕ) (h : n≤N) : ∀ j,(R n).2 j ≤ C j := by
    induction n with
    | zero => simp [R,walk]
    | succ n ih =>
      have prev := ih (by omega)
      have can := progress n prev (by omega)
      intro j
      change (R n).2 j+tick (R n).1 j ≤ C j
      by_cases e : (R n).1=j
      · subst j; simp [tick];omega
      · simpa [tick,e] using prev j
  have le := bounded N le_rfl
  have filled : (R N).2=C := by
    funext j
    by_contra neg
    have sum := Finset.sum_lt_sum (s:=Finset.univ) (fun j _ => le j)
      ⟨j,Finset.mem_univ _,lt_of_le_of_ne (le j) neg⟩
    change (∑ j,(walk f s N).2 j)<N at sum
    rw [departures] at sum;omega
  have final : (R N).1=t := by
    by_contra ne
    have eq := balance f s N t
    change (R N).2 t+tick (R N).1 t=incoming f (R N).2 t+tick s t at eq
    rw [filled] at eq
    have pair := flow t
    simp [tick,ne] at eq pair
    omega
  exact ⟨final,filled,fun n hn => progress n (bounded n hn.le) hn⟩

end LastExit

namespace DecimalOdometer
open LastExit
abbrev V := Fin 10

def choose (fallback : V) : List (ℕ × V) → ℕ → V
  | [], _ => fallback
  | (q,j)::rest, n => if n<q then j else choose fallback rest (n-q)

def visits (fallback dest : V) : List (ℕ × V) → ℕ → ℕ
  | [], n => n*tick fallback dest
  | (q,j)::rest,n => min n q*tick j dest+visits fallback dest rest (n-q)

theorem visits_zero (f j : V) (b : List (ℕ × V)) : visits f j b 0=0 := by
  induction b with
  | nil => simp [visits]
  | cons h b ih => simp [visits,ih]

theorem visits_succ (f j : V) (b : List (ℕ × V)) (n : ℕ) :
    visits f j b (n+1)=visits f j b n+tick (choose f b n) j := by
  induction b generalizing n with
  | nil => simp [visits,choose,Nat.add_mul]
  | cons h b ih =>
    obtain ⟨q,v⟩ := h
    by_cases h : n<q
    · simp [visits,choose,h,Nat.min_eq_left h.le,Nat.min_eq_left (by omega : n+1≤q),
          Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le (by omega : n+1≤q),visits_zero,Nat.add_mul]
    · have eq : n+1-q=(n-q)+1 := by omega
      simp [visits,choose,h,eq,Nat.min_eq_right (by omega : q≤n+1),Nat.min_eq_right (by omega : q≤n),ih,Nat.add_assoc]

def capacity (r : V) (d : ℕ) := d.factorial -
  if 1<d ∧ (r.val=0 ∨ 10<r.val+d) then (d-1).factorial else 0

def destination (r : V) (d : ℕ) : V := ⟨(r.val+d)%10, Nat.mod_lt _ (by decide)⟩
def book (r : V) : List (ℕ × V) :=
  (List.range 9).map fun i => (capacity r (i+1), destination r (i+1))
def route (r : V) := choose r (book r)

theorem exact_counts (r j : V) (n : ℕ) :
    countTo route r j n=visits r j (book r) n := by
  induction n with
  | zero => simp [countTo,visits_zero]
  | succ n ih => rw [count_succ, ih, visits_succ];rfl

def quota (r : V) : ℕ :=
  ![355922,355921,361834,362707,362859,362889,362889,362860,362708,361835] r

def distance (r : V) := (r.val+4)%10

theorem certified_traversal :
    (walk route 0 3612424).1=6 ∧ (walk route 0 3612424).2=quota ∧
      ∀ n<3612424,(walk route 0 n).2 (walk route 0 n).1<quota (walk route 0 n).1 := by
  have sum : ∑ r,quota r=3612424 := by decide
  have flow : ∀ j, quota j+tick (6 : V) j=incoming route quota j+tick 0 j := by
    simp only [incoming,exact_counts]
    decide
  have tree : ∀ j : V,j≠6 → 0<quota j → distance (route j (quota j-1))<distance j := by decide
  simpa only [sum] using certificate route 0 6 quota distance flow tree

end DecimalOdometer

namespace DecimalWalk
open OMA.S_oeis_a095205 Finset

abbrev Phase := Fin 10
def digitsIn (r d : Phase) := (List.range d.val).map fun j => (r.val+j)%10
def permutations (l : List ℕ) := l.permutations.toFinset

theorem perm_card {l : List ℕ} (h : l.Nodup) : (permutations l).card=l.length.factorial := by
  rw [permutations,List.toFinset_card_of_nodup (List.nodup_permutations _ h),List.length_permutations]

theorem digits_distinct (r d : Phase) : (digitsIn r d).Nodup := by decide +revert

theorem digit_profile (r d i : Phase) :
    (digitsIn r d).count i.val=multiplicity r.val d.val i := by decide +revert

theorem unique_phase {r s d : Phase} (pos : 0<d.val)
    (eq : ∀ i : Phase,(digitsIn r d).count i.val=(digitsIn s d).count i.val) : r=s := by
  have all : ∀ r s d : Phase, 0<d.val →
      (∀ i : Phase,(digitsIn r d).count i.val=(digitsIn s d).count i.val) → r=s := by decide
  exact all r s d pos eq

theorem select_word {l : List ℕ} (good : Allowed l) {k : ℕ} (d : Phase)
    (len : (decDigits k).length=d.val) :
    Allowed (l++[k]) ↔ (decDigits k).Perm (digitsIn ⟨width l%10,Nat.mod_lt _ (by decide)⟩ d) := by
  let r : Phase := ⟨width l%10,Nat.mod_lt _ (by decide)⟩
  rw [classifies good,List.perm_iff_count]
  constructor
  · intro h i
    by_cases hi : i<10
    · change (decDigits k).count i=(digitsIn r d).count (⟨i,hi⟩ : Phase).val
      rw [digit_profile];simpa only [len] using (h ⟨i,hi⟩)
    · have one : i∉decDigits k := fun mem => hi (digit_bound mem)
      have two : i∉digitsIn r d := by
        intro mem
        obtain ⟨j,_,he⟩ := List.mem_map.mp mem
        exact hi (he ▸ Nat.mod_lt _ (by decide))
      exact (List.count_eq_zero.mpr one).trans (List.count_eq_zero.mpr two).symm
  · intro h i
    rw [len,←digit_profile r d i]
    exact h i

def validWord (w : List ℕ) := w=[0] ∨ w.head?≠some 0
instance (w : List ℕ) : Decidable (validWord w) := by unfold validWord;infer_instance

def words (l : List ℕ) := (permutations l).filter validWord

private theorem starts_zero {l : List ℕ} (hz : 0∈l) :
    (permutations l).filter (fun w => w.head?=some 0) =
      (permutations (l.erase 0)).image (List.cons 0) := by
  ext w
  cases w with
  | nil => simp
  | cons a w =>
    by_cases e : a=0
    · subst a
      simp [permutations,List.cons_perm_iff_perm_erase,hz]
    · simp [e,Ne.symm e]

theorem word_count (L : List ℕ) (nd : L.Nodup) :
    (words L).card=L.length.factorial -
      (if 1<L.length ∧ 0∈L then (L.length-1).factorial else 0) := by
  classical
  by_cases cut : 1<L.length ∧ 0∈L
  · have shortFalse : ∀ w∈permutations L,w≠[0] := by
      intro w h e
      have eq := (List.mem_permutations.mp (List.mem_toFinset.mp h)).length_eq
      rw [e] at eq
      have := cut.1
      simp at eq; omega
    have strip : words L=(permutations L).filter (fun w => ¬w.head?=some 0) := by
      ext w; by_cases hw : w∈permutations L
      · simp [words,hw,validWord,shortFalse w hw]
      · simp [words,hw]
    have total := Finset.card_filter_add_card_filter_not (s:=permutations L) (fun w => w.head?=some 0)
    rw [←strip,starts_zero cut.2, Finset.card_image_of_injective _ (show Function.Injective (List.cons (0:ℕ)) from fun _ _ eq => (List.cons.inj eq).2),
        perm_card (nd.erase _),List.length_erase_of_mem cut.2,perm_card nd] at total
    rw [if_pos cut];omega
  · have all : words L=permutations L := by
      apply Finset.filter_true_of_mem
      intro w hw
      have eq := List.mem_permutations.mp (List.mem_toFinset.mp hw)
      by_cases zero : w.head?=some 0
      · left
        obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp zero
        have hz : 0∈L := eq.mem_iff.mp (by simp)
        have len := eq.length_eq
        have := not_and.mp cut
        cases t with
        | nil => rfl
        | cons b t => simp at len; exfalso; exact cut ⟨by omega,hz⟩
      · exact Or.inr zero
    rw [all,perm_card nd,if_neg cut,Nat.sub_zero]

end DecimalWalk

namespace DecimalWalk
open OMA.S_oeis_a095205

def encode (w : List ℕ) := Nat.ofDigits 10 w.reverse
def pool (r d : Phase) := (words (digitsIn r d)).image encode

theorem from_decimal (k : ℕ) : encode (decDigits k).reverse=k := by
  by_cases z : k=0
  · subst k; rfl
  · simp [encode,decDigits,z,Nat.ofDigits_digits]

theorem legal_decimal (k : ℕ) : validWord (decDigits k).reverse := by
  by_cases z : k=0
  · subst k;left;rfl
  · right
    rw [decDigits,if_neg z,List.head?_reverse,List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr z)]
    exact fun h => Nat.getLast_digit_ne_zero 10 z (Option.some.inj h)

theorem to_decimal {w : List ℕ} (digits : ∀ i∈w,i<10) (valid : validWord w)
    (nonempty : w≠[]) : (decDigits (encode w)).reverse=w := by
  rcases valid with zero|nz
  · subst w;rfl
  · have last : ∀ h : w.reverse≠[],w.reverse.getLast h≠0 := by
      intro h eq
      apply nz
      rw [List.head?_eq_some_head nonempty,←List.getLast_reverse h,eq]
    have eq := Nat.digits_ofDigits 10 (by decide) w.reverse (by simpa using digits) last
    have pos : encode w≠0 := by
      intro hz
      change Nat.ofDigits 10 w.reverse=0 at hz
      rw [hz] at eq
      simp [nonempty] at eq
    rw [decDigits,if_neg pos]; simp [encode,eq]

theorem digits_bounds (r d : Phase) : ∀ i∈digitsIn r d,i<10 := by
  intro i hi
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
  exact Nat.mod_lt _ (by decide)

theorem pool_mem {r d : Phase} (pos : 0<d.val) (k : ℕ) :
    k∈pool r d ↔ (decDigits k).Perm (digitsIn r d) := by
  constructor
  · rintro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨perm,valid⟩ := Finset.mem_filter.mp hw
    have p := List.mem_permutations.mp (List.mem_toFinset.mp perm)
    have len := p.length_eq
    have nonempty : w≠[] := by
      intro e; simp [e,digitsIn] at len;omega
    have eq := to_decimal (fun i hi => digits_bounds r d _ (p.mem_iff.mp hi)) valid nonempty
    apply (List.reverse_perm _).symm.trans
    rw [eq];exact p
  · intro perm
    apply Finset.mem_image.mpr
    refine ⟨(decDigits k).reverse,Finset.mem_filter.mpr ⟨?_,legal_decimal k⟩,from_decimal k⟩
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr ((List.reverse_perm _).trans perm))

theorem pool_card {r d : Phase} (pos : 0<d.val) :
    (pool r d).card=DecimalOdometer.capacity r d.val := by
  unfold pool
  rw [Finset.card_image_of_injOn]
  · have zeros : ∀ r d : Phase, 0∈digitsIn r d ↔ 0<d.val ∧ (r.val=0 ∨ 10<r.val+d.val) := by decide
    rw [word_count _ (digits_distinct _ _)]
    simp only [zeros r d,show (digitsIn r d).length=d.val by simp [digitsIn],pos,true_and,DecimalOdometer.capacity]
  · intro a ha b hb e
    have inv (w : List ℕ) (hw : w∈words (digitsIn r d)) : (decDigits (encode w)).reverse=w := by
      obtain ⟨h,valid⟩ := Finset.mem_filter.mp hw
      have p := List.mem_permutations.mp (List.mem_toFinset.mp h)
      apply to_decimal (fun i hi => digits_bounds r d _ (p.mem_iff.mp hi)) valid
      intro eq
      have len := p.length_eq
      simp [eq,digitsIn] at len
      omega
    rw [←inv a ha,←inv b hb,e]

end DecimalWalk

namespace DecimalOdometer
open LastExit

def size (b : List (ℕ × V)) := (b.map Prod.fst).sum
def gap (r v : V) := (v.val+10-r.val)%10

private theorem no_visit {f j : V} (different : f≠j) (b : List (ℕ × V))
    (absent : ∀ p∈b,p.2≠j) (n : ℕ) : visits f j b n=0 := by
  induction b generalizing n with
  | nil => simp [visits,tick,different]
  | cons h b ih =>
    have e := absent h (by simp)
    simp [visits,tick,e,ih (fun p hp => absent p (by simp [hp]))]

private theorem first_open (f : V) (score : V → ℕ) (b : List (ℕ × V))
    (away : ∀ p∈b,p.2≠f) (ordered : b.Pairwise (fun x y => score x.2<score y.2)) :
    ∀ n<size b, ∃ p∈b, choose f b n=p.2 ∧ visits f p.2 b n<p.1 ∧
      ∀ e∈b,score e.2<score p.2 → visits f e.2 b n=e.1 := by
  induction b with
  | nil => simp [size]
  | cons h b ih =>
    obtain ⟨q,v⟩ := h
    obtain ⟨before,order⟩ := List.pairwise_cons.mp ordered
    have awayV := away (q,v) (by simp)
    have sep (e : ℕ × V) (he : e∈b) : e.2≠v := by
      have smaller := before e he
      exact fun eq => (by simpa [eq] using smaller : False)
    intro n nn
    by_cases early : n<q
    · refine ⟨(q,v),by simp,by simp [choose,early],?_,?_⟩
      · simpa [visits, Nat.min_eq_left early.le,Nat.sub_eq_zero_of_le early.le,visits_zero,tick] using early
      · intro e mem lt
        rcases List.mem_cons.mp mem with rfl|inTail
        · omega
        · have := before e inTail;omega
    · have len : size ((q,v)::b)=q+size b := rfl
      obtain ⟨p,hp,chosen,openp,earlier⟩ := ih (fun e he => away e (by simp [he])) order (n-q) (by omega)
      refine ⟨p,by simp [hp],by simpa [choose,early] using chosen,?_,?_⟩
      · simpa [visits,tick,Ne.symm (sep p hp)] using openp
      · intro e he lt
        rcases List.mem_cons.mp he with rfl|inTail
        · simp [visits,tick,Nat.min_eq_right (by omega : q≤n),
                no_visit (Ne.symm awayV) b sep]
        · simpa [visits,tick,Ne.symm (sep e inTail)] using earlier e inTail lt

theorem allocation : ∀ r d : V, 0<d.val → (capacity r d.val,destination r d.val)∈book r := by decide

theorem move_information {r : V} {n : ℕ} (lt : n<quota r) :
    ∃ d : V, 0<d.val ∧ route r n=destination r d.val ∧
      countTo route r (destination r d.val) n<capacity r d.val ∧
      ∀ e : V,0<e.val → e.val<d.val →
        countTo route r (destination r e.val) n=capacity r e.val := by
  have sizeOk : ∀ r : V,quota r ≤ size (book r) := by decide
  have good : ∀ r : V, (∀ p∈book r,p.2≠r) ∧ (book r).Pairwise (fun x y => gap r x.2<gap r y.2) := by decide
  have isGap : ∀ r d : V, gap r (destination r d.val)=d.val := by decide
  obtain ⟨p,hp,next,openp,prev⟩ := first_open r (gap r) (book r) (good r).1 (good r).2 n (lt.trans_le (sizeOk r))
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have lim := List.mem_range.mp hi
  let d : V := ⟨i+1,by omega⟩
  refine ⟨d,by dsimp [d];omega,next,?_,?_⟩
  · rw [exact_counts];exact openp
  · intro e pos low
    rw [exact_counts]
    apply prev _ (allocation r e pos)
    change gap r (destination r e.val)<gap r (destination r d.val)
    rwa [isGap,isGap]

theorem six_full (d : V) (h : 0<d.val) :
    countTo route 6 (destination 6 d.val) (quota 6)=capacity 6 d.val := by
  rw [exact_counts]
  decide +revert

end DecimalOdometer

namespace DecimalWalk
open OMA.S_oeis_a095205

def target : ℕ := 1023456789

theorem target_legal (l : List ℕ) (h : Allowed l) : Allowed (l++[target]) := by
  apply (classifies h target).2
  have digits : decDigits target=[9,8,7,6,5,4,3,2,0,1] := by decide
  rw [digits]
  have small : ∀ r i : Phase, ([9,8,7,6,5,4,3,2,0,1] : List ℕ).count i.val=multiplicity r.val 10 i := by decide
  exact small ⟨width l%10,Nat.mod_lt _ (by decide)⟩

theorem width_bound (x m : ℕ) (pos : 0 < m) : (decDigits x).length ≤ m ↔ x < 10^m := by
  by_cases z : x=0
  · simp [z,decDigits,show 1 ≤ m by omega]
  · simpa [decDigits,z] using (Nat.digits_length_le_iff (b:=10) (k:=m) (by decide) x)

def digit (x j : ℕ) := x/10^j%10

private theorem digit_split (x j : ℕ) : x/10^j=10*(x/10^(j+1))+digit x j := by
  rw [pow_succ,←Nat.div_div_eq_div_mul,Nat.add_comm]
  exact (Nat.mod_add_div _ _).symm

theorem smallest_pandigital {x : ℕ} (len : (decDigits x).length=10) (nd : (decDigits x).Nodup)
    (ub : x ≤ target) : x=target := by
  have nz : x≠0 := by rintro rfl; simp [decDigits] at len
  rw [decDigits,if_neg nz] at len nd
  have pos : 1000000000 ≤ x := by
    by_contra! small
    have := (Nat.digits_length_le_iff (b:=10) (k:=9) (by decide) x).2 (by simpa using small)
    omega
  have distinct {i j : ℕ} (hi : i < 10) (hj : j < 10) (ne : i≠j) : digit x i≠digit x j := by
    have iok : i < (Nat.digits 10 x).length := by omega
    have jok : j < (Nat.digits 10 x).length := by omega
    have db (k : ℕ) (hk : k < (Nat.digits 10 x).length) :
        digit x k = (Nat.digits 10 x)[k] := by
      rw [digit,←Nat.getD_digits x k (by decide : 2 ≤ 10), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk,Option.getD_some]
    rw [db i iok,db j jok]
    exact fun eq => ne (nd.getElem_inj_iff.mp eq)
  change x ≤ 1023456789 at ub
  have pref9 : x/1000000000=1 := by omega
  have dig9 : digit x 9=1 := by simpa [digit,pref9] using (show (x/1000000000)%10=1 by omega)
  have lim8 : x/100000000 ≤ 10 := by omega
  have div8 : x/100000000=10+digit x 8 := by simpa only [Nat.reduceAdd,Nat.reducePow,pref9,Nat.reduceMul] using digit_split x 8
  have dig8 : digit x 8=0 := by omega
  have pref8 : x/100000000=10 := by omega
  have lim7 : x/10000000 ≤ 102 := by omega
  have div7 : x/10000000=100+digit x 7 := by simpa only [Nat.reduceAdd,Nat.reducePow,pref8,Nat.reduceMul] using digit_split x 7
  have dig7 : digit x 7=2 := by
    have no0 : digit x 7 ≠ 0 := dig8 ▸ distinct (i:=7) (j:=8) (by decide) (by decide) (by decide)
    have no1 : digit x 7 ≠ 1 := dig9 ▸ distinct (i:=7) (j:=9) (by decide) (by decide) (by decide)
    omega
  have pref7 : x/10000000=102 := by omega
  have lim6 : x/1000000 ≤ 1023 := by omega
  have div6 : x/1000000=1020+digit x 6 := by simpa only [Nat.reduceAdd,Nat.reducePow,pref7,Nat.reduceMul] using digit_split x 6
  have dig6 : digit x 6=3 := by
    have no0 : digit x 6 ≠ 0 := dig8 ▸ distinct (i:=6) (j:=8) (by decide) (by decide) (by decide)
    have no1 : digit x 6 ≠ 1 := dig9 ▸ distinct (i:=6) (j:=9) (by decide) (by decide) (by decide)
    have no2 : digit x 6 ≠ 2 := dig7 ▸ distinct (i:=6) (j:=7) (by decide) (by decide) (by decide)
    omega
  have pref6 : x/1000000=1023 := by omega
  have lim5 : x/100000 ≤ 10234 := by omega
  have div5 : x/100000=10230+digit x 5 := by simpa only [Nat.reduceAdd,Nat.reducePow,pref6,Nat.reduceMul] using digit_split x 5
  have dig5 : digit x 5=4 := by
    have no0 : digit x 5 ≠ 0 := dig8 ▸ distinct (i:=5) (j:=8) (by decide) (by decide) (by decide)
    have no1 : digit x 5 ≠ 1 := dig9 ▸ distinct (i:=5) (j:=9) (by decide) (by decide) (by decide)
    have no2 : digit x 5 ≠ 2 := dig7 ▸ distinct (i:=5) (j:=7) (by decide) (by decide) (by decide)
    have no3 : digit x 5 ≠ 3 := dig6 ▸ distinct (i:=5) (j:=6) (by decide) (by decide) (by decide)
    omega
  have pref5 : x/100000=10234 := by omega
  have lim4 : x/10000 ≤ 102345 := by omega
  have div4 : x/10000=102340+digit x 4 := by simpa only [Nat.reduceAdd,Nat.reducePow,pref5,Nat.reduceMul] using digit_split x 4
  have dig4 : digit x 4=5 := by
    have no0 : digit x 4 ≠ 0 := dig8 ▸ distinct (i:=4) (j:=8) (by decide) (by decide) (by decide)
    have no1 : digit x 4 ≠ 1 := dig9 ▸ distinct (i:=4) (j:=9) (by decide) (by decide) (by decide)
    have no2 : digit x 4 ≠ 2 := dig7 ▸ distinct (i:=4) (j:=7) (by decide) (by decide) (by decide)
    have no3 : digit x 4 ≠ 3 := dig6 ▸ distinct (i:=4) (j:=6) (by decide) (by decide) (by decide)
    have no4 : digit x 4 ≠ 4 := dig5 ▸ distinct (i:=4) (j:=5) (by decide) (by decide) (by decide)
    omega
  have pref4 : x/10000=102345 := by omega
  have lim3 : x/1000 ≤ 1023456 := by omega
  have div3 : x/1000=1023450+digit x 3 := by simpa only [Nat.reduceAdd,Nat.reducePow,pref4,Nat.reduceMul] using digit_split x 3
  have dig3 : digit x 3=6 := by
    have no0 : digit x 3 ≠ 0 := dig8 ▸ distinct (i:=3) (j:=8) (by decide) (by decide) (by decide)
    have no1 : digit x 3 ≠ 1 := dig9 ▸ distinct (i:=3) (j:=9) (by decide) (by decide) (by decide)
    have no2 : digit x 3 ≠ 2 := dig7 ▸ distinct (i:=3) (j:=7) (by decide) (by decide) (by decide)
    have no3 : digit x 3 ≠ 3 := dig6 ▸ distinct (i:=3) (j:=6) (by decide) (by decide) (by decide)
    have no4 : digit x 3 ≠ 4 := dig5 ▸ distinct (i:=3) (j:=5) (by decide) (by decide) (by decide)
    have no5 : digit x 3 ≠ 5 := dig4 ▸ distinct (i:=3) (j:=4) (by decide) (by decide) (by decide)
    omega
  have pref3 : x/1000=1023456 := by omega
  have lim2 : x/100 ≤ 10234567 := by omega
  have div2 : x/100=10234560+digit x 2 := by simpa only [Nat.reduceAdd,Nat.reducePow,pref3,Nat.reduceMul] using digit_split x 2
  have dig2 : digit x 2=7 := by
    have no0 : digit x 2 ≠ 0 := dig8 ▸ distinct (i:=2) (j:=8) (by decide) (by decide) (by decide)
    have no1 : digit x 2 ≠ 1 := dig9 ▸ distinct (i:=2) (j:=9) (by decide) (by decide) (by decide)
    have no2 : digit x 2 ≠ 2 := dig7 ▸ distinct (i:=2) (j:=7) (by decide) (by decide) (by decide)
    have no3 : digit x 2 ≠ 3 := dig6 ▸ distinct (i:=2) (j:=6) (by decide) (by decide) (by decide)
    have no4 : digit x 2 ≠ 4 := dig5 ▸ distinct (i:=2) (j:=5) (by decide) (by decide) (by decide)
    have no5 : digit x 2 ≠ 5 := dig4 ▸ distinct (i:=2) (j:=4) (by decide) (by decide) (by decide)
    have no6 : digit x 2 ≠ 6 := dig3 ▸ distinct (i:=2) (j:=3) (by decide) (by decide) (by decide)
    omega
  have pref2 : x/100=10234567 := by omega
  have lim1 : x/10 ≤ 102345678 := by omega
  have div1 : x/10=102345670+digit x 1 := by simpa only [Nat.reduceAdd,Nat.reducePow,pref2,Nat.reduceMul] using digit_split x 1
  have dig1 : digit x 1=8 := by
    have no0 : digit x 1 ≠ 0 := dig8 ▸ distinct (i:=1) (j:=8) (by decide) (by decide) (by decide)
    have no1 : digit x 1 ≠ 1 := dig9 ▸ distinct (i:=1) (j:=9) (by decide) (by decide) (by decide)
    have no2 : digit x 1 ≠ 2 := dig7 ▸ distinct (i:=1) (j:=7) (by decide) (by decide) (by decide)
    have no3 : digit x 1 ≠ 3 := dig6 ▸ distinct (i:=1) (j:=6) (by decide) (by decide) (by decide)
    have no4 : digit x 1 ≠ 4 := dig5 ▸ distinct (i:=1) (j:=5) (by decide) (by decide) (by decide)
    have no5 : digit x 1 ≠ 5 := dig4 ▸ distinct (i:=1) (j:=4) (by decide) (by decide) (by decide)
    have no6 : digit x 1 ≠ 6 := dig3 ▸ distinct (i:=1) (j:=3) (by decide) (by decide) (by decide)
    have no7 : digit x 1 ≠ 7 := dig2 ▸ distinct (i:=1) (j:=2) (by decide) (by decide) (by decide)
    omega
  have pref1 : x/10=102345678 := by omega
  have lim0 : x/1 ≤ 1023456789 := by omega
  have div0 : x/1=1023456780+digit x 0 := by simpa only [Nat.reduceAdd,Nat.reducePow,pref1,Nat.reduceMul] using digit_split x 0
  have dig0 : digit x 0=9 := by
    have no0 : digit x 0 ≠ 0 := dig8 ▸ distinct (i:=0) (j:=8) (by decide) (by decide) (by decide)
    have no1 : digit x 0 ≠ 1 := dig9 ▸ distinct (i:=0) (j:=9) (by decide) (by decide) (by decide)
    have no2 : digit x 0 ≠ 2 := dig7 ▸ distinct (i:=0) (j:=7) (by decide) (by decide) (by decide)
    have no3 : digit x 0 ≠ 3 := dig6 ▸ distinct (i:=0) (j:=6) (by decide) (by decide) (by decide)
    have no4 : digit x 0 ≠ 4 := dig5 ▸ distinct (i:=0) (j:=5) (by decide) (by decide) (by decide)
    have no5 : digit x 0 ≠ 5 := dig4 ▸ distinct (i:=0) (j:=4) (by decide) (by decide) (by decide)
    have no6 : digit x 0 ≠ 6 := dig3 ▸ distinct (i:=0) (j:=3) (by decide) (by decide) (by decide)
    have no7 : digit x 0 ≠ 7 := dig2 ▸ distinct (i:=0) (j:=2) (by decide) (by decide) (by decide)
    have no8 : digit x 0 ≠ 8 := dig1 ▸ distinct (i:=0) (j:=1) (by decide) (by decide) (by decide)
    omega
  have pref0 : x/1=1023456789 := by omega
  simpa [target] using pref0

end DecimalWalk

namespace DecimalWalk
open OMA.S_oeis_a095205 DecimalOdometer LastExit

def phase (l : List ℕ) : Phase := ⟨width l%10, Nat.mod_lt _ (by decide)⟩
def consumed (r d : Phase) (l : List ℕ) := (pool r d ∩ l.toFinset).card

theorem digit_length_pos (k : ℕ) : 0 < (decDigits k).length := by
  by_cases eq : k=0
  · simp [decDigits,eq]
  · simpa [decDigits,eq] using List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr eq : Nat.digits 10 k≠[])

theorem pool_length {k : ℕ} {r d : Phase} (pos : 0 < d.val) (old : k∈pool r d) :
    (decDigits k).length=d.val := by
  simpa [digitsIn] using ((pool_mem pos k).1 old).length_eq

theorem unique_pool {r s d e : Phase} (dp : 0 < d.val) (ep : 0 < e.val) {k : ℕ}
    (one : k∈pool r d) (two : k∈pool s e) : r=s ∧ d=e := by
  have eq : d=e := Fin.ext ((pool_length dp one).symm.trans (pool_length ep two))
  subst e
  have eqp := ((pool_mem dp k).mp one).symm.trans ((pool_mem ep k).mp two)
  exact ⟨unique_phase dp (fun i => eqp.count_eq i.val),rfl⟩

theorem known_of_full {r d : Phase} {l : List ℕ} (full : consumed r d l=(pool r d).card)
    {k : ℕ} (hk : k∈pool r d) : k∈l := by
  have eq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₂:=l.toFinset) (s₁:=pool r d)) full.ge
  exact List.mem_toFinset.mp ((Finset.mem_inter.mp (eq ▸ hk)).2)

theorem new_of_available {r d : Phase} {l : List ℕ} (available : consumed r d l < (pool r d).card) :
    ∃ k∈pool r d,k∉l := by
  by_contra! none
  have sub : pool r d ⊆ l.toFinset := fun k h => List.mem_toFinset.mpr (none k h)
  have eq := Finset.inter_eq_left.mpr sub
  unfold consumed at available
  rw [eq] at available
  omega

theorem least_choice {l : List ℕ} {k : ℕ} (w : Admissible l k) :
    Admissible l (OMA.S_oeis_a095205.next l) ∧ OMA.S_oeis_a095205.next l ≤ k := by
  classical
  have hex : ∃ m,Admissible l m := ⟨k,w⟩
  simp only [OMA.S_oeis_a095205.next,dif_pos hex]
  exact ⟨Nat.find_spec hex,Nat.find_min' hex w⟩

theorem short_selection {l : List ℕ} (good : Allowed l) (d : Phase) (pos : 0 < d.val)
    (avail : consumed (phase l) d l < capacity (phase l) d.val)
    (full : ∀ e : Phase,0 < e.val → e.val < d.val → consumed (phase l) e l=capacity (phase l) e.val) :
    Admissible l (OMA.S_oeis_a095205.next l) ∧ OMA.S_oeis_a095205.next l∈pool (phase l) d := by
  rw [←pool_card pos] at avail
  obtain ⟨k,hk,fresh⟩ := new_of_available avail
  have len := pool_length pos hk
  have allowed := (select_word good d len).2 ((pool_mem pos k).1 hk)
  let x := OMA.S_oeis_a095205.next l
  obtain ⟨valid,small⟩ := least_choice (k:=k) (l:=l) ⟨fresh,allowed⟩
  have lenX : (decDigits x).length ≤ d.val :=
    (width_bound x d.val pos).2 (lt_of_le_of_lt small ((width_bound k d.val pos).1 len.le))
  let e : Phase := ⟨(decDigits x).length,by have := d.isLt;omega⟩
  have ep : 0 < e.val := digit_length_pos x
  have inE : x∈pool (phase l) e := (pool_mem ep x).2 ((select_word good e rfl).1 valid.2)
  have eq : e=d := by
    apply Fin.ext
    by_contra! diff
    have eqCard := (full e ep (lt_of_le_of_ne lenX diff)).trans (pool_card ep).symm
    exact valid.1 (known_of_full eqCard inE)
  exact ⟨valid,eq ▸ inE⟩

end DecimalWalk

namespace DecimalWalk
open DecimalOdometer LastExit OMA.S_oeis_a095205

def state (n : ℕ) := walk route 0 n

structure Tracks (n : ℕ) : Prop where
  clean : Allowed (terms n)
  atPhase : phase (terms n)=(state n).1
  short : ∀ k∈terms n,(decDigits k).length < 10
  counts : ∀ r d : Phase,0 < d.val → consumed r d (terms n) =
    countTo route r (destination r d.val) ((state n).2 r)

theorem phase_step (l : List ℕ) (k : ℕ) :
    phase (l++[k])=destination (phase l) (decDigits k).length := by
  apply Fin.ext
  simp [phase,destination,width,List.flatMap_append,Nat.add_mod]

theorem consumed_step (r d : Phase) (l : List ℕ) (x : ℕ) (hx : x∉l) :
    consumed r d (l++[x])=consumed r d l + if x∈pool r d then 1 else 0 := by
  unfold consumed
  have toSet : (l++[x]).toFinset=insert x l.toFinset := by ext y;simp [or_comm]
  rw [toSet]
  by_cases h : x∈pool r d
  · rw [if_pos h,show pool r d∩insert x l.toFinset=insert x (pool r d∩l.toFinset) by
      ext y;by_cases e : y=x <;> simp [e,h]]
    rw [Finset.card_insert_of_notMem (by simp [hx])]
  · rw [if_neg h,Nat.add_zero,show pool r d∩insert x l.toFinset=pool r d∩l.toFinset by
      ext y;by_cases e : y=x <;> simp [e,h]]

theorem tracks_zero : Tracks 0 := by
  refine ⟨?_,rfl,?_,?_⟩
  · intro i j h hj;simp [freq,terms]
  · simp [terms]
  · intro r d h;simp [consumed,state,walk,countTo,terms]

theorem tracks_next {n : ℕ} (t : Tracks n) (early : n<3612424) : Tracks (n+1) := by
  let l := terms n
  let r := phase l
  let x := OMA.S_oeis_a095205.next l
  let u := (state n).2
  have here : r=(state n).1 := t.atPhase
  have budget := certified_traversal.2.2 n early
  change u (state n).1 < quota (state n).1 at budget
  rw [←here] at budget
  obtain ⟨d,pos,moved,avail,full⟩ := move_information budget
  have sel := short_selection t.clean d pos ((t.counts _ _ pos).trans_lt avail)
    (fun e ep low => (t.counts _ _ ep).trans (full e ep low))
  have fresh : x∉l := sel.1.1
  have hit : x∈pool r d := sel.2
  have len : (decDigits x).length=d.val := pool_length pos hit
  have step1 : (state (n+1)).1=route r (u r) := by rw [here];rfl
  have step2 : (state (n+1)).2=addOne u r := by rw [here];rfl
  have exactly : terms (n+1)=l++[x] := rfl
  refine ⟨sel.1.2,?_,?_,?_⟩
  · rw [exactly,phase_step,len,step1,moved]
  · intro j hj
    rw [exactly] at hj
    rcases List.mem_append.mp hj with old|new
    · exact t.short j old
    · have e := List.mem_singleton.mp new
      rw [e,len];exact d.isLt
  · intro s e ep
    rw [exactly,consumed_step _ _ _ _ fresh,t.counts _ _ ep,step2]
    by_cases sr : s=r
    · subst s
      simp only [addOne,tick,if_pos rfl]
      change countTo route r (destination r e.val) (u r) + (if x∈pool r e then 1 else 0) =
        countTo route r (destination r e.val) (u r + 1)
      rw [count_succ,moved]
      by_cases ed : e=d
      · subst e
        simp [hit,tick]
      · have missing : x∉pool r e := fun mem => ed (unique_pool ep pos mem hit).2
        have dest : destination r d.val≠destination r e.val := by
          have inject : ∀ r e d : Phase,destination r d.val=destination r e.val → d=e := by decide
          exact fun z => ed (inject r e d z).symm
        simp [missing,tick,dest]
    · have missing : x∉pool s e := fun mem => sr (unique_pool ep pos mem hit).1
      simp [addOne,tick,missing,Ne.symm sr,u]

theorem tracked (n : ℕ) (le : n≤3612424) : Tracks n := by
  induction n with
  | zero => exact tracks_zero
  | succ n ih => exact tracks_next (ih (by omega)) (by omega)

end DecimalWalk

namespace DecimalWalk
open OMA.S_oeis_a095205 DecimalOdometer LastExit

theorem exact_index : a 3612424=1023456789 := by
  let N := 3612424
  let l := terms N
  let x := OMA.S_oeis_a095205.next l
  have t := tracked N (le_refl _)
  have whereAt : phase l=6 := t.atPhase.trans certified_traversal.1
  have ten : (decDigits target).length=10 := by decide
  have fresh : target∉l := by
    intro h
    have small := t.short target h
    omega
  obtain ⟨valid,up⟩ := least_choice (l:=l) (k:=target) ⟨fresh,target_legal l t.clean⟩
  have limit : (decDigits x).length ≤ 10 :=
    (width_bound x 10 (by decide)).2 (lt_of_le_of_lt up (by decide : target<10^10))
  have len : (decDigits x).length=10 := by
    by_contra! ne
    let d : Phase := ⟨(decDigits x).length,by omega⟩
    have dp : 0 < d.val := digit_length_pos x
    have allowed := ((select_word t.clean d rfl).1 valid.2)
    have hit : x∈pool (phase l) d := (pool_mem dp x).2 allowed
    have all := t.counts (phase l) d dp
    change consumed (phase l) d l=countTo route (phase l) (destination (phase l) d.val) ((state N).2 (phase l)) at all
    have filled : (state N).2=quota := certified_traversal.2.1
    rw [whereAt,filled,six_full d dp,←pool_card dp] at all
    rw [whereAt] at hit
    exact valid.1 (known_of_full all hit)
  have nd : (decDigits x).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro i
    by_cases hi : i<10
    · have eq := (classifies t.clean x).1 valid.2 ⟨i,hi⟩
      rw [len] at eq
      have one : ∀ r i : Phase,multiplicity r.val 10 i=1 := by decide
      have count := eq.trans (one (phase l) ⟨i,hi⟩)
      exact count.le
    · rw [List.count_eq_zero.mpr (fun h => hi (digit_bound h))]
      decide
  exact smallest_pandigital len nd up

theorem history_monotone {j n : ℕ} (le : j≤n) : terms j ⊆ terms n := by
  induction n,le using Nat.le_induction with
  | base => exact fun _ h => h
  | succ n h ih => exact fun _ m => List.mem_append_left _ (ih m)

theorem first_index {n : ℕ} (before : n<3612424) : a n≠1023456789 := by
  intro e
  have mem : a n∈terms (n+1) := by simp [terms,a]
  have found := history_monotone (show n+1 ≤ 3612424 by omega) mem
  have short := (tracked 3612424 le_rfl).short (a n) found
  rw [e] at short
  exact (by decide : ¬(decDigits 1023456789).length<10) short

end DecimalWalk

namespace DecimalWalk
open OMA.S_oeis_a095205 DecimalOdometer LastExit Finset

def pandigitals := (words (List.range 10)).image encode

theorem pan_iff (k : ℕ) : k∈pandigitals ↔ (decDigits k).Perm (List.range 10) := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨h,ok⟩ := mem_filter.mp hw
    have p := List.mem_permutations.mp (List.mem_toFinset.mp h)
    have len : w.length=10 := by simpa using p.length_eq
    have ne : w≠[] := by intro e;simp [e] at len
    have e := to_decimal (fun i hi => List.mem_range.mp (p.mem_iff.mp hi)) ok ne
    apply (List.reverse_perm _).symm.trans
    rw [e];exact p
  · intro p
    exact mem_image.mpr ⟨(decDigits k).reverse,mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr ((List.reverse_perm _).trans p)),legal_decimal _⟩,from_decimal _⟩

theorem pan_card : pandigitals.card=3265920 := by
  unfold pandigitals
  rw [card_image_of_injOn]
  · rw [word_count _ List.nodup_range];decide
  · intro a ha b hb eq
    have leftInv (w : List ℕ) (hw : w∈words (List.range 10)) : (decDigits (encode w)).reverse=w := by
      obtain ⟨h,ok⟩ := mem_filter.mp hw
      have p := List.mem_permutations.mp (List.mem_toFinset.mp h)
      apply to_decimal (fun i hi => List.mem_range.mp (p.mem_iff.mp hi)) ok
      intro e;have len := p.length_eq;simp [e] at len
    rw [←leftInv a ha,←leftInv b hb,eq]

theorem pan_length {k : ℕ} (mem : k∈pandigitals) : (decDigits k).length=10 := by
  simpa using ((pan_iff k).1 mem).length_eq

theorem pan_legal {k : ℕ} {l : List ℕ} (ok : Allowed l) (size : (decDigits k).length=10) :
    Allowed (l++[k]) ↔ k∈pandigitals := by
  have one : ∀ r i : Phase,multiplicity r.val 10 i=1 := by decide
  rw [classifies ok,pan_iff,List.perm_iff_count]
  constructor
  · intro h i
    by_cases hi : i < 10
    · have eq := h ⟨i,hi⟩
      rw [size] at eq
      simpa [hi] using (eq.trans (one (phase l) ⟨i,hi⟩))
    · simp [List.count_eq_zero.mpr (fun mem => hi (digit_bound mem) : i∉decDigits k),hi]
  · intro h i
    rw [size]
    change (decDigits k).count i.val=multiplicity (phase l).val 10 i
    rw [one]
    simpa [i.isLt] using h i.val

theorem all_short_at_six {s k : ℕ} (late : 3612424 ≤ s) (good : Allowed (terms s))
    (atSix : phase (terms s)=6) (selected : Allowed (terms s++[k])) (short : (decDigits k).length < 10) :
    k∈terms s := by
  let d : Phase := ⟨_,short⟩
  have pos : 0 < d.val := digit_length_pos k
  have mem := (pool_mem (r:=phase (terms s)) pos k).2 ((select_word good d rfl).1 selected)
  rw [atSix] at mem
  let N : ℕ := 3612424
  have all := (tracked N (le_refl _)).counts (6 : Phase) d pos
  have b : (state N).2=quota := certified_traversal.2.1
  rw [b,six_full d pos,←pool_card pos] at all
  exact history_monotone late (known_of_full all mem)

structure BlockAt (j : ℕ) : Prop where
  good : Allowed (terms (3612424+j))
  six : phase (terms (3612424+j))=6
  total : (pandigitals ∩ (terms (3612424+j)).toFinset).card=j
  sizes : ∀ x∈terms (3612424+j),(decDigits x).length ≤ 10

theorem start_block : BlockAt 0 := by
  let t := tracked 3612424 le_rfl
  refine ⟨t.clean,t.atPhase.trans certified_traversal.1,?_,fun x h => (t.short x h).le⟩
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨pan,old⟩ := Finset.mem_inter.mp hm
  exact (t.short m (List.mem_toFinset.mp old)).ne (pan_length pan)

theorem block_choice {j : ℕ} (b : BlockAt j) (left : j < 3265920) :
    Admissible (terms (3612424+j)) (a (3612424+j)) ∧ a (3612424+j)∈pandigitals := by
  let l := terms (3612424+j)
  have fresh : ∃ x∈pandigitals,x∉l := by
    by_contra! none
    have sub : pandigitals⊆l.toFinset := fun x hx => List.mem_toFinset.mpr (none x hx)
    have total := b.total
    change (pandigitals ∩ l.toFinset).card=j at total
    rw [Finset.inter_eq_left.mpr sub,pan_card] at total;omega
  obtain ⟨x,pan,unused⟩ := fresh
  obtain ⟨valid,small⟩ := least_choice (l:=l) (k:=x) ⟨unused,(pan_legal b.good (pan_length pan)).2 pan⟩
  have le := (width_bound (a (3612424+j)) 10 (by decide)).2
    (lt_of_le_of_lt small ((width_bound x 10 (by decide)).1 (pan_length pan).le))
  have eq : (decDigits (a (3612424+j))).length=10 := by
    by_contra! ne
    exact valid.1 (all_short_at_six (by omega) b.good b.six valid.2 (lt_of_le_of_ne le ne))
  exact ⟨valid,(pan_legal b.good eq).1 valid.2⟩

theorem block_for (j : ℕ) (within : j ≤ 3265920) : BlockAt j := by
  induction j with
  | zero => exact start_block
  | succ j ih =>
    have prev := ih (by omega)
    obtain ⟨valid,pan⟩ := block_choice prev (by omega)
    let l := terms (3612424+j)
    let x := a (3612424+j)
    have xp : x∈pandigitals := pan
    have fresh : x∉l := valid.1
    have step : terms (3612424+(j+1))=l++[x] := rfl
    refine ⟨valid.2,?_,?_,?_⟩
    · rw [step,phase_step,pan_length pan,prev.six];decide
    · have expanded : pandigitals ∩ (l++[x]).toFinset=insert x (pandigitals∩l.toFinset) := by
        ext y;by_cases e : y=x <;> simp [e,xp]
      rw [step,expanded,Finset.card_insert_of_notMem (by simp [fresh]),prev.total]
    · intro y hy
      rw [step] at hy
      rcases List.mem_append.mp hy with old|new
      · exact prev.sizes y old
      · rw [List.mem_singleton.mp new];exact (pan_length pan).le

theorem pandigital_block (j : ℕ) (hj : j < 3265920) : a (3612424+j)∈pandigitals :=
  (block_choice (block_for j hj.le) hj).2

end DecimalWalk

namespace DecimalWalk
open OMA.S_oeis_a095205

theorem small_distinct {l : List ℕ} (good : Allowed l) {k : ℕ} (legal : Allowed (l++[k]))
    (cap : (decDigits k).length ≤ 10) : (decDigits k).Nodup := by
  by_cases exactTen : (decDigits k).length=10
  · have eqp := (pan_iff k).1 ((pan_legal good exactTen).1 legal)
    exact eqp.nodup_iff.mpr List.nodup_range
  · let d : Phase := ⟨(decDigits k).length,by omega⟩
    have p := (select_word good d rfl).1 legal
    exact p.nodup_iff.mpr (digits_distinct _ _)

theorem all_earlier_distinct {n : ℕ} (hn : n < 6878344) : (decDigits (a n)).Nodup := by
  by_cases early : n < 3612424
  · have t := tracked (n+1) (by omega)
    have mem : a n∈terms (n+1) := by simp [terms,a]
    exact small_distinct (tracked n (by omega)).clean t.clean (t.short _ mem).le
  · let j := n-3612424
    have h : j < 3265920 := by dsimp [j];omega
    have eq : n=3612424+j := by dsimp [j];omega
    rw [eq]
    exact ((pan_iff _).1 (pandigital_block j h)).nodup_iff.mpr List.nodup_range

theorem first_repetition_length : (decDigits (a 6878344)).length=11 := by
  have b := block_for 3265920 le_rfl
  let l := terms 6878344
  have good : Allowed l := b.good
  have six : phase l=6 := b.six
  let y := 10234566789
  have eleven : (decDigits y).length=11 := by decide
  have fresh : y∉l := by
    intro mem;have := b.sizes y mem;omega
  have legal : Allowed (l++[y]) := by
    apply (classifies good y).2
    have rule : ∀ r : Phase, r=6 → ∀ i : Phase, (decDigits 10234566789).count i.val =
        multiplicity r.val (decDigits 10234566789).length i := by decide
    exact rule (phase l) six
  obtain ⟨valid,small⟩ := least_choice (l:=l) (k:=y) ⟨fresh,legal⟩
  let x := a 6878344
  have upper : (decDigits x).length ≤ 11 := (width_bound x 11 (by decide)).2
    (lt_of_le_of_lt small (by decide : y < 10^11))
  change (decDigits x).length=11
  by_contra! different
  by_cases ten : (decDigits x).length=10
  · have pan := (pan_legal good ten).1 valid.2
    have total : (pandigitals∩l.toFinset).card=pandigitals.card := b.total.trans pan_card.symm
    have eq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁:=pandigitals) (s₂:=l.toFinset)) total.ge
    exact valid.1 (List.mem_toFinset.mp ((Finset.mem_inter.mp (eq ▸ pan)).2))
  · have lt : (decDigits x).length<10 := by omega
    exact valid.1 (all_short_at_six (s:=6878344) (k:=x) (by decide) good six valid.2 lt)

theorem first_repetition : ¬(decDigits (a 6878344)).Nodup := by
  intro nd
  have sub : (decDigits (a 6878344)).toFinset ⊆ Finset.range 10 :=
    fun _ hk => Finset.mem_range.mpr (digit_bound (List.mem_toFinset.mp hk))
  have b := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd,first_repetition_length,Finset.card_range] at b
  omega

end DecimalWalk

namespace DecimalWalk
open OMA.S_oeis_a095205

theorem past_term {i j : ℕ} (lt : i < j) : a i∈terms j :=
  history_monotone (j:=i+1) (n:=j) (by omega) (by simp [terms,a])

theorem sorted_pandigitals {i j : ℕ} (ij : i < j) (last : j < 3265920) :
    a (3612424+i) < a (3612424+j) := by
  let s := 3612424+i
  let t := 3612424+j
  have st : s < t := by dsimp [s,t];omega
  have early := block_for i (by omega)
  have later := block_choice (block_for j last.le) last
  have unused : a t∉terms s := fun h => later.1.1 (history_monotone st.le h)
  have allowed := (pan_legal early.good (pan_length later.2)).2 later.2
  have le : a s ≤ a t := (least_choice (k:=a t) (l:=terms s) ⟨unused,allowed⟩).2
  have ne : a s≠a t := fun eq => later.1.1 (eq ▸ past_term st)
  exact lt_of_le_of_ne le ne

theorem unique_target (n : ℕ) : a n=target ↔ n=3612424 := by
  constructor
  · intro eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with before|after
    · exact first_index before eq
    · have used := past_term after
      rw [exact_index] at used
      classical
      by_cases hex : ∃ x,Admissible (terms n) x
      · obtain ⟨x,hx⟩ := hex
        have good := (least_choice hx).1.1
        change a n∉terms n at good
        exact good (eq ▸ used)
      · have az : a n=0 := by simp [a,OMA.S_oeis_a095205.next,hex]
        exact (by decide : target≠0) (eq.symm.trans az)
  · rintro rfl;exact exact_index

end DecimalWalk

#print axioms DecimalWalk.digit_bound
#print axioms DecimalWalk.counts_sum
#print axioms DecimalWalk.flat_profile
#print axioms DecimalWalk.profile_iff
#print axioms DecimalWalk.classifies
#print axioms LastExit.count_succ
#print axioms LastExit.count_mono
#print axioms LastExit.flow_mono
#print axioms LastExit.flow_add
#print axioms LastExit.balance
#print axioms LastExit.departures
#print axioms LastExit.strict_inflow
#print axioms LastExit.certificate
#print axioms DecimalOdometer.visits_zero
#print axioms DecimalOdometer.visits_succ
#print axioms DecimalOdometer.exact_counts
#print axioms DecimalOdometer.certified_traversal
#print axioms DecimalWalk.perm_card
#print axioms DecimalWalk.digits_distinct
#print axioms DecimalWalk.digit_profile
#print axioms DecimalWalk.unique_phase
#print axioms DecimalWalk.select_word
#print axioms DecimalWalk.word_count
#print axioms DecimalWalk.from_decimal
#print axioms DecimalWalk.legal_decimal
#print axioms DecimalWalk.to_decimal
#print axioms DecimalWalk.digits_bounds
#print axioms DecimalWalk.pool_mem
#print axioms DecimalWalk.pool_card
#print axioms DecimalOdometer.allocation
#print axioms DecimalOdometer.move_information
#print axioms DecimalOdometer.six_full
#print axioms DecimalWalk.target_legal
#print axioms DecimalWalk.width_bound
#print axioms DecimalWalk.smallest_pandigital
#print axioms DecimalWalk.digit_length_pos
#print axioms DecimalWalk.pool_length
#print axioms DecimalWalk.unique_pool
#print axioms DecimalWalk.known_of_full
#print axioms DecimalWalk.new_of_available
#print axioms DecimalWalk.least_choice
#print axioms DecimalWalk.short_selection
#print axioms DecimalWalk.phase_step
#print axioms DecimalWalk.consumed_step
#print axioms DecimalWalk.tracks_zero
#print axioms DecimalWalk.tracks_next
#print axioms DecimalWalk.tracked
#print axioms DecimalWalk.exact_index
#print axioms DecimalWalk.history_monotone
#print axioms DecimalWalk.first_index
#print axioms DecimalWalk.pan_iff
#print axioms DecimalWalk.pan_card
#print axioms DecimalWalk.pan_length
#print axioms DecimalWalk.pan_legal
#print axioms DecimalWalk.all_short_at_six
#print axioms DecimalWalk.start_block
#print axioms DecimalWalk.block_choice
#print axioms DecimalWalk.block_for
#print axioms DecimalWalk.pandigital_block
#print axioms DecimalWalk.small_distinct
#print axioms DecimalWalk.all_earlier_distinct
#print axioms DecimalWalk.first_repetition_length
#print axioms DecimalWalk.first_repetition
#print axioms DecimalWalk.past_term
#print axioms DecimalWalk.sorted_pandigitals
#print axioms DecimalWalk.unique_target
