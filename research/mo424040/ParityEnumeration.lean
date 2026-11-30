import Mathlib

/-!
# Parity-alternating permutations avoiding 321 or 123

Companion to the all-length enumeration problem of Per Alexandersson, with
prior computations by Michael Albert, Peter Taylor and Jay Pantone. The
finite registration by @Genbox checks seven values. The accompanying note
proves the counting identity, complexity and asymptotic bounds and explains
which steps are formalized. See MathOverflow 424040 and OEIS A354208/A355089.
-/

namespace OMA.Parity321
open Finset

/-- Zero-based indices give the same parity-equality condition as one-based indices. -/
def avoids321 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k, i < j → j < k → ¬ (p k < p j ∧ p j < p i)

def increasingPieces {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  (∀ i j, i < j → i < p i → j < p j → p i < p j) ∧
  (∀ i j, i < j → p i ≤ i → p j ≤ j → p i < p j)

private theorem smaller_after_excedance {n : ℕ} (p : Equiv.Perm (Fin n)) {j : Fin n} (hj : j < p j) :
    ∃ k, j < k ∧ p k < p j := by
  classical
  let s := (Finset.Iio (p j)).image p.symm
  have card : s.card = (p j).val := by
    rw [show s=(Finset.Iio (p j)).image p.symm from rfl, Finset.card_image_of_injective _ p.symm.injective]
    simp
  by_contra! no
  have sub : s ⊆ Finset.Iio j := by
    intro k hin
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hin
    have small := Finset.mem_Iio.mp hv
    apply Finset.mem_Iio.mpr
    rcases lt_trichotomy (p.symm v) j with yes|eqn|late
    · exact yes
    · have := congrArg p eqn;simpa using (ne_of_lt small) (by simpa using this)
    · exact (not_lt_of_ge (no _ late) (by simpa using small)).elim
  have H := Finset.card_le_card sub
  rw [card] at H;simp only [Fin.card_Iio] at H
  exact (not_le_of_gt hj) H

private theorem larger_before_inversion {n : ℕ} (p : Equiv.Perm (Fin n)) {i j : Fin n}
    (ij : i < j) (pi : p i ≤ i) (inv : p j < p i) : ∃ k, k < i ∧ p i < p k := by
  classical
  let s := (Finset.Iio i).image p
  have card : s.card = i.val := by
    rw [show s=(Finset.Iio i).image p from rfl,Finset.card_image_of_injective _ p.injective];simp
  by_contra! no
  have sub : s ⊆ (Finset.Iio (p i)).erase (p j) := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
    have ki := Finset.mem_Iio.mp hk
    have ki_ne := p.injective.ne ki.ne
    have kj_ne := p.injective.ne (ki.trans ij).ne
    exact Finset.mem_erase.mpr ⟨kj_ne,Finset.mem_Iio.mpr (lt_of_le_of_ne (no k ki) ki_ne)⟩
  have bound := Finset.card_le_card sub
  have erase := Finset.card_erase_add_one (Finset.mem_Iio.mpr inv)
  rw [card] at bound;simp only [Fin.card_Iio] at erase
  have c : (p i).val ≤ i.val := pi
  omega

/-- The unique partition into excedances and nonexcedances gives two increasing subsequences. -/
theorem avoids_iff_increasing {n : ℕ} (p : Equiv.Perm (Fin n)) : avoids321 p ↔ increasingPieces p := by
  constructor
  · intro no
    constructor
    · intro i j ij _ hi
      by_contra! inv
      have rev := lt_of_le_of_ne inv (p.injective.ne ij.ne')
      obtain ⟨k,jk,small⟩ := smaller_after_excedance p hi
      exact no i j k ij jk ⟨small,rev⟩
    · intro i j ij hi _
      by_contra! inv
      have rev : p j < p i := lt_of_le_of_ne inv (p.injective.ne ij.ne')
      obtain ⟨k,ki,big⟩ := larger_before_inversion p ij hi rev
      exact no k i j ki ij ⟨rev,big⟩
  · rintro ⟨up,down⟩ i j k ij jk ⟨below,above⟩
    by_cases pos : j < p j
    · exact (not_lt_of_ge above.le) (up _ _ ij (ij.trans (pos.trans above)) pos)
    · have nj := le_of_not_gt pos
      exact (not_lt_of_ge below.le) (down _ _ jk nj (below.le.trans (nj.trans jk.le)))

end OMA.Parity321

namespace OMA.Parity321
open Finset

def rankMatch {n : ℕ} (p v : Finset (Fin n)) (card : p.card = v.card) : p ≃o v :=
  (p.orderIsoOfFin rfl).symm.trans (v.orderIsoOfFin card.symm)

private theorem match_agrees {n : ℕ} {P V : Finset (Fin n)} (card : P.card=V.card) (f : P → Fin n)
    (mem : ∀ x, f x ∈ V) (mono : StrictMono f) (x : P) : (rankMatch P V card x).val=f x := by
  let e := P.orderIsoOfFin (k:=P.card) rfl
  have h := Finset.orderEmbOfFin_unique (s:=V) card.symm (f:=fun j => f (e j)) (fun j => mem (e j)) (mono.comp e.strictMono)
  have hx := congrFun h (e.symm x)
  simpa [e,rankMatch] using hx.symm

private theorem complement_card {n : ℕ} {P V : Finset (Fin n)} (card : P.card = V.card) : Pᶜ.card=Vᶜ.card := by
  simp [Finset.card_compl,card]

def assemble {n : ℕ} (P V : Finset (Fin n)) (card : P.card=V.card) (i : Fin n) : Fin n :=
  if hi : i∈P then (rankMatch P V card ⟨i,hi⟩).val
  else (rankMatch Pᶜ Vᶜ (complement_card card) ⟨i,Finset.mem_compl.mpr hi⟩).val

private theorem assemble_mem {n : ℕ} {P V : Finset (Fin n)} (card : P.card=V.card) (i : Fin n) :
    assemble P V card i ∈ V ↔ i ∈ P := by
  by_cases hi : i∈P
  · simp [assemble,hi]
  · have h := (rankMatch Pᶜ Vᶜ (complement_card card) ⟨i,Finset.mem_compl.mpr hi⟩).property
    simp only [assemble,hi,iff_false]
    exact Finset.mem_compl.mp h

theorem assemble_bijective {n : ℕ} (P V : Finset (Fin n)) (card : P.card=V.card) :
    Function.Bijective (assemble P V card) := by
  apply Finite.injective_iff_bijective.mp
  intro i j hij
  have iffmem : i∈P ↔ j∈P := by rw [← assemble_mem card i, ← assemble_mem card j,hij]
  by_cases hi : i∈P
  · have hj := iffmem.mp hi
    simp only [assemble,dif_pos hi,dif_pos hj] at hij
    exact congrArg Subtype.val ((rankMatch P V card).injective (Subtype.ext hij))
  · have hj := iffmem.not.mp hi
    simp only [assemble,dif_neg hi,dif_neg hj] at hij
    exact congrArg Subtype.val ((rankMatch Pᶜ Vᶜ (complement_card card)).injective (Subtype.ext hij))

/-- The unique permutation obtained by matching the two marked lists, and both complements, in order. -/
noncomputable def assemblePerm {n : ℕ} (P V : Finset (Fin n)) (card : P.card=V.card) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (assemble_bijective P V card)

def marked {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n) := univ.filter (fun i => i < p i)

@[simp] theorem marked_mem {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : i ∈ marked p ↔ i<p i := by
  simp [marked]

/-- The excedance-position/value masks uniquely reconstruct every 321-avoiding permutation. -/
theorem reconstruct {n : ℕ} (p : Equiv.Perm (Fin n)) (avoid : avoids321 p) :
    assemblePerm (marked p) ((marked p).image p) (Finset.card_image_of_injective _ p.injective).symm = p := by
  let P := marked p
  let V := P.image p
  have card : P.card=V.card := (Finset.card_image_of_injective _ p.injective).symm
  have member (i : Fin n) : p i ∈ V ↔ i∈P := by
    constructor
    · rintro hx; obtain ⟨j,hj,eqn⟩ := Finset.mem_image.mp hx; rwa [←p.injective eqn]
    · intro hx; exact Finset.mem_image_of_mem p hx
  obtain ⟨up,dn⟩ := (avoids_iff_increasing p).mp avoid
  apply Equiv.ext
  intro i
  change assemble P V card i = p i
  by_cases hi : i∈P
  · simp only [assemble,dif_pos hi]
    apply match_agrees card (fun x => p x) (fun x => (member x).mpr x.property)
    exact fun x y hxy => up _ _ hxy ((marked_mem p x).mp x.property) ((marked_mem p y).mp y.property)
  · simp only [assemble,dif_neg hi]
    apply match_agrees (complement_card card) (fun x => p x) (fun x => Finset.mem_compl.mpr ((member x).not.mpr (Finset.mem_compl.mp x.property)))
    exact fun x y hxy => dn _ _ hxy (le_of_not_gt (fun hx => Finset.mem_compl.mp x.property ((marked_mem p x).mpr hx))) (le_of_not_gt (fun hy => Finset.mem_compl.mp y.property ((marked_mem p y).mpr hy)))

def sameParity {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop := ∀ i, (p i).val % 2 = i.val % 2

/-- Coordinate and parity conditions on the two sorted lists of positions and values. -/
def validMasks {n : ℕ} (P V : Finset (Fin n)) (card : P.card=V.card) : Prop :=
  (∀ i, i ∈ P ↔ i < assemble P V card i) ∧
  ∀ i, (assemble P V card i).val % 2 = i.val % 2

private theorem assemble_image {n : ℕ} (P V : Finset (Fin n)) (card : P.card=V.card) :
    P.image (assemble P V card) = V := by
  ext y
  constructor
  · rintro hy; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy; exact (assemble_mem card i).mpr hi
  · intro hy
    obtain ⟨i,rfl⟩ := (assemble_bijective P V card).2 y
    exact Finset.mem_image_of_mem _ ((assemble_mem card i).mp hy)

/-- Exact parametrization of the requested permutations by two subsets of equal size. -/
theorem unique_iff_validMasks {n : ℕ} (P V : Finset (Fin n)) (card : P.card=V.card) :
    (∃! p : Equiv.Perm (Fin n), avoids321 p ∧ sameParity p ∧ marked p=P ∧ P.image p=V) ↔ validMasks P V card := by
  have choose {p : Equiv.Perm (Fin n)} (h : avoids321 p ∧ sameParity p ∧ marked p=P ∧ P.image p=V) : assemblePerm P V card=p := by
    obtain ⟨ha,_,hp,hv⟩ := h
    subst P
    subst V
    exact reconstruct p ha
  constructor
  · rintro ⟨p,hp,_⟩
    have eqn := choose hp
    have hm : marked p=P := hp.2.2.1
    have ev (i : Fin n) : assemble P V card i=p i := congrArg (fun q : Equiv.Perm (Fin n) => q i) eqn
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [ev,←hm,marked_mem]
    · rw [ev]; exact hp.2.1 i
  · rintro ⟨order,par⟩
    let p := assemblePerm P V card
    have ev (i : Fin n) : p i=assemble P V card i := rfl
    have hm : marked p=P := by ext i; rw [marked_mem,ev];exact (order i).symm
    refine ⟨p,⟨(avoids_iff_increasing p).mpr ?_,par,hm,assemble_image P V card⟩,fun q hq => (choose hq).symm⟩
    constructor
    · intro i j hij hi hj
      have hP := (order i).mpr hi
      have hQ := (order j).mpr hj
      simp only [ev,assemble,dif_pos hP,dif_pos hQ]
      exact (rankMatch P V card).strictMono (show (⟨i,hP⟩ : P)<⟨j,hQ⟩ from hij)
    · intro i j hij hi hj
      have hP : i∉P := fun h => (not_lt_of_ge hi) ((order i).mp h)
      have hQ : j∉P := fun h => (not_lt_of_ge hj) ((order j).mp h)
      simp only [ev,assemble,dif_neg hP,dif_neg hQ]
      exact (rankMatch Pᶜ Vᶜ (complement_card card)).strictMono (show (⟨i,Finset.mem_compl.mpr hP⟩ : ↥Pᶜ)<⟨j,Finset.mem_compl.mpr hQ⟩ from hij)

end OMA.Parity321

namespace OMA.Parity321

inductive Event | rise | fall | levelOne | levelZero deriving DecidableEq, Repr

structure QueueState where
  ones : List Bool
  zeros : List Bool
  deriving DecidableEq, Repr

def empty : QueueState := ⟨[],[]⟩

def step (b : Bool) (s : QueueState) : Event → Option QueueState
  | .rise => some ⟨s.ones ++ [b],s.zeros ++ [b]⟩
  | .fall => match s.ones, s.zeros with
    | x::xs,y::ys => if x=b ∧ y=b then some ⟨xs,ys⟩ else none
    | _,_ => none
  | .levelOne => match s.ones with
    | x::xs => if x=b then some ⟨xs++[b],s.zeros⟩ else none
    | [] => none
  | .levelZero => match s.zeros with
    | [] => if s.ones=[] then some empty else none
    | y::ys => if y=b then some ⟨s.ones,ys++[b]⟩ else none

def run (s : QueueState) (b : Bool) : List Event → Option QueueState
  | [] => some s
  | e::es => (step b s e).bind (fun t => run t (!b) es)

def dual : Event → Event
  | .rise => .fall
  | .fall => .rise
  | .levelOne => .levelOne
  | .levelZero => .levelZero

def mirror (s : QueueState) : QueueState := ⟨s.ones.reverse,s.zeros.reverse⟩

theorem step_lengths {s t : QueueState} {b : Bool} {e : Event}
    (balanced : s.ones.length = s.zeros.length) (success : step b s e = some t) :
    t.ones.length = t.zeros.length := by
  rcases s with ⟨_ | ⟨x,xs⟩, _ | ⟨y,ys⟩⟩ <;> cases e <;>
    simp_all [step,empty] <;> (try rcases success with ⟨he, rfl⟩) <;> simp_all

private theorem back_level (xs : List Bool) (b : Bool) :
    (xs++[b]).reverse = b :: xs.reverse := by simp

theorem step_reverses {s t : QueueState} {b : Bool} {e : Event}
    (balanced : s.ones.length = s.zeros.length) (success : step b s e = some t) :
    step b (mirror t) (dual e) = some (mirror s) := by
  rcases s with ⟨_ | ⟨x,xs⟩, _ | ⟨y,ys⟩⟩ <;> cases e <;>
    simp_all [step,empty,dual,mirror] <;> (try rcases success with ⟨he, rfl⟩) <;> simp_all

end OMA.Parity321

namespace OMA.Parity321

def sourceOne : Event → Bool | .rise | .levelOne => true | _ => false

def targetOne : Event → Bool | .fall | .levelOne => true | _ => false

def sourceZero : Event → Bool | .rise | .levelZero => true | _ => false

def targetZero : Event → Bool | .fall | .levelZero => true | _ => false

def word (take : Event → Bool) (b : Bool) : List Event → List Bool
  | [] => []
  | e :: es => if take e then b :: word take (!b) es else word take (!b) es

def Fits (s : QueueState) (b : Bool) (es : List Event) (t : QueueState) : Prop :=
  s.ones ++ word sourceOne b es = word targetOne b es ++ t.ones ∧
  s.zeros ++ word sourceZero b es = word targetZero b es ++ t.zeros

def heightStep (h : ℕ) : Event → Option ℕ
  | .rise => some (h+1)
  | .fall => if h=0 then none else some (h-1)
  | .levelOne => if h=0 then none else some h
  | .levelZero => some h

def heightRun (h : ℕ) : List Event → Option ℕ
  | [] => some h
  | e::es => (heightStep h e).bind (heightRun · es)

private theorem height_of_step {s u : QueueState} {b : Bool} {e : Event}
    (balanced : s.ones.length=s.zeros.length) (ok : step b s e=some u) :
    heightStep s.ones.length e=some u.ones.length := by
  rcases s with ⟨_ | ⟨x,xs⟩, _ | ⟨y,ys⟩⟩ <;> cases e <;>
    simp_all [heightStep,step,empty] <;> (try rcases ok with ⟨he, rfl⟩) <;> simp_all

private theorem fits_step {s u : QueueState} {b : Bool} {e : Event} (es : List Event) (t : QueueState)
    (balanced : s.ones.length=s.zeros.length) (ok : step b s e=some u) :
    Fits s b (e::es) t ↔ Fits u (!b) es t := by
  rcases s with ⟨_ | ⟨x,xs⟩, _ | ⟨y,ys⟩⟩ <;> cases e <;>
    simp_all [step,empty,Fits,word,sourceOne,sourceZero,targetOne,targetZero] <;>
    (try rcases ok with ⟨he, rfl⟩) <;> simp_all [List.append_assoc]

private theorem first_possible {s t : QueueState} {b : Bool} {e : Event} {es : List Event}
    (balanced : s.ones.length=s.zeros.length) (allowed : (heightStep s.ones.length e).isSome)
    (fits : Fits s b (e::es) t) : ∃ u, step b s e=some u := by
  rcases s with ⟨_ | ⟨x,xs⟩, _ | ⟨y,ys⟩⟩ <;> cases e <;>
    simp_all [heightStep,step,empty,Fits,word,sourceOne,sourceZero,targetOne,targetZero]

/-- An accepted event word is exactly a valid height trace whose two pairs of parity streams agree. -/
theorem run_iff {s t : QueueState} (b : Bool) (es : List Event) (balanced : s.ones.length=s.zeros.length) :
    run s b es=some t ↔ heightRun s.ones.length es=some t.ones.length ∧ Fits s b es t := by
  induction es generalizing s b with
  | nil => rcases s with ⟨a,c⟩; rcases t with ⟨u,v⟩; simp [run,heightRun,Fits,word,QueueState.mk.injEq]; aesop
  | cons e es ih =>
    cases ok : step b s e with
    | some u =>
      have hu := step_lengths balanced ok
      simp only [run,ok,Option.bind_some,heightRun,height_of_step balanced ok,fits_step es t balanced ok]
      exact ih (!b) hu
    | none =>
      simp only [run,ok,Option.bind_none,reduceCtorEq,false_iff,not_and]
      intro hr hf
      have h : (heightStep s.ones.length e).isSome := by
        cases ha : heightStep s.ones.length e <;> simp_all [heightRun]
      obtain ⟨u,hu⟩ := first_possible balanced h hf
      simp_all

end OMA.Parity321

namespace OMA.Parity321

def phase (b : Bool) : ℕ → Bool
  | 0 => b
  | n+1 => !(phase b n)

@[simp] theorem phase_neg (b : Bool) (n : ℕ) : phase (!b) n = !(phase b n) := by
  induction n <;> simp [phase, *]

@[simp] theorem phase_twice (b : Bool) (n : ℕ) : phase (phase b n) n=b := by
  induction n <;> simp [phase, *]

theorem run_append (s : QueueState) (b : Bool) (es fs : List Event) :
    run s b (es++fs) = (run s b es).bind (fun t => run t (phase b es.length) fs) := by
  induction es generalizing s b with
  | nil => simp [run,phase]
  | cons e es ih => cases h : step b s e <;> simp [run,h,ih,phase]

/-- Reverse the order of events, switch rises with falls, and reverse each pending queue. -/
theorem run_reverses {s t : QueueState} {b : Bool} {es : List Event}
    (balanced : s.ones.length=s.zeros.length) (ok : run s b es=some t) :
    run (mirror t) (!(phase b es.length)) (es.reverse.map dual) = some (mirror s) := by
  induction es generalizing s b with
  | nil => simpa [run] using congrArg (Option.map mirror) ok.symm
  | cons e es ih =>
    cases h : step b s e with
    | none => simp [run,h] at ok
    | some u =>
      have hr := ih (s:=u) (b:=!b) (step_lengths balanced h) (by simpa [run,h] using ok)
      simp only [phase_neg,Bool.not_not,List.map_reverse] at hr
      simp [List.reverse_cons,phase,run_append,hr,run,step_reverses balanced h]

def flipState (s : QueueState) : QueueState := ⟨s.ones.map (!·), s.zeros.map (!·)⟩

theorem step_flip (b : Bool) (s : QueueState) (e : Event) :
    step (!b) (flipState s) e=(step b s e).map flipState := by
  rcases s with ⟨_ | ⟨x,xs⟩, _ | ⟨y,ys⟩⟩ <;> cases e <;> cases b <;>
    (try cases x) <;> (try cases y) <;> simp [step,flipState,empty]

theorem run_flip (s : QueueState) (b : Bool) (es : List Event) :
    run (flipState s) (!b) es=(run s b es).map flipState := by
  induction es generalizing b s with
  | nil => simp [run]
  | cons e es ih => cases eqn : step b s e <;> simp [run,step_flip,eqn,← ih]

end OMA.Parity321

namespace OMA.Parity321

def avoids123 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k, i < j → j < k → ¬ (p i < p j ∧ p j < p k)

theorem complement_avoids {n : ℕ} (p : Equiv.Perm (Fin n)) :
    avoids321 (p.trans Fin.revPerm) ↔ avoids123 p := by
  simp only [avoids321,avoids123,Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_lt_rev,and_comm]

theorem complement_parity {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (((p.trans Fin.revPerm) i).val % 2=i.val % 2) ↔
      (if n%2=1 then (p i).val%2=i.val%2 else (p i).val%2≠i.val%2) := by
  change ((p i).rev.val%2=i.val%2) ↔ _
  change ((n-((p i).val+1))%2=i.val%2) ↔ _
  have := (p i).isLt
  split_ifs <;> omega

/-- Complementary position/value parity uses the same two queues. A fixed point is forbidden. -/
def oppStep (b : Bool) (s : QueueState) : Event → Option QueueState
  | .rise => some ⟨s.ones ++ [b],s.zeros ++ [b]⟩
  | .fall => match s.ones, s.zeros with
    | x::xs,y::ys => if x=(!b) ∧ y=(!b) then some ⟨xs,ys⟩ else none
    | _,_ => none
  | .levelOne => match s.ones with
    | x::xs => if x=(!b) then some ⟨xs++[b],s.zeros⟩ else none
    | [] => none
  | .levelZero => match s.zeros with
    | [] => none
    | y::ys => if y=(!b) then some ⟨s.ones,ys++[b]⟩ else none

def oppRun (s : QueueState) (b : Bool) : List Event → Option QueueState
  | [] => some s
  | e::es => (oppStep b s e).bind (fun t => oppRun t (!b) es)

theorem opp_lengths {s t : QueueState} {b : Bool} {e : Event}
    (balanced : s.ones.length=s.zeros.length) (ok : oppStep b s e=some t) : t.ones.length=t.zeros.length := by
  rcases s with ⟨_ | ⟨x,xs⟩, _ | ⟨y,ys⟩⟩ <;> cases e <;>
    simp_all [oppStep] <;> (try rcases ok with ⟨he,rfl⟩) <;> simp_all

theorem opp_reverses {s t : QueueState} {b : Bool} {e : Event}
    (balanced : s.ones.length=s.zeros.length) (ok : oppStep b s e=some t) :
    oppStep b (flipState (mirror t)) (dual e)=some (flipState (mirror s)) := by
  rcases s with ⟨_ | ⟨x,xs⟩, _ | ⟨y,ys⟩⟩ <;> cases e <;>
    simp_all [oppStep,dual,mirror,flipState] <;> (try rcases ok with ⟨he,rfl⟩) <;> simp_all

end OMA.Parity321

noncomputable section
namespace OMA.Parity321

private abbrev gold := Real.goldenRatio

private def headWeight (b : Bool) : List Bool → ℝ
  | [] => 1
  | x::_ => if x=b then gold else 1

def weight (b : Bool) (s : QueueState) : ℝ := headWeight b s.ones * headWeight b s.zeros

private def observed (b : Bool) : Option QueueState → ℝ
  | none => 0
  | some s => weight b s

private theorem head_bounds (b : Bool) (s : List Bool) :
    1 ≤ headWeight b s ∧ headWeight b s ≤ gold := by
  cases s with
  | nil => simp [headWeight,Real.one_lt_goldenRatio.le]
  | cons a s => by_cases eqn : a=b <;> simp [headWeight,eqn,Real.one_lt_goldenRatio.le]

theorem weight_bounds (b : Bool) (s : QueueState) : 1 ≤ weight b s ∧ weight b s ≤ gold^2 := by
  obtain ⟨x,X⟩ := head_bounds b s.ones
  obtain ⟨y,Y⟩ := head_bounds b s.zeros
  exact ⟨one_le_mul_of_one_le_of_one_le x y, by rw [sq]; exact mul_le_mul X Y (by linarith) (by linarith [Real.one_lt_goldenRatio])⟩

/-- Multiplicities are essential: two horizontal events may reach the same state. -/
theorem weighted_step_bound (b : Bool) (s : QueueState) (balanced : s.ones.length=s.zeros.length) :
    observed (!b) (step b s .rise) + observed (!b) (step b s .fall) +
      observed (!b) (step b s .levelOne) + observed (!b) (step b s .levelZero) ≤ gold^2*weight b s := by
  have g1 : 1 ≤ gold := Real.one_lt_goldenRatio.le
  have g2 : gold^2 = gold+1 := Real.goldenRatio_sq
  have g3 : gold^3 = 2*gold+1 := by calc
    gold^3 = gold^2*gold := by ring
    _ = _ := by rw [g2];nlinarith [g2]
  have g4 : gold^4 = 3*gold+2 := by calc
    gold^4 = gold^2*gold^2 := by ring
    _ = _ := by rw [g2];nlinarith [g2]
  rcases s with ⟨A,B⟩
  rcases A with _|⟨x,xs⟩ <;> rcases B with _|⟨y,ys⟩
  · cases b <;> simp [step,empty,observed,weight,headWeight] <;> nlinarith
  · simp at balanced
  · simp at balanced
  · have h1 := (head_bounds (!b) (xs++[b])).2
    have h0 := (head_bounds (!b) (ys++[b])).2
    have hxy := (weight_bounds (!b) ⟨xs,ys⟩).2
    have hr1 := (weight_bounds (!b) ⟨xs++[b],y::ys⟩).2
    have hr0 := (weight_bounds (!b) ⟨x::xs,ys++[b]⟩).2
    cases b <;> cases x <;> cases y <;>
      simp [step,observed,weight,headWeight] at h1 h0 hxy hr1 hr0 ⊢ <;> nlinarith

def prefixCount : ℕ → Bool → QueueState → ℕ
  | 0, _, _ => 1
  | n+1, b, s =>
    let atChild := fun (e : Event) => ((step b s e).map (prefixCount n (!b))).getD 0
    atChild .rise + atChild .fall + atChild .levelOne + atChild .levelZero

/-- Bound on all prefixes, including those which cannot be completed. -/
theorem prefixCount_bound (n : ℕ) (b : Bool) (s : QueueState) (balanced : s.ones.length=s.zeros.length) :
    (prefixCount n b s : ℝ) ≤ (gold^2)^n * weight b s := by
  induction n generalizing b s with
  | zero => simpa [prefixCount] using (weight_bounds b s).1
  | succ n ih =>
    have bound (e : Event) : (((step b s e).map (prefixCount n (!b))).getD 0 : ℝ) ≤
        (gold^2)^n * observed (!b) (step b s e) := by
      cases hx : step b s e with
      | none => simp [observed]
      | some t => simpa [observed] using ih (!b) t (step_lengths balanced hx)
    have total := add_le_add (add_le_add (add_le_add (bound .rise) (bound .fall)) (bound .levelOne)) (bound .levelZero)
    have parent := mul_le_mul_of_nonneg_left (weighted_step_bound b s balanced) (show 0 ≤ (gold^2)^n by positivity)
    simp only [prefixCount,Nat.cast_add]
    rw [pow_succ (gold^2) n]
    exact total.trans (by simpa only [mul_add,←mul_assoc] using parent)

end OMA.Parity321
end

namespace OMA.Parity321

def swapQueues (s : QueueState) : QueueState := ⟨s.zeros,s.ones⟩

structure CertRow where
  state : QueueState
  coeff : ℕ
  dist : ℕ
  links : List (Event × ℕ)

instance : Inhabited CertRow := ⟨⟨empty,0,0,[]⟩⟩

def certAt (rows : Array CertRow) (i : ℕ) : CertRow := rows[i]?.getD default

def numericCheck (rows : Array CertRow) (i : ℕ) : Bool :=
  let row := certAt rows i
  decide (row.coeff ≤ 10^12 ∧ (∀ x ∈ row.links, x.2 < rows.size) ∧
    221 * row.coeff ≤ 100 * (row.links.map (fun x => (certAt rows x.2).coeff)).sum)

def checkRow (rows : Array CertRow) (i : ℕ) : Bool :=
  let row := rows[i]?.getD default
  let target := fun (j : ℕ) => rows[j]?.getD default
  let okLink := fun (x : Event × ℕ) =>
    let t := (target x.2).state
    let got := (step false row.state x.1).map flipState
    decide (x.2 < rows.size ∧ (got = some t ∨ got = some (swapQueues t)))
  decide (numericCheck rows i ∧ i < rows.size ∧ row.dist ≤ 35 ∧ 0 < row.coeff ∧ row.state.ones.length = row.state.zeros.length ∧
    row.state.ones.length ≤ 6 ∧ (row.links.map Prod.fst).Nodup ∧
    (if i=0 then row.state=empty ∧ row.dist=0 else row.links.any (fun x => (target x.2).dist < row.dist)) ∧
    row.links.all okLink)

def certWalks (rows : Array CertRow) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, i => ((certAt rows i).links.map (fun x => certWalks rows n x.2)).sum

private theorem map_sum_bound {α : Type} (l : List α) (A B : ℕ) (f g : α → ℕ)
    (h : ∀ x ∈ l, A*f x ≤ B*g x) : A*(l.map f).sum ≤ B*(l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem certWalks_bound (rows : Array CertRow) (valid : ∀ i, i<rows.size → numericCheck rows i=true)
    (n i : ℕ) (hi : i<rows.size) :
    221^n * (certAt rows i).coeff ≤ 100^n * 10^12 * certWalks rows n i := by
  have props (j : ℕ) (hj : j<rows.size) := valid j hj
  induction n generalizing i with
  | zero =>
    have H := props i hi
    simp only [numericCheck,decide_eq_true_eq] at H
    simpa [certWalks] using H.1
  | succ n ih =>
    have H := props i hi
    simp only [numericCheck,decide_eq_true_eq] at H
    have agg := map_sum_bound (certAt rows i).links (221^n) (100^n*10^12)
      (fun x => (certAt rows x.2).coeff) (fun x => certWalks rows n x.2)
      (fun x hx => ih x.2 (H.2.1 x hx))
    calc
      221^(n+1) * (certAt rows i).coeff = 221^n * (221*(certAt rows i).coeff) := by ring
      _ ≤ 221^n * (100*_) := Nat.mul_le_mul_left _ H.2.2
      _ = 100 * (221^n * _) := by ring
      _ ≤ 100 * (100^n*10^12 * _) := Nat.mul_le_mul_left _ agg
      _ = 100^(n+1)*10^12*certWalks rows (n+1) i := by simp only [certWalks,pow_succ];ring

end OMA.Parity321

namespace OMA.Parity321

private def rows : Array CertRow := #[
  ⟨⟨[], []⟩, 372093136681, 0, [(.rise,1),(.levelZero,0)]⟩,
  ⟨⟨[true], [true]⟩, 451688848798, 3, [(.rise,2)]⟩,
  ⟨⟨[false,true], [false,true]⟩, 1000000000000, 2, [(.rise,3),(.levelOne,4),(.levelZero,4),(.fall,5)]⟩,
  ⟨⟨[true,false,true], [true,false,true]⟩, 390414486585, 5, [(.rise,6)]⟩,
  ⟨⟨[true,false], [false,true]⟩, 610719642501, 3, [(.rise,7),(.levelZero,2)]⟩,
  ⟨⟨[false], [false]⟩, 602059639515, 1, [(.rise,8),(.levelOne,1),(.levelZero,1),(.fall,0)]⟩,
  ⟨⟨[false,true,false,true], [false,true,false,true]⟩, 864343867742, 4, [(.rise,9),(.levelOne,10),(.levelZero,10),(.fall,11)]⟩,
  ⟨⟨[true,false,true], [false,true,true]⟩, 352080406957, 5, [(.rise,12),(.levelZero,13)]⟩,
  ⟨⟨[true,true], [true,true]⟩, 57437075930, 8, [(.rise,14)]⟩,
  ⟨⟨[true,false,true,false,true], [true,false,true,false,true]⟩, 189142497167, 7, [(.rise,15)]⟩,
  ⟨⟨[true,false,true,false], [false,true,false,true]⟩, 469597454762, 5, [(.rise,16),(.levelZero,6)]⟩,
  ⟨⟨[false,true,false], [false,true,false]⟩, 785245073907, 3, [(.rise,17),(.levelOne,7),(.levelZero,7),(.fall,2)]⟩,
  ⟨⟨[true,false,false,true], [false,true,false,true]⟩, 279905032167, 6, [(.rise,18),(.levelZero,19)]⟩,
  ⟨⟨[false,true,false], [false,false,true]⟩, 499570502582, 4, [(.rise,20),(.levelOne,21),(.levelZero,3),(.fall,4)]⟩,
  ⟨⟨[false,false,true], [false,false,true]⟩, 127160712698, 7, [(.rise,22),(.levelOne,23),(.levelZero,23),(.fall,24)]⟩,
  ⟨⟨[false,true,false,true,false,true], [false,true,false,true,false,true]⟩, 418745111088, 6, [(.levelOne,25),(.levelZero,25),(.fall,26)]⟩,
  ⟨⟨[true,false,true,false,true], [false,true,false,true,true]⟩, 175304235177, 7, [(.rise,27),(.levelZero,28)]⟩,
  ⟨⟨[true,false,true,true], [true,false,true,true]⟩, 34303786212, 10, [(.rise,29)]⟩,
  ⟨⟨[true,false,true,false,true], [false,true,true,false,true]⟩, 181593827390, 7, [(.rise,30),(.levelZero,31)]⟩,
  ⟨⟨[false,true,true,false], [false,true,false,true]⟩, 438091677161, 5, [(.rise,32),(.levelOne,33),(.levelZero,12),(.fall,13)]⟩,
  ⟨⟨[true,true,false,true], [true,false,true,true]⟩, 27049922920, 10, [(.rise,34)]⟩,
  ⟨⟨[true,true,false], [false,true,true]⟩, 77821783453, 8, [(.rise,35),(.levelZero,14)]⟩,
  ⟨⟨[true,true,false,true], [true,true,false,true]⟩, 19867826989, 10, [(.rise,36)]⟩,
  ⟨⟨[true,true,false], [true,false,true]⟩, 62442323200, 8, [(.rise,37)]⟩,
  ⟨⟨[true,false], [true,false]⟩, 136770333819, 6, [(.rise,38)]⟩,
  ⟨⟨[true,false,true,false,true,false], [false,true,false,true,false,true]⟩, 189142497167, 7, [(.levelZero,15)]⟩,
  ⟨⟨[false,true,false,true,false], [false,true,false,true,false]⟩, 548780422939, 5, [(.levelOne,16),(.levelZero,16),(.fall,6)]⟩,
  ⟨⟨[true,false,true,false,false,true], [false,true,false,true,false,true]⟩, 89784013433, 8, [(.levelZero,39)]⟩,
  ⟨⟨[false,true,false,true,false], [false,true,false,false,true]⟩, 298324383850, 6, [(.levelOne,40),(.levelZero,18),(.fall,19)]⟩,
  ⟨⟨[false,true,false,false,true], [false,true,false,false,true]⟩, 75945612347, 9, [(.levelOne,41),(.levelZero,41),(.fall,42)]⟩,
  ⟨⟨[true,false,false,true,false,true], [false,true,false,true,false,true]⟩, 90297937422, 8, [(.levelZero,43)]⟩,
  ⟨⟨[false,true,false,true,false], [false,false,true,false,true]⟩, 311735072412, 6, [(.levelOne,44),(.levelZero,9),(.fall,10)]⟩,
  ⟨⟨[true,false,true,false,true], [true,false,false,true,true]⟩, 51960096707, 9, [(.rise,45)]⟩,
  ⟨⟨[true,false,true,false], [false,false,true,true]⟩, 138461407904, 7, [(.rise,46),(.levelZero,12)]⟩,
  ⟨⟨[false,true,false,false,true], [false,false,true,false,true]⟩, 59886187124, 9, [(.levelOne,47),(.levelZero,48),(.fall,49)]⟩,
  ⟨⟨[true,false,false,true], [false,false,true,true]⟩, 45129977365, 9, [(.rise,50),(.levelZero,51)]⟩,
  ⟨⟨[false,false,true,false,true], [false,false,true,false,true]⟩, 43985648622, 9, [(.levelOne,52),(.levelZero,52),(.fall,53)]⟩,
  ⟨⟨[false,true,false,true], [false,false,true,true]⟩, 138241896755, 7, [(.rise,54),(.levelOne,55),(.levelZero,56),(.fall,57)]⟩,
  ⟨⟨[false,true,true], [false,true,true]⟩, 302797676284, 5, [(.rise,58),(.levelOne,59),(.levelZero,59),(.fall,60)]⟩,
  ⟨⟨[false,true,false,true,true,false], [false,true,false,true,false,true]⟩, 198774031442, 7, [(.levelOne,61),(.levelZero,27),(.fall,28)]⟩,
  ⟨⟨[true,false,true,true,false], [false,true,false,true,true]⟩, 40778849715, 10, [(.rise,62),(.levelZero,29)]⟩,
  ⟨⟨[true,false,true,true,false], [false,true,true,false,true]⟩, 32415048319, 10, [(.rise,63),(.levelZero,34)]⟩,
  ⟨⟨[false,true,true,false], [false,true,true,false]⟩, 103306913053, 8, [(.rise,64),(.levelOne,35),(.levelZero,35),(.fall,14)]⟩,
  ⟨⟨[false,true,true,false,true,false], [false,true,false,true,false,true]⟩, 199911814654, 7, [(.levelOne,65),(.levelZero,30),(.fall,31)]⟩,
  ⟨⟨[true,true,false,true,false], [false,true,false,true,true]⟩, 31414505596, 10, [(.rise,66),(.levelZero,34)]⟩,
  ⟨⟨[false,true,true,false,false,true], [false,true,false,true,false,true]⟩, 115035154943, 8, [(.levelOne,67),(.levelZero,68),(.fall,69)]⟩,
  ⟨⟨[true,true,false,false,true], [false,true,false,true,true]⟩, 26636535713, 10, [(.rise,70),(.levelZero,71)]⟩,
  ⟨⟨[true,true,false,true,false], [false,true,true,false,true]⟩, 23123773870, 10, [(.rise,72),(.levelZero,36)]⟩,
  ⟨⟨[true,false,true,true,false], [true,false,true,false,true]⟩, 27162473060, 10, [(.rise,73)]⟩,
  ⟨⟨[true,false,true,false], [false,true,true,false]⟩, 82296585885, 8, [(.rise,74),(.levelZero,37)]⟩,
  ⟨⟨[true,true,false,false,true], [false,true,true,false,true]⟩, 22807662837, 10, [(.rise,75),(.levelZero,76)]⟩,
  ⟨⟨[false,true,true,false], [true,false,false,true]⟩, 77106199295, 8, [(.rise,77),(.levelOne,78)]⟩,
  ⟨⟨[true,true,false,true,false], [true,false,true,false,true]⟩, 17137995486, 10, [(.rise,79)]⟩,
  ⟨⟨[true,false,true,false], [true,false,true,false]⟩, 63104426410, 8, [(.rise,80)]⟩,
  ⟨⟨[true,true,false,false,true], [true,false,true,false,true]⟩, 19013196636, 10, [(.rise,81)]⟩,
  ⟨⟨[true,true,false,false], [false,true,false,true]⟩, 67104555105, 8, [(.rise,82),(.levelZero,37)]⟩,
  ⟨⟨[true,false,true,false], [true,false,false,true]⟩, 70382760900, 8, [(.rise,83)]⟩,
  ⟨⟨[true,false,false], [false,true,false]⟩, 149555076561, 6, [(.rise,84),(.levelZero,38)]⟩,
  ⟨⟨[true,false,false,true], [true,false,false,true]⟩, 75485994458, 8, [(.rise,85)]⟩,
  ⟨⟨[true,false,false], [false,false,true]⟩, 169190958748, 6, [(.rise,86),(.levelZero,7)]⟩,
  ⟨⟨[false,false], [false,false]⟩, 256499924423, 4, [(.rise,87),(.levelOne,8),(.levelZero,8),(.fall,1)]⟩,
  ⟨⟨[true,false,true,false,true,false], [false,true,false,false,true,true]⟩, 51960096707, 9, [(.levelZero,45)]⟩,
  ⟨⟨[true,false,true,false,false,true], [false,true,false,false,true,true]⟩, 14335229928, 11, [(.levelZero,88)]⟩,
  ⟨⟨[true,false,false,true,false,true], [false,true,false,false,true,true]⟩, 11877923071, 11, [(.levelZero,89)]⟩,
  ⟨⟨[true,false,false,true,true], [true,false,false,true,true]⟩, 11291892841, 11, [(.rise,90)]⟩,
  ⟨⟨[true,false,true,false,true,false], [false,false,true,false,true,true]⟩, 40554437668, 9, [(.levelZero,27)]⟩,
  ⟨⟨[true,false,true,false,false,true], [false,false,true,false,true,true]⟩, 9662808119, 11, [(.levelZero,91)]⟩,
  ⟨⟨[true,false,true,false,true,false], [false,false,true,true,false,true]⟩, 40786571403, 9, [(.levelZero,30)]⟩,
  ⟨⟨[true,false,false,true,true,false], [false,true,false,true,false,true]⟩, 51960096707, 9, [(.levelZero,45)]⟩,
  ⟨⟨[false,true,false,true,false], [false,false,true,true,false]⟩, 161931204169, 7, [(.levelOne,46),(.levelZero,32),(.fall,12)]⟩,
  ⟨⟨[true,false,true,false,false,true], [false,false,true,true,false,true]⟩, 10435215308, 11, [(.levelZero,92)]⟩,
  ⟨⟨[false,false,true,true,false], [false,true,false,false,true]⟩, 48535768334, 9, [(.levelOne,93),(.levelZero,50),(.fall,51)]⟩,
  ⟨⟨[true,false,false,true,false,true], [false,false,true,false,true,true]⟩, 7208384465, 11, [(.levelZero,94)]⟩,
  ⟨⟨[false,true,false,true,false,true], [false,true,false,false,true,true]⟩, 60135363387, 9, [(.levelOne,95),(.levelZero,96),(.fall,97)]⟩,
  ⟨⟨[true,false,false,true,true], [false,true,false,true,true]⟩, 43955618424, 9, [(.rise,98),(.levelZero,99)]⟩,
  ⟨⟨[true,false,false,true,false,true], [false,false,true,true,false,true]⟩, 7922137267, 11, [(.levelZero,100)]⟩,
  ⟨⟨[false,false,true,true,false], [false,false,true,false,true]⟩, 42572053365, 9, [(.levelOne,101),(.levelZero,54),(.fall,56)]⟩,
  ⟨⟨[false,true,true,false,true], [true,false,false,true,true]⟩, 48222581732, 9, [(.rise,102),(.levelOne,103)]⟩,
  ⟨⟨[false,true,true,false], [false,false,true,true]⟩, 122483866968, 7, [(.rise,104),(.levelOne,105),(.levelZero,58),(.fall,59)]⟩,
  ⟨⟨[false,true,false,true,false,true], [false,false,true,false,true,true]⟩, 37942038047, 9, [(.levelOne,106),(.fall,107)]⟩,
  ⟨⟨[false,true,false,true,true], [false,true,false,true,true]⟩, 139707735929, 7, [(.levelOne,108),(.levelZero,108),(.fall,109)]⟩,
  ⟨⟨[false,true,false,true,false,true], [false,false,true,true,false,true]⟩, 42093571021, 9, [(.levelOne,110),(.fall,111)]⟩,
  ⟨⟨[true,false,true,false,true], [false,false,true,true,true]⟩, 10321777740, 12, [(.rise,112),(.levelZero,113)]⟩,
  ⟨⟨[false,true,true,false,true], [false,true,false,true,true]⟩, 155821338269, 7, [(.levelOne,114),(.levelZero,115),(.fall,116)]⟩,
  ⟨⟨[true,false,true,true], [false,true,true,true]⟩, 28304313414, 10, [(.rise,117),(.levelZero,118)]⟩,
  ⟨⟨[false,true,true,false,true], [false,true,true,false,true]⟩, 167119455481, 7, [(.levelOne,119),(.levelZero,119),(.fall,120)]⟩,
  ⟨⟨[true,true,false,true], [false,true,true,true]⟩, 22493725654, 10, [(.rise,121),(.levelZero,122)]⟩,
  ⟨⟨[true,true,true], [true,true,true]⟩, 1305621969, 15, [(.rise,123)]⟩,
  ⟨⟨[false,true,false,true,true,false], [false,true,true,false,false,true]⟩, 31736957791, 10, [(.levelOne,124),(.levelZero,70),(.fall,71)]⟩,
  ⟨⟨[false,true,true,false,true,false], [false,true,true,false,false,true]⟩, 26296693183, 10, [(.levelOne,125),(.levelZero,75),(.fall,76)]⟩,
  ⟨⟨[false,true,true,false,false,true], [false,true,true,false,false,true]⟩, 24999272998, 10, [(.levelOne,126),(.levelZero,126),(.fall,127)]⟩,
  ⟨⟨[false,true,false,true,true,false], [true,false,true,false,false,true]⟩, 21392620486, 10, [(.levelOne,128)]⟩,
  ⟨⟨[false,true,false,true,true,false], [true,false,false,true,false,true]⟩, 23102663119, 10, [(.levelOne,129)]⟩,
  ⟨⟨[true,false,true,true,false], [true,false,false,true,true]⟩, 7540126301, 12, [(.rise,130)]⟩,
  ⟨⟨[false,true,true,false,true,false], [true,false,true,false,false,true]⟩, 15958739041, 10, [(.levelOne,131)]⟩,
  ⟨⟨[true,false,true,true,false,false], [false,true,false,true,false,true]⟩, 27162473060, 10, [(.levelZero,73)]⟩,
  ⟨⟨[true,false,true,false,true,false], [false,true,true,false,false,true]⟩, 19013196636, 10, [(.levelZero,81)]⟩,
  ⟨⟨[false,true,true,false,false], [false,true,false,true,false]⟩, 86958817790, 8, [(.levelOne,82),(.levelZero,74),(.fall,37)]⟩,
  ⟨⟨[true,false,true,false,false,true], [false,true,true,false,false,true]⟩, 17101177273, 10, [(.levelZero,132)]⟩,
  ⟨⟨[false,true,true,false,false], [false,true,false,false,true]⟩, 80212755849, 8, [(.levelOne,133),(.levelZero,77),(.fall,78)]⟩,
  ⟨⟨[false,true,true,false,true,false], [true,false,false,true,false,true]⟩, 17538925941, 10, [(.levelOne,134)]⟩,
  ⟨⟨[true,true,false,true,false], [true,false,false,true,true]⟩, 4854882347, 12, [(.rise,135)]⟩,
  ⟨⟨[false,true,true,false,false,true], [true,false,false,true,false,true]⟩, 18207104313, 10, [(.levelOne,136)]⟩,
  ⟨⟨[false,true,true,false,false], [false,false,true,false,true]⟩, 88553516103, 8, [(.levelOne,137),(.levelZero,32),(.fall,33)]⟩,
  ⟨⟨[true,true,false,false,true], [true,false,false,true,true]⟩, 5315774190, 12, [(.rise,138)]⟩,
  ⟨⟨[true,true,false,false], [false,false,true,true]⟩, 21175948331, 10, [(.rise,139),(.levelZero,35)]⟩,
  ⟨⟨[true,true,false,true,false,false], [false,true,false,true,false,true]⟩, 17137995486, 10, [(.levelZero,79)]⟩,
  ⟨⟨[true,false,true,false,false], [false,true,false,true,false]⟩, 66862391391, 8, [(.rise,140),(.levelZero,80)]⟩,
  ⟨⟨[true,false,true,false,false], [false,true,false,false,true]⟩, 73365482145, 8, [(.rise,141),(.levelZero,83)]⟩,
  ⟨⟨[false,true,false,false], [false,true,false,false]⟩, 162569865920, 6, [(.rise,142),(.levelOne,84),(.levelZero,84),(.fall,38)]⟩,
  ⟨⟨[true,true,false,false,true,false], [false,true,false,true,false,true]⟩, 19013196636, 10, [(.levelZero,81)]⟩,
  ⟨⟨[true,false,false,true,false], [false,true,false,true,false]⟩, 74178324770, 8, [(.rise,143),(.levelZero,83)]⟩,
  ⟨⟨[true,true,false,false,false,true], [false,true,false,true,false,true]⟩, 4662231904, 13, [(.levelZero,144)]⟩,
  ⟨⟨[false,true,false,true,false], [true,false,false,false,true]⟩, 18189290262, 11, [(.rise,145),(.levelOne,146)]⟩,
  ⟨⟨[true,false,true,false,false], [false,false,true,false,true]⟩, 81600929785, 8, [(.rise,147),(.levelZero,16)]⟩,
  ⟨⟨[true,false,false,true,false], [false,true,false,false,true]⟩, 78504151434, 8, [(.rise,148),(.levelZero,85)]⟩,
  ⟨⟨[false,true,false,false], [false,false,true,false]⟩, 184869869314, 6, [(.rise,149),(.levelOne,86),(.levelZero,17),(.fall,7)]⟩,
  ⟨⟨[true,false,false,false,true], [false,true,false,false,true]⟩, 14435274603, 11, [(.rise,150),(.levelZero,151)]⟩,
  ⟨⟨[false,true,false,false], [false,false,false,true]⟩, 48228024458, 9, [(.rise,152),(.levelOne,153),(.levelZero,20),(.fall,21)]⟩,
  ⟨⟨[true,false,false,true,false], [false,false,true,false,true]⟩, 84527059955, 8, [(.rise,154),(.levelZero,18)]⟩,
  ⟨⟨[false,false,true,false], [false,false,true,false]⟩, 200933883835, 6, [(.rise,155),(.levelOne,20),(.levelZero,20),(.fall,3)]⟩,
  ⟨⟨[true,false,false,false,true], [false,false,true,false,true]⟩, 11851427476, 11, [(.rise,156),(.levelZero,157)]⟩,
  ⟨⟨[false,false,true,false], [false,false,false,true]⟩, 37947733416, 9, [(.rise,158),(.levelOne,159),(.levelZero,22),(.fall,23)]⟩,
  ⟨⟨[false,false,false,true], [false,false,false,true]⟩, 2890533988, 14, [(.rise,160),(.levelOne,161),(.levelZero,161),(.fall,162)]⟩,
  ⟨⟨[true,false,false,true,true,false], [false,true,false,false,true,true]⟩, 11291892841, 11, [(.levelZero,90)]⟩,
  ⟨⟨[true,false,false,true,true,false], [false,false,true,false,true,true]⟩, 7724411075, 11, [(.levelZero,98)]⟩,
  ⟨⟨[true,false,false,true,true,false], [false,false,true,true,false,true]⟩, 8223945987, 11, [(.levelZero,102)]⟩,
  ⟨⟨[false,false,true,true,false], [false,false,true,true,false]⟩, 38898333785, 9, [(.levelOne,104),(.levelZero,104),(.fall,58)]⟩,
  ⟨⟨[false,true,false,true,true,false], [false,true,false,false,true,true]⟩, 47361409393, 9, [(.levelOne,163),(.levelZero,98),(.fall,99)]⟩,
  ⟨⟨[false,true,true,false,true,false], [false,true,false,false,true,true]⟩, 51147295712, 9, [(.levelOne,164),(.levelZero,102),(.fall,103)]⟩,
  ⟨⟨[false,true,true,false,false,true], [false,true,false,false,true,true]⟩, 16693186740, 11, [(.levelOne,165),(.levelZero,166),(.fall,167)]⟩,
  ⟨⟨[false,true,false,true,true,false], [false,false,true,false,true,true]⟩, 35331266389, 9, [(.levelOne,168),(.fall,108)]⟩,
  ⟨⟨[false,true,false,true,true,false], [false,false,true,true,false,true]⟩, 37860525711, 9, [(.levelOne,169),(.fall,115)]⟩,
  ⟨⟨[true,false,true,true,false], [false,false,true,true,true]⟩, 6877647217, 12, [(.rise,170),(.levelZero,117)]⟩,
  ⟨⟨[false,true,true,false,true,false], [false,false,true,false,true,true]⟩, 38829663359, 9, [(.levelOne,171),(.fall,114)]⟩,
  ⟨⟨[false,true,true,false,false,true], [false,false,true,false,true,true]⟩, 10748289139, 11, [(.levelOne,172),(.fall,173)]⟩,
  ⟨⟨[false,true,true,false,true,false], [false,false,true,true,false,true]⟩, 40308952417, 9, [(.levelOne,174),(.fall,119)]⟩,
  ⟨⟨[true,true,false,true,false], [false,false,true,true,true]⟩, 5628312291, 12, [(.rise,175),(.levelZero,121)]⟩,
  ⟨⟨[false,true,true,false,false,true], [false,false,true,true,false,true]⟩, 11768663771, 11, [(.levelOne,176),(.fall,177)]⟩,
  ⟨⟨[true,true,false,false,true], [false,false,true,true,true]⟩, 1751738640, 14, [(.rise,178),(.levelZero,179)]⟩,
  ⟨⟨[true,false,true,false,true,true], [false,true,false,true,true,true]⟩, 8319809070, 12, [(.levelZero,180)]⟩,
  ⟨⟨[true,false,true,true,false,true], [false,true,false,true,true,true]⟩, 6603486564, 12, [(.levelZero,181)]⟩,
  ⟨⟨[true,false,true,true,true], [true,false,true,true,true]⟩, 509303290, 17, [(.rise,182)]⟩,
  ⟨⟨[true,false,true,false,true,true], [false,true,true,false,true,true]⟩, 8403049753, 12, [(.levelZero,183)]⟩,
  ⟨⟨[false,false,true,true,true,false], [false,true,false,true,false,true]⟩, 10321777740, 12, [(.levelZero,112),(.fall,113)]⟩,
  ⟨⟨[false,true,true,true,false,true], [true,false,true,false,true,true]⟩, 6469302959, 12, [(.levelOne,184)]⟩,
  ⟨⟨[false,true,true,true,false], [false,true,false,true,true]⟩, 33800210691, 10, [(.levelOne,185),(.levelZero,117),(.fall,118)]⟩,
  ⟨⟨[true,true,false,true,false,true], [false,true,false,true,true,true]⟩, 5353157633, 12, [(.levelZero,186)]⟩,
  ⟨⟨[true,false,true,true,false,true], [false,true,true,false,true,true]⟩, 6681938206, 12, [(.levelZero,187)]⟩,
  ⟨⟨[true,true,false,true,true], [true,false,true,true,true]⟩, 407964160, 17, [(.rise,188)]⟩,
  ⟨⟨[true,false,true,true,false,true], [false,true,true,true,false,true]⟩, 4761612378, 12, [(.levelZero,189)]⟩,
  ⟨⟨[false,true,true,true,false], [false,true,true,false,true]⟩, 27196835660, 10, [(.levelOne,190),(.levelZero,121),(.fall,122)]⟩,
  ⟨⟨[true,true,true,false,true], [true,false,true,true,true]⟩, 294217390, 17, [(.rise,191)]⟩,
  ⟨⟨[true,true,true,false], [false,true,true,true]⟩, 1606746377, 15, [(.rise,192),(.levelZero,123)]⟩,
  ⟨⟨[true,true,false,true,false,true], [false,true,true,false,true,true]⟩, 5541764246, 12, [(.levelZero,193)]⟩,
  ⟨⟨[true,true,false,true,true], [true,true,false,true,true]⟩, 335887744, 17, [(.rise,194)]⟩,
  ⟨⟨[true,true,false,true,false,true], [false,true,true,true,false,true]⟩, 3496542101, 12, [(.levelZero,195)]⟩,
  ⟨⟨[false,true,true,true,false], [true,false,true,false,true]⟩, 22741492131, 10, [(.rise,196),(.levelOne,197)]⟩,
  ⟨⟨[true,true,true,false,true], [true,true,false,true,true]⟩, 214853000, 17, [(.rise,198)]⟩,
  ⟨⟨[true,true,true,false], [true,false,true,true]⟩, 1487992742, 15, [(.rise,199)]⟩,
  ⟨⟨[true,true,true,false,true], [true,true,true,false,true]⟩, 143929718, 17, [(.rise,200)]⟩,
  ⟨⟨[true,true,true,false], [true,true,false,true]⟩, 1108619465, 15, [(.rise,201)]⟩,
  ⟨⟨[true,true,false], [true,true,false]⟩, 4038223315, 13, [(.rise,202)]⟩,
  ⟨⟨[true,false,true,true,false,false], [false,true,false,false,true,true]⟩, 7540126301, 12, [(.levelZero,130)]⟩,
  ⟨⟨[true,false,true,true,false,false], [false,false,true,false,true,true]⟩, 6475063503, 12, [(.levelZero,62)]⟩,
  ⟨⟨[true,false,true,true,false,false], [false,false,true,true,false,true]⟩, 5365125398, 12, [(.levelZero,63)]⟩,
  ⟨⟨[true,false,false,true,true,false], [false,true,true,false,false,true]⟩, 5315774190, 12, [(.levelZero,138)]⟩,
  ⟨⟨[false,true,true,false,false], [false,false,true,true,false]⟩, 26276370410, 10, [(.levelOne,139),(.levelZero,64),(.fall,35)]⟩,
  ⟨⟨[true,true,false,true,false,false], [false,true,false,false,true,true]⟩, 4854882347, 12, [(.levelZero,135)]⟩,
  ⟨⟨[true,true,false,false,true,false], [false,true,false,false,true,true]⟩, 5315774190, 12, [(.levelZero,138)]⟩,
  ⟨⟨[true,true,false,false,false,true], [false,true,false,false,true,true]⟩, 791240809, 15, [(.levelZero,203)]⟩,
  ⟨⟨[true,true,false,true,false,false], [false,false,true,false,true,true]⟩, 4364582675, 12, [(.levelZero,66)]⟩,
  ⟨⟨[true,true,false,true,false,false], [false,false,true,true,false,true]⟩, 3255946880, 12, [(.levelZero,72)]⟩,
  ⟨⟨[true,false,true,false,false], [false,false,true,true,false]⟩, 20539834593, 10, [(.rise,204),(.levelZero,74)]⟩,
  ⟨⟨[true,true,false,false,true,false], [false,false,true,false,true,true]⟩, 4713470389, 12, [(.levelZero,70)]⟩,
  ⟨⟨[true,true,false,false,false,true], [false,false,true,false,true,true]⟩, 609168588, 15, [(.levelZero,205)]⟩,
  ⟨⟨[true,true,false,false,true,false], [false,false,true,true,false,true]⟩, 3578341062, 12, [(.levelZero,75)]⟩,
  ⟨⟨[true,false,false,true,false], [false,false,true,true,false]⟩, 22476461492, 10, [(.rise,206),(.levelZero,77)]⟩,
  ⟨⟨[true,true,false,false,false,true], [false,false,true,true,false,true]⟩, 517926881, 15, [(.levelZero,207)]⟩,
  ⟨⟨[false,false,true,true,false], [true,false,false,false,true]⟩, 3360270789, 13, [(.rise,208),(.levelOne,209)]⟩,
  ⟨⟨[false,true,false,true,false,false], [false,true,false,false,false,true]⟩, 18419336878, 11, [(.levelOne,210),(.levelZero,145),(.fall,146)]⟩,
  ⟨⟨[false,true,false,false,true,false], [false,true,false,false,false,true]⟩, 14619547465, 11, [(.levelOne,211),(.levelZero,150),(.fall,151)]⟩,
  ⟨⟨[false,true,false,false,false,true], [false,true,false,false,false,true]⟩, 1127553386, 16, [(.levelOne,212),(.levelZero,212),(.fall,213)]⟩,
  ⟨⟨[false,true,false,true,false,false], [false,false,true,false,false,true]⟩, 18603624544, 11, [(.levelOne,214),(.fall,40)]⟩,
  ⟨⟨[false,true,false,true,false,false], [false,false,false,true,false,true]⟩, 14322476582, 11, [(.levelOne,215),(.fall,44)]⟩,
  ⟨⟨[true,false,true,false,false], [false,false,false,true,true]⟩, 12167440688, 11, [(.rise,216),(.levelZero,46)]⟩,
  ⟨⟨[false,false,true,false,true,false], [false,true,false,false,false,true]⟩, 11851427476, 11, [(.levelZero,156),(.fall,157)]⟩,
  ⟨⟨[false,true,false,false,true,false], [false,false,true,false,false,true]⟩, 14793232607, 11, [(.levelOne,217),(.fall,41)]⟩,
  ⟨⟨[false,true,false,false,false,true], [false,false,true,false,false,true]⟩, 903197326, 16, [(.levelOne,218),(.fall,219)]⟩,
  ⟨⟨[false,true,false,false,true,false], [false,false,false,true,false,true]⟩, 10541797503, 11, [(.levelOne,220),(.fall,47)]⟩,
  ⟨⟨[true,false,false,true,false], [false,false,false,true,true]⟩, 10412278316, 11, [(.rise,221),(.levelZero,50)]⟩,
  ⟨⟨[false,true,false,false,false,true], [false,false,false,true,false,true]⟩, 651371827, 16, [(.levelOne,222),(.fall,223)]⟩,
  ⟨⟨[true,false,false,false,true], [false,false,false,true,true]⟩, 666663365, 16, [(.rise,224),(.levelZero,225)]⟩,
  ⟨⟨[false,false,true,false,true,false], [false,false,true,false,false,true]⟩, 12268986186, 11, [(.fall,48)]⟩,
  ⟨⟨[false,false,true,false,false,true], [false,false,true,false,false,true]⟩, 743626382, 16, [(.fall,226)]⟩,
  ⟨⟨[false,false,true,false,true,false], [false,false,false,true,false,true]⟩, 7741041451, 11, [(.fall,52)]⟩,
  ⟨⟨[false,true,false,true,false,true], [true,false,false,false,true,true]⟩, 10701725593, 11, [(.levelOne,227)]⟩,
  ⟨⟨[false,true,false,true,false], [false,false,false,true,true]⟩, 39645968825, 9, [(.levelOne,228),(.levelZero,54),(.fall,55)]⟩,
  ⟨⟨[false,false,true,false,false,true], [false,false,false,true,false,true]⟩, 475665939, 16, [(.fall,229)]⟩,
  ⟨⟨[false,true,false,false,true], [false,false,false,true,true]⟩, 3294287089, 14, [(.levelOne,230),(.levelZero,231),(.fall,232)]⟩,
  ⟨⟨[false,false,false,true,false,true], [false,false,false,true,false,true]⟩, 318647935, 16, [(.fall,233)]⟩,
  ⟨⟨[false,false,true,false,true], [false,false,false,true,true]⟩, 2454387503, 14, [(.levelOne,234),(.levelZero,235),(.fall,236)]⟩,
  ⟨⟨[false,false,true,true], [false,false,true,true]⟩, 8940276755, 12, [(.rise,237),(.levelOne,238),(.levelZero,238),(.fall,239)]⟩,
  ⟨⟨[false,false,true,true,true,false], [false,true,true,false,false,true]⟩, 1751738640, 14, [(.levelZero,178),(.fall,179)]⟩,
  ⟨⟨[true,true,false,false,true,true], [false,true,false,true,true,true]⟩, 1517796844, 14, [(.levelZero,240)]⟩,
  ⟨⟨[false,false,true,true,true,false], [true,false,true,false,false,true]⟩, 1348646507, 14, [(.levelOne,241)]⟩,
  ⟨⟨[true,true,false,false,true,true], [false,true,true,false,true,true]⟩, 1538357801, 14, [(.levelZero,242)]⟩,
  ⟨⟨[false,false,true,true,true,false], [true,false,false,true,false,true]⟩, 1146645270, 14, [(.levelOne,243)]⟩,
  ⟨⟨[false,true,true,true,false,true], [true,true,false,false,true,true]⟩, 990506768, 14, [(.levelOne,244)]⟩,
  ⟨⟨[false,true,true,true,false], [true,false,false,true,true]⟩, 6448841798, 12, [(.rise,245),(.levelOne,246)]⟩,
  ⟨⟨[true,false,true,true,true,false], [false,true,false,true,true,true]⟩, 509303290, 17, [(.levelZero,182)]⟩,
  ⟨⟨[true,false,true,true,true,false], [false,true,true,false,true,true]⟩, 407964160, 17, [(.levelZero,188)]⟩,
  ⟨⟨[true,false,true,true,true,false], [false,true,true,true,false,true]⟩, 294217390, 17, [(.levelZero,191)]⟩,
  ⟨⟨[false,true,true,true,false], [false,true,true,true,false]⟩, 1907870785, 15, [(.levelOne,192),(.levelZero,192),(.fall,123)]⟩,
  ⟨⟨[true,true,false,true,true,false], [false,true,false,true,true,true]⟩, 407964160, 17, [(.levelZero,188)]⟩,
  ⟨⟨[true,true,true,false,true,false], [false,true,false,true,true,true]⟩, 294217390, 17, [(.levelZero,191)]⟩,
  ⟨⟨[true,true,true,false,false,true], [false,true,false,true,true,true]⟩, 301124407, 17, [(.levelZero,247)]⟩,
  ⟨⟨[true,true,false,true,true,false], [false,true,true,false,true,true]⟩, 335887744, 17, [(.levelZero,194)]⟩,
  ⟨⟨[true,true,false,true,true,false], [false,true,true,true,false,true]⟩, 214853000, 17, [(.levelZero,198)]⟩,
  ⟨⟨[true,false,true,true,false], [false,true,true,true,false]⟩, 1784747674, 15, [(.rise,248),(.levelZero,199)]⟩,
  ⟨⟨[true,true,true,false,true,false], [false,true,true,false,true,true]⟩, 214853000, 17, [(.levelZero,198)]⟩,
  ⟨⟨[true,true,true,false,false,true], [false,true,true,false,true,true]⟩, 244219769, 17, [(.levelZero,249)]⟩,
  ⟨⟨[true,true,true,false,true,false], [false,true,true,true,false,true]⟩, 143929718, 17, [(.levelZero,200)]⟩,
  ⟨⟨[true,true,false,true,false], [false,true,true,true,false]⟩, 1298151107, 15, [(.rise,250),(.levelZero,201)]⟩,
  ⟨⟨[true,true,true,false,false,true], [false,true,true,true,false,true]⟩, 167119935, 17, [(.levelZero,251)]⟩,
  ⟨⟨[false,true,true,true,false], [true,true,false,false,true]⟩, 1308815031, 15, [(.rise,252),(.levelOne,253)]⟩,
  ⟨⟨[true,false,true,true,false], [true,false,true,true,false]⟩, 1646324421, 15, [(.rise,254)]⟩,
  ⟨⟨[false,true,true,true,false,false], [false,true,false,true,false,true]⟩, 23692693813, 10, [(.levelOne,255),(.levelZero,196),(.fall,197)]⟩,
  ⟨⟨[true,true,true,false,false], [false,true,false,true,true]⟩, 1654990337, 15, [(.rise,256),(.levelZero,199)]⟩,
  ⟨⟨[true,true,false,true,false], [true,false,true,true,false]⟩, 1053083202, 15, [(.rise,257)]⟩,
  ⟨⟨[true,true,true,false,false], [false,true,true,false,true]⟩, 1239497084, 15, [(.rise,258),(.levelZero,201)]⟩,
  ⟨⟨[true,false,true,true,false], [true,true,false,false,true]⟩, 1197021852, 15, [(.rise,259)]⟩,
  ⟨⟨[true,true,false,false], [false,true,true,false]⟩, 4856747431, 13, [(.rise,260),(.levelZero,202)]⟩,
  ⟨⟨[true,true,false,true,false], [true,true,false,true,false]⟩, 705458937, 15, [(.rise,261)]⟩,
  ⟨⟨[true,true,true,false,false], [true,false,true,false,true]⟩, 951228297, 15, [(.rise,262)]⟩,
  ⟨⟨[true,true,false,true,false], [true,true,false,false,true]⟩, 819123757, 15, [(.rise,263)]⟩,
  ⟨⟨[true,true,false,false], [true,false,true,false]⟩, 3663449355, 13, [(.rise,264)]⟩,
  ⟨⟨[true,true,false,false,true], [true,true,false,false,true]⟩, 911573355, 15, [(.rise,265)]⟩,
  ⟨⟨[true,true,false,false], [true,false,false,true]⟩, 4316950434, 13, [(.rise,266)]⟩,
  ⟨⟨[true,false,false], [true,false,false]⟩, 10247524384, 11, [(.rise,267)]⟩,
  ⟨⟨[false,false,true,true,false,false], [false,true,false,false,false,true]⟩, 3360270789, 13, [(.levelZero,208),(.fall,209)]⟩,
  ⟨⟨[false,true,false,true,true,false], [true,false,false,false,true,true]⟩, 2985786590, 13, [(.levelOne,268)]⟩,
  ⟨⟨[false,false,true,true,false,false], [false,false,true,false,false,true]⟩, 3405790968, 13, [(.fall,93)]⟩,
  ⟨⟨[false,true,true,false,true,false], [true,false,false,false,true,true]⟩, 2538573342, 13, [(.levelOne,269)]⟩,
  ⟨⟨[false,false,true,true,false,false], [false,false,false,true,false,true]⟩, 2192896218, 13, [(.fall,101)]⟩,
  ⟨⟨[false,true,true,false,false,true], [true,false,false,false,true,true]⟩, 2172071808, 13, [(.levelOne,270)]⟩,
  ⟨⟨[false,true,true,false,false], [false,false,false,true,true]⟩, 12105105536, 11, [(.levelOne,271),(.levelZero,104),(.fall,105)]⟩,
  ⟨⟨[false,false,false,true,true,false], [false,true,false,false,false,true]⟩, 666663365, 16, [(.levelZero,224),(.fall,225)]⟩,
  ⟨⟨[true,false,false,false,true,true], [false,true,false,false,true,true]⟩, 656989723, 16, [(.levelZero,272)]⟩,
  ⟨⟨[false,false,false,true,true,false], [false,false,true,false,false,true]⟩, 540681422, 16, [(.fall,231)]⟩,
  ⟨⟨[true,false,false,false,true,true], [false,false,true,false,true,true]⟩, 419606644, 16, [(.levelZero,273)]⟩,
  ⟨⟨[false,false,false,true,true,false], [false,false,false,true,false,true]⟩, 369989066, 16, [(.fall,235)]⟩,
  ⟨⟨[false,false,true,true,false,true], [true,false,false,false,true,true]⟩, 447911014, 16, [(.levelOne,274)]⟩,
  ⟨⟨[false,false,true,true,false], [false,false,false,true,true]⟩, 2449692136, 14, [(.levelOne,275),(.levelZero,237),(.fall,238)]⟩,
  ⟨⟨[false,true,false,false,true,true], [false,true,false,false,true,true]⟩, 3644819716, 14, [(.levelOne,276),(.levelZero,276),(.fall,277)]⟩,
  ⟨⟨[true,false,true,false,true,false], [false,false,false,true,true,true]⟩, 2105878161, 14, [(.levelZero,112)]⟩,
  ⟨⟨[true,false,true,false,false,true], [false,false,false,true,true,true]⟩, 369718215, 16, [(.levelZero,278)]⟩,
  ⟨⟨[false,true,false,false,true,true], [false,false,true,false,true,true]⟩, 2331435025, 14, [(.levelOne,279),(.fall,280)]⟩,
  ⟨⟨[true,false,false,true,false,true], [false,false,false,true,true,true]⟩, 289751716, 16, [(.levelZero,281)]⟩,
  ⟨⟨[false,false,true,true,false,true], [false,true,false,false,true,true]⟩, 2650102733, 14, [(.levelZero,282),(.fall,283)]⟩,
  ⟨⟨[true,false,false,true,true], [false,false,true,true,true]⟩, 1812141519, 14, [(.rise,284),(.levelZero,285)]⟩,
  ⟨⟨[false,false,true,false,true,true], [false,false,true,false,true,true]⟩, 1561825002, 14, [(.fall,286)]⟩,
  ⟨⟨[false,true,false,true,false,true], [false,false,false,true,true,true]⟩, 2105937084, 14, [(.levelOne,287),(.fall,288)]⟩,
  ⟨⟨[false,false,true,true,false,true], [false,false,true,false,true,true]⟩, 1813469071, 14, [(.fall,289)]⟩,
  ⟨⟨[false,true,false,true,true], [false,false,true,true,true]⟩, 8110559658, 12, [(.levelOne,290),(.levelZero,291),(.fall,292)]⟩,
  ⟨⟨[false,false,true,true,false,true], [false,false,true,true,false,true]⟩, 2018144478, 14, [(.fall,293)]⟩,
  ⟨⟨[false,true,true,false,true], [false,false,true,true,true]⟩, 9557354462, 12, [(.levelOne,294),(.levelZero,295),(.fall,296)]⟩,
  ⟨⟨[false,true,true,true], [false,true,true,true]⟩, 22687131666, 10, [(.rise,297),(.levelOne,298),(.levelZero,298),(.fall,299)]⟩,
  ⟨⟨[false,true,true,true,false,false], [false,true,false,false,true,true]⟩, 6610272976, 12, [(.levelOne,300),(.levelZero,245),(.fall,246)]⟩,
  ⟨⟨[false,true,true,true,false,false], [false,false,true,false,true,true]⟩, 5620181567, 12, [(.levelOne,301),(.fall,185)]⟩,
  ⟨⟨[false,true,true,true,false,false], [false,false,true,true,false,true]⟩, 4808778906, 12, [(.levelOne,302),(.fall,190)]⟩,
  ⟨⟨[true,true,true,false,false], [false,false,true,true,true]⟩, 307932969, 17, [(.rise,303),(.levelZero,192)]⟩,
  ⟨⟨[false,true,true,true,false,false], [false,true,true,false,false,true]⟩, 1454518359, 15, [(.levelOne,304),(.levelZero,252),(.fall,253)]⟩,
  ⟨⟨[false,true,true,true,false,false], [true,false,true,false,false,true]⟩, 928972777, 15, [(.levelOne,305)]⟩,
  ⟨⟨[false,true,true,true,false,false], [true,false,false,true,false,true]⟩, 991636201, 15, [(.levelOne,306)]⟩,
  ⟨⟨[true,true,true,false,false], [true,false,false,true,true]⟩, 194882484, 17, [(.rise,307)]⟩,
  ⟨⟨[true,false,true,true,false,false], [false,true,true,false,false,true]⟩, 1197021852, 15, [(.levelZero,259)]⟩,
  ⟨⟨[false,true,true,false,false], [false,true,true,false,false]⟩, 5675271548, 13, [(.levelOne,260),(.levelZero,260),(.fall,202)]⟩,
  ⟨⟨[false,true,false,true,true,false], [true,true,false,false,false,true]⟩, 818524116, 15, [(.levelOne,308)]⟩,
  ⟨⟨[true,true,false,true,false,false], [false,true,true,false,false,true]⟩, 819123757, 15, [(.levelZero,263)]⟩,
  ⟨⟨[true,false,true,false,false], [false,true,true,false,false]⟩, 4342471512, 13, [(.rise,309),(.levelZero,264)]⟩,
  ⟨⟨[false,true,true,false,true,false], [true,true,false,false,false,true]⟩, 641485211, 15, [(.levelOne,310)]⟩,
  ⟨⟨[true,true,false,false,true,false], [false,true,true,false,false,true]⟩, 911573355, 15, [(.levelZero,265)]⟩,
  ⟨⟨[false,true,true,false,false], [true,false,false,true,false]⟩, 4955524628, 13, [(.rise,311),(.levelOne,266)]⟩,
  ⟨⟨[true,true,false,false,false,true], [false,true,true,false,false,true]⟩, 714152128, 15, [(.levelZero,312)]⟩,
  ⟨⟨[false,true,true,false,false], [true,false,false,false,true]⟩, 3297772285, 13, [(.rise,313),(.levelOne,314)]⟩,
  ⟨⟨[true,false,true,false,false], [true,false,true,false,false]⟩, 3457745319, 13, [(.rise,315)]⟩,
  ⟨⟨[true,true,true,false,false,false], [false,true,false,true,false,true]⟩, 951228297, 15, [(.levelZero,262)]⟩,
  ⟨⟨[true,true,false,false,false], [false,true,false,true,false]⟩, 3711134058, 13, [(.rise,316),(.levelZero,264)]⟩,
  ⟨⟨[true,false,true,false,false], [true,false,false,true,false]⟩, 4014863498, 13, [(.rise,317)]⟩,
  ⟨⟨[true,true,false,false,false], [false,true,false,false,true]⟩, 4358396384, 13, [(.rise,318),(.levelZero,266)]⟩,
  ⟨⟨[true,false,true,false,false], [true,false,false,false,true]⟩, 3144183694, 13, [(.rise,319)]⟩,
  ⟨⟨[true,false,false,false], [false,true,false,false]⟩, 10453496722, 11, [(.rise,320),(.levelZero,267)]⟩,
  ⟨⟨[true,false,false,true,false], [true,false,false,true,false]⟩, 4467997126, 13, [(.rise,321)]⟩,
  ⟨⟨[true,true,false,false,false], [false,false,true,false,true]⟩, 4693420570, 13, [(.rise,322),(.levelZero,82)]⟩,
  ⟨⟨[true,false,false,true,false], [true,false,false,false,true]⟩, 3500354236, 13, [(.rise,323)]⟩,
  ⟨⟨[true,false,false,false], [false,false,true,false]⟩, 12965380413, 11, [(.rise,324),(.levelZero,84)]⟩,
  ⟨⟨[true,false,false,false,true], [true,false,false,false,true]⟩, 2514962213, 13, [(.rise,325)]⟩,
  ⟨⟨[true,false,false,false], [false,false,false,true]⟩, 10293744869, 11, [(.rise,326),(.levelZero,86)]⟩,
  ⟨⟨[false,false,false], [false,false,false]⟩, 27124893105, 9, [(.rise,327),(.levelOne,87),(.levelZero,87),(.fall,8)]⟩,
  ⟨⟨[true,false,true,true,false,false], [false,false,false,true,true,true]⟩, 357394650, 16, [(.levelZero,170)]⟩,
  ⟨⟨[true,true,false,true,false,false], [false,false,false,true,true,true]⟩, 275154658, 16, [(.levelZero,175)]⟩,
  ⟨⟨[true,true,false,false,true,false], [false,false,false,true,true,true]⟩, 233941796, 16, [(.levelZero,178)]⟩,
  ⟨⟨[true,true,false,false,false,true], [false,false,false,true,true,true]⟩, 15073566, 20, [(.levelZero,328)]⟩,
  ⟨⟨[true,false,false,true,true,false], [false,false,false,true,true,true]⟩, 322574552, 16, [(.levelZero,284)]⟩,
  ⟨⟨[false,true,false,true,true,false], [false,false,false,true,true,true]⟩, 2056665290, 14, [(.levelOne,329),(.fall,290)]⟩,
  ⟨⟨[false,true,true,false,true,false], [false,false,false,true,true,true]⟩, 2195396685, 14, [(.levelOne,330),(.fall,294)]⟩,
  ⟨⟨[false,true,true,false,false,true], [false,false,false,true,true,true]⟩, 431452947, 16, [(.levelOne,331),(.fall,332)]⟩,
  ⟨⟨[false,false,true,true,true,false], [false,true,false,false,true,true]⟩, 1812141519, 14, [(.levelZero,284),(.fall,285)]⟩,
  ⟨⟨[true,false,false,true,true,true], [false,true,false,true,true,true]⟩, 1503296260, 14, [(.levelZero,333)]⟩,
  ⟨⟨[false,false,true,true,true,false], [false,false,true,false,true,true]⟩, 1420192713, 14, [(.fall,291)]⟩,
  ⟨⟨[false,true,true,false,true,true], [true,false,false,true,true,true]⟩, 1413747972, 14, [(.levelOne,334)]⟩,
  ⟨⟨[false,false,true,true,true,false], [false,false,true,true,false,true]⟩, 1581070975, 14, [(.fall,295)]⟩,
  ⟨⟨[false,true,true,true,false,true], [true,false,false,true,true,true]⟩, 1156382441, 14, [(.levelOne,335)]⟩,
  ⟨⟨[false,true,true,true,false], [false,false,true,true,true]⟩, 6144599848, 12, [(.levelOne,336),(.levelZero,297),(.fall,298)]⟩,
  ⟨⟨[false,true,false,true,true,true], [false,true,false,true,true,true]⟩, 7655148734, 12, [(.levelOne,337),(.levelZero,337),(.fall,338)]⟩,
  ⟨⟨[true,false,true,false,true,true], [false,false,true,true,true,true]⟩, 105569804, 19, [(.levelZero,339)]⟩,
  ⟨⟨[false,true,true,false,true,true], [false,true,false,true,true,true]⟩, 8888560144, 12, [(.levelOne,340),(.levelZero,341),(.fall,342)]⟩,
  ⟨⟨[true,false,true,true,false,true], [false,false,true,true,true,true]⟩, 91757744, 19, [(.levelZero,343)]⟩,
  ⟨⟨[false,true,true,true,false,true], [false,true,false,true,true,true]⟩, 6960950448, 12, [(.levelOne,344),(.levelZero,345),(.fall,346)]⟩,
  ⟨⟨[true,false,true,true,true], [false,true,true,true,true]⟩, 456004921, 17, [(.rise,347),(.levelZero,348)]⟩,
  ⟨⟨[false,true,true,false,true,true], [false,true,true,false,true,true]⟩, 9891758760, 12, [(.levelOne,349),(.levelZero,349),(.fall,350)]⟩,
  ⟨⟨[true,true,false,true,false,true], [false,false,true,true,true,true]⟩, 69049005, 19, [(.levelZero,351)]⟩,
  ⟨⟨[false,true,true,true,false,true], [false,true,true,false,true,true]⟩, 7749481187, 12, [(.levelOne,352),(.levelZero,353),(.fall,354)]⟩,
  ⟨⟨[true,true,false,true,true], [false,true,true,true,true]⟩, 399916164, 17, [(.rise,355),(.levelZero,356)]⟩,
  ⟨⟨[false,true,true,true,false,true], [false,true,true,true,false,true]⟩, 5567908572, 12, [(.levelOne,357),(.levelZero,357),(.fall,358)]⟩,
  ⟨⟨[true,true,true,false,true], [false,true,true,true,true]⟩, 295734163, 17, [(.rise,359),(.levelZero,360)]⟩,
  ⟨⟨[true,true,true,true], [true,true,true,true]⟩, 3844753, 24, [(.rise,361)]⟩,
  ⟨⟨[false,false,true,true,true,false], [true,true,false,false,false,true]⟩, 33371571, 19, [(.levelOne,362)]⟩,
  ⟨⟨[true,true,true,false,false,false], [false,true,false,false,true,true]⟩, 194882484, 17, [(.levelZero,307)]⟩,
  ⟨⟨[true,true,true,false,false,false], [false,false,true,false,true,true]⟩, 166997594, 17, [(.levelZero,256)]⟩,
  ⟨⟨[true,true,true,false,false,false], [false,false,true,true,false,true]⟩, 130877619, 17, [(.levelZero,258)]⟩,
  ⟨⟨[true,true,false,false,false], [false,false,true,true,false]⟩, 824321847, 15, [(.rise,363),(.levelZero,260)]⟩,
  ⟨⟨[false,true,true,false,false,false], [false,true,false,false,false,true]⟩, 3328167753, 13, [(.levelOne,364),(.levelZero,313),(.fall,314)]⟩,
  ⟨⟨[false,true,true,false,false,false], [false,false,true,false,false,true]⟩, 3129915597, 13, [(.levelOne,365),(.fall,133)]⟩,
  ⟨⟨[false,true,true,false,false,false], [false,false,false,true,false,true]⟩, 2560130596, 13, [(.levelOne,366),(.fall,137)]⟩,
  ⟨⟨[true,true,false,false,false], [false,false,false,true,true]⟩, 794904929, 15, [(.rise,367),(.levelZero,139)]⟩,
  ⟨⟨[true,false,true,false,false,false], [false,true,false,false,false,true]⟩, 3144183694, 13, [(.levelZero,319)]⟩,
  ⟨⟨[false,true,false,false,false], [false,true,false,false,false]⟩, 10659469060, 11, [(.levelOne,320),(.levelZero,320),(.fall,267)]⟩,
  ⟨⟨[false,true,false,true,false,false], [true,false,false,false,false,true]⟩, 233722406, 18, [(.levelOne,368)]⟩,
  ⟨⟨[true,false,true,false,false,false], [false,false,true,false,false,true]⟩, 2982721244, 13, [(.levelZero,141)]⟩,
  ⟨⟨[true,false,false,true,false,false], [false,true,false,false,false,true]⟩, 3500354236, 13, [(.levelZero,323)]⟩,
  ⟨⟨[false,true,false,false,false], [false,false,true,false,false]⟩, 13195427030, 11, [(.levelOne,324),(.levelZero,142),(.fall,84)]⟩,
  ⟨⟨[false,true,false,false,true,false], [true,false,false,false,false,true]⟩, 203143702, 18, [(.levelOne,369)]⟩,
  ⟨⟨[true,false,true,false,false,false], [false,false,false,true,false,true]⟩, 2417961608, 13, [(.levelZero,147)]⟩,
  ⟨⟨[true,false,false,false,true,false], [false,true,false,false,false,true]⟩, 2514962213, 13, [(.levelZero,325)]⟩,
  ⟨⟨[false,true,false,false,false], [false,false,false,true,false]⟩, 10478017731, 11, [(.levelOne,326),(.levelZero,149),(.fall,86)]⟩,
  ⟨⟨[true,false,false,false,false,true], [false,true,false,false,false,true]⟩, 148980733, 18, [(.levelZero,370)]⟩,
  ⟨⟨[false,true,false,false,false], [false,false,false,false,true]⟩, 860574679, 16, [(.levelOne,371),(.levelZero,152),(.fall,153)]⟩,
  ⟨⟨[true,false,false,true,false,false], [false,false,true,false,false,true]⟩, 3018156976, 13, [(.levelZero,148)]⟩,
  ⟨⟨[false,false,true,false,false], [false,false,true,false,false]⟩, 15863183427, 11, [(.levelOne,149),(.levelZero,149),(.fall,17)]⟩,
  ⟨⟨[false,false,true,false,true,false], [true,false,false,false,false,true]⟩, 152868520, 18, [(.levelOne,372)]⟩,
  ⟨⟨[true,false,false,true,false,false], [false,false,false,true,false,true]⟩, 2503153112, 13, [(.levelZero,154)]⟩,
  ⟨⟨[true,false,false,false,true,false], [false,false,true,false,false,true]⟩, 2150767213, 13, [(.levelZero,150)]⟩,
  ⟨⟨[false,false,true,false,false], [false,false,false,true,false]⟩, 12502760006, 11, [(.levelOne,152),(.levelZero,155),(.fall,20)]⟩,
  ⟨⟨[true,false,false,false,false,true], [false,false,true,false,false,true]⟩, 114492312, 18, [(.levelZero,373)]⟩,
  ⟨⟨[false,false,true,false,false], [false,false,false,false,true]⟩, 770887447, 16, [(.levelOne,374),(.levelZero,158),(.fall,159)]⟩,
  ⟨⟨[true,false,false,false,true,false], [false,false,false,true,false,true]⟩, 1579349076, 13, [(.levelZero,156)]⟩,
  ⟨⟨[false,false,false,true,false], [false,false,false,true,false]⟩, 9168169309, 11, [(.levelOne,158),(.levelZero,158),(.fall,22)]⟩,
  ⟨⟨[true,false,false,false,false,true], [false,false,false,true,false,true]⟩, 87660282, 18, [(.levelZero,375)]⟩,
  ⟨⟨[false,false,false,true,false], [false,false,false,false,true]⟩, 567069549, 16, [(.levelOne,376),(.levelZero,160),(.fall,161)]⟩,
  ⟨⟨[false,false,false,false,true], [false,false,false,false,true]⟩, 8511951, 23, [(.levelOne,377),(.levelZero,377),(.fall,378)]⟩,
  ⟨⟨[false,false,true,true,true,false], [true,false,false,false,true,true]⟩, 73881770, 18, [(.levelOne,379)]⟩,
  ⟨⟨[true,true,false,false,true,true], [false,false,true,true,true,true]⟩, 12835674, 21, [(.levelZero,380)]⟩,
  ⟨⟨[true,false,true,true,true,false], [false,false,true,true,true,true]⟩, 67292935, 19, [(.levelZero,347)]⟩,
  ⟨⟨[true,true,false,true,true,false], [false,false,true,true,true,true]⟩, 51714900, 19, [(.levelZero,355)]⟩,
  ⟨⟨[true,true,true,false,true,false], [false,false,true,true,true,true]⟩, 39595171, 19, [(.levelZero,359)]⟩,
  ⟨⟨[true,true,true,false,false,true], [false,false,true,true,true,true]⟩, 8112043, 21, [(.levelZero,381)]⟩,
  ⟨⟨[false,true,true,true,true,false], [false,true,false,true,true,true]⟩, 517441171, 17, [(.levelOne,382),(.levelZero,347),(.fall,348)]⟩,
  ⟨⟨[false,true,true,true,true,false], [false,true,true,false,true,true]⟩, 449742568, 17, [(.levelOne,383),(.levelZero,355),(.fall,356)]⟩,
  ⟨⟨[false,true,true,true,true,false], [false,true,true,true,false,true]⟩, 329830443, 17, [(.levelOne,384),(.levelZero,359),(.fall,360)]⟩,
  ⟨⟨[true,true,true,true,false], [false,true,true,true,true]⟩, 4274058, 24, [(.rise,385),(.levelZero,361)]⟩,
  ⟨⟨[false,true,true,true,true,false], [true,false,true,false,true,true]⟩, 338437668, 17, [(.levelOne,386)]⟩,
  ⟨⟨[false,true,true,true,true,false], [true,false,true,true,false,true]⟩, 253476066, 17, [(.levelOne,387)]⟩,
  ⟨⟨[true,true,true,true,false], [true,false,true,true,true]⟩, 3832317, 24, [(.rise,388)]⟩,
  ⟨⟨[false,true,true,true,true,false], [true,true,false,true,false,true]⟩, 194072275, 17, [(.levelOne,389)]⟩,
  ⟨⟨[true,true,true,true,false], [true,true,false,true,true]⟩, 2893698, 24, [(.rise,390)]⟩,
  ⟨⟨[true,true,true,true,false], [true,true,true,false,true]⟩, 1862157, 24, [(.rise,391)]⟩,
  ⟨⟨[true,true,true,false], [true,true,true,false]⟩, 15120410, 22, [(.rise,392)]⟩,
  ⟨⟨[false,true,true,true,false,false], [true,false,false,false,true,true]⟩, 163567843, 17, [(.levelOne,393)]⟩,
  ⟨⟨[false,false,true,true,false,false], [true,false,false,false,false,true]⟩, 28417072, 20, [(.levelOne,394)]⟩,
  ⟨⟨[false,false,false,true,true,false], [true,false,false,false,false,true]⟩, 17959361, 20, [(.levelOne,395)]⟩,
  ⟨⟨[true,false,true,false,false,false], [false,false,false,false,true,true]⟩, 136014536, 18, [(.levelZero,216)]⟩,
  ⟨⟨[true,false,false,true,false,false], [false,false,false,false,true,true]⟩, 110311346, 18, [(.levelZero,221)]⟩,
  ⟨⟨[true,false,false,false,true,false], [false,false,false,false,true,true]⟩, 75486211, 18, [(.levelZero,224)]⟩,
  ⟨⟨[true,false,false,false,false,true], [false,false,false,false,true,true]⟩, 950444, 25, [(.levelZero,396)]⟩,
  ⟨⟨[false,true,false,true,false,false], [false,false,false,false,true,true]⟩, 749271694, 16, [(.levelOne,397),(.fall,228)]⟩,
  ⟨⟨[false,true,false,false,true,false], [false,false,false,false,true,true]⟩, 561174062, 16, [(.levelOne,398),(.fall,230)]⟩,
  ⟨⟨[false,true,false,false,false,true], [false,false,false,false,true,true]⟩, 8484419, 23, [(.levelOne,399),(.fall,400)]⟩,
  ⟨⟨[false,false,true,false,true,false], [false,false,false,false,true,true]⟩, 429659214, 16, [(.fall,234)]⟩,
  ⟨⟨[false,false,true,false,false,true], [false,false,false,false,true,true]⟩, 6406398, 23, [(.fall,401)]⟩,
  ⟨⟨[false,false,false,true,false,true], [false,false,false,false,true,true]⟩, 4122655, 23, [(.fall,402)]⟩,
  ⟨⟨[false,false,false,true,true], [false,false,false,true,true]⟩, 33475280, 21, [(.levelOne,403),(.levelZero,403),(.fall,404)]⟩,
  ⟨⟨[false,true,true,true,false,false], [false,false,false,true,true,true]⟩, 362125043, 16, [(.levelOne,405),(.fall,336)]⟩,
  ⟨⟨[false,true,true,true,true,false], [true,false,false,true,true,true]⟩, 62912939, 19, [(.levelOne,406)]⟩,
  ⟨⟨[false,true,true,true,true,false], [true,true,false,false,true,true]⟩, 39760472, 19, [(.levelOne,407)]⟩,
  ⟨⟨[false,true,true,true,true,false], [true,true,true,false,false,true]⟩, 2104201, 24, [(.levelOne,408)]⟩,
  ⟨⟨[true,true,true,true,false,false], [false,true,false,true,true,true]⟩, 3832317, 24, [(.levelZero,388)]⟩,
  ⟨⟨[true,true,true,true,false,false], [false,true,true,false,true,true]⟩, 2893698, 24, [(.levelZero,390)]⟩,
  ⟨⟨[true,true,true,true,false,false], [false,true,true,true,false,true]⟩, 1862157, 24, [(.levelZero,391)]⟩,
  ⟨⟨[true,true,true,false,false], [false,true,true,true,false]⟩, 16921613, 22, [(.rise,409),(.levelZero,392)]⟩,
  ⟨⟨[true,true,true,false,false], [true,false,true,true,false]⟩, 14183211, 22, [(.rise,410)]⟩,
  ⟨⟨[true,true,true,false,false], [true,true,false,true,false]⟩, 9127202, 22, [(.rise,411)]⟩,
  ⟨⟨[true,true,true,false,false], [true,true,false,false,true]⟩, 10313562, 22, [(.rise,412)]⟩,
  ⟨⟨[true,true,false,false], [true,true,false,false]⟩, 53484248, 20, [(.rise,413)]⟩,
  ⟨⟨[true,true,true,false,false,false], [false,false,false,true,true,true]⟩, 6808561, 21, [(.levelZero,303)]⟩,
  ⟨⟨[false,true,true,false,false,false], [false,false,false,false,true,true]⟩, 139283800, 18, [(.levelOne,414),(.fall,271)]⟩,
  ⟨⟨[false,false,true,true,false,false], [false,false,false,false,true,true]⟩, 88026244, 18, [(.fall,275)]⟩,
  ⟨⟨[false,false,false,true,true,false], [false,false,false,false,true,true]⟩, 4658520, 23, [(.fall,403)]⟩,
  ⟨⟨[true,false,false,false,true,true], [false,false,false,true,true,true]⟩, 3987706, 23, [(.levelZero,415)]⟩,
  ⟨⟨[false,true,false,false,true,true], [false,false,false,true,true,true]⟩, 31400403, 21, [(.levelOne,416),(.fall,417)]⟩,
  ⟨⟨[false,false,true,false,true,true], [false,false,false,true,true,true]⟩, 20206835, 21, [(.fall,418)]⟩,
  ⟨⟨[false,false,true,true,false,true], [false,false,false,true,true,true]⟩, 22833335, 21, [(.fall,419)]⟩,
  ⟨⟨[false,false,true,true,true], [false,false,true,true,true]⟩, 118409496, 19, [(.levelOne,420),(.levelZero,420),(.fall,421)]⟩,
  ⟨⟨[true,true,true,true,false,false], [false,false,true,true,true,true]⟩, 429304, 26, [(.levelZero,385)]⟩,
  ⟨⟨[false,true,true,true,false,false], [true,true,false,false,false,true]⟩, 8828436, 22, [(.levelOne,422)]⟩,
  ⟨⟨[true,true,true,false,false,false], [false,true,true,false,false,true]⟩, 10313562, 22, [(.levelZero,412)]⟩,
  ⟨⟨[true,true,false,false,false], [false,true,true,false,false]⟩, 59204213, 20, [(.rise,423),(.levelZero,413)]⟩,
  ⟨⟨[true,true,false,false,false], [true,false,true,false,false]⟩, 44736185, 20, [(.rise,424)]⟩,
  ⟨⟨[true,true,false,false,false], [true,false,false,true,false]⟩, 50551028, 20, [(.rise,425)]⟩,
  ⟨⟨[true,true,false,false,false], [true,false,false,false,true]⟩, 43271811, 20, [(.rise,426)]⟩,
  ⟨⟨[true,false,false,false], [true,false,false,false]⟩, 175604750, 18, [(.rise,427)]⟩,
  ⟨⟨[false,false,true,true,true,false], [false,false,false,true,true,true]⟩, 19545394, 21, [(.fall,420)]⟩,
  ⟨⟨[true,false,false,true,true,true], [false,false,true,true,true,true]⟩, 12663506, 21, [(.levelZero,428)]⟩,
  ⟨⟨[false,true,false,true,true,true], [false,false,true,true,true,true]⟩, 99042041, 19, [(.levelOne,429),(.fall,430)]⟩,
  ⟨⟨[false,true,true,false,true,true], [false,false,true,true,true,true]⟩, 111915601, 19, [(.levelOne,431),(.fall,432)]⟩,
  ⟨⟨[false,true,true,true,false,true], [false,false,true,true,true,true]⟩, 95800044, 19, [(.levelOne,433),(.fall,434)]⟩,
  ⟨⟨[false,true,true,true,true], [false,true,true,true,true]⟩, 388773713, 17, [(.levelOne,435),(.levelZero,435),(.fall,436)]⟩,
  ⟨⟨[false,true,true,false,false,false], [true,false,false,false,false,true]⟩, 28035907, 20, [(.levelOne,437)]⟩,
  ⟨⟨[true,true,false,false,false,false], [false,true,false,false,false,true]⟩, 43271811, 20, [(.levelZero,426)]⟩,
  ⟨⟨[true,false,false,false,false], [false,true,false,false,false]⟩, 175998693, 18, [(.rise,438),(.levelZero,427)]⟩,
  ⟨⟨[true,true,false,false,false,false], [false,false,true,false,false,true]⟩, 41445949, 20, [(.levelZero,318)]⟩,
  ⟨⟨[true,false,false,false,false], [false,false,true,false,false]⟩, 206325503, 18, [(.rise,439),(.levelZero,320)]⟩,
  ⟨⟨[true,true,false,false,false,false], [false,false,false,true,false,true]⟩, 31188665, 20, [(.levelZero,322)]⟩,
  ⟨⟨[true,false,false,false,false], [false,false,false,true,false]⟩, 180904339, 18, [(.rise,440),(.levelZero,324)]⟩,
  ⟨⟨[true,false,false,false,false], [false,false,false,false,true]⟩, 133751430, 18, [(.rise,441),(.levelZero,326)]⟩,
  ⟨⟨[false,false,false,false], [false,false,false,false]⟩, 593208479, 16, [(.rise,442),(.levelOne,327),(.levelZero,327),(.fall,87)]⟩,
  ⟨⟨[false,true,true,true,true,false], [false,false,true,true,true,true]⟩, 62069071, 19, [(.levelOne,443),(.fall,435)]⟩,
  ⟨⟨[true,false,true,true,true,true], [false,true,true,true,true,true]⟩, 872154, 26, [(.levelZero,444)]⟩,
  ⟨⟨[true,true,false,true,true,true], [false,true,true,true,true,true]⟩, 781879, 26, [(.levelZero,445)]⟩,
  ⟨⟨[true,true,true,false,true,true], [false,true,true,true,true,true]⟩, 590380, 26, [(.levelZero,446)]⟩,
  ⟨⟨[true,true,true,true,false,true], [false,true,true,true,true,true]⟩, 379922, 26, [(.levelZero,447)]⟩,
  ⟨⟨[true,true,true,true,true], [true,true,true,true,true]⟩, 734, 35, [(.rise,448)]⟩,
  ⟨⟨[true,true,false,false,false,false], [false,false,false,false,true,true]⟩, 3664119, 22, [(.levelZero,367)]⟩,
  ⟨⟨[false,true,false,false,false,false], [false,false,false,false,false,true]⟩, 1930875, 25, [(.levelOne,449),(.fall,371)]⟩,
  ⟨⟨[false,false,true,false,false,false], [false,false,false,false,false,true]⟩, 1731014, 25, [(.fall,374)]⟩,
  ⟨⟨[false,false,false,true,false,false], [false,false,false,false,false,true]⟩, 1307051, 25, [(.fall,376)]⟩,
  ⟨⟨[false,false,false,false,true,false], [false,false,false,false,false,true]⟩, 841115, 25, [(.fall,377)]⟩,
  ⟨⟨[false,false,false,false,false,true], [false,false,false,false,false,true]⟩, 1627, 34, [(.fall,450)]⟩,
  ⟨⟨[true,true,true,true,true,false], [false,true,true,true,true,true]⟩, 734, 35, [(.levelZero,448)]⟩,
  ⟨⟨[true,true,true,true,false], [true,true,true,true,false]⟩, 3604, 33, [(.rise,451)]⟩,
  ⟨⟨[false,false,false,false,true,true], [false,false,false,false,true,true]⟩, 7980, 32, [(.fall,452)]⟩,
  ⟨⟨[true,true,true,false,false], [true,true,true,false,false]⟩, 17668, 31, [(.rise,453)]⟩,
  ⟨⟨[false,false,false,true,true,true], [false,false,false,true,true,true]⟩, 39116, 30, [(.fall,454)]⟩,
  ⟨⟨[true,true,false,false,false], [true,true,false,false,false]⟩, 86601, 29, [(.rise,455)]⟩,
  ⟨⟨[false,false,true,true,true,true], [false,false,true,true,true,true]⟩, 191728, 28, [(.fall,456)]⟩,
  ⟨⟨[true,false,false,false,false], [true,false,false,false,false]⟩, 424470, 27, [(.rise,457)]⟩,
  ⟨⟨[false,true,true,true,true,true], [false,true,true,true,true,true]⟩, 939741, 26, [(.levelOne,458),(.levelZero,458),(.fall,459)]⟩,
  ⟨⟨[true,false,false,false,false,false], [false,false,false,false,false,true]⟩, 171606, 27, [(.levelZero,441)]⟩,
  ⟨⟨[false,false,false,false,false], [false,false,false,false,false]⟩, 1737295, 25, [(.levelOne,442),(.levelZero,442),(.fall,327)]⟩
]

private def checkBlock (q : ℕ) : Bool := (List.range 10).all (fun k => checkRow rows (10*q+k))

private theorem verified_0 : checkBlock 0=true := by decide +kernel
private theorem verified_1 : checkBlock 1=true := by decide +kernel
private theorem verified_2 : checkBlock 2=true := by decide +kernel
private theorem verified_3 : checkBlock 3=true := by decide +kernel
private theorem verified_4 : checkBlock 4=true := by decide +kernel
private theorem verified_5 : checkBlock 5=true := by decide +kernel
private theorem verified_6 : checkBlock 6=true := by decide +kernel
private theorem verified_7 : checkBlock 7=true := by decide +kernel
private theorem verified_8 : checkBlock 8=true := by decide +kernel
private theorem verified_9 : checkBlock 9=true := by decide +kernel
private theorem verified_10 : checkBlock 10=true := by decide +kernel
private theorem verified_11 : checkBlock 11=true := by decide +kernel
private theorem verified_12 : checkBlock 12=true := by decide +kernel
private theorem verified_13 : checkBlock 13=true := by decide +kernel
private theorem verified_14 : checkBlock 14=true := by decide +kernel
private theorem verified_15 : checkBlock 15=true := by decide +kernel
private theorem verified_16 : checkBlock 16=true := by decide +kernel
private theorem verified_17 : checkBlock 17=true := by decide +kernel
private theorem verified_18 : checkBlock 18=true := by decide +kernel
private theorem verified_19 : checkBlock 19=true := by decide +kernel
private theorem verified_20 : checkBlock 20=true := by decide +kernel
private theorem verified_21 : checkBlock 21=true := by decide +kernel
private theorem verified_22 : checkBlock 22=true := by decide +kernel
private theorem verified_23 : checkBlock 23=true := by decide +kernel
private theorem verified_24 : checkBlock 24=true := by decide +kernel
private theorem verified_25 : checkBlock 25=true := by decide +kernel
private theorem verified_26 : checkBlock 26=true := by decide +kernel
private theorem verified_27 : checkBlock 27=true := by decide +kernel
private theorem verified_28 : checkBlock 28=true := by decide +kernel
private theorem verified_29 : checkBlock 29=true := by decide +kernel
private theorem verified_30 : checkBlock 30=true := by decide +kernel
private theorem verified_31 : checkBlock 31=true := by decide +kernel
private theorem verified_32 : checkBlock 32=true := by decide +kernel
private theorem verified_33 : checkBlock 33=true := by decide +kernel
private theorem verified_34 : checkBlock 34=true := by decide +kernel
private theorem verified_35 : checkBlock 35=true := by decide +kernel
private theorem verified_36 : checkBlock 36=true := by decide +kernel
private theorem verified_37 : checkBlock 37=true := by decide +kernel
private theorem verified_38 : checkBlock 38=true := by decide +kernel
private theorem verified_39 : checkBlock 39=true := by decide +kernel
private theorem verified_40 : checkBlock 40=true := by decide +kernel
private theorem verified_41 : checkBlock 41=true := by decide +kernel
private theorem verified_42 : checkBlock 42=true := by decide +kernel
private theorem verified_43 : checkBlock 43=true := by decide +kernel
private theorem verified_44 : checkBlock 44=true := by decide +kernel
private theorem verified_45 : checkBlock 45=true := by decide +kernel

private theorem allBlocks (q : ℕ) (hq : q<46) : checkBlock q=true := by
  interval_cases q
  · exact verified_0
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7
  · exact verified_8
  · exact verified_9
  · exact verified_10
  · exact verified_11
  · exact verified_12
  · exact verified_13
  · exact verified_14
  · exact verified_15
  · exact verified_16
  · exact verified_17
  · exact verified_18
  · exact verified_19
  · exact verified_20
  · exact verified_21
  · exact verified_22
  · exact verified_23
  · exact verified_24
  · exact verified_25
  · exact verified_26
  · exact verified_27
  · exact verified_28
  · exact verified_29
  · exact verified_30
  · exact verified_31
  · exact verified_32
  · exact verified_33
  · exact verified_34
  · exact verified_35
  · exact verified_36
  · exact verified_37
  · exact verified_38
  · exact verified_39
  · exact verified_40
  · exact verified_41
  · exact verified_42
  · exact verified_43
  · exact verified_44
  · exact verified_45

/-- The finite state table has 460 rows and passes all transition, weight and return checks. -/
theorem finite_growth_certificate : rows.size=460 ∧ (∀ i, i<460 → checkRow rows i=true) ∧
    (certAt rows 0).coeff=372093136681 := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  intro i hi
  have block := allBlocks (i/10) (by omega)
  have pos := List.all_eq_true.mp block (i%10) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod] using pos

/-- Counts labelled paths in the certified subgraph, with their event multiplicities. -/
theorem finite_growth_bound (n : ℕ) : 221^n * 372093136681 ≤ 100^n * 10^12 * certWalks rows n 0 := by
  obtain ⟨size,checks,first⟩ := finite_growth_certificate
  have all (i : ℕ) (hi : i<rows.size) : numericCheck rows i=true := by
    have ci := checks i (by simpa only [size] using hi)
    simp only [checkRow,decide_eq_true_eq] at ci
    exact ci.1
  simpa only [first] using certWalks_bound rows all n 0 (by omega)

end OMA.Parity321
