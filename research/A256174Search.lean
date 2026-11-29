import Std

/-!
# Lower bounds on the length of a boomerang-fractions return

Starting at 1, first add 1/n, then add 1/n or take reciprocals until 1
is reached again. Compare all possible middle values reached from either
end of a putative short word. Consecutive reciprocals cancel. The search
below works with exact rationals and its completeness is proved for every
word, including words with redundant moves.
-/
namespace A256174Search

def run (t : Rat) : List Bool → Rat → Rat
  | [], x => x
  | true :: w, x => run t w (x+t)
  | false :: w, x => run t w x⁻¹

private def points (t : Rat) (x : Rat) : Nat → List Rat
  | 0 => [x]
  | 1 => [x,x⁻¹,x+t]
  | k+2 => x :: x⁻¹ :: (points t (x+t) (k+1) ++ points t (x⁻¹+t) k)

private theorem seed (t x : Rat) (d : Nat) : x ∈ points t x d := by
  cases d with
  | zero => simp [points]
  | succ d => cases d <;> simp [points]
private theorem flipped (t x : Rat) (d : Nat) : x⁻¹ ∈ points t x (d+1) := by
  cases d <;> simp [points]
private theorem added {t x a : Rat} {d : Nat} (mem : a ∈ points t (x+t) d) :
    a ∈ points t x (d+1) := by
  cases d with
  | zero => have h : a=x+t := by simpa [points] using mem
            simp [points,h]
  | succ d => simp [points,mem]
private theorem flipped_added {t x a : Rat} {d : Nat} (mem : a ∈ points t (x⁻¹+t) d) :
    a ∈ points t x (d+2) := by simp [points,mem]

private theorem covers (t : Rat) (w : List Bool) (x : Rat) (d : Nat) (h : w.length≤d) :
    run t w x ∈ points t x d := by
  cases w with
  | nil => exact seed t x d
  | cons op w =>
    cases op with
    | true =>
      cases d with
      | zero => simp at h
      | succ d =>
        apply added
        exact covers t w (x+t) d (by simp at h;omega)
    | false =>
      cases w with
      | nil =>
        cases d with
        | zero => simp at h
        | succ d => exact flipped t x d
      | cons op w =>
        cases op with
        | false =>
          simp only [run,Rat.inv_inv]
          exact covers t w x d (by simp at h;omega)
        | true =>
          cases d with
          | zero => simp at h
          | succ d =>
            cases d with
            | zero => simp at h
            | succ d =>
              apply flipped_added
              exact covers t w (x⁻¹+t) d (by simp at h;omega)
termination_by w.length

theorem append (t : Rat) (u v : List Bool) (x : Rat) :
    run t (u++v) x=run t v (run t u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons op u ih => cases op <;> simp [run,ih]

private theorem undo (t : Rat) (w : List Bool) (x : Rat) :
    run (-t) w.reverse (run t w x)=x := by
  induction w generalizing x with
  | nil => rfl
  | cons op w ih =>
    cases op <;> simp only [List.reverse_cons,append,run,ih]
    · exact Rat.inv_inv x
    · grind

structure Raw where
  p : Int
  q : Int

def Raw.val (x : Raw) := Rat.divInt x.p x.q
def Raw.flip (x : Raw) : Raw := ⟨x.q,x.p⟩
def Raw.add (x : Raw) (s n : Int) : Raw := ⟨x.p*n+s*x.q,x.q*n⟩
def Raw.key (x : Raw) := ((x.p*(2^256))/x.q).toNat

private theorem equal_key {a b : Raw} (ap : 0<a.q) (bp : 0<b.q) (eq : a.val=b.val) :
    a.key=b.key := by
  have cross := (Rat.divInt_eq_divInt_iff (show a.q≠0 by omega) (show b.q≠0 by omega)).mp eq
  unfold Raw.key
  congr 1
  calc (a.p*2^256)/a.q = (b.q*(a.p*2^256))/(b.q*a.q) :=
          (Int.mul_ediv_mul_of_pos _ _ bp).symm
       _ = (a.q*(b.p*2^256))/(a.q*b.q) := by
         rw [Int.mul_comm b.q a.q];congr 1;grind
       _ = _ := Int.mul_ediv_mul_of_pos _ _ ap

theorem flip_val (r : Raw) : r.flip.val=r.val⁻¹ := (Rat.inv_divInt ..).symm

theorem add_val (r : Raw) {s n : Int} (hn : n≠0) (hq : r.q≠0) :
    (r.add s n).val=r.val+Rat.divInt s n := by
  dsimp [Raw.val,Raw.add]
  rw [Rat.divInt_add_divInt _ _ hq hn]

def node (mark : Nat → Bool) (side : Bool) (r : Raw) :=
  decide (0<r.p ∧ 0<r.q) && (mark r.key == side)
def verify (mark : Nat → Bool) (side : Bool) (s n : Int) (r : Raw) : Nat → Bool
  | 0 => node mark side r
  | 1 => node mark side r && node mark side r.flip && node mark side (r.add s n)
  | d+2 => node mark side r && node mark side r.flip &&
      verify mark side s n (r.add s n) (d+1) && verify mark side s n (r.flip.add s n) d

private theorem tested {mark : Nat → Bool} {side : Bool} {r : Raw}
    (h : node mark side r=true) : 0<r.p ∧ 0<r.q ∧ mark r.key=side := by
  simp only [node,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h;exact ⟨h.1.1,h.1.2,h.2⟩

private theorem sound {mark : Nat → Bool} {side : Bool} {s n : Int} (hn : 0<n)
    (r : Raw) (d : Nat) (checked : verify mark side s n r d=true)
    (x : Rat) (mem : x ∈ points (Rat.divInt s n) r.val d) :
    ∃ a : Raw, a.val=x ∧ 0<a.q ∧ mark a.key=side := by
  have one (a : Raw) (eq : x=a.val) (h : node mark side a=true) :
      ∃ a : Raw, a.val=x ∧ 0<a.q ∧ mark a.key=side := ⟨a,eq.symm,(tested h).2⟩
  cases d with
  | zero =>
    simp only [points,List.mem_singleton] at mem
    exact one r mem checked
  | succ d =>
    cases d with
    | zero =>
      simp only [verify,Bool.and_eq_true] at checked
      obtain ⟨⟨base,flip⟩,add⟩ := checked
      have av := add_val r (s:=s) (show n≠0 by omega) (show r.q≠0 from Int.ne_of_gt (tested base).2.1)
      simp only [points,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with eq|eq|eq
      · exact one r eq base
      · exact one r.flip (eq.trans (flip_val r).symm) flip
      · exact one _ (eq.trans av.symm) add
    | succ d =>
      simp only [verify,Bool.and_eq_true] at checked
      obtain ⟨⟨⟨base,flip⟩,add⟩,flipadd⟩ := checked
      have nv : n≠0 := by omega
      have av := add_val r (s:=s) nv (Int.ne_of_gt (tested base).2.1)
      have bv := add_val r.flip (s:=s) nv (Int.ne_of_gt (tested flip).2.1)
      rw [flip_val] at bv
      simp only [points,List.mem_cons,List.mem_append] at mem
      rcases mem with eq|eq|mem|mem
      · exact one r eq base
      · exact one r.flip (eq.trans (flip_val r).symm) flip
      · rw [← av] at mem
        exact sound hn _ (d+1) add x mem
      · rw [← bv] at mem
        exact sound hn _ d flipadd x mem
termination_by d

theorem excluded {mark : Nat→Bool} {n : Int} {d : Nat} (hn : 0<n)
    (left : verify mark false 1 n ⟨n+1,n⟩ d=true)
    (right : verify mark true (-1) n ⟨1,1⟩ d=true)
    (w : List Bool) (len : w.length≤2*d) : run (Rat.divInt 1 n) (true::w) 1≠1 := by
  intro failed
  let t := Rat.divInt 1 n
  let u := w.take d
  let v := w.drop d
  let middle := run t u (1+t)
  have hu : u.length≤d := by simp [u];omega
  have hv : v.length≤d := by simp [v];omega
  have back : run t v middle=1 := by
    change run t w (1+t)=1 at failed
    rw [← List.take_append_drop d w,append] at failed
    exact failed
  have eq := undo t v middle
  rw [back] at eq
  have lmem := covers t u (1+t) d hu
  have rmem := covers (-t) v.reverse (1:Rat) d (by simpa using hv)
  rw [eq] at rmem
  have lv : (Raw.mk (n+1) n).val=1+t := by
    change Rat.divInt (n+1) n=Rat.divInt 1 1+Rat.divInt 1 n
    rw [Rat.divInt_add_divInt _ _ (by decide) (show n≠0 by omega)];simp
  have neg : Rat.divInt (-1) n= -t := by simp [t,Rat.neg_divInt]
  change middle ∈ points t (1+t) d at lmem
  rw [← lv] at lmem
  rw [← neg] at rmem
  obtain ⟨a,ae,ap,al⟩ := sound hn _ _ left _ lmem
  obtain ⟨b,be,bp,bl⟩ := sound hn _ _ right middle rmem
  have key := equal_key ap bp (ae.trans be.symm)
  rw [key,bl] at al;contradiction

def colored (m mul bias : Nat) (bit : Nat → Bool) (x : Nat) : Bool :=
  let z := x%2305843009213693951
  xor (bit (z%m)) (bit (((mul*z+bias)%2305843009213693951)%m))

theorem join {mark : Nat→Bool} {side : Bool} {s n : Int} {r a b : Raw} {d : Nat}
    (top : (node mark side r && node mark side r.flip) = true)
    (ea : r.add s n=a) (eb : r.flip.add s n=b)
    (left : verify mark side s n a (d+1)=true) (right : verify mark side s n b d=true) :
    verify mark side s n r (d+2)=true := by
  change (((node mark side r && node mark side r.flip) && verify mark side s n (r.add s n) (d+1)) && verify mark side s n (r.flip.add s n) d)=true
  rw [top,ea,eb,left,right];decide

end A256174Search
