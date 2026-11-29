import research.A256174Search

/-!
# Four addition runs in a boomerang word

Let a,c,d,e be the positive numbers of additions before, between and after
three reciprocals. In a short balanced return a+d=c+e=s and the step is
1/n with n≥s². A necessary condition is c≥d+3 or d≥c+2.
-/
namespace A256174Search

private theorem adds (t x : Rat) (k : Nat) :
    run t (List.replicate k true) x=x+(k:Rat)*t := by
  induction k generalizing x with
  | zero => simp [run];grind
  | succ k ih =>
    rw [List.replicate_succ,run,ih]
    have eq : ((k+1:Nat):Rat)=(k:Rat)+1 := by exact_mod_cast (show k+1=k+1 from rfl)
    rw [eq];grind

def fourRuns (a c d e : Nat) : List Bool :=
  List.replicate a true ++ [false] ++ List.replicate c true ++ [false] ++
    List.replicate d true ++ [false] ++ List.replicate e true

private theorem run_add (n : Int) (hn : 0<n) (r : Raw) (hq : 0<r.q) (k : Nat) :
    run (Rat.divInt 1 n) (List.replicate k true) r.val = (r.add k n).val := by
  rw [adds,add_val r (Int.ne_of_gt hn) (Int.ne_of_gt hq)]
  rw [Rat.divInt_eq_div,Rat.divInt_eq_div]
  change r.val+(k:Rat)*(1/(n:Rat))=r.val+(k:Rat)/(n:Rat)
  grind

private theorem shift_pos {r : Raw} (p : 0<r.p) (q : 0<r.q) {n k : Int} (pn : 0<n) (pk : 0≤k) :
    0<(r.add k n).p ∧ 0<(r.add k n).q := by
  exact ⟨Int.add_pos_of_pos_of_nonneg (Int.mul_pos p pn) (Int.mul_nonneg pk (Int.le_of_lt q)),
    Int.mul_pos q pn⟩

/-- The fixed-point equation after clearing the four denominators. -/
theorem four_run_equation (n s : Int) (a c d e : Nat) (pn : 0<n)
    (bal1 : (a:Int)+d=s) (bal2 : (c:Int)+e=s)
    (hit : run (Rat.divInt 1 n) (fourRuns a c d e) 1=1) :
    (s^2-2*c*d)*n^2+((c:Int)*d)*(d-c:Int)*n+((c:Int)*d)*(s-c)*(s-d)=0 := by
  let r : Raw := ⟨1,1⟩
  let A := r.add a n
  let C := A.flip.add c n
  let D := C.flip.add d n
  let E := D.flip.add e n
  have pp := shift_pos (r:=r) (by decide) (by decide) pn (Int.natCast_nonneg a)
  have pc := shift_pos (r:=A.flip) pp.2 pp.1 pn (Int.natCast_nonneg c)
  have pd := shift_pos (r:=C.flip) pc.2 pc.1 pn (Int.natCast_nonneg d)
  have pe := shift_pos (r:=D.flip) pd.2 pd.1 pn (Int.natCast_nonneg e)
  have initial : r.val=1 := by decide +kernel
  have path : run (Rat.divInt 1 n) (fourRuns a c d e) r.val=r.val := by simpa only [initial] using hit
  simp only [fourRuns,append,run] at path
  rw [run_add n pn r (by decide) a] at path
  rw [← flip_val A,run_add n pn A.flip pp.1 c] at path
  rw [← flip_val C,run_add n pn C.flip pc.1 d] at path
  rw [← flip_val D,run_add n pn D.flip pd.1 e] at path
  have eq := (Rat.divInt_eq_divInt_iff (Int.ne_of_gt pe.2) (show r.q≠0 by decide)).mp
    (show E.val=r.val from path)
  have ea : (a:Int)=s-d := by omega
  have ee : (e:Int)=s-c := by omega
  dsimp [E,D,C,A,r,Raw.add,Raw.flip] at eq
  rw [ea,ee] at eq
  grind only

private theorem force_gap {s n c d : Int} (pc : 0<c) (pd : 0<d) (cs : c<s) (ds : d<s)
    (large : s^2≤n)
    (equation : (s^2-2*c*d)*n^2+(c*d)*(d-c)*n+(c*d)*(s-c)*(s-d)=0) :
    d+3≤c ∨ c+2≤d := by
  let P := c*d
  let A := (s-c)*(s-d)
  let D := s^2-2*P
  have pP : 0<P := Int.mul_pos pc pd
  have pA : 0<A := Int.mul_pos (by omega) (by omega)
  have gap1 := Int.mul_pos pc (show 0<s-d by omega)
  have gap2 := Int.mul_pos pd (show 0<s-c by omega)
  have total : P+A < n := by
    have identity : P+A+c*(s-d)+d*(s-c)=s^2 := by dsimp [P,A];grind
    omega
  have pn : 0<n := by omega
  have pn2 := Int.mul_pos pn pn
  have pAn := Int.mul_pos pP (show 0<n-A by omega)
  have pPA := Int.mul_pos pP pA
  have pPn := Int.mul_pos (show 0<n-P by omega) pn
  have pAP := Int.mul_pos (show 0<n-P by omega) pA
  have ineq := Int.mul_pos (show 0<n-(P+A) by omega) pn
  have relation : D*n^2=P*(c-d)*n-P*A := by
    change (s^2-2*c*d)*n^2+(c*d)*(d-c)*n+(c*d)*(s-c)*(s-d)=0 at equation
    dsimp [D,P,A];grind only
  by_cases h1 : d+3≤c
  · exact Or.inl h1
  by_cases h2 : c+2≤d
  · exact Or.inr h2
  have opts : c-d= -1 ∨ c-d=0 ∨ c-d=1 ∨ c-d=2 := by omega
  have nz : 0<n^2 := by grind
  have small (lo : -n^2<D*n^2) (hi : D*n^2<n^2) : D=0 := by
    by_cases dp : 1≤D
    · have cmp := Int.mul_le_mul_of_nonneg_right dp (Int.le_of_lt nz);omega
    by_cases dn : D≤ -1
    · have cmp := Int.mul_le_mul_of_nonneg_right dn (Int.le_of_lt nz);omega
    omega
  rcases opts with h|h|h|h <;> rw [h] at relation
  · have zero := small (by grind only) (by grind only)
    rw [zero] at relation;grind
  · have zero := small (by grind only) (by grind only)
    rw [zero] at relation;grind
  · have zero := small (by grind only) (by grind only)
    rw [zero] at relation;grind
  · have pos : 0<D := by
      by_cases neg : D≤0
      · have cmp := Int.mul_nonpos_of_nonpos_of_nonneg neg (Int.le_of_lt nz)
        grind only
      · omega
    have smaller : 2*P<n := by dsimp [D] at pos;omega
    have cmp := Int.mul_pos (show 0<n-2*P by omega) pn
    have zero := small (by grind only) (by grind only)
    omega

/-- A short balanced four-run return requires a gap in its two interior runs. -/
theorem interior_gap (n s : Int) (a c d e : Nat) (pa : 0<a) (pc : 0<c) (pd : 0<d)
    (pe : 0<e) (large : s^2≤n) (bal1 : (a:Int)+d=s) (bal2 : (c:Int)+e=s)
    (hit : run (Rat.divInt 1 n) (fourRuns a c d e) 1=1) :
    d+3≤c ∨ c+2≤d := by
  have ps : 0<s := by omega
  have sq := Int.mul_pos ps ps
  have pn : 0<n := by grind
  have rule := four_run_equation n s a c d e pn bal1 bal2 hit
  have result := force_gap (s:=s) (n:=n) (c:=(c:Int)) (d:=(d:Int))
    (by omega) (by omega) (by omega) (by omega) large rule
  omega
end A256174Search
