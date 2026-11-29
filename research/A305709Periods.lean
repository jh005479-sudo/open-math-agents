import research.A305709Pell

/-!
# Periodic families among the Pell candidates in OEIS A305709

At a Pell pair (u,v) let A = u²+2v²+2uv = 2a+1. Multiply u+v√2 by
m+k√2 to get U+V√2 and by (m-k√2)(1+√2) to get G+H√2. Expanding
the product gives UH+VG = (m²-2k²)A. A centered residue c lets us
choose q=(G²+2H²-c)/98 for the three parameters of norm ±7.
-/
namespace A305709Periods
open A305709Pell

private structure Lin where
  x : Int
  y : Int
private structure Quad where
  xx : Int
  xy : Int
  yy : Int

private def Lin.val (l : Lin) (x y : Int) := l.x*x+l.y*y
private def Quad.val (r : Quad) (x y : Int) := r.xx*x*x+r.xy*x*y+r.yy*y*y
private def Lin.combine (i : Int) (a : Lin) (j : Int) (b : Lin) : Lin :=
  ⟨i*a.x+j*b.x,i*a.y+j*b.y⟩
private def Quad.combine (i : Int) (a : Quad) (j : Int) (b : Quad) : Quad :=
  ⟨i*a.xx+j*b.xx,i*a.xy+j*b.xy,i*a.yy+j*b.yy⟩
private def times (a b : Lin) : Quad := ⟨a.x*b.x, a.x*b.y+a.y*b.x, a.y*b.y⟩

private theorem lvalue (i j : Int) (a b : Lin) (x y : Int) :
    (Lin.combine i a j b).val x y=i*a.val x y+j*b.val x y := by
  simp only [Lin.combine,Lin.val]; grind
private theorem qvalue (i j : Int) (a b : Quad) (x y : Int) :
    (Quad.combine i a j b).val x y=i*a.val x y+j*b.val x y := by
  simp only [Quad.combine,Quad.val]; grind
private theorem tvalue (a b : Lin) (x y : Int) :
    (times a b).val x y=a.val x y*b.val x y := by
  simp only [times,Lin.val,Quad.val]; grind

private def positive (r : Quad) := decide (0<r.xx ∧ 0≤r.xy ∧ 0<r.yy)
private theorem positive_at {r : Quad} (good : positive r=true) {x y : Int}
    (hx : 0≤x) (hy : 0≤y) (nz : 0<x+y) : 0<r.val x y := by
  obtain ⟨xx,xy,yy⟩ := of_decide_eq_true good
  have mid := Int.mul_nonneg (Int.mul_nonneg xy hx) hy
  unfold Quad.val
  by_cases zero : x=0
  · subst x
    have yp : 0<y := by omega
    have := Int.mul_pos (Int.mul_pos yy yp) yp
    simp_all
  · have xp : 0<x := by omega
    have := Int.mul_pos (Int.mul_pos xx xp) xp
    have := Int.mul_nonneg (Int.mul_nonneg (show 0≤r.yy by omega) hy) hy
    omega

private def uf : Lin := ⟨17,7⟩
private def vf : Lin := ⟨12,5⟩
private def area := Quad.combine 1 (times uf uf) 2
  (Quad.combine 1 (times vf vf) 1 (times uf vf))
private def norm := Quad.combine 1 (times uf uf) (-2) (times vf vf)
private def frameU (m k : Int) := Lin.combine m uf (2*k) vf
private def frameV (m k : Int) := Lin.combine k uf m vf
private def frameG (m k : Int) := Lin.combine (m-2*k) uf (2*(m-k)) vf
private def frameH (m k : Int) := Lin.combine (m-k) uf (m-2*k) vf

private def err (m k s c : Int) (second : Bool) : Quad :=
  let f := m*m-2*k*k
  let h := m*m-2*m*k+2*k*k
  let residual := if second then
    Quad.combine (-2*s*f) (times (frameH m k) (frameH m k))
      (-2*c) (times (frameV m k) (frameV m k))
    else Quad.combine (s*f) (times (frameG m k) (frameG m k))
      (-c) (times (frameU m k) (frameU m k))
  Quad.combine 1 residual ((h*h-f*f)*s) norm

private def validMargins (m k s c : Int) : Bool :=
  [false,true].all fun second => [(-1:Int),1].all fun sign =>
    positive (Quad.combine 98 area sign (err m k s c second))

private theorem between {A a T q e : Int} (aEq : A=2*a+1)
    (identity : 98*q*T=49*(A^2+1)+e) (low : 0<98*A+e) (high : 0<98*A-e) :
    2*a^2 < q*T ∧ q*T < 2*(a+1)^2  := by
  subst A
  have left : 98*(q*T-2*a^2) = 98*(2*a+1)+e := by grind
  have right : 98*(2*(a+1)^2-q*T) = 98*(2*a+1)-e := by grind
  omega

private theorem from_pair {a q U V : Int}
    (first : 2*a^2 < q*(U^2) ∧ q*(U^2)<2*(a+1)^2)
    (second : 2*a^2 < q*(2*V^2) ∧ q*(2*V^2)<2*(a+1)^2)
    (diff : U^2≠2*V^2) : Good 2 a := by
  have apos := Int.sq_nonneg a
  have pq : q≠0 := by rintro rfl;omega
  have ne : q*U^2≠q*(2*V^2) := by
    intro same;exact diff (Int.eq_of_mul_eq_mul_left pq same)
  by_cases lt : q*U^2<q*(2*V^2)
  · exact ⟨_,_,2*a*q*U*V,first.1,lt,second.2,by grind⟩
  · exact ⟨_,_,2*a*q*U*V,second.1,by omega,first.2,by grind⟩

private theorem unit_frame {u v U V G H m k f h s A : Int}
    (nrm : u*u-2*v*v=s) (ef : f=m*m-2*k*k)
    (eh : h=m*m-2*m*k+2*k*k)
    (eU : U=m*u+2*k*v) (eV : V=k*u+m*v)
    (eG : G=(m-2*k)*u+2*(m-k)*v) (eH : H=(m-k)*u+(m-2*k)*v)
    (eA : A=u*u+2*v*v+2*u*v) :
    U^2-2*V^2=s*f ∧ U*H+V*G=f*A ∧ U*H-V*G=s*h := by
  subst U;subst V;subst G;subst H;subst A;subst f;subst h;rw [← nrm];grind

private theorem frame_identities {U V G H f h s A q c : Int}
    (unit : s*s=1) (seven : f*f=49) (res : 98*q=G*G+2*H*H-c)
    (nrm : U^2-2*V^2=s*f) (sum : U*H+V*G=f*A) (det : U*H-V*G=s*h) :
    98*q*U^2=49*(A^2+1)+(s*f*G^2+h*h-49-c*U^2) ∧
    98*q*(2*V^2)=49*(A^2+1)+(-2*s*f*H^2+h*h-49-2*c*V^2) := by
  have sumSq := congrArg (fun z : Int => z*z) sum
  have detSq := congrArg (fun z : Int => z*z) det
  have fsq : f*A*(f*A)=49*A^2 := by
    calc _ = (f*f)*A^2 := by grind
         _ = _ := by rw [seven]
  have hsq : s*h*(s*h)=h*h := by
    calc _ = (s*s)*(h*h) := by ac_rfl
         _ = _ := by rw [unit];grind
  change (U*H+V*G)*(U*H+V*G)=_ at sumSq
  change (U*H-V*G)*(U*H-V*G)=_ at detSq
  rw [fsq] at sumSq
  rw [hsq] at detSq
  have expand : 49*(A^2+1)=49*A^2+49 := by grind
  have scale : -2*s*f= -2*(s*f) := by grind
  rw [res,expand,← sumSq,← detSq,scale,← nrm]
  grind only

private def zz (m k u v : Int) :=
  ((m-2*k)*u+2*(m-k)*v)^2+2*((m-k)*u+(m-2*k)*v)^2

private theorem template {x y m k s c a : Int} (hx : 0≤x) (hy : 0≤y) (nz : 0<x+y)
    (nrm : (uf.val x y)^2-2*(vf.val x y)^2=s)
    (unit : s*s=1) (seven : (m*m-2*k*k)*(m*m-2*k*k)=49)
    (residue : (zz m k (uf.val x y) (vf.val x y)-c)%98=0)
    (aEq : (uf.val x y)^2+2*(vf.val x y)^2+2*uf.val x y*vf.val x y=2*a+1)
    (margins : validMargins m k s c=true) : Good 2 a := by
  let u := uf.val x y
  let v := vf.val x y
  let U := (frameU m k).val x y
  let V := (frameV m k).val x y
  let G := (frameG m k).val x y
  let H := (frameH m k).val x y
  let A := u^2+2*v^2+2*u*v
  let f := m*m-2*k*k
  let h := m*m-2*m*k+2*k*k
  have nrm' : u*u-2*v*v=s := by change u^2-2*v^2=s at nrm;grind
  have vals := unit_frame (U:=U) (V:=V) (G:=G) (H:=H) (A:=A)
    nrm' (show f=m*m-2*k*k from rfl) (show h=m*m-2*m*k+2*k*k from rfl)
    (lvalue ..) (lvalue ..) (lvalue ..) (lvalue ..) (by dsimp [A];grind)
  have ZZ : zz m k u v=G*G+2*H*H := by
    simp only [zz,G,H,frameG,frameH,lvalue,u,v];grind
  let q := (zz m k u v-c)/98
  have div := Int.emod_add_mul_ediv (zz m k u v-c) 98
  change (zz m k u v-c)%98=0 at residue
  rw [residue] at div
  have res : 98*q=G*G+2*H*H-c := by change 98*((zz m k u v-c)/98)=_;omega
  have ids := frame_identities unit seven res vals.1 vals.2.1 vals.2.2
  have Av : area.val x y=A := by
    simp only [area,qvalue,tvalue,A,u,v];grind
  have Nv : norm.val x y=s := by
    simp only [norm,qvalue,tvalue]
    change 1*(u*u)+ -2*(v*v)=s
    grind
  have one : ((h*h-f*f)*s)*s=h*h-49 := by
    calc _ = (h*h-f*f)*(s*s) := by ac_rfl
         _ = _ := by rw [unit,show f*f=49 from seven];grind
  have E1 : (err m k s c false).val x y=s*f*G^2+h*h-49-c*U^2 := by
    simp only [err,Bool.false_eq_true,if_false,qvalue,tvalue,Nv]
    change 1*(s*f*(G*G)+ -c*(U*U))+((h*h-f*f)*s)*s=_
    rw [one];grind
  have E2 : (err m k s c true).val x y= -2*s*f*H^2+h*h-49-2*c*V^2 := by
    simp only [err,if_true,qvalue,tvalue,Nv]
    change 1*(-2*s*f*(H*H)+ -2*c*(V*V))+((h*h-f*f)*s)*s=_
    rw [one];grind
  have safe (b : Bool) (t : Int) (sgn : t= -1 ∨ t=1) :
      0<98*A+t*(err m k s c b).val x y := by
    have hm : positive (Quad.combine 98 area t (err m k s c b))=true := by
      simp only [validMargins,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at margins
      obtain ⟨⟨a₁,a₂⟩,b₁,b₂⟩ := margins
      cases b <;> rcases sgn with rfl|rfl <;> assumption
    have hpos := positive_at hm hx hy nz
    rwa [qvalue,Av] at hpos
  have bounds (b : Bool) : 0<98*A+(err m k s c b).val x y ∧
      0<98*A-(err m k s c b).val x y := by
    have lo := safe b 1 (Or.inr rfl)
    have hi := safe b (-1) (Or.inl rfl)
    omega
  have b1 := bounds false
  have b2 := bounds true
  rw [E1] at b1
  rw [E2] at b2
  have neq : U^2≠2*V^2 := by
    intro eq
    have D := vals.1
    rw [eq,Int.sub_self] at D
    have nzs : s≠0 := by intro es;rw [es] at unit;contradiction
    have nzf : f≠0 := by intro ef;change f*f=49 at seven;rw [ef] at seven;contradiction
    exact (Int.mul_ne_zero nzs nzf) D.symm
  exact from_pair (between aEq ids.1 b1.1 b1.2) (between aEq ids.2 b2.1 b2.2) neq

private structure Row where
  u : Int
  v : Int
  s : Int
  m : Int
  k : Int
  c : Int
deriving Inhabited

private def index (j : Nat) : Fin 42 := ⟨j%42, Nat.mod_lt _ (by decide)⟩
private def advance (i : Fin 42) := index (i.val+1)
private theorem index_succ (j : Nat) : index (j+1)=advance (index j) := by
  apply Fin.ext
  change (j+1)%42=(j%42+1)%42
  omega

/-- Zero-based indices of the Pell candidates covered by the three norm-seven
transformations. Each of the ten classes recurs every twenty-one steps. -/
def covered (j : Nat) := [4,6,7,9,10,11,14,15,19,20].contains (j%21)

private def rows : List Row := [
  ⟨1,1,-1,0,0,0⟩, ⟨3,2,1,0,0,0⟩, ⟨7,5,-1,0,0,0⟩,
  ⟨17,12,1,0,0,0⟩, ⟨41,29,-1,3,1,-3⟩, ⟨1,70,1,0,0,0⟩,
  ⟨43,71,-1,1,2,-13⟩, ⟨87,16,1,1,2,-5⟩, ⟨21,5,-1,0,0,0⟩,
  ⟨31,26,1,1,2,1⟩, ⟨83,57,-1,5,3,1⟩, ⟨1,42,1,3,1,-5⟩,
  ⟨85,43,-1,0,0,0⟩, ⟨73,30,1,0,0,0⟩, ⟨35,5,-1,1,2,-3⟩,
  ⟨45,40,1,5,3,-3⟩, ⟨27,85,-1,0,0,0⟩, ⟨1,14,1,0,0,0⟩,
  ⟨29,15,-1,0,0,0⟩, ⟨59,44,1,1,2,9⟩, ⟨49,5,-1,1,2,11⟩,
  ⟨59,54,1,0,0,0⟩, ⟨69,15,-1,0,0,0⟩, ⟨1,84,1,0,0,0⟩,
  ⟨71,85,-1,0,0,0⟩, ⟨45,58,1,3,1,-3⟩, ⟨63,5,-1,0,0,0⟩,
  ⟨73,68,1,1,2,-13⟩, ⟨13,43,-1,1,2,-5⟩, ⟨1,56,1,0,0,0⟩,
  ⟨15,57,-1,1,2,1⟩, ⟨31,72,1,5,3,1⟩, ⟨77,5,-1,3,1,-5⟩,
  ⟨87,82,1,0,0,0⟩, ⟨55,71,-1,0,0,0⟩, ⟨1,28,1,1,2,-3⟩,
  ⟨57,29,-1,5,3,-3⟩, ⟨17,86,1,0,0,0⟩, ⟨91,5,-1,0,0,0⟩,
  ⟨3,96,1,0,0,0⟩, ⟨97,1,-1,1,2,9⟩, ⟨1,0,1,1,2,11⟩]
private def row (i : Fin 42) := rows[i.val]!

private theorem cycleTable : ∀ i : Fin 42,
    let r := row i
    let t := row (advance i)
    t.u=(r.u+2*r.v)%98 ∧ t.v=(r.u+r.v)%98 ∧ t.s= -r.s := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem frameTable : ∀ i : Fin 42, covered i.val=true →
    let r := row i
    (r.s=1 ∨ r.s= -1) ∧ (r.m*r.m-2*r.k*r.k)^2=49 ∧
    (zz r.m r.k r.u r.v-r.c)%98=0 ∧ validMargins r.m r.k r.s r.c=true := by decide

private def Cong (a b : Int) := a%98=b%98
private theorem addC {a b c d : Int} (h : Cong a b) (g : Cong c d) : Cong (a+c) (b+d) := by
  unfold Cong at *
  rw [Int.add_emod a c,Int.add_emod b d,h,g]
private theorem mulC {a b c d : Int} (h : Cong a b) (g : Cong c d) : Cong (a*c) (b*d) := by
  unfold Cong at *
  rw [Int.mul_emod a c,Int.mul_emod b d,h,g]
private theorem subC {a b c d : Int} (h : Cong a b) (g : Cong c d) : Cong (a-c) (b-d) := by
  unfold Cong at *
  rw [Int.sub_emod a c,Int.sub_emod b d,h,g]
private theorem sqC {a b : Int} (h : Cong a b) : Cong (a^2) (b^2) := by
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using mulC h h

private theorem states (j : Nat) :
    let (u,v) := pell j
    let r := row (index j)
    Cong u r.u ∧ Cong v r.v ∧ u*u-2*v*v=r.s := by
  induction j with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨u,v,eq⟩ : ∃ u v, pell j=(u,v) := ⟨_,_,rfl⟩
    rw [eq] at ih
    obtain ⟨eu,ev,es⟩ := ih
    rw [pell,eq,index_succ]
    have tab := cycleTable (index j)
    obtain ⟨tu,tv,ts⟩ := tab
    dsimp only []
    rw [tu,tv,ts]
    refine ⟨?_,?_,?_⟩
    · have e := addC eu (mulC (show Cong 2 2 from rfl) ev)
      unfold Cong at *
      rwa [Int.emod_emod]
    · have e := addC eu ev
      unfold Cong at *
      rwa [Int.emod_emod]
    · grind

private theorem cone (j : Nat) :
    let (u,v) := pell (j+2)
    0≤5*u-7*v ∧ 0≤17*v-12*u ∧ 0<(5*u-7*v)+(17*v-12*u) := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨u,v,eq⟩ : ∃ u v, pell (j+2)=(u,v) := ⟨_,_,rfl⟩
    rw [eq] at ih
    rw [show j+1+2=(j+2)+1 by omega,pell,eq]
    dsimp only [] at *
    omega

/-- Infinitely many of the previously possible exceptions satisfy the strict
three-term square-product inequality, in ten of the 21 Pell index classes. -/
theorem periodic_boundaries (j : Nat) (chosen : covered j=true) : Good 2 (boundary j) := by
  have two : 2≤j := by
    apply Classical.byContradiction
    intro bad
    have small : j=0 ∨ j=1 := by omega
    rcases small with rfl|rfl <;> change false=true at chosen <;> contradiction
  obtain ⟨u,v,eq⟩ : ∃ u v, pell j=(u,v) := ⟨_,_,rfl⟩
  let r := row (index j)
  have hc : covered (index j).val=true := by
    have same : (j%42)%21=j%21 := by omega
    simpa only [covered,index,same] using chosen
  have ⟨sg,se,rr,mm⟩ := frameTable (index j) hc
  have state := states j
  rw [eq] at state
  obtain ⟨ur,vr,nr⟩ := state
  change u*u-2*v*v=r.s at nr
  change r.s=1 ∨ r.s= -1 at sg
  let x := 5*u-7*v
  let y := 17*v-12*u
  have cv := cone (j-2)
  rw [Nat.sub_add_cancel two,eq] at cv
  have ux : uf.val x y=u := by dsimp [uf,Lin.val,x,y];omega
  have vy : vf.val x y=v := by dsimp [vf,Lin.val,x,y];omega
  apply template (x:=x) (y:=y) (m:=r.m) (k:=r.k) (s:=r.s) (c:=r.c) cv.1 cv.2.1 cv.2.2
  · rw [ux,vy];grind
  · rcases sg with h|h <;> rw [h] <;> decide
  · change (r.m*r.m-2*r.k*r.k)^2=49 at se;grind
  · rw [ux,vy]
    have Gc := addC (mulC (show Cong (r.m-2*r.k) _ from rfl) ur)
      (mulC (show Cong (2*(r.m-r.k)) _ from rfl) vr)
    have Hc := addC (mulC (show Cong (r.m-r.k) _ from rfl) ur)
      (mulC (show Cong (r.m-2*r.k) _ from rfl) vr)
    have zc := subC (addC (sqC Gc) (mulC (show Cong 2 2 from rfl) (sqC Hc)))
      (show Cong r.c r.c from rfl)
    exact zc.trans rr
  · rw [ux,vy]
    unfold boundary
    rw [eq]
    change u^2+2*v^2+2*u*v = 2*(min (u*u) (2*v*v)+u*v)+1
    rcases sg with h|h <;> rw [h] at nr
    · rw [Int.min_eq_right (by omega)];grind
    · rw [Int.min_eq_left (by omega)];grind
  · exact mm

/-- Every failure in square class two has an index in the remaining eleven
classes. The index refers to (1+√2)^(j+1), starting with a₀=2. -/
theorem remaining_indices (a : Nat) (pos : 0<a) (fails : ¬Good 2 a) :
    ∃ j : Nat, (a:Int)=boundary j ∧
      [0,1,2,3,5,8,12,13,16,17,18].contains (j%21)=true := by
  rcases only_boundaries a pos with yes | ⟨j,eq⟩
  · exact False.elim (fails yes)
  refine ⟨j,eq,?_⟩
  have no : covered j=false := by
    cases h : covered j with
    | false => rfl
    | true => rw [eq] at fails;exact False.elim (fails (periodic_boundaries j h))
  have complement : ∀ i : Fin 21, covered i.val=false →
      [0,1,2,3,5,8,12,13,16,17,18].contains i.val=true := by decide
  apply complement ⟨j%21,Nat.mod_lt _ (by decide)⟩
  simpa only [covered,Nat.mod_mod] using no

end A305709Periods
