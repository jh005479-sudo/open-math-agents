import research.A305709Periods

/-!
# Pell multiplier certificates for the square-product problem A305709

The quadratic identities and positive-coefficient test generalize the norm-seven
construction in A305709Periods. The square of the norm is a parameter here.
Indices begin at zero, so the Pell pair at j is (1+√2)^(j+1).
The period lengths 15 and 68 were observed in desk note #845875 by
@perturbedmuffin. This file proves the indicated classes for all j.
See A305709NormFamilies.md for the statement and proof outline.
-/
namespace A305709NormFamilies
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

private def validMargins (D m k s c : Int) : Bool :=
  [false,true].all fun second => [(-1:Int),1].all fun sign =>
    positive (Quad.combine (2*D) area sign (err m k s c second))

private theorem between {A a T q e D : Int} (hD : 0<D) (aEq : A=2*a+1)
    (identity : (2*D)*q*T=D*(A^2+1)+e) (low : 0<(2*D)*A+e) (high : 0<(2*D)*A-e) :
    2*a^2 < q*T ∧ q*T < 2*(a+1)^2  := by
  subst A
  have left : (2*D)*(q*T-2*a^2) = (2*D)*(2*a+1)+e := by grind
  have right : (2*D)*(2*(a+1)^2-q*T) = (2*D)*(2*a+1)-e := by grind
  have p : 0 < 2*D := by omega
  have l : 0 < (2*D)*(q*T-2*a^2) := left.symm ▸ low
  have r : 0 < (2*D)*(2*(a+1)^2-q*T) := right.symm ▸ high
  have := Int.pos_of_mul_pos_right l p
  have := Int.pos_of_mul_pos_right r p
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

private theorem frame_identities {U V G H f h s A q c D : Int}
    (unit : s*s=1) (normSq : f*f=D) (res : (2*D)*q=G*G+2*H*H-c)
    (nrm : U^2-2*V^2=s*f) (sum : U*H+V*G=f*A) (det : U*H-V*G=s*h) :
    (2*D)*q*U^2=D*(A^2+1)+(s*f*G^2+h*h-D-c*U^2) ∧
    (2*D)*q*(2*V^2)=D*(A^2+1)+(-2*s*f*H^2+h*h-D-2*c*V^2) := by
  have sumSq := congrArg (fun z : Int => z*z) sum
  have detSq := congrArg (fun z : Int => z*z) det
  have fsq : f*A*(f*A)=D*A^2 := by
    calc _ = (f*f)*A^2 := by grind
         _ = _ := by rw [normSq]
  have hsq : s*h*(s*h)=h*h := by
    calc _ = (s*s)*(h*h) := by ac_rfl
         _ = _ := by rw [unit];grind
  change (U*H+V*G)*(U*H+V*G)=_ at sumSq
  change (U*H-V*G)*(U*H-V*G)=_ at detSq
  rw [fsq] at sumSq
  rw [hsq] at detSq
  have expand : D*(A^2+1)=D*A^2+D := by grind
  have scale : -2*s*f= -2*(s*f) := by grind
  rw [res,expand,← sumSq,← detSq,scale,← nrm]
  grind only

private def zz (m k u v : Int) :=
  ((m-2*k)*u+2*(m-k)*v)^2+2*((m-k)*u+(m-2*k)*v)^2

private theorem template {x y m k s c a D : Int} (hD : 0<D) (hx : 0≤x) (hy : 0≤y) (nz : 0<x+y)
    (nrm : (uf.val x y)^2-2*(vf.val x y)^2=s)
    (unit : s*s=1) (normSq : (m*m-2*k*k)*(m*m-2*k*k)=D)
    (residue : (zz m k (uf.val x y) (vf.val x y)-c)%(2*D)=0)
    (aEq : (uf.val x y)^2+2*(vf.val x y)^2+2*uf.val x y*vf.val x y=2*a+1)
    (margins : validMargins D m k s c=true) : Good 2 a := by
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
  let q := (zz m k u v-c)/(2*D)
  have div := Int.emod_add_mul_ediv (zz m k u v-c) (2*D)
  change (zz m k u v-c)%(2*D)=0 at residue
  rw [residue] at div
  have res : (2*D)*q=G*G+2*H*H-c := by
    change (2*D)*((zz m k u v-c)/(2*D))=_
    rw [Int.zero_add] at div
    rw [div,ZZ]
  have ids := frame_identities unit normSq res vals.1 vals.2.1 vals.2.2
  have Av : area.val x y=A := by
    simp only [area,qvalue,tvalue,A,u,v];grind
  have Nv : norm.val x y=s := by
    simp only [norm,qvalue,tvalue]
    change 1*(u*u)+ -2*(v*v)=s
    grind
  have one : ((h*h-f*f)*s)*s=h*h-D := by
    calc _ = (h*h-f*f)*(s*s) := by ac_rfl
         _ = _ := by rw [unit,show f*f=D from normSq];grind
  have E1 : (err m k s c false).val x y=s*f*G^2+h*h-D-c*U^2 := by
    simp only [err,Bool.false_eq_true,if_false,qvalue,tvalue,Nv]
    change 1*(s*f*(G*G)+ -c*(U*U))+((h*h-f*f)*s)*s=_
    rw [one];grind
  have E2 : (err m k s c true).val x y= -2*s*f*H^2+h*h-D-2*c*V^2 := by
    simp only [err,if_true,qvalue,tvalue,Nv]
    change 1*(-2*s*f*(H*H)+ -2*c*(V*V))+((h*h-f*f)*s)*s=_
    rw [one];grind
  have safe (b : Bool) (t : Int) (sgn : t= -1 ∨ t=1) :
      0<(2*D)*A+t*(err m k s c b).val x y := by
    have hm : positive (Quad.combine (2*D) area t (err m k s c b))=true := by
      simp only [validMargins,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at margins
      obtain ⟨⟨a₁,a₂⟩,b₁,b₂⟩ := margins
      cases b <;> rcases sgn with rfl|rfl <;> assumption
    have hpos := positive_at hm hx hy nz
    rwa [qvalue,Av] at hpos
  have bounds (b : Bool) : 0<(2*D)*A+(err m k s c b).val x y ∧
      0<(2*D)*A-(err m k s c b).val x y := by
    have lo := safe b 1 (Or.inr rfl)
    have hi := safe b (-1) (Or.inl rfl)
    omega
  have b1 := bounds false
  have b2 := bounds true
  rw [E1] at b1
  rw [E2] at b2
  have neq : U^2≠2*V^2 := by
    intro eq
    have diff := vals.1
    rw [eq,Int.sub_self] at diff
    have nzs : s≠0 := by intro es;rw [es] at unit;contradiction
    have nzf : f≠0 := by intro ef;change f*f=D at normSq;rw [ef,Int.zero_mul] at normSq;omega
    exact (Int.mul_ne_zero nzs nzf) diff.symm
  exact from_pair (between hD aEq ids.1 b1.1 b1.2) (between hD aEq ids.2 b2.1 b2.2) neq

private structure Row where
  u : Int
  v : Int
  s : Int
  m : Int
  k : Int
  c : Int
deriving Inhabited


private def index (P : Nat) [NeZero P] (j : Nat) : Fin P := ⟨j%P,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne P))⟩
private def advance {P : Nat} [NeZero P] (i : Fin P) := index P (i.val+1)
private theorem index_succ (P j : Nat) [NeZero P] : index P (j+1)=advance (index P j) := by
  apply Fin.ext
  change (j+1)%P=(j%P+1)%P
  exact (Nat.mod_add_mod j P 1).symm

private structure Certificate (D : Int) (P : Nat) [NeZero P] where
  row : Fin P → Row
  useRow : Fin P → Bool
  initial : let r:=row (index P 0); r.u=1 ∧ r.v=1 ∧ r.s= -1
  step_ok : ∀ i : Fin P, let r:=row i; let t:=row (advance i)
                          t.u=(r.u+2*r.v)%(2*D) ∧ t.v=(r.u+r.v)%(2*D) ∧ t.s= -r.s
  margins_ok : ∀ i : Fin P, useRow i=true → let r:=row i
                 (r.s=1 ∨ r.s= -1) ∧ (r.m*r.m-2*r.k*r.k)^2=D ∧
                 (zz r.m r.k r.u r.v-r.c)%(2*D)=0 ∧ validMargins D r.m r.k r.s r.c=true

private def Cong (D a b : Int) := a%(2*D)=b%(2*D)
private theorem addC {D a b c d : Int} (h : Cong D a b) (g : Cong D c d) : Cong D (a+c) (b+d) := by
  unfold Cong at *
  rw [Int.add_emod a c,Int.add_emod b d,h,g]
private theorem mulC {D a b c d : Int} (h : Cong D a b) (g : Cong D c d) : Cong D (a*c) (b*d) := by
  unfold Cong at *
  rw [Int.mul_emod a c,Int.mul_emod b d,h,g]
private theorem subC {D a b c d : Int} (h : Cong D a b) (g : Cong D c d) : Cong D (a-c) (b-d) := by
  unfold Cong at *
  rw [Int.sub_emod a c,Int.sub_emod b d,h,g]
private theorem sqC {D a b : Int} (h : Cong D a b) : Cong D (a^2) (b^2) := by
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using mulC h h

private theorem states {D : Int} {P : Nat} [NeZero P] (cert : Certificate D P) (j : Nat) :
    let (u,v) := pell j
    let r := cert.row (index P j)
    Cong D u r.u ∧ Cong D v r.v ∧ u*u-2*v*v=r.s := by
  induction j with
  | zero =>
    have ini:=cert.initial
    obtain ⟨hu,hv,hs⟩:=ini
    change Cong D 1 _ ∧ Cong D 1 _ ∧ -1=_
    rw [hu,hv,hs]
    exact ⟨rfl,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨u,v,eq⟩ : ∃ u v, pell j=(u,v) := ⟨_,_,rfl⟩
    rw [eq] at ih
    obtain ⟨eu,ev,es⟩ := ih
    rw [pell,eq,index_succ]
    have tab := cert.step_ok (index P j)
    obtain ⟨tu,tv,ts⟩ := tab
    dsimp only []
    rw [tu,tv,ts]
    refine ⟨?_,?_,?_⟩
    · have e := addC eu (mulC (show Cong D 2 2 from rfl) ev)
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

private theorem certified {D : Int} {P : Nat} [NeZero P] (hD : 0<D)
    (cert : Certificate D P) (j : Nat) (two : 2≤j) (chosen : cert.useRow (index P j)=true) :
    Good 2 (boundary j) := by
  obtain ⟨u,v,eq⟩ : ∃ u v, pell j=(u,v) := ⟨_,_,rfl⟩
  let r := cert.row (index P j)
  have ⟨sg,se,rr,mm⟩ := cert.margins_ok (index P j) chosen
  have state := states cert j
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
  apply template hD (x:=x) (y:=y) (m:=r.m) (k:=r.k) (s:=r.s) (c:=r.c) cv.1 cv.2.1 cv.2.2
  · rw [ux,vy];grind
  · rcases sg with h|h <;> rw [h] <;> decide
  · change (r.m*r.m-2*r.k*r.k)^2=D at se;grind
  · rw [ux,vy]
    have Gc := addC (mulC (show Cong D (r.m-2*r.k) _ from rfl) ur)
      (mulC (show Cong D (2*(r.m-r.k)) _ from rfl) vr)
    have Hc := addC (mulC (show Cong D (r.m-r.k) _ from rfl) ur)
      (mulC (show Cong D (r.m-2*r.k) _ from rfl) vr)
    have zc := subC (addC (sqC Gc) (mulC (show Cong D 2 2 from rfl) (sqC Hc)))
      (show Cong D r.c r.c from rfl)
    exact zc.trans rr
  · rw [ux,vy]
    unfold boundary
    rw [eq]
    change u^2+2*v^2+2*u*v = 2*(min (u*u) (2*v*v)+u*v)+1
    rcases sg with h|h <;> rw [h] at nr
    · rw [Int.min_eq_right (by omega)];grind
    · rw [Int.min_eq_left (by omega)];grind
  · exact mm


/-- Zero-based Pell indices certified using multipliers of absolute norm 31. -/
def covered31 (j : Nat) : Bool := [5, 6, 7, 13, 14].contains (j%15)

private def rows31 : Array Row := #[
  ⟨1,1,-1,0,0,0⟩, ⟨3,2,1,0,0,0⟩, ⟨7,5,-1,0,0,0⟩,
  ⟨17,12,1,0,0,0⟩, ⟨41,29,-1,0,0,0⟩, ⟨99,70,1,1,4,49⟩,
  ⟨239,169,-1,1,4,-17⟩, ⟨577,408,1,9,5,-17⟩, ⟨1393,985,-1,0,0,0⟩,
  ⟨1441,456,1,0,0,0⟩, ⟨431,1897,-1,0,0,0⟩, ⟨381,406,1,0,0,0⟩,
  ⟨1193,787,-1,0,0,0⟩, ⟨845,58,1,1,4,33⟩, ⟨961,903,-1,7,3,33⟩,
  ⟨845,1864,1,0,0,0⟩, ⟨729,787,-1,0,0,0⟩, ⟨381,1516,1,0,0,0⟩,
  ⟨1491,1897,-1,0,0,0⟩, ⟨1441,1466,1,0,0,0⟩, ⟨529,985,-1,1,4,49⟩,
  ⟨577,1514,1,1,4,-17⟩, ⟨1683,169,-1,9,5,-17⟩, ⟨99,1852,1,0,0,0⟩,
  ⟨1881,29,-1,0,0,0⟩, ⟨17,1910,1,0,0,0⟩, ⟨1915,5,-1,0,0,0⟩,
  ⟨3,1920,1,0,0,0⟩, ⟨1921,1,-1,1,4,33⟩, ⟨1,0,1,7,3,33⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def cert31 : Certificate 961 30 where
  row i := rows31[i.val]!
  useRow i := covered31 i.val
  initial := by decide +kernel
  step_ok := by decide +kernel
  margins_ok := by decide +kernel

theorem norm31_boundaries (j : Nat) (two : 2≤j) (h : covered31 j=true) : Good 2 (boundary j) := by
  apply certified (by decide : (0:Int)<961) cert31 j two
  change covered31 (j%30)=true
  have e : (j%30)%15=j%15 := by omega
  simpa only [covered31,e] using h

/-- Zero-based Pell indices certified using multipliers of absolute norm 17. -/
def covered17 (j : Nat) : Bool := [6, 8, 12, 14, 15, 24, 25, 41, 51, 52, 53, 56, 57, 59, 66, 67].contains (j%68)

private def rows17 : Array Row := #[
  ⟨1,1,-1,0,0,0⟩, ⟨3,2,1,0,0,0⟩, ⟨7,5,-1,0,0,0⟩,
  ⟨17,12,1,0,0,0⟩, ⟨41,29,-1,0,0,0⟩, ⟨99,70,1,0,0,0⟩,
  ⟨239,169,-1,1,3,-15⟩, ⟨577,408,1,0,0,0⟩, ⟨237,407,-1,5,2,13⟩,
  ⟨473,66,1,0,0,0⟩, ⟨27,539,-1,0,0,0⟩, ⟨527,566,1,0,0,0⟩,
  ⟨503,515,-1,5,2,21⟩, ⟨377,440,1,0,0,0⟩, ⟨101,239,-1,5,2,-1⟩,
  ⟨1,340,1,9,7,-1⟩, ⟨103,341,-1,0,0,0⟩, ⟨207,444,1,0,0,0⟩,
  ⟨517,73,-1,0,0,0⟩, ⟨85,12,1,0,0,0⟩, ⟨109,97,-1,0,0,0⟩,
  ⟨303,206,1,0,0,0⟩, ⟨137,509,-1,0,0,0⟩, ⟨577,68,1,0,0,0⟩,
  ⟨135,67,-1,1,3,9⟩, ⟨269,202,1,7,4,9⟩, ⟨95,471,-1,0,0,0⟩,
  ⟨459,566,1,0,0,0⟩, ⟨435,447,-1,0,0,0⟩, ⟨173,304,1,0,0,0⟩,
  ⟨203,477,-1,0,0,0⟩, ⟨1,102,1,0,0,0⟩, ⟨205,103,-1,0,0,0⟩,
  ⟨411,308,1,0,0,0⟩, ⟨449,141,-1,0,0,0⟩, ⟨153,12,1,0,0,0⟩,
  ⟨177,165,-1,0,0,0⟩, ⟨507,342,1,0,0,0⟩, ⟨35,271,-1,0,0,0⟩,
  ⟨577,306,1,0,0,0⟩, ⟨33,305,-1,0,0,0⟩, ⟨65,338,1,5,2,-9⟩,
  ⟨163,403,-1,0,0,0⟩, ⟨391,566,1,0,0,0⟩, ⟨367,379,-1,0,0,0⟩,
  ⟨547,168,1,0,0,0⟩, ⟨305,137,-1,0,0,0⟩, ⟨1,442,1,0,0,0⟩,
  ⟨307,443,-1,0,0,0⟩, ⟨37,172,1,0,0,0⟩, ⟨381,209,-1,0,0,0⟩,
  ⟨221,12,1,1,3,1⟩, ⟨245,233,-1,7,4,1⟩, ⟨133,478,1,1,3,-21⟩,
  ⟨511,33,-1,0,0,0⟩, ⟨577,544,1,0,0,0⟩, ⟨509,543,-1,1,3,-25⟩,
  ⟨439,474,1,1,3,-13⟩, ⟨231,335,-1,0,0,0⟩, ⟨323,566,1,5,2,15⟩,
  ⟨299,311,-1,0,0,0⟩, ⟨343,32,1,0,0,0⟩, ⟨407,375,-1,0,0,0⟩,
  ⟨1,204,1,0,0,0⟩, ⟨409,205,-1,0,0,0⟩, ⟨241,36,1,0,0,0⟩,
  ⟨313,277,-1,1,3,-19⟩, ⟨289,12,1,1,3,-33⟩, ⟨313,301,-1,0,0,0⟩,
  ⟨337,36,1,0,0,0⟩, ⟨409,373,-1,0,0,0⟩, ⟨577,204,1,0,0,0⟩,
  ⟨407,203,-1,0,0,0⟩, ⟨235,32,1,0,0,0⟩, ⟨299,267,-1,1,3,15⟩,
  ⟨255,566,1,0,0,0⟩, ⟨231,243,-1,5,2,-13⟩, ⟨139,474,1,0,0,0⟩,
  ⟨509,35,-1,0,0,0⟩, ⟨1,544,1,0,0,0⟩, ⟨511,545,-1,5,2,-21⟩,
  ⟨445,478,1,0,0,0⟩, ⟨245,345,-1,5,2,1⟩, ⟨357,12,1,9,7,1⟩,
  ⟨381,369,-1,0,0,0⟩, ⟨541,172,1,0,0,0⟩, ⟨307,135,-1,0,0,0⟩,
  ⟨577,442,1,0,0,0⟩, ⟨305,441,-1,0,0,0⟩, ⟨31,168,1,0,0,0⟩,
  ⟨367,199,-1,0,0,0⟩, ⟨187,566,1,0,0,0⟩, ⟨163,175,-1,1,3,-9⟩,
  ⟨513,338,1,7,4,-9⟩, ⟨33,273,-1,0,0,0⟩, ⟨1,306,1,0,0,0⟩,
  ⟨35,307,-1,0,0,0⟩, ⟨71,342,1,0,0,0⟩, ⟨177,413,-1,0,0,0⟩,
  ⟨425,12,1,0,0,0⟩, ⟨449,437,-1,0,0,0⟩, ⟨167,308,1,0,0,0⟩,
  ⟨205,475,-1,0,0,0⟩, ⟨577,102,1,0,0,0⟩, ⟨203,101,-1,0,0,0⟩,
  ⟨405,304,1,0,0,0⟩, ⟨435,131,-1,0,0,0⟩, ⟨119,566,1,0,0,0⟩,
  ⟨95,107,-1,0,0,0⟩, ⟨309,202,1,5,2,9⟩, ⟨135,511,-1,0,0,0⟩,
  ⟨1,68,1,0,0,0⟩, ⟨137,69,-1,0,0,0⟩, ⟨275,206,1,0,0,0⟩,
  ⟨109,481,-1,0,0,0⟩, ⟨493,12,1,0,0,0⟩, ⟨517,505,-1,0,0,0⟩,
  ⟨371,444,1,0,0,0⟩, ⟨103,237,-1,0,0,0⟩, ⟨577,340,1,1,3,-1⟩,
  ⟨101,339,-1,7,4,-1⟩, ⟨201,440,1,1,3,21⟩, ⟨503,63,-1,0,0,0⟩,
  ⟨51,566,1,0,0,0⟩, ⟨27,39,-1,1,3,25⟩, ⟨105,66,1,1,3,13⟩,
  ⟨237,171,-1,0,0,0⟩, ⟨1,408,1,5,2,-15⟩, ⟨239,409,-1,0,0,0⟩,
  ⟨479,70,1,0,0,0⟩, ⟨41,549,-1,0,0,0⟩, ⟨561,12,1,0,0,0⟩,
  ⟨7,573,-1,0,0,0⟩, ⟨575,2,1,0,0,0⟩, ⟨1,577,-1,1,3,19⟩,
  ⟨577,0,1,1,3,33⟩, ⟨577,577,-1,0,0,0⟩, ⟨575,576,1,0,0,0⟩,
  ⟨571,573,-1,0,0,0⟩, ⟨561,566,1,0,0,0⟩, ⟨537,549,-1,0,0,0⟩,
  ⟨479,508,1,0,0,0⟩, ⟨339,409,-1,1,3,-15⟩, ⟨1,170,1,0,0,0⟩,
  ⟨341,171,-1,5,2,13⟩, ⟨105,512,1,0,0,0⟩, ⟨551,39,-1,0,0,0⟩,
  ⟨51,12,1,0,0,0⟩, ⟨75,63,-1,5,2,21⟩, ⟨201,138,1,0,0,0⟩,
  ⟨477,339,-1,5,2,-1⟩, ⟨577,238,1,9,7,-1⟩, ⟨475,237,-1,0,0,0⟩,
  ⟨371,134,1,0,0,0⟩, ⟨61,505,-1,0,0,0⟩, ⟨493,566,1,0,0,0⟩,
  ⟨469,481,-1,0,0,0⟩, ⟨275,372,1,0,0,0⟩, ⟨441,69,-1,0,0,0⟩,
  ⟨1,510,1,0,0,0⟩, ⟨443,511,-1,1,3,9⟩, ⟨309,376,1,7,4,9⟩,
  ⟨483,107,-1,0,0,0⟩, ⟨119,12,1,0,0,0⟩, ⟨143,131,-1,0,0,0⟩,
  ⟨405,274,1,0,0,0⟩, ⟨375,101,-1,0,0,0⟩, ⟨577,476,1,0,0,0⟩,
  ⟨373,475,-1,0,0,0⟩, ⟨167,270,1,0,0,0⟩, ⟨129,437,-1,0,0,0⟩,
  ⟨425,566,1,0,0,0⟩, ⟨401,413,-1,0,0,0⟩, ⟨71,236,1,0,0,0⟩,
  ⟨543,307,-1,0,0,0⟩, ⟨1,272,1,0,0,0⟩, ⟨545,273,-1,0,0,0⟩,
  ⟨513,240,1,5,2,-9⟩, ⟨415,175,-1,0,0,0⟩, ⟨187,12,1,0,0,0⟩,
  ⟨211,199,-1,0,0,0⟩, ⟨31,410,1,0,0,0⟩, ⟨273,441,-1,0,0,0⟩,
  ⟨577,136,1,0,0,0⟩, ⟨271,135,-1,0,0,0⟩, ⟨541,406,1,0,0,0⟩,
  ⟨197,369,-1,0,0,0⟩, ⟨357,566,1,1,3,1⟩, ⟨333,345,-1,7,4,1⟩,
  ⟨445,100,1,1,3,-21⟩, ⟨67,545,-1,0,0,0⟩, ⟨1,34,1,0,0,0⟩,
  ⟨69,35,-1,1,3,-25⟩, ⟨139,104,1,1,3,-13⟩, ⟨347,243,-1,0,0,0⟩,
  ⟨255,12,1,5,2,15⟩, ⟨279,267,-1,0,0,0⟩, ⟨235,546,1,0,0,0⟩,
  ⟨171,203,-1,0,0,0⟩, ⟨577,374,1,0,0,0⟩, ⟨169,373,-1,0,0,0⟩,
  ⟨337,542,1,0,0,0⟩, ⟨265,301,-1,1,3,-19⟩, ⟨289,566,1,1,3,-33⟩,
  ⟨265,277,-1,0,0,0⟩, ⟨241,542,1,0,0,0⟩, ⟨169,205,-1,0,0,0⟩,
  ⟨1,374,1,0,0,0⟩, ⟨171,375,-1,0,0,0⟩, ⟨343,546,1,0,0,0⟩,
  ⟨279,311,-1,1,3,15⟩, ⟨323,12,1,0,0,0⟩, ⟨347,335,-1,5,2,-13⟩,
  ⟨439,104,1,0,0,0⟩, ⟨69,543,-1,0,0,0⟩, ⟨577,34,1,0,0,0⟩,
  ⟨67,33,-1,5,2,-21⟩, ⟨133,100,1,0,0,0⟩, ⟨333,233,-1,5,2,1⟩,
  ⟨221,566,1,9,7,1⟩, ⟨197,209,-1,0,0,0⟩, ⟨37,406,1,0,0,0⟩,
  ⟨271,443,-1,0,0,0⟩, ⟨1,136,1,0,0,0⟩, ⟨273,137,-1,0,0,0⟩,
  ⟨547,410,1,0,0,0⟩, ⟨211,379,-1,0,0,0⟩, ⟨391,12,1,0,0,0⟩,
  ⟨415,403,-1,1,3,-9⟩, ⟨65,240,1,7,4,-9⟩, ⟨545,305,-1,0,0,0⟩,
  ⟨577,272,1,0,0,0⟩, ⟨543,271,-1,0,0,0⟩, ⟨507,236,1,0,0,0⟩,
  ⟨401,165,-1,0,0,0⟩, ⟨153,566,1,0,0,0⟩, ⟨129,141,-1,0,0,0⟩,
  ⟨411,270,1,0,0,0⟩, ⟨373,103,-1,0,0,0⟩, ⟨1,476,1,0,0,0⟩,
  ⟨375,477,-1,0,0,0⟩, ⟨173,274,1,0,0,0⟩, ⟨143,447,-1,0,0,0⟩,
  ⟨459,12,1,0,0,0⟩, ⟨483,471,-1,0,0,0⟩, ⟨269,376,1,5,2,9⟩,
  ⟨443,67,-1,0,0,0⟩, ⟨577,510,1,0,0,0⟩, ⟨441,509,-1,0,0,0⟩,
  ⟨303,372,1,0,0,0⟩, ⟨469,97,-1,0,0,0⟩, ⟨85,566,1,0,0,0⟩,
  ⟨61,73,-1,0,0,0⟩, ⟨207,134,1,0,0,0⟩, ⟨475,341,-1,0,0,0⟩,
  ⟨1,238,1,1,3,-1⟩, ⟨477,239,-1,7,4,-1⟩, ⟨377,138,1,1,3,21⟩,
  ⟨75,515,-1,0,0,0⟩, ⟨527,12,1,0,0,0⟩, ⟨551,539,-1,1,3,25⟩,
  ⟨473,512,1,1,3,13⟩, ⟨341,407,-1,0,0,0⟩, ⟨577,170,1,5,2,-15⟩,
  ⟨339,169,-1,0,0,0⟩, ⟨99,508,1,0,0,0⟩, ⟨537,29,-1,0,0,0⟩,
  ⟨17,566,1,0,0,0⟩, ⟨571,5,-1,0,0,0⟩, ⟨3,576,1,0,0,0⟩,
  ⟨577,1,-1,1,3,19⟩, ⟨1,0,1,1,3,33⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def cert17 : Certificate 289 272 where
  row i := rows17[i.val]!
  useRow i := covered17 i.val
  initial := by decide +kernel
  step_ok := by decide +kernel
  margins_ok := by decide +kernel

theorem norm17_boundaries (j : Nat) (two : 2≤j) (h : covered17 j=true) : Good 2 (boundary j) := by
  apply certified (by decide : (0:Int)<289) cert17 j two
  change covered17 (j%272)=true
  have e : (j%272)%68=j%68 := by omega
  simpa only [covered17,e] using h
/-- Union of the norm-seven, norm-31 and norm-17 sufficient conditions. -/
def covered (j : Nat) : Bool :=
  A305709Periods.covered j || covered31 j || covered17 j

/-- Each covered index gives two strictly interior factors whose product
with 2a² is a square. The index j starts at zero. -/
theorem covered_boundaries (j : Nat) (h : covered j = true) : Good 2 (boundary j) := by
  have two : 2 ≤ j := by
    apply Classical.byContradiction
    intro small
    have e : j = 0 ∨ j = 1 := by omega
    rcases e with rfl | rfl <;> change false = true at h <;> contradiction
  simp only [covered,Bool.or_eq_true] at h
  rcases h with (old | norm31) | norm17
  · exact A305709Periods.periodic_boundaries j old
  · exact norm31_boundaries j two norm31
  · exact norm17_boundaries j two norm17

/-- The classification can be read as a necessary condition for exceptions
to the strict square-product inequality in squarefree class two. -/
theorem remaining_indices (a : Nat) (pos : 0 < a) (fails : ¬Good 2 a) :
    ∃ j : Nat, (a : Int) = boundary j ∧ covered j = false := by
  rcases only_boundaries a pos with yes | ⟨j, eq⟩
  · exact False.elim (fails yes)
  refine ⟨j, eq, ?_⟩
  cases h : covered j with
  | false => rfl
  | true => rw [eq] at fails; exact False.elim (fails (covered_boundaries j h))

theorem covered_period (j : Nat) : covered (j+7140) = covered j := by
  have a : (j+7140)%21 = j%21 := by omega
  have b : (j+7140)%15 = j%15 := by omega
  have c : (j+7140)%68 = j%68 := by omega
  simp only [covered, A305709Periods.covered, covered31, covered17, a, b, c]

/-- Count one complete period, in adjacent blocks of 105 indices. -/
def periodCount (test : Nat → Bool) : Nat :=
  ((List.range 68).map fun b => (List.range 105).countP fun r => test (105*b+r)).sum

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem coverage_count : periodCount covered = 5216 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem additional_count :
    periodCount (fun j => covered j && !A305709Periods.covered j) = 1816 := by decide +kernel
end A305709NormFamilies
