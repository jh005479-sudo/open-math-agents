import research.A305709Pell

/-!
# All square-product triple windows of squarefree part three

For every a>0 two integers x<y exist strictly between 3a² and 3(a+1)²
such that 3a²xy is square. This removes the entire squarefree-part-three
case of Peter Kagey's conjecture A305709, including the large a missed
by the nearest-square argument. The two Pell orbits used have norms
+1 and −2. Their closed and open windows interlock.
https://oeis.org/A305709
-/
namespace A305709CoreThree
open A305709Pell

/-- When the multiplier interval has length greater than one, the first
integer above its left endpoint gives two admissible natural witnesses. -/
private theorem scale {p a L H u v : Int} (pp : 0 < p) (lpos : 0 < L) (lt : L < H)
    (prod : L*H = p*(u*v)^2)
    (gap : (p*a^2+L)*H < p*(a+1)^2*L) : Good p a := by
  let n := p*a^2
  let q := n/L+1
  have npos : 0≤n := Int.mul_nonneg (by omega) (Int.sq_nonneg _)
  have rpos := Int.emod_nonneg n (show L≠0 by omega)
  have rlt := Int.emod_lt_of_pos n lpos
  have div := Int.emod_add_mul_ediv n L
  have bounds : n<q*L ∧ q*L ≤ n+L := by dsimp [q];grind
  have pq : 0<q := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonpos_of_nonpos_of_nonneg (show q≤0 by omega) (show 0≤L by omega)
    omega
  have upper := Int.mul_le_mul_of_nonneg_right bounds.2 (show 0≤H by omega)
  have high : q*H < p*(a+1)^2 := by
    apply Int.lt_of_mul_lt_mul_right (a:=L)
    · calc q*H*L = q*L*H := by ac_rfl
           _ < p*(a+1)^2*L := Int.lt_of_le_of_lt upper gap
    · omega
  exact ⟨q*L,q*H,p*a*q*u*v,bounds.1,Int.mul_lt_mul_of_pos_left lt pq,high,by
    calc p*a^2*(q*L)*(q*H) = p*a^2*q^2*(L*H) := by grind
         _ = (p*a*q*u*v)^2 := by rw [prod];grind⟩

/-- Writing D=H−L turns a lower bound on the interval length into a single
squared-distance test. The lemma applies to any squarefree part p. -/
theorem window_test {p a L H D u v : Int} (pp : 0<p) (lp : 0<L) (dp : 0<D)
    (diff : H=L+D) (prod : L*H=p*(u*v)^2)
    (inside : (D*a-L)^2 < (p-D)*(u*v)^2) : Good p a := by
  have identity : D*(p*(a+1)^2*L-(p*a^2+L)*H) =
      p*((p-D)*(u*v)^2 - (D*a-L)^2) := by
    calc _ = (p-D)*(L*H)-p*(D*a-L)^2 := by rw [diff];grind
         _ = _ := by rw [prod];grind
  have pos := Int.mul_pos pp (show 0 < (p-D)*(u*v)^2-(D*a-L)^2 by omega)
  apply scale pp lp (by omega) prod
  apply Classical.byContradiction
  intro h
  have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤D by omega)
    (show p*(a+1)^2*L-(p*a^2+L)*H ≤ 0 by omega)
  omega

private theorem plus_window {u v a : Int} (pu : 0<u) (pv : 0<v) (norm : u^2=3*v^2+1)
    (left : 3*v^2-u*v ≤ a) (right : a ≤ 3*v^2+u*v) : Good 3 a := by
  let L := 3*v^2
  have Lpos : 0<L := by dsimp [L]; have := Int.mul_pos pv pv;grind
  apply window_test (u:=u) (v:=v) (H:=u^2) (D:=1) (by decide) Lpos (by decide) norm
  · dsimp [L];grind
  · have rect := Int.mul_nonneg (show 0≤a-(L-u*v) by dsimp [L];omega)
      (show 0≤L+u*v-a by dsimp [L];omega)
    have t := Int.mul_pos pu pv
    have sq := Int.mul_pos t t
    grind

private theorem minus_window {u v a : Int} (pu : 0<u) (_pv : 0<v) (norm : 3*v^2=u^2+2)
    (left : u^2-u*v < 2*a) (right : 2*a < u^2+u*v) : Good 3 a := by
  have Lpos : 0<u^2 := by have := Int.mul_pos pu pu;grind
  apply window_test (u:=u) (v:=v) (H:=3*v^2) (D:=2) (by decide) Lpos (by decide) norm
  · grind
  · have h := Int.mul_pos (show 0<2*a-(u^2-u*v) by omega) (show 0<u^2+u*v-2*a by omega)
    grind

/-- Positive norm-one solutions, starting at (2,1) and multiplying by 2+√3. -/
def orbit : Nat → Int × Int
  | 0 => (2,1)
  | j+1 => let (u,v) := orbit j; (2*u+3*v,u+2*v)

private def leftEnd (u v : Int) := 3*v^2-u*v
private def rightEnd (u v : Int) := 3*v^2+u*v

private theorem orbit_data (j : Nat) :
    let (u,v) := orbit j
    0<u ∧ 0<v ∧ u^2=3*v^2+1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨u,v,h⟩ : ∃ u v, orbit j=(u,v) := ⟨_,_,rfl⟩
    rw [h] at ih
    rw [orbit,h]
    obtain ⟨pu,pv,norm⟩ := ih
    exact ⟨by omega,by omega,by grind⟩

private theorem between {u v a : Int} (pu : 0<u) (pv : 0<v) (norm : u^2=3*v^2+1)
    (left : rightEnd u v < a) (right : a < leftEnd (2*u+3*v) (u+2*v)) : Good 3 a := by
  apply minus_window (u:=u+3*v) (v:=u+v) (by omega) (by omega) (by grind)
  · unfold rightEnd at left;grind
  · unfold leftEnd at right;grind

private def edge (j : Nat) := let (u,v) := orbit j; rightEnd u v

private theorem step_up (j : Nat) : edge j < edge (j+1) := by
  obtain ⟨u,v,h⟩ : ∃ u v, orbit j=(u,v) := ⟨_,_,rfl⟩
  have d := orbit_data j
  rw [h] at d
  have uv := Int.mul_pos d.1 d.2.1
  have vv := Int.mul_pos d.2.1 d.2.1
  have uu := Int.mul_pos d.1 d.1
  simp only [edge,orbit,h,rightEnd]
  grind

/-- The adjacent pairs of intervals cover every positive parameter a. -/
theorem core_three (a : Nat) (pa : 0 < a) : Good 3 a := by
  have cover (j : Nat) (h : (a:Int) ≤ edge j) : Good 3 a := by
    induction j with
    | zero =>
      apply plus_window (u:=2) (v:=1) (by decide) (by decide) (by decide) _ h
      change (1:Int) ≤ a;omega
    | succ j ih =>
      by_cases old : (a:Int) ≤ edge j
      · exact ih old
      obtain ⟨u,v,hp⟩ : ∃ u v, orbit j=(u,v) := ⟨_,_,rfl⟩
      have d := orbit_data j
      rw [hp] at d
      have e := orbit_data (j+1)
      simp only [orbit,hp] at e
      simp only [edge,orbit,hp] at old h
      by_cases left : leftEnd (2*u+3*v) (u+2*v) ≤ a
      · exact plus_window e.1 e.2.1 e.2.2 left h
      · exact between d.1 d.2.1 d.2.2 (by omega) (by omega)
  have bound (j : Nat) : (j:Int) ≤ edge j := by
    induction j with
    | zero => decide
    | succ j ih => have := step_up j;omega
  exact cover a (bound a)

theorem natural_core_three (a : Nat) (ha : 0 < a) :
    ∃ x y z : Nat, 3*a^2 < x ∧ x < y ∧ y < 3*(a+1)^2 ∧ 3*a^2*x*y=z^2 :=
  natural_witnesses (core_three a ha)

end A305709CoreThree
