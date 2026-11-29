import Std

/-!
# Pell windows for square-product triples in A305709

For n = 2a² the next integer with the same squarefree part is 2(a+1)².
Write (u,v) for the coefficients of (1+√2)^(j+1), and L for the smaller
of u² and 2v². They differ by 1. A common scalar times these two numbers
gives a pair in the required interval whenever L−uv < a < L+uv.
The next such window begins exactly at L+uv. Thus a failure is possible
only at their endpoints, starting 2, 14, 84, 492, 2870. Endpoints are
candidates; the first two are the known exceptions, and 84 already works.
Source: https://oeis.org/A305709
Existing composite-core reduction: https://github.com/lefttosolve2/open-math-agents/pull/113156
-/
namespace A305709Pell

/-- The two witnesses x,y lie in the open interval with the same-square-class
endpoints. Their positivity makes these integer certificates natural numbers. -/
def Good (p a : Int) : Prop :=
  ∃ x y z : Int, p*a^2 < x ∧ x < y ∧ y < p*(a+1)^2 ∧ p*a^2*x*y = z^2

def pell : Nat → Int × Int
  | 0 => (1,1)
  | j+1 => let (u,v) := pell j; (u+2*v,u+v)

private def low (u v : Int) := min (u*u) (2*v*v)
def boundary (j : Nat) := let (u,v) := pell j; low u v+u*v

private theorem data_at (j : Nat) :
    let (u,v) := pell j
    0<u ∧ 0<v ∧ (u*u+1=2*v*v ∨ u*u=2*v*v+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨u,v,h⟩ : ∃ u v, pell j=(u,v) := ⟨_,_,rfl⟩
    rw [h] at ih
    obtain ⟨pu,pv,eq⟩ := ih
    rw [pell,h]
    dsimp
    refine ⟨by omega,by omega,?_⟩
    rcases eq with eq|eq
    · right; grind
    · left; grind

private theorem next_window {u v : Int} (eq : u*u+1=2*v*v ∨ u*u=2*v*v+1) :
    low (u+2*v) (u+v) - (u+2*v)*(u+v) = low u v + u*v := by
  unfold low
  rcases eq with eq|eq
  · rw [Int.min_eq_right (by grind), Int.min_eq_left (by omega)]
    grind
  · rw [Int.min_eq_left (by grind), Int.min_eq_right (by omega)]
    grind

private theorem endpoints (j : Nat) :
    let (u,v) := pell (j+1)
    low u v - u*v = boundary j := by
  obtain ⟨u,v,h⟩ : ∃ u v, pell j=(u,v) := ⟨_,_,rfl⟩
  have old := data_at j
  rw [h] at old
  simpa only [pell,h,boundary] using next_window old.2.2

theorem growth (j : Nat) : 2*boundary j ≤ boundary (j+1) := by
  obtain ⟨u,v,h⟩ : ∃ u v, pell j=(u,v) := ⟨_,_,rfl⟩
  have old := data_at j
  rw [h] at old
  have base := endpoints j
  simp only [boundary,pell,h] at base ⊢
  have b : low u v ≤ u*u := Int.min_le_left _ _
  have vv := Int.mul_pos old.2.1 old.2.1
  have uv := Int.mul_pos old.1 old.2.1
  grind

/-- An entire open window has explicit witnesses q*L and q*(L+1). -/
private theorem window {a u v : Int} (pu : 0<u) (pv : 0<v)
    (eq : u*u+1=2*v*v ∨ u*u=2*v*v+1)
    (left : low u v - u*v < a) (right : a < low u v + u*v) : Good 2 a := by
  let L := low u v
  have shape : (L=u*u ∧ L+1=2*v*v) ∨ (L=2*v*v ∧ L+1=u*u) := by
    dsimp [L,low]
    rcases eq with eq|eq
    · rw [Int.min_eq_left (by omega)]
      exact Or.inl ⟨rfl,eq⟩
    · rw [Int.min_eq_right (by omega)]
      exact Or.inr ⟨rfl,eq.symm⟩
  have pL : 0<L := by
    rcases shape with h|h
    · rw [h.1]; exact Int.mul_pos pu pu
    · rw [h.1]; exact Int.mul_pos (Int.mul_pos (by decide) pv) pv
  have norm : L*(L+1) = 2*(u*v)^2 := by
    rcases shape with h|h <;> rw [show L*(L+1) = (L+1)*L by ac_rfl,h.2,h.1] <;> grind
  let n := 2*a^2
  let q := n/L+1
  have rpos := Int.emod_nonneg n (show L ≠ 0 by omega)
  have rlt := Int.emod_lt_of_pos n pL
  have div := Int.emod_add_mul_ediv n L
  have bounds : n < q*L ∧ q*L ≤ n+L := by dsimp [q]; grind
  have posn : 0 ≤ n := by dsimp [n]; have := Int.sq_nonneg a; omega
  have posq : 0<q := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonpos_of_nonpos_of_nonneg (show q≤0 by omega) (show 0≤L by omega)
    omega
  have interval := Int.mul_pos (show 0<a-(L-u*v) by dsimp [L];omega)
    (show 0<L+u*v-a by dsimp [L];omega)
  have gap : (n+L)*(L+1) < (2*(a+1)^2)*L := by dsimp [n]; grind
  have qb := Int.mul_le_mul_of_nonneg_right bounds.2 (show 0≤L+1 by omega)
  have high : q*(L+1) < 2*(a+1)^2 := by
    apply Int.lt_of_mul_lt_mul_right (a:=L)
    · calc q*(L+1)*L = q*L*(L+1) := by ac_rfl
           _ < 2*(a+1)^2*L := Int.lt_of_le_of_lt qb gap
    · omega
  exact ⟨q*L,q*(L+1),2*a*q*u*v,bounds.1,by grind,high,by
    calc 2*a^2*(q*L)*(q*(L+1)) = 2*a^2*q^2*(L*(L+1)) := by grind
         _ = (2*a*q*u*v)^2 := by rw [norm]; grind⟩

/-- Outside the explicit Pell sequence, every n=2a² has a three-term
square product (n,x,y) before the next square-class endpoint. -/
theorem only_boundaries (a : Nat) (ha : 0<a) :
    Good 2 a ∨ ∃ j : Nat, (a:Int) = boundary j := by
  have cover (j : Nat) (h : (a:Int) < boundary j) :
      Good 2 a ∨ ∃ i : Nat, (a:Int) = boundary i := by
    induction j with
    | zero =>
      left
      exact window (u:=1) (v:=1) (by decide) (by decide) (by decide) (by
        change (0:Int) < a; omega) h
    | succ j ih =>
      by_cases smaller : (a:Int) < boundary j
      · exact ih smaller
      by_cases exactEdge : (a:Int) = boundary j
      · exact Or.inr ⟨j,exactEdge⟩
      left
      have dj := data_at (j+1)
      have e := endpoints j
      obtain ⟨u,v,hp⟩ : ∃ u v, pell (j+1)=(u,v) := ⟨_,_,rfl⟩
      rw [hp] at dj e
      unfold boundary at h
      rw [hp] at h
      exact window dj.1 dj.2.1 dj.2.2 (by dsimp at e;omega) h
  have beyond (j : Nat) : (j:Int)+1 < boundary j := by
    induction j with
    | zero => decide
    | succ j ih => have := growth j; omega
  exact cover a (by have := beyond a;omega)

/-- A failed core-two window forces 8a(a+1)+1 to be a square. -/
theorem exceptional_square (a : Nat) (ha : 0 < a) (fails : ¬ Good 2 a) :
    ∃ b : Int, 8*(a:Int)*(a+1)+1 = b^2 := by
  obtain ⟨j,hj⟩ := (only_boundaries a ha).resolve_left fails
  obtain ⟨u,v,h⟩ : ∃ u v, pell j=(u,v) := ⟨_,_,rfl⟩
  have data := data_at j
  unfold boundary at hj
  rw [h] at hj data
  change (a:Int) = low u v+u*v at hj
  refine ⟨u*u+2*v*v+4*u*v,?_⟩
  have one : (u*u-2*v*v)^2=1 := by
    rcases data.2.2 with eq|eq
    · rw [show u*u-2*v*v = -1 by omega];decide
    · rw [show u*u-2*v*v = 1 by omega];decide
  have center : 2*(a:Int)+1 = u*u+2*v*v+2*u*v := by
    unfold low at hj
    rcases data.2.2 with eq|eq
    · rw [Int.min_eq_left (by omega)] at hj;grind
    · rw [Int.min_eq_right (by omega)] at hj;grind
  calc
    8*(a:Int)*(a+1)+1 = 2*(2*(a:Int)+1)^2-1 := by grind
    _ = (u*u+2*v*v+4*u*v)^2 := by rw [center,← one];grind

/-- A second, independent obstruction for n=p a². If r=floor(sqrt(p)),
r²<p<(r+1)² and p≠r(r+1), then a≤2r is sufficient. In particular this
applies to every odd prime p, since r(r+1) is composite for r>1. -/
theorem large_prime_region {p a r : Int} (pr : 0 < r) (pa : 0 < a)
    (below : r^2 < p) (above : p < (r+1)^2) (off : p ≠ r*(r+1))
    (small : a ≤ 2*r) : Good p a := by
  have ppos : 0 < p := by have := Int.sq_nonneg r;omega
  by_cases near : p-r^2 ≤ r
  · have delta : p-r^2 < r := by
      rw [show r*(r+1) = r^2+r by grind] at off
      omega
    have nonneg : 0 ≤ p-r^2 := by omega
    have h₁ := Int.mul_le_mul_of_nonneg_right small nonneg
    have h₂ := Int.mul_lt_mul_of_pos_left delta (show 0<2*r by omega)
    have h₃ := Int.mul_pos pa (show 0<2*r^2-a*(p-r^2) by grind)
    let q := a^2+2*a
    have pq : 0<q := by dsimp [q];have := Int.sq_nonneg a;omega
    refine ⟨q*r^2,q*p,p*a*q*r,?_,Int.mul_lt_mul_of_pos_left below pq,?_,by grind⟩
    · dsimp [q];grind
    · dsimp [q];grind
  · let q := a^2+1
    have pq : 0<q := by dsimp [q];have := Int.sq_nonneg a;omega
    have delta : (r+1)^2-p ≤ r := by grind
    have h₁ := Int.mul_le_mul_of_nonneg_right delta (show 0≤q by omega)
    have h₂ := Int.mul_le_mul_of_nonneg_right small (show 0≤r*a by
      have := Int.mul_pos pr pa;omega)
    have h₃ := Int.mul_le_mul_of_nonneg_right (show r^2+r+1 ≤ p by omega) (show 0≤2*a by omega)
    have h₄ := Int.mul_le_mul_of_nonneg_left (show 1≤a by omega) (show 0≤r by omega)
    refine ⟨q*p,q*(r+1)^2,p*a*q*(r+1),?_,Int.mul_lt_mul_of_pos_left above pq,?_,by grind⟩
    · dsimp [q];grind
    · dsimp [q] at h₁ ⊢;grind

/-- Convert the positive integer witnesses to the natural-number form used in the catalogue. -/
theorem natural_witnesses {p a : Nat} (h : Good p a) :
    ∃ x y z : Nat, p*a^2 < x ∧ x < y ∧ y < p*(a+1)^2 ∧ p*a^2*x*y = z^2 := by
  obtain ⟨x,y,z,l,m,r,sq⟩ := h
  have base : 0 ≤ (p:Int)*(a:Int)^2 :=
    Int.mul_nonneg (by omega) (Int.sq_nonneg _)
  have hx := Int.natAbs_of_nonneg (show 0≤x by omega)
  have hy := Int.natAbs_of_nonneg (show 0≤y by omega)
  refine ⟨x.natAbs,y.natAbs,z.natAbs,Int.ofNat_lt.mp ?_,Int.ofNat_lt.mp ?_,Int.ofNat_lt.mp ?_,?_⟩
  · simpa only [Int.natCast_mul,Int.natCast_pow,hx] using l
  · simpa only [hx,hy] using m
  · simpa only [Int.natCast_mul,Int.natCast_pow,Int.natCast_succ,hy] using r
  · simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs sq

/-- The third and fourth Pell boundary candidates do have witnesses. -/
theorem two_later_boundaries : Good 2 84 ∧ Good 2 492 := by
  exact ⟨⟨3*69^2,6*49^2,2*84*3*69*49,by decide⟩,
         ⟨7*263^2,14*186^2,2*492*7*263*186,by decide⟩⟩

end A305709Pell
