import OMAStatements.S_oeis_a282058
import OMAProofs.P_mo_302465_R1_H1

/-!
All odd-square lifts of the 25 proposed exceptional roots in OEIS A282058.
The quaternion identities were developed for MO 302465 (PR #125147).
The three-square theorem is taken from the merged PR #67827.
-/

namespace SunProducts

abbrev V (R : Type) := R × R × R
abbrev Q (R : Type) := R × R × R × R

def len {R : Type} [CommRing R] (v : V R) := v.1^2+v.2.1^2+v.2.2^2
def mass {R : Type} [CommRing R] (h : Q R) := h.1^2+h.2.1^2+h.2.2.1^2+h.2.2.2^2

def rotate {R : Type} [CommRing R] (h : Q R) (v : V R) : V R :=
  let (a,b,c,d) := h
  let (x,y,z) := v
  ⟨(a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z,
   2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z,
   2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z⟩

/-- Four choices of norm-preserving signed rotations or scalar multiplication. -/
def move {R : Type} [CommRing R] (k : Fin 4) (h : Q R) (v : V R) : V R :=
  match k with
  | 0 => ⟨mass h*v.1,mass h*v.2.1,mass h*v.2.2⟩
  | 1 => rotate h v
  | 2 => rotate ⟨h.1,h.2.1,h.2.2.1,-h.2.2.2⟩ v
  | 3 => rotate ⟨h.1,h.2.1,-h.2.2.1,h.2.2.2⟩ v

theorem size_move (k : Fin 4) (h : Q ℤ) (v : V ℤ) :
    len (move k h v) = mass h ^ 2 * len v := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨x,y,z⟩ := v
  fin_cases k <;> dsimp [len,move,mass,rotate] <;> ring

def rz (v : V ℤ) : V (ZMod 8) := ⟨v.1,v.2.1,v.2.2⟩
def qz (v : Q ℤ) : Q (ZMod 8) := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩

theorem cast_move (k : Fin 4) (h : Q ℤ) (v : V ℤ) :
    rz (move k h v) = move k (qz h) (rz v) := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨x,y,z⟩ := v
  fin_cases k <;> simp [rz,qz,move,mass,rotate]

def core {R : Type} [CommRing R] (j : Bool) : Q R := ⟨if j then 2 else 0,1,1,1⟩
def liftQ (j : Bool) (s t u : ℤ) : Q ℤ := ⟨if j then 2 else 0,1+4*s,1+4*t,1+4*u⟩

theorem residue_move (k : Fin 4) (j : Bool) (s t u : ℤ) (v : V (ZMod 8)) :
    move k (qz (liftQ j s t u)) v = move k (core j) v := by
  obtain ⟨x,y,z⟩ := v
  have eight : (8 : ZMod 8)=0 := by decide
  have sixteen : (16 : ZMod 8)=0 := by decide
  have thirtytwo : (32 : ZMod 8)=0 := by decide
  cases j <;> fin_cases k <;> apply Prod.ext
  all_goals try apply Prod.ext
  all_goals dsimp [qz,move,liftQ,core,rotate,mass]
  all_goals push_cast
  all_goals ring_nf
  all_goals simp only [eight,sixteen,thirtytwo,mul_zero,zero_mul,add_zero,zero_add,sub_zero,zero_sub,neg_zero]
  all_goals ring


end SunProducts
namespace SunProducts

theorem three_residue (n : ℕ) (rn : n%8=1 ∨ n%8=3) :
    ∃ a b c : ℕ, a^2+b^2+c^2=n := by
  apply OMAmo302465R1H1Legendre.legendre_three_squares
  intro i j h
  cases i with
  | zero => simp at h; omega
  | succ i =>
    have hd : 4 ∣ n := ⟨4^i*(8*j+7),by rw [h,pow_succ]; ring⟩
    omega

private theorem signs {a : ℕ} (odd : a%2=1) : ∃ s : ℤ, (1+4*s)^2=(a:ℤ)^2 := by
  have odd' : (a:ℤ)%2=1 := by exact_mod_cast odd
  by_cases plus : (a:ℤ)%4=1
  · exact ⟨((a:ℤ)-1)/4,by rw [show 1+4*(((a:ℤ)-1)/4)=(a:ℤ) by omega]⟩
  · refine ⟨(-(a:ℤ)-1)/4,?_⟩
    rw [show 1+4*((-(a:ℤ)-1)/4)= -(a:ℤ) by omega]
    ring

theorem factor (p : ℕ) (hp : p%4=3) :
    ∃ (j : Bool) (s t u : ℤ), mass (liftQ j s t u) = (p:ℤ) := by
  let j := decide (p%8=7)
  let n := p - (if j then 4 else 0)
  have hn : n%8=3 := by dsimp [n,j]; split <;> simp_all <;> omega
  obtain ⟨a,b,c,e⟩ := three_residue n (Or.inr hn)
  have table : ∀ a b c : Fin 4, (a.val^2+b.val^2+c.val^2)%4=3 →
      a.val%2=1 ∧ b.val%2=1 ∧ c.val%2=1 := by decide
  have rem : (a^2+b^2+c^2)%4=3 := by rw [e]; omega
  have reduce (x : ℕ) : x ≡ x%4 [MOD 4] := by simp [Nat.ModEq]
  have congr := (((reduce a).pow 2).add ((reduce b).pow 2)).add ((reduce c).pow 2)
  have odd := table ⟨a%4,by omega⟩ ⟨b%4,by omega⟩ ⟨c%4,by omega⟩
  dsimp at odd
  have threeOdds := odd (Eq.trans (Eq.symm congr) rem)
  obtain ⟨s,hs⟩ := signs (a:=a) (by omega)
  obtain ⟨t,ht⟩ := signs (a:=b) (by omega)
  obtain ⟨u,hu⟩ := signs (a:=c) (by omega)
  refine ⟨j,s,t,u,?_⟩
  dsimp [mass,liftQ]
  rw [hs,ht,hu]
  have sum : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=(n:ℤ) := by exact_mod_cast e
  by_cases h : p%8=7
  · have E : j=true := by simp [j,h]
    have P : n+4=p := by dsimp [n]; rw [E]; simp; omega
    have P' : (n:ℤ)+4=p := by exact_mod_cast P
    rw [E]; norm_num; linarith
  · have E : j=false := by simp [j,h]
    have P : n=p := by simp [n,E]
    rw [E]; norm_num; rw [← P]; linarith


end SunProducts
namespace SunProducts

def coreOdd {R : Type} [CommRing R] (j : Bool) : Q R := ⟨1,2,if j then 2 else 0,0⟩
def liftOdd (j : Bool) (a b c d : ℤ) : Q ℤ :=
  ⟨1+4*a,2+4*b,(if j then 2 else 0)+4*c,4*d⟩
def alt {R : Type} [CommRing R] (k : Fin 3) (h : Q R) (v : V R) : V R :=
  match k with
  | 0 => move 0 h v
  | 1 => move 1 h v
  | 2 => move 1 ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩ v

theorem size_alt (k : Fin 3) (h : Q ℤ) (v : V ℤ) :
    len (alt k h v)= mass h ^ 2*len v := by
  fin_cases k
  · exact size_move 0 h v
  · exact size_move 1 h v
  · let t : Q ℤ := ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩
    calc
      len (move 1 t v) = mass t ^ 2*len v := size_move 1 t v
      _ = mass h ^ 2*len v := by dsimp [t,mass]; ring

theorem cast_alt (k : Fin 3) (h : Q ℤ) (v : V ℤ) :
    rz (alt k h v)=alt k (qz h) (rz v) := by
  fin_cases k
  · exact cast_move 0 h v
  · exact cast_move 1 h v
  · exact cast_move 1 ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩ v

theorem residue_alt (k : Fin 3) (j : Bool) (a b c d : ℤ) (v : V (ZMod 8)) :
    alt k (qz (liftOdd j a b c d)) v = alt k (coreOdd j) v := by
  obtain ⟨x,y,z⟩ := v
  have eight : (8 : ZMod 8)=0 := by decide
  have sixteen : (16 : ZMod 8)=0 := by decide
  have thirtytwo : (32 : ZMod 8)=0 := by decide
  have twentyfour : (24 : ZMod 8)=0 := by decide
  cases j <;> fin_cases k <;> apply Prod.ext
  all_goals try apply Prod.ext
  all_goals dsimp [alt,qz,move,liftOdd,coreOdd,rotate,mass]
  all_goals push_cast
  all_goals ring_nf
  all_goals simp only [eight,sixteen,twentyfour,thirtytwo,mul_zero,zero_mul,add_zero,zero_add,sub_zero,zero_sub,neg_zero]
  all_goals ring

private theorem mixed_triple (n : ℕ) (hn : n%4=1 ∨ n%4=2) :
    ∃ b c d : ℕ, b%2=1 ∧ d%2=0 ∧ b^2+c^2+d^2=n := by
  have ok : ∀ i j : ℕ, n ≠ 4^i*(8*j+7) := by
    intro i j eq
    cases i with
    | zero => simp at eq; omega
    | succ i =>
      have dv : 4 ∣ n := ⟨4^i*(8*j+7),by rw [eq,pow_succ]; ring⟩
      omega
  obtain ⟨x,y,z,sum⟩ := OMAmo302465R1H1Legendre.legendre_three_squares n ok
  have m (x : ℕ) : x ≡ x%4 [MOD 4] := by simp [Nat.ModEq]
  have eq := (((m x).pow 2).add ((m y).pow 2)).add ((m z).pow 2)
  rw [sum] at eq
  have tab : ∀ a b c : Fin 4, ((a.val^2+b.val^2+c.val^2)%4=1 ∨ (a.val^2+b.val^2+c.val^2)%4=2) →
      (a.val%2=1 ∧ c.val%2=0) ∨ (a.val%2=1 ∧ b.val%2=0) ∨
      (b.val%2=1 ∧ c.val%2=0) ∨ (b.val%2=1 ∧ a.val%2=0) ∨
      (c.val%2=1 ∧ a.val%2=0) ∨ (c.val%2=1 ∧ b.val%2=0) := by decide
  have cases := tab ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ ⟨z%4,by omega⟩
  dsimp at cases
  change n%4= _ at eq
  specialize cases (by rwa [← eq])
  rcases cases with h|h|h|h|h|h
  · exact ⟨x,y,z,by omega,by omega,sum⟩
  · exact ⟨x,z,y,by omega,by omega,by linarith⟩
  · exact ⟨y,x,z,by omega,by omega,by linarith⟩
  · exact ⟨y,z,x,by omega,by omega,by linarith⟩
  · exact ⟨z,y,x,by omega,by omega,by linarith⟩
  · exact ⟨z,x,y,by omega,by omega,by linarith⟩

theorem odd_factor (q : ℕ) (gt : 1<q) (cls : q%4=1) :
    ∃ (j : Bool) (a b c d : ℤ), mass (liftOdd j a b c d) = (q:ℤ) := by
  have decomp : ∃ (a : ℤ) (r : ℕ), (r%4=1 ∨ r%4=2) ∧
      (q:ℤ)=(1+4*a)^2+4*(r:ℤ) := by
    have cases : q%16=1 ∨ q%16=5 ∨ q%16=9 ∨ q%16=13 := by omega
    rcases cases with h|h|h|h
    · refine ⟨-1,(q-9)/4,Or.inr (by omega),?_⟩; norm_num; omega
    · refine ⟨0,(q-1)/4,Or.inl (by omega),?_⟩; norm_num; omega
    · refine ⟨0,(q-1)/4,Or.inr (by omega),?_⟩; norm_num; omega
    · refine ⟨-1,(q-9)/4,Or.inl (by omega),?_⟩; norm_num; omega
  obtain ⟨a,r,rem,E⟩ := decomp
  obtain ⟨b,c,d,hb,hd,sum⟩ := mixed_triple r rem
  let j := decide (c%2=1)
  refine ⟨j,a,((b:ℤ)-1)/2,(c:ℤ)/2,(d:ℤ)/2,?_⟩
  have B : 2+4*(((b:ℤ)-1)/2)=2*b := by omega
  have D : 4*((d:ℤ)/2)=2*d := by omega
  have C : (if j then 2 else 0)+4*((c:ℤ)/2)=2*c := by dsimp [j]; split <;> simp_all <;> omega
  dsimp only [liftOdd,mass]
  rw [B,C,D]
  have S : (b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=(r:ℤ) := by exact_mod_cast sum
  linarith [E,S]


end SunProducts

namespace A282058Lifts
open SunProducts OMA.S_oeis_a282058

/-- A pair of coordinates converts to two odd squares after dividing by eight. -/
def readyOdd (s : V (ZMod 8)) : Prop := s.2.1+s.2.2=4 ∧ s.2.1-s.2.2=4

instance (s : V (ZMod 8)) : Decidable (readyOdd s) := by unfold readyOdd; infer_instance

private theorem threeCertificates (m : ℕ) (hm : m∈known) (j : Bool) :
    ∃ (k : Fin 4) (v : V ℤ), len v=8*(m:ℤ)+1 ∧ readyOdd (move k (core j) (rz v)) := by
  simp [known] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases j
  · exact ⟨2,(5,2,2),by decide,by decide⟩
  · exact ⟨2,(5,2,2),by decide,by decide⟩
  · exact ⟨2,(7,2,2),by decide,by decide⟩
  · exact ⟨2,(7,2,2),by decide,by decide⟩
  · exact ⟨2,(1,6,6),by decide,by decide⟩
  · exact ⟨2,(1,6,6),by decide,by decide⟩
  · exact ⟨2,(3,2,10),by decide,by decide⟩
  · exact ⟨2,(3,2,10),by decide,by decide⟩
  · exact ⟨2,(13,2,2),by decide,by decide⟩
  · exact ⟨2,(13,2,2),by decide,by decide⟩
  · exact ⟨2,(3,2,18),by decide,by decide⟩
  · exact ⟨2,(3,2,18),by decide,by decide⟩
  · exact ⟨1,(7,10,14),by decide,by decide⟩
  · exact ⟨1,(7,10,14),by decide,by decide⟩
  · exact ⟨1,(5,6,18),by decide,by decide⟩
  · exact ⟨1,(5,6,18),by decide,by decide⟩
  · exact ⟨2,(5,14,14),by decide,by decide⟩
  · exact ⟨2,(5,14,14),by decide,by decide⟩
  · exact ⟨1,(7,2,22),by decide,by decide⟩
  · exact ⟨1,(7,2,22),by decide,by decide⟩
  · exact ⟨2,(15,2,18),by decide,by decide⟩
  · exact ⟨2,(15,2,18),by decide,by decide⟩
  · exact ⟨1,(21,6,10),by decide,by decide⟩
  · exact ⟨1,(21,6,10),by decide,by decide⟩
  · exact ⟨2,(7,18,18),by decide,by decide⟩
  · exact ⟨2,(7,18,18),by decide,by decide⟩
  · exact ⟨1,(3,2,30),by decide,by decide⟩
  · exact ⟨1,(3,2,30),by decide,by decide⟩
  · exact ⟨1,(21,6,26),by decide,by decide⟩
  · exact ⟨1,(21,6,26),by decide,by decide⟩
  · exact ⟨2,(1,10,34),by decide,by decide⟩
  · exact ⟨2,(1,10,34),by decide,by decide⟩
  · exact ⟨1,(7,18,30),by decide,by decide⟩
  · exact ⟨1,(7,18,30),by decide,by decide⟩
  · exact ⟨1,(1,14,34),by decide,by decide⟩
  · exact ⟨1,(1,14,34),by decide,by decide⟩
  · exact ⟨2,(33,2,42),by decide,by decide⟩
  · exact ⟨2,(33,2,42),by decide,by decide⟩
  · exact ⟨1,(3,38,42),by decide,by decide⟩
  · exact ⟨1,(3,38,42),by decide,by decide⟩
  · exact ⟨2,(15,18,58),by decide,by decide⟩
  · exact ⟨2,(15,18,58),by decide,by decide⟩
  · exact ⟨2,(23,42,42),by decide,by decide⟩
  · exact ⟨2,(23,42,42),by decide,by decide⟩
  · exact ⟨2,(9,6,86),by decide,by decide⟩
  · exact ⟨2,(9,6,86),by decide,by decide⟩
  · exact ⟨2,(5,14,86),by decide,by decide⟩
  · exact ⟨2,(5,14,86),by decide,by decide⟩
  · exact ⟨1,(31,54,66),by decide,by decide⟩
  · exact ⟨1,(31,54,66),by decide,by decide⟩

private theorem oneCertificates (m : ℕ) (hm : m∈known) (j : Bool) :
    ∃ (k : Fin 3) (v : V ℤ), len v=8*(m:ℤ)+1 ∧ readyOdd (alt k (coreOdd j) (rz v)) := by
  simp [known] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases j
  · exact ⟨2,(1,4,4),by decide,by decide⟩
  · exact ⟨1,(1,4,4),by decide,by decide⟩
  · exact ⟨2,(5,4,4),by decide,by decide⟩
  · exact ⟨1,(5,4,4),by decide,by decide⟩
  · exact ⟨2,(3,0,8),by decide,by decide⟩
  · exact ⟨1,(3,0,8),by decide,by decide⟩
  · exact ⟨2,(7,0,8),by decide,by decide⟩
  · exact ⟨1,(7,0,8),by decide,by decide⟩
  · exact ⟨2,(7,8,8),by decide,by decide⟩
  · exact ⟨1,(7,8,8),by decide,by decide⟩
  · exact ⟨2,(7,12,12),by decide,by decide⟩
  · exact ⟨1,(7,12,12),by decide,by decide⟩
  · exact ⟨2,(5,8,16),by decide,by decide⟩
  · exact ⟨1,(5,8,16),by decide,by decide⟩
  · exact ⟨2,(15,4,12),by decide,by decide⟩
  · exact ⟨1,(15,4,12),by decide,by decide⟩
  · exact ⟨2,(1,4,20),by decide,by decide⟩
  · exact ⟨1,(1,4,20),by decide,by decide⟩
  · exact ⟨2,(5,16,16),by decide,by decide⟩
  · exact ⟨1,(5,16,16),by decide,by decide⟩
  · exact ⟨2,(3,12,20),by decide,by decide⟩
  · exact ⟨1,(3,12,20),by decide,by decide⟩
  · exact ⟨2,(1,0,24),by decide,by decide⟩
  · exact ⟨1,(1,0,24),by decide,by decide⟩
  · exact ⟨2,(11,0,24),by decide,by decide⟩
  · exact ⟨1,(11,0,24),by decide,by decide⟩
  · exact ⟨2,(9,16,24),by decide,by decide⟩
  · exact ⟨1,(9,16,24),by decide,by decide⟩
  · exact ⟨2,(1,24,24),by decide,by decide⟩
  · exact ⟨1,(1,24,24),by decide,by decide⟩
  · exact ⟨2,(13,8,32),by decide,by decide⟩
  · exact ⟨1,(13,8,32),by decide,by decide⟩
  · exact ⟨2,(11,24,24),by decide,by decide⟩
  · exact ⟨1,(11,24,24),by decide,by decide⟩
  · exact ⟨2,(13,20,28),by decide,by decide⟩
  · exact ⟨1,(13,20,28),by decide,by decide⟩
  · exact ⟨2,(3,12,52),by decide,by decide⟩
  · exact ⟨1,(3,12,52),by decide,by decide⟩
  · exact ⟨2,(9,0,56),by decide,by decide⟩
  · exact ⟨1,(9,0,56),by decide,by decide⟩
  · exact ⟨2,(3,40,48),by decide,by decide⟩
  · exact ⟨1,(3,40,48),by decide,by decide⟩
  · exact ⟨2,(21,4,60),by decide,by decide⟩
  · exact ⟨1,(21,4,60),by decide,by decide⟩
  · exact ⟨2,(5,48,72),by decide,by decide⟩
  · exact ⟨1,(5,48,72),by decide,by decide⟩
  · exact ⟨2,(17,52,68),by decide,by decide⟩
  · exact ⟨1,(17,52,68),by decide,by decide⟩
  · exact ⟨2,(3,60,68),by decide,by decide⟩
  · exact ⟨1,(3,60,68),by decide,by decide⟩


private theorem mod_eq {x : ℤ} (h : (x : ZMod 8)=4) : x%8=4 := by
  exact (ZMod.intCast_eq_intCast_iff' x 4 8).mp (by simpa using h)

private theorem recover (n : ℕ) (v : V ℤ) (norm : len v = 8*(n:ℤ)+1)
    (par : readyOdd (rz v)) : IsTriPlusTwoOddSq n := by
  obtain ⟨w,b,c⟩ := v
  change w^2+b^2+c^2=8*(n:ℤ)+1 at norm
  change (b:ZMod 8)+c=4 ∧ (b:ZMod 8)-c=4 at par
  have plus : (b+c)%8=4 := mod_eq (by push_cast; exact par.1)
  have minus : (b-c)%8=4 := mod_eq (by push_cast; exact par.2)
  let u := (b+c)/8
  let v := (b-c)/8
  have B : b=4*(u+v+1) := by dsimp [u,v]; omega
  have C : c=4*(u-v) := by dsimp [u,v]; omega
  have E : 8*(n:ℤ)+1=w^2+8*(2*u+1)^2+8*(2*v+1)^2 := by
    calc
      _ = w^2+b^2+c^2 := norm.symm
      _ = _ := by rw [B,C]; ring
  have wo : Odd (w^2) := ⟨4*((n:ℤ)-(2*u+1)^2-(2*v+1)^2),by linarith only [E]⟩
  have W : Odd w := (Int.odd_pow' (show 2≠0 by decide)).mp wo
  have U : Odd (2*u+1) := ⟨u,rfl⟩
  have Z : Odd (2*v+1) := ⟨v,rfl⟩
  obtain ⟨k,K⟩ := W.natAbs
  obtain ⟨i,I⟩ := U.natAbs
  obtain ⟨j,J⟩ := Z.natAbs
  have sqabs (x : ℤ) : (x.natAbs:ℤ)^2=x^2 := by simp
  have nat_eq : 8*n+1=(2*k+1)^2+8*(2*i+1)^2+8*(2*j+1)^2 := by
    rw [← K,← I,← J]
    exact_mod_cast (show 8*(n:ℤ)+1=(w.natAbs:ℤ)^2+8*((2*u+1).natAbs:ℤ)^2+8*((2*v+1).natAbs:ℤ)^2 by simpa only [sqabs] using E)
  have tri : 8*(k*(k+1)/2)+1=(2*k+1)^2 := by
    have T := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
    nlinarith only [T]
  exact ⟨k,i,j,by omega⟩

/-- Every odd square multiplier greater than one gives an odd-square
representation at each of the 25 roots. Primality is unnecessary. -/
theorem all_odd_lifts (m : ℕ) (hm : m∈known) (p : ℕ) (gt : 1<p) (odd : p%2=1) :
    IsTriPlusTwoOddSq ((p^2*(8*m+1))/8) := by
  let n := (p^2*(8*m+1))/8
  have tab : ∀ x<8, x%2=1 → x^2%8=1 := by decide
  have A : p^2%8=1 := by rw [Nat.pow_mod]; exact tab _ (Nat.mod_lt _ (by decide)) (by omega)
  have B : (p^2*(8*m+1))%8=1 := by rw [Nat.mul_mod,A]; simp
  have N : 8*n+1=p^2*(8*m+1) := by dsimp [n]; omega
  have Z : 8*(n:ℤ)+1=(p:ℤ)^2*(8*m+1) := by exact_mod_cast N
  by_cases cl : p%4=3
  · obtain ⟨j,a,b,c,M⟩ := factor p cl
    obtain ⟨k,v,V,P⟩ := threeCertificates m hm j
    let out := move k (liftQ j a b c) v
    apply recover n out
    · dsimp only [out]; rw [size_move,M,V,← Z]
    · dsimp only [out]; rw [cast_move,residue_move]; exact P
  · obtain ⟨j,a,b,c,d,M⟩ := odd_factor p gt (by omega)
    obtain ⟨k,v,V,P⟩ := oneCertificates m hm j
    let out := alt k (liftOdd j a b c d) v
    apply recover n out
    · dsimp only [out]; rw [size_alt,M,V,← Z]
    · dsimp only [out]; rw [cast_alt,residue_alt]; exact P

end A282058Lifts
