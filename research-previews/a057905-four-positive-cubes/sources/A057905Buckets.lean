import A057905Endpoint

namespace A057905Ternary

def pairValue (r : ℤ) (x : ℕ) : Option ℤ :=
  let y := inverse 8 (r-F x)
  if y < 6488 then some (F x + F y) else none

/-- All normalized pair sums of bounded indices with prescribed ternary residue. -/
def bucket (r : ℤ) : List ℤ := (List.range 6488).filterMap (pairValue r)

theorem mem_bucket {r t : ℤ} :
    t ∈ bucket r ↔ ∃ x y : Fin 6488, F x.val+F y.val=t ∧ t ≡ r [ZMOD 6561] := by
  unfold bucket
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,hit⟩
    let y := inverse 8 (r-F x)
    have nonneg := (inverse_bounds 8 (r-F x)).1
    change (if y < 6488 then some (F x+F y) else none) = some t at hit
    split at hit
    next small =>
      have cast : (y.toNat : ℤ) = y := Int.toNat_of_nonneg nonneg
      refine ⟨⟨x,List.mem_range.mp hx⟩,⟨y.toNat,by omega⟩,?_,?_⟩
      · change F x + F (y.toNat : ℤ)=t
        simpa [cast] using Option.some.inj hit
      · have hy : F y ≡ r-F x [ZMOD 6561] := inverse_correct 8 (r-F x)
        rw [←Option.some.inj hit]
        simpa using hy.add_left (F x)
    next => cases hit
  · rintro ⟨x,y,defn,h⟩
    have orig : F x.val + F y.val ≡ r [ZMOD (3:ℤ)^8] := by
      rw [show (3:ℤ)^8 = 6561 by decide,defn]
      exact h
    have decode := decode_exact 8 (x.val : ℤ) (y.val : ℤ) r (by positivity)
      (by have := y.isLt; norm_num; omega) orig
    refine ⟨x.val,List.mem_range.mpr x.isLt,?_⟩
    have hy : (y.val : ℤ) < 6488 := by exact_mod_cast y.isLt
    simp [pairValue,←decode,hy,defn]

def target : ℤ := 819241142202

/-- A representation of the endpoint exists exactly when two complementary
residue buckets contain a pair of sums which add to the normalized target. -/
theorem endpoint_iff :
    (∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a^3+b^3+c^3+d^3=endpoint) ↔
    ∃ r : Fin 6561, ∃ t ∈ bucket r.val, target-t ∈ bucket (target-r.val) := by
  constructor
  · rintro ⟨a,b,c,d,_,_,_,_,eqn⟩
    obtain ⟨ha,hb,hc,hd⟩ := roots_mod_three eqn
    obtain ⟨w,rfl⟩ := root_index (a:=a) (by omega) ha
    obtain ⟨x,rfl⟩ := root_index (a:=b) (by omega) hb
    obtain ⟨y,rfl⟩ := root_index (a:=c) (by omega) hc
    obtain ⟨z,rfl⟩ := root_index (a:=d) (by omega) hd
    have eqi : (3*(w.val:ℤ)+2)^3+(3*(x.val:ℤ)+2)^3+
        (3*(y.val:ℤ)+2)^3+(3*(z.val:ℤ)+2)^3=(endpoint:ℤ) := by exact_mod_cast eqn
    have total := four_terms.mp eqi
    let t := F w.val+F x.val
    let r := t%6561
    have lo : 0≤r := Int.emod_nonneg _ (by decide)
    have hi : r<6561 := Int.emod_lt_of_pos _ (by decide)
    have cast : (r.toNat : ℤ)=r := Int.toNat_of_nonneg lo
    have modt : t ≡ r [ZMOD 6561] := by simp [r,Int.ModEq]
    refine ⟨⟨r.toNat,by omega⟩,t,mem_bucket.mpr ⟨w,x,rfl,?_⟩,mem_bucket.mpr ⟨y,z,?_,?_⟩⟩
    · change t ≡ (r.toNat : ℤ) [ZMOD 6561]
      rwa [cast]
    · dsimp [target,t]
      omega
    · change target-t ≡ target-(r.toNat : ℤ) [ZMOD 6561]
      rw [cast]
      exact Int.ModEq.rfl.sub modt
  · rintro ⟨r,t,ht,hs⟩
    obtain ⟨w,x,left,_⟩ := mem_bucket.mp ht
    obtain ⟨y,z,right,_⟩ := mem_bucket.mp hs
    have total : F w.val+F x.val+F y.val+F z.val=819241142202 := by
      dsimp [target] at right
      omega
    have eqn := four_terms.mpr total
    refine ⟨3*w.val+2,3*x.val+2,3*y.val+2,3*z.val+2,by omega,by omega,by omega,by omega,?_⟩
    exact_mod_cast eqn
end A057905Ternary
