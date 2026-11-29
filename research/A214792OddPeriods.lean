import research.A214790Even

/-!
# Restricting the remaining odd moduli of the Fibonacci first-hit conjectures

Away from the prime 5, three distinct prime-power factors imply a Fibonacci
period T with 147T≤128n. The separate factor 3 has period 8 modulo 3,
and the valuation at 5 does not weaken this bound because its normalized
period is precisely its prime power.
-/
namespace A214791TwicePrime

/-- One can omit a prime by setting its exponent to zero. -/
def twoBases (m : Nat) : Prop := ∃ p q a b : Nat, PrimeFactor p ∧ PrimeFactor q ∧ m=p^a*q^b

private theorem basePrime (p : Nat) (h : p=3 ∨ p=5) : IsPrimeN p := by
  have large : 1<p := by rcases h with h|h <;> omega
  refine ⟨large,?_⟩
  intro d hd
  have bound:=Nat.le_of_dvd (show 0<p by omega) hd
  have top : p<6 := by rcases h with h|h <;> omega
  have tab : ∀ i j : Fin 6, (i.val=3 ∨ i.val=5) → j.val∣i.val → j.val=1 ∨ j.val=i.val := by decide +kernel
  exact tab ⟨p,top⟩ ⟨d,by omega⟩ h hd

private theorem one_base {p : Nat} (hp : PrimeFactor p) (e : Nat) : twoBases (p^e) :=
  ⟨p,p,e,0,hp,hp,by simp⟩

private theorem times_four {u v a b : Nat} (cop : Nat.Coprime a b)
    (ra : ReturnsN a (4*u)) (rb : ReturnsN b (4*v)) : ReturnsN (a*b) (4*(u*v)) := by
  apply coprime_ret cop
  · simpa only [Nat.mul_assoc] using ret_multiple ra v
  · have e : 4*v*u=4*(u*v) := by grobner
    simpa only [e] using ret_multiple rb u

private theorem three_clean (m : Nat) (hm : 1<m) (ok : Clean m) :
    twoBases m ∨ ∃ h, 0<h ∧ ReturnsN m (4*h) ∧ 343*h≤64*m := by
  obtain ⟨p,prime,pd⟩:=choose_prime m hm
  obtain ⟨e,r,eq,nd⟩:=peel prime.1 m (by omega)
  cases e with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ pd))
  | succ e =>
    have pp:=prime.1
    have pr : 0<r := by by_cases z:r=0 <;> simp_all <;> omega
    by_cases one : r=1
    · left;rw [eq,one,Nat.mul_one];exact one_base (euclid prime) _
    have rd : r∣m := ⟨p^(e+1),eq.trans (Nat.mul_comm _ _)⟩
    obtain ⟨v,pv,rv,_,shape⟩:=clean_period r (by omega) (clean_div ok rd)
    rcases shape with ⟨q,j,hq,hj⟩|small
    · exact Or.inl ⟨p,q,e+1,j+1,euclid prime,hq,by rw [eq,hj]⟩
    · obtain ⟨u,pu,ru,bu⟩:=pp_period prime (clean_div ok pd) e
      have comb:=times_four ((cp_of_prime prime nd).pow_left (e+1)) ru rv
      have bound:=Nat.mul_le_mul bu small
      refine Or.inr ⟨u*v,Nat.mul_pos pu pv,eq ▸ comb,?_⟩
      rw [eq]
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound

private theorem seed_lift (p h : Nat) (r : ReturnsN p (4*h)) (e : Nat) :
    ReturnsN (p^(e+1)) (4*(h*p^e)) := by
  induction e with
  | zero => simpa using r
  | succ e ih =>
    have pdiv : p∣p^(e+1) := ⟨p^e,by rw [Nat.pow_succ,Nat.mul_comm]⟩
    have l:=lift ih pdiv
    rw [Nat.pow_succ p (e+1),Nat.pow_succ p e]
    rw [Nat.pow_succ p e] at l
    simpa only [Nat.mul_assoc] using l

private theorem strip_three (m : Nat) (pos : 0<m) (odd : ¬2∣m) (five : ¬5∣m) :
    twoBases m ∨ ∃ h, 0<h ∧ ReturnsN m (4*h) ∧ 147*h≤32*m := by
  have p3:=basePrime 3 (Or.inl rfl)
  obtain ⟨a,s,eq,nd⟩:=peel p3.1 m pos
  have sd : s∣m := ⟨3^a,eq.trans (Nat.mul_comm _ _)⟩
  have ps : 0<s := by by_cases z:s=0 <;> simp_all <;> omega
  have clean : Clean s := ⟨fun d=>odd (Nat.dvd_trans d sd),nd,fun d=>five (Nat.dvd_trans d sd)⟩
  by_cases one : s=1
  · left;rw [eq,one,Nat.mul_one];exact one_base (euclid p3) _
  cases a with
  | zero =>
    have same : m=s := by simpa using eq
    rw [same]
    rcases three_clean s (by omega) clean with two|⟨h,ph,ret,small⟩
    · exact Or.inl two
    · exact Or.inr ⟨h,ph,ret,by omega⟩
  | succ a =>
    obtain ⟨v,pv,rv,_,sh⟩:=clean_period s (by omega) clean
    rcases sh with ⟨q,j,hq,hj⟩|short
    · exact Or.inl ⟨3,q,a+1,j+1,euclid p3,hq,by rw [eq,hj]⟩
    · have rt : ReturnsN 3 (4*2) := ret_of_phase (by decide) (by decide +kernel)
      have combined:=times_four ((cp_of_prime p3 nd).pow_left (a+1)) (seed_lift 3 2 rt a) rv
      have pa:=Nat.pow_pos (by decide : 0<3) (n:=a)
      refine Or.inr ⟨(2*3^a)*v,Nat.mul_pos (by omega) pv,eq ▸ combined,?_⟩
      rw [eq,Nat.pow_succ]
      calc
        _ = (6*3^a)*(49*v) := by grobner
        _ ≤ (6*3^a)*(16*s) := Nat.mul_le_mul_left _ short
        _ = _ := by grobner

/-- An odd modulus outside the two-base family (after removing powers of 5)
has a uniformly short Fibonacci period. -/
theorem odd_shape (n : Nat) (pos : 0<n) (odd : n%2=1) :
    (∃ a m, n=5^a*m ∧ twoBases m) ∨ ∃ T, 0<T ∧ ReturnsN n T ∧ 147*T≤128*n := by
  have p5:=basePrime 5 (Or.inr rfl)
  obtain ⟨a,m,eq,nd⟩:=peel p5.1 n pos
  have md : m∣n := ⟨5^a,eq.trans (Nat.mul_comm _ _)⟩
  have mpos : 0<m := by by_cases z:m=0 <;> simp_all <;> omega
  have modd : ¬2∣m := by intro h;have d:=Nat.dvd_trans h md;omega
  rcases strip_three m mpos modd nd with two|⟨h,ph,r,bd⟩
  · exact Or.inl ⟨a,m,eq,two⟩
  · cases a with
    | zero =>
      have same : n=m := by simpa using eq
      rw [same]
      exact Or.inr ⟨4*h,by omega,r,by omega⟩
    | succ a =>
      have rt : ReturnsN 5 (4*5) := ret_of_phase (by decide) (by decide +kernel)
      have joined:=times_four ((cp_of_prime p5 nd).pow_left (a+1)) (seed_lift 5 5 rt a) r
      have pf:=Nat.pow_pos (by decide : 0<5) (n:=a)
      refine Or.inr ⟨4*((5*5^a)*h),Nat.mul_pos (by decide) (Nat.mul_pos (by omega) ph),eq ▸ joined,?_⟩
      rw [eq,Nat.pow_succ]
      calc
        _ = (4*5*5^a)*(147*h) := by grobner
        _ ≤ (4*5*5^a)*(32*m) := Nat.mul_le_mul_left _ bd
        _ = _ := by grobner

private def smallPrimes : List Nat := [3,7,11,13,17,19,23,29,31,37,41,43,47,53]

private theorem small_prime {p : Nat} (h : p∈smallPrimes) : PrimeFactor p := by
  have size : 1<p ∧ p<54 := by
    simp [smallPrimes] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  apply euclid
  refine ⟨size.1,?_⟩
  intro d hd
  have dsmall:=Nat.le_of_dvd (show 0<p by omega) hd
  have tab : ∀ i j : Fin 54, j.val∈smallPrimes → i.val∣j.val → i.val=1 ∨ i.val=j.val := by decide +kernel
  exact tab ⟨d,by omega⟩ ⟨p,size.2⟩ h hd

private theorem small_shapes (n : Nat) (odd : n%2=1) (small : n<55) :
    ∃ a m, n=5^a*m ∧ twoBases m := by
  let data : List (Nat × Nat × Nat × Nat × Nat) := [
    (0,3,0,3,0), (0,3,1,3,0), (1,3,0,3,0), (0,7,1,3,0),
    (0,3,2,3,0), (0,11,1,3,0), (0,13,1,3,0), (1,3,1,3,0),
    (0,17,1,3,0), (0,19,1,3,0), (0,3,1,7,1), (0,23,1,3,0),
    (2,3,0,3,0), (0,3,3,3,0), (0,29,1,3,0), (0,31,1,3,0),
    (0,3,1,11,1), (1,7,1,3,0), (0,37,1,3,0), (0,3,1,13,1),
    (0,41,1,3,0), (0,43,1,3,0), (1,3,2,3,0), (0,47,1,3,0),
    (0,7,2,3,0), (0,3,1,17,1), (0,53,1,3,0)]
  let row (i : Nat) := data[i/2]?.getD (0,3,0,3,0)
  have tab : ∀ i : Fin 55, i.val%2=1 →
      let (a,p,b,q,c):=row i.val
      p∈smallPrimes ∧ q∈smallPrimes ∧ i.val=5^a*(p^b*q^c) := by decide +kernel
  have result := tab ⟨n,small⟩ odd
  obtain ⟨a,p,b,q,c,h⟩ : ∃ a p b q c, row n=(a,p,b,q,c) := by
    obtain ⟨a,p,b,q,c⟩:=row n
    exact ⟨_,_,_,_,_,rfl⟩
  change (let (a,p,b,q,c):=row n; p∈smallPrimes ∧ q∈smallPrimes ∧ n=5^a*(p^b*q^c)) at result
  rw [h] at result
  exact ⟨a,p^b*q^c,result.2.2,p,q,b,c,small_prime result.1,small_prime result.2.1,rfl⟩

/-- Every odd term of either sequence has at most two prime bases apart from 5. -/
theorem odd_first_hit_shape (n : Nat) (odd : n%2=1)
    (first : firstHit n (n+7) ∨ firstHit n (n-7)) :
    ∃ a p q b c : Nat, PrimeFactor p ∧ PrimeFactor q ∧ n=5^a*(p^b*q^c) := by
  suffices shaped : ∃ a m, n=5^a*m ∧ twoBases m by
    obtain ⟨a,m,eq,p,q,b,c,hp,hq,fac⟩:=shaped
    exact ⟨a,p,q,b,c,hp,hq,by rw [eq,fac]⟩
  by_cases small : n<55
  · exact small_shapes n odd small
  have pos : 0<n := by omega
  letI : NeZero n := ⟨by omega⟩
  rcases odd_shape n pos odd with done|⟨T,pt,ret,short⟩
  · exact done
  have impossible (i : Nat) (firstHitAt : firstHit n i) (bound : T<i) : False := by
    have hit:=residue_transfer firstHitAt.2.1 (congrArg Prod.snd (index_mod (phase_of_ret ret) i))
    have nz : 0<i%T := by
      by_cases z : i%T=0
      · rw [z,show fib 0=0 from rfl,Nat.zero_add] at hit
        have l:=Nat.le_of_dvd (by decide : 0<8) hit;omega
      · omega
    exact firstHitAt.2.2 _ nz (by have :=Nat.mod_lt i pt;omega) hit
  rcases first with h|h <;> exact False.elim (impossible _ h (by omega))

end A214791TwicePrime
