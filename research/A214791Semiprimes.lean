import research.A214792OddPeriods

/-!
# The odd semiprime case of A214791

A split prime acts on the Fibonacci companion matrix Q by Q^p=Q,
and an inert one by Q^p=I−Q. At a mixed product the inert prime itself
supplies an earlier hit. If both primes are inert, the terminal hit gives
a proper period at the larger prime. That period is short enough to force
an earlier hit modulo their product.
-/
namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private theorem ord_min {m : Nat} [NeZero m] (B : Nat) (pos : 0<B) (ret : phase m B=(1,0)) :
    ∃ d, 0<d ∧ phase m d=(1,0) ∧ ∀ j, 0<j → phase m j=(1,0) → d≤j := by
  induction B using Nat.strongRecOn with
  | ind B ih =>
    by_cases smaller : ∃ j, 0<j ∧ j<B ∧ phase m j=(1,0)
    · obtain ⟨j,pj,lt,r⟩:=smaller;exact ih j lt pj r
    · refine ⟨B,pos,ret,?_⟩
      intro j pj r
      by_cases lt : j<B
      · exact False.elim (smaller ⟨j,pj,lt,r⟩)
      · omega

private theorem ord_divides {m d : Nat} [NeZero m] (pos : 0<d) (r : phase m d=(1,0))
    (least : ∀ j,0<j → phase m j=(1,0) → d≤j) {a : Nat} (ha : phase m a=(1,0)) :
    d∣a := by
  apply Nat.dvd_of_mod_eq_zero
  by_cases z : a%d=0
  · exact z
  · have lt:=Nat.mod_lt a pos
    have h : phase m (a%d)=(1,0) := (index_mod r a).symm.trans ha
    have bad:=least (a%d) (by omega) h
    omega

private theorem cancel_prefix (m : Nat) [NeZero m] (k i j : Nat)
    (eq : phase m (k+i)=phase m (k+j)) : phase m i=phase m j := by
  induction k with
  | zero => simpa using eq
  | succ k ih =>
    apply ih
    rw [show k+1+i=(k+i)+1 by omega,show k+1+j=(k+j)+1 by omega,ph_add m (k+i) 1,ph_add m (k+j) 1,
        show phase m 1=(0,1) from rfl] at eq
    have x:=congrArg Prod.fst eq
    have y:=congrArg Prod.snd eq
    apply Prod.ext <;> dsimp only [mul] at x y ⊢ <;> grobner

private theorem early {n t T : Nat} (big : 8<n) (pos : 0<T) (lt : T<t) (r : ReturnsN n T)
    (hit : n∣fib t+8) : ∃ i,0<i ∧ i<t ∧ n∣fib i+8 := by
  letI : NeZero n := ⟨by omega⟩
  have d:=residue_transfer hit (congrArg Prod.snd (index_mod (phase_of_ret r) t))
  have nz : 0<t%T := by
    by_cases z : t%T=0
    · rw [z,show fib 0=0 from rfl,Nat.zero_add] at d
      have :=Nat.le_of_dvd (by decide : 0<8) d;omega
    · omega
  exact ⟨t%T,nz,by have:=Nat.mod_lt t pos;omega,d⟩

private theorem positive_det (m : Nat) [NeZero m] (j : Nat) :
    let (a,b):=phase m (2*j)
    a^2+a*b-b^2=1 := by
  induction j with
  | zero => change (1:Fin m)^2+1*0-0^2=1;grobner
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega,ph_add,show phase m 2=(1,1) from rfl]
    dsimp only [mul] at ih ⊢
    grobner

private theorem across_split {p q : Nat} [NeZero p] [NeZero q] (hq : 1<q)
    (inert : phase p p=(1,-1)) (split : phase q q=(0,1)) (cp : p.Coprime q)
    (pp : 1<p) (hit : p*q∣fib (p*q+7)+8) :
    ∃ i,0<i ∧ i<p*q+7 ∧ p*q∣fib i+8 := by
  have hp : p∣fib (p+7)+8 := by
    apply divides_cast (fib (p+7)+8)
    rw [natCast_add,←fib_power]
    change (phase p (p+7)).2+(8:Fin p)=0
    rw [ph_add,inert,show phase p 7=(8,13) from rfl]
    dsimp [mul];grobner
  have hqhit := Nat.dvd_trans (Nat.dvd_mul_left q p) hit
  have eq : p*q+7=(q-1)*p+(p+7) := by
    have eq : q-1+1=q := by omega
    grobner
  have qh : q∣fib (p+7)+8 := residue_transfer hqhit (by rw [eq,period (split_period hq split)])
  have gt := Nat.mul_lt_mul_of_pos_left hq (show 0<p by omega)
  exact ⟨p+7,by omega,by simpa using gt,cp.mul_dvd_of_dvd_of_dvd hp qh⟩

private theorem inert_other {p q : Nat} [NeZero q] (prime : IsPrimeN q)
    (odd : p%2=1) (inert : phase q q=(1,-1)) (hit : q∣fib (p*q+7)+8) (qodd : q%2=1) :
    phase q p=(0,1) ∨ phase q p=(-(144:Fin q),-(233:Fin q)) := by
  let t:=p*q+7
  let a:=(phase q t).1
  let b:=(phase q t).2
  let c:=(phase q p).1
  let d:=(phase q p).2
  have tEven : t%2=0 := by
    have r:=Nat.mul_mod p q 2
    rw [odd,qodd] at r
    dsimp [t];omega
  have det:=positive_det q (t/2)
  rw [show 2*(t/2)=t by omega] at det
  change a^2+a*b-b^2=1 at det
  have y:=cast_zero hit
  rw [natCast_add,← fib_power] at y
  change b+8=0 at y
  have z : (a-13)*(a+5)=0 := by grobner
  have half : phase q (q+1)=(-1,0) := by
    rw [ph_add,inert,show phase q 1=(0,1) from rfl]
    apply Prod.ext <;> dsimp [mul] <;> grobner
  have idx : t+p=2*(q+1)*(p/2)+(q+1+7) := by
    have ps : p=2*(p/2)+1 := by omega
    dsimp [t];grobner
  have composite := ph_add q t p
  rw [idx,period (inert_period inert),ph_add q (q+1) 7,half,
        show phase q 7=(8,13) from rfl] at composite
  have x:=congrArg Prod.fst composite
  have v:=congrArg Prod.snd composite
  change (-1:Fin q)*8+0*13=a*c+b*d at x
  change (-1:Fin q)*13+0*8+0*13=a*d+b*c+b*d at v
  have hb : b= -8 := by grobner
  rcases zero_product (euclid prime) _ _ z with h|h
  · have ha : a=13 := by grobner
    rw [ha,hb] at x v
    have solve (c d : Fin q) (x : -8=13*c+(-8)*d) (v : -13=13*d+(-8)*c+(-8)*d) : c= -144 ∧ d= -233 := by
      constructor
      · calc
          c = 5*(13*c+(-8)*d)+8*(13*d+(-8)*c+(-8)*d) := by grobner
          _ = -144 := by rw [← x,← v];grobner
      · calc
          d = 8*(13*c+(-8)*d)+13*(13*d+(-8)*c+(-8)*d) := by grobner
          _ = -233 := by rw [← x,← v];grobner
    obtain ⟨cc,dd⟩:=solve c d (by grobner) (by grobner)
    exact Or.inr (Prod.ext cc dd)
  · have ha : a= -5 := by grobner
    rw [ha,hb] at x v
    have solve (c d : Fin q) (x : -8=(-5)*c+(-8)*d) (v : -13=(-5)*d+(-8)*c+(-8)*d) : c=0 ∧ d=1 := by
      constructor
      · calc
          c = (-13)*((-5)*c+(-8)*d)+8*((-5)*d+(-8)*c+(-8)*d) := by grobner
          _ = 0 := by rw [← x,← v];grobner
      · calc
          d = 8*((-5)*c+(-8)*d)+(-5)*((-5)*d+(-8)*c+(-8)*d) := by grobner
          _ = 1 := by rw [← x,← v];grobner
    obtain ⟨cc,dd⟩:=solve c d (by grobner) (by grobner)
    exact Or.inl (Prod.ext cc dd)

private theorem shortened_product {p q S : Nat} [NeZero p] [NeZero q] (big : 8<p*q)
    (pp : 2<p) (qq : 2<q) (po : p%2=1) (qo : q%2=1) (cp : p.Coprime q)
    (pr : phase p p=(1,-1)) (qr : phase q q=(1,-1))
    (sp : 0<S) (short : S<2*(q+1)) (sr : phase q S=(1,0))
    (hit : p*q∣fib (p*q+7)+8) : ∃ i,0<i ∧ i<p*q+7 ∧ p*q∣fib i+8 := by
  obtain ⟨d,dp,dr,minimal⟩:=ord_min S sp sr
  have ds:=minimal S sp sr
  obtain ⟨k,eq⟩:=ord_divides dp dr minimal (inert_period qr)
  have half : phase q (q+1)=(-1,0) := by
    rw [ph_add,qr,show phase q 1=(0,1) from rfl]
    apply Prod.ext <;> dsimp [mul] <;> grobner
  have nodiv : ¬ d∣q+1 := by
    rintro ⟨l,hl⟩
    have pos := period dr l 0
    rw [Nat.add_zero,← hl,half] at pos
    have imposs := congrArg Prod.fst pos
    change -(1:Fin q)=1 at imposs
    have z : (2:Fin q)=0 := by grobner
    have b:=Nat.le_of_dvd (by decide : 0<2) (divides_cast 2 z)
    omega
  have ko : k%2=1 := by
    by_cases ev:k%2=0
    · have ks : k=2*(k/2) := by omega
      apply False.elim;apply nodiv;refine ⟨k/2,?_⟩
      have doubled : 2*(q+1)=2*(d*(k/2)) := by rw [eq,ks];grobner
      omega
    · omega
  have kbig : 3≤k := by
    by_cases one:k=1
    · rw [one,Nat.mul_one] at eq;omega
    · omega
  have mod4 : d%4=0 := by
    have j : (2*(q+1))%4=0 := by omega
    rw [eq,Nat.mul_mod] at j
    have ko' : k%4%2=1 := by omega
    have tab : ∀ i j : Fin 4, j.val%2=1 → (i.val*j.val)%4=0 → i.val=0 := by decide +kernel
    exact tab ⟨d%4,Nat.mod_lt _ (by decide)⟩ ⟨k%4,Nat.mod_lt _ (by decide)⟩ ko' j
  let P := ((p+1)/2)*d
  have rp : ReturnsN p P := by
    have pe : (p+1)=2*((p+1)/2) := by omega
    have de : d=4*(d/4) := by omega
    have e : P=2*(p+1)*(d/4) := by dsimp only [P];grobner
    rw [e];exact ret_multiple (ret_of_phase (by omega) (inert_period pr)) _
  have rq : ReturnsN q P := by
    dsimp only [P];rw [Nat.mul_comm];exact ret_multiple (ret_of_phase (by omega) dr) _
  have triple : 3*d≤2*(q+1) := by
    rw [eq,Nat.mul_comm d k];exact Nat.mul_le_mul_right _ kbig
  have bound:=Nat.mul_le_mul_left ((p+1)/2) triple
  have pe : 2*((p+1)/2)=p+1 := by omega
  have b : 3*P≤(p+1)*(q+1) := by
    dsimp only [P];conv => rhs;rw [←pe]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound
  have pq : p≤p*q := Nat.le_mul_of_pos_right _ (by omega)
  have qq' : q≤p*q := Nat.le_mul_of_pos_left _ (by omega)
  have exp : (p+1)*(q+1)=p*q+p+q+1 := by grobner
  exact early big (Nat.mul_pos (by omega) dp) (by omega) (coprime_ret cp rp rq) hit

private theorem inert_short {p q : Nat} [NeZero q] (lt : p<q) (pp : 2<p) (qq : 10<q)
    (choice : phase q p=(0,1) ∨ phase q p=(-(144:Fin q),-(233:Fin q))) :
    ∃ S,0<S ∧ S<2*(q+1) ∧ phase q S=(1,0) := by
  rcases choice with one|neg
  · refine ⟨p-1,by omega,by omega,?_⟩
    apply cancel_prefix q 1 (p-1) 0
    rw [show 1+(p-1)=p by omega];exact one
  have sq : phase q (2*p)=phase q 26 := by
    rw [show 2*p=p+p by omega,ph_add q p p,neg,show 26=13+13 by decide,ph_add q 13 13,
        show phase q 13=(144,233) from rfl]
    apply Prod.ext <;> dsimp only [mul] <;> grobner
  by_cases small : p<13
  · refine ⟨26-2*p,by omega,by omega,?_⟩
    apply cancel_prefix q (2*p) (26-2*p) 0
    rw [show 2*p+(26-2*p)=26 by omega,Nat.add_zero];exact sq.symm
  by_cases equal : p=13
  · rw [equal,show phase q 13=(144,233) from rfl] at neg
    have x:=congrArg Prod.fst neg
    have y:=congrArg Prod.snd neg
    change (144:Fin q)= -144 at x
    change (233:Fin q)= -233 at y
    have z : (2:Fin q)=0 := by grobner
    have bad:=Nat.le_of_dvd (by decide : 0<2) (divides_cast 2 z)
    omega
  · refine ⟨2*p-26,by omega,by omega,?_⟩
    apply cancel_prefix q 26 (2*p-26) 0
    rw [show 26+(2*p-26)=2*p by omega,Nat.add_zero];exact sq

private theorem five_other {r : Nat} [NeZero r] (pr : IsPrimeN r) (odd : r%2=1) (notFive : r≠5) :
    ¬5*r∣fib (5*r+7)+8 := by
  intro hit
  have hr:=Nat.dvd_trans (Nat.dvd_mul_left r 5) hit
  have pos:=pr.1
  rcases roots (euclid pr) with div|split|inert
  · have lim:=Nat.le_of_dvd (by decide : 0<5) div
    have tab : ∀ i : Fin 6,1<i.val → i.val∣5 → i.val=5 := by decide +kernel
    exact notFive (tab ⟨r,by omega⟩ pos div)
  · have idx : 5*r+7=(r-1)*5+12 := by omega
    have h : r∣fib 12+8 := residue_transfer hr (by rw [idx,period (split_period pos split)])
    change r∣152 at h
    have lim:=Nat.le_of_dvd (by decide : 0<152) h
    have tab : ∀ i : Fin 153,1<i.val → i.val%2=1 → i.val∣152 → i.val=19 := by decide +kernel
    have e:=tab ⟨r,by omega⟩ pos odd h
    change r=19 at e
    subst r;exact (by rw [←fib_power];decide +kernel : ¬5*19∣fib (5*19+7)+8) hit
  · have eq:=cast_zero hr
    rw [natCast_add,← fib_power] at eq
    change (phase r (5*r+7)).2+8=0 at eq
    have half : phase r (r+1)=(-1,0) := by
      rw [ph_add,inert,show phase r 1=(0,1) from rfl]
      apply Prod.ext <;> dsimp only [mul] <;> grobner
    rw [show 5*r+7=2*(r+1)*2+(r+1+2) by omega,period (inert_period inert),
      ph_add r (r+1) 2,half,show phase r 2=(1,1) from rfl] at eq
    dsimp only [mul] at eq
    have rd : r∣7 := divides_cast 7 (by grobner)
    have lim:=Nat.le_of_dvd (by decide : 0<7) rd
    have tab : ∀ i : Fin 8,1<i.val → i.val∣7 → i.val=7 := by decide +kernel
    have e:=tab ⟨r,by omega⟩ pos rd
    change r=7 at e
    subst r;exact (by rw [←fib_power];decide +kernel : ¬5*7∣fib (5*7+7)+8) hit

/-- A product of two different odd primes cannot have its first positive hit at n+7. -/
theorem odd_semiprime_earlier {p q : Nat} (lt : p<q) (hp : IsPrimeN p) (hq : IsPrimeN q)
    (po : p%2=1) (qo : q%2=1) (hit : p*q∣fib (p*q+7)+8) :
    ∃ i,0<i ∧ i<p*q+7 ∧ p*q∣fib i+8 := by
  have pp:=hp.1;have qq:=hq.1
  letI : NeZero p := ⟨by omega⟩
  letI : NeZero q := ⟨by omega⟩
  have cop : p.Coprime q := cp_of_prime hp (fun d => by rcases hq.2 p d with e|e <;> omega)
  have big : 8<p*q := by have :=Nat.mul_le_mul (show 3≤p by omega) (show 3≤q by omega);omega
  by_cases pf:p=5
  · subst p;exact False.elim (five_other hq qo (by omega) hit)
  by_cases qf:q=5
  · subst q;rw [Nat.mul_comm p 5] at hit;exact False.elim (five_other hp po (by omega) hit)
  have nofive (u : Nat) (pr : 1<u) (nf : u≠5) : ¬u∣5 := by
    intro d;have lim:=Nat.le_of_dvd (by decide : 0<5) d
    have tab : ∀ i : Fin 6,1<i.val → i.val∣5 → i.val=5 := by decide +kernel
    exact nf (tab ⟨u,by omega⟩ pr d)
  rcases roots (euclid hp) with d|ps|pi
  · exact False.elim (nofive p pp pf d)
  · rcases roots (euclid hq) with d|qs|qi
    · exact False.elim (nofive q qq qf d)
    · let T:=(p-1)*(q-1)
      have a : ReturnsN p T := ret_multiple (ret_of_phase pp (split_period pp ps)) _
      have b : ReturnsN q T := by
        dsimp only [T];rw [Nat.mul_comm];exact ret_multiple (ret_of_phase qq (split_period qq qs)) _
      have bd:=Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)
      exact early big (Nat.mul_pos (by omega) (by omega)) (by omega) (coprime_ret cop a b) hit
    · rw [Nat.mul_comm p q] at hit ⊢
      exact across_split pp qi ps cop.symm qq hit
  · rcases roots (euclid hq) with d|qs|qi
    · exact False.elim (nofive q qq qf d)
    · exact across_split qq pi qs cop pp hit
    · by_cases small:q≤10
      · have tab : ∀ i j : Fin 11,2<i.val → i.val<j.val → i.val%2=1 → j.val%2=1 →
            i.val≠5 → j.val≠5 → i.val*j.val∣(power (i.val*j.val+7)).2+8 →
            ∃ k : Fin 80,0<k.val ∧ k.val<i.val*j.val+7 ∧ i.val*j.val∣(power k.val).2+8 := by decide +kernel
        obtain ⟨k,pk,bk,dk⟩:=tab ⟨p,by omega⟩ ⟨q,by omega⟩ (show 2<p by omega) lt po qo pf qf (by simpa only [fib_power] using hit)
        exact ⟨k.val,pk,bk,by simpa only [fib_power] using dk⟩
      · have choice:=inert_other hq po qi (Nat.dvd_trans (Nat.dvd_mul_left q p) hit) qo
        obtain ⟨S,sp,short,r⟩:=inert_short lt (by omega) (by omega) choice
        exact shortened_product big (by omega) (by omega) po qo cop pi qi sp short r hit

#print axioms odd_semiprime_earlier
end A214791TwicePrime
