import research.A214791Cubes

/-!
# Remaining possible odd composite Fibonacci moduli

A modular square-root certificate excludes every prime congruent to 3
modulo 4 from the large factors in the final cofactor calculation.
-/
namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

private theorem bAbove (n k : Nat) (h : n<k) : choose n k=0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose,ih k (by omega),ih (k+1) (by omega)]

private theorem bDiagonal (n : Nat) : choose n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,ih,bAbove n (n+1) (by omega)]

private theorem bWeighted (n k : Nat) :
    (k+1)*choose (n+1) (k+1)=(n+1)*choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have step:=ih 0
      simp only [choose, Nat.zero_add, Nat.one_mul, Nat.mul_one] at step ⊢
      omega
    | succ k =>
      have left:=ih k
      have right:=ih (k+1)
      have mid : choose (n+1) (k+1) = choose n k + choose n (k+1) := rfl
      rw [show choose (n+2) (k+2) = choose (n+1) (k+1)+choose (n+1) (k+2) from rfl]
      grind only


private theorem bSum_add (f g : Nat → Nat) (n : Nat) :
    total (fun k => f k+g k) n = total f n + total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih];omega

private theorem bDrop (f : Nat → Nat) (n : Nat) :
    total f (n+1) = f 0 + total (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [show total f (n+2)=total f (n+1)+f (n+1) from rfl,ih,total];omega


private theorem bInterior {p : Nat} (hp : PrimeFactor p) (k : Nat) (hk : 0<k) (lt : k<p) :
    p ∣ choose p k := by
  have w:=bWeighted (p-1) (k-1)
  rw [show p-1+1=p by omega,show k-1+1=k by omega] at w
  have h : p∣k*choose p k := ⟨choose (p-1) (k-1),w⟩
  rcases hp.2 _ _ h with bad|good
  · have := Nat.le_of_dvd hk bad;omega
  · exact good


private theorem total_times (f : Nat→Nat) (n x : Nat) :
    total (fun k=>f k*x) n=total f n*x := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.add_mul]

private def powersum (x n : Nat) := total (fun k=>choose n k*x^k) (n+1)
private theorem binomial_power (x n : Nat) : powersum x n=(1+x)^n := by
  induction n with
  | zero => simp [powersum,total,choose]
  | succ n ih =>
    let left (k : Nat) := choose n k*x^k*x
    let right (k : Nat) := choose n (k+1)*x^(k+1)
    have split (k : Nat) : choose (n+1) (k+1)*x^(k+1)=left k+right k := by
      simp only [left,right,choose,Nat.pow_succ,Nat.add_mul,Nat.mul_assoc]
    have all : (fun k=>choose (n+1) (k+1)*x^(k+1))=(fun k=>left k+right k) := funext split
    have last : right n = 0 := by simp [right,bAbove n (n+1) (by omega)]
    have middle : powersum x n=1+total right n := by
      unfold powersum;rw [bDrop];simp [right,choose]
    have l : total left (n+1)=powersum x n*x := total_times (fun k=>choose n k*x^k) (n+1) x
    change total _ (n+2)=_
    rw [bDrop,all,bSum_add,l,show total right (n+1)=total right n+right n from rfl,last,Nat.pow_succ,←ih,middle]
    change 1*1+((1+total right n)*x+(total right n+0))=(1+total right n)*(1+x)
    grobner

private theorem freshmen (p x : Nat) (pr : PrimeFactor p) :
    (1+x)^p%p=(1+x^p)%p := by
  rw [←binomial_power];unfold powersum;rw [total,bDiagonal]
  have mid (m : Nat) (lt : m<p) : p∣total (fun k=>choose p (k+1)*x^(k+1)) m := by
    induction m with
    | zero => exact Nat.dvd_zero p
    | succ m ih => exact Nat.dvd_add (ih (by omega)) (Nat.dvd_mul_right_of_dvd (bInterior pr (m+1) (by omega) lt) _)
  have pp:=pr.1
  have h:=bDrop (fun k=>choose p k*x^k) (p-1)
  rw [show p-1+1=p by omega] at h
  rw [h];obtain ⟨u,e⟩:=mid (p-1) (by omega)
  rw [e];simp only [choose,Nat.pow_zero,Nat.one_mul]
  rw [Nat.add_right_comm,Nat.add_mul_mod_self_left]

private theorem little_fermat (p x : Nat) (pr : PrimeFactor p) : x^p%p=x%p := by
  induction x with
  | zero => rw [Nat.zero_pow (by have:=pr.1;omega)]
  | succ x ih =>
    rw [Nat.add_comm x 1,freshmen p x pr,Nat.add_mod,ih,←Nat.add_mod]

/-- A prime equal to 3 modulo 4 cannot divide a number with a square root of -1. -/
theorem root_obstruction {q R x : Nat} (prime : PrimeFactor q) (three : q%4=3)
    (cert : R∣x^2+1) : ¬q∣R := by
  intro qr
  have qq:=prime.1
  letI : NeZero q:=⟨by omega⟩
  have eq:=cast_zero (Nat.dvd_trans qr cert)
  rw [natCast_add,natCast_pow] at eq
  have ss : (x:Fin q)^2= -1 := by grobner
  have fp : (x:Fin q)^q=(x:Fin q) := by
    rw [←natCast_pow];apply Fin.ext;exact little_fermat q x prime
  have four : (x:Fin q)^4=1 := by grobner
  have f (k : Nat) : (x:Fin q)^(4*k)=1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [show 4*(k+1)=4*k+4 by omega,pow_add,ih,four];grobner
  have idx := congrArg (fun e : Nat => (x:Fin q)^e) (show q=4*(q/4)+3 by omega)
  rw [pow_add,f] at idx
  rw [idx] at fp
  have twox : (2:Fin q)*x=0 := by grobner
  rcases zero_product prime _ _ twox with bad|bad
  · have bd:=Nat.le_of_dvd (by decide : 0<2) (divides_cast 2 bad);omega
  · have one : (1:Fin q)=0 := by grobner
    have bd:=Nat.le_of_dvd (by decide : 0<1) (divides_cast 1 one);omega

private theorem no_five {n : Nat} (odd : n%2=1) (hit : n∣fib (n+7)+8) : ¬5∣n := by
  intro d
  have z:=terminal_residue d hit (by decide : 0<20) (by decide +kernel)
  have cases : (n+7)%20=2 ∨ (n+7)%20=12 := by omega
  rcases cases with x|x <;> rw [x] at z
  · exact (by decide +kernel : ((A214791PrimePowers.state 5 2).1+8)%5≠0) z
  · exact (by decide +kernel : ((A214791PrimePowers.state 5 12).1+8)%5≠0) z

private theorem divisor_prime {p : Nat} (hp : PrimeFactor p) : IsPrimeN p := by
  refine ⟨hp.1,?_⟩
  rintro d ⟨k,e⟩
  have pp:=hp.1
  have dp : 0<d := by by_cases z:d=0 <;> simp_all <;> omega
  have kp : 0<k := by by_cases z:k=0 <;> simp_all <;> omega
  rcases hp.2 d k (by rw [←e];exact Nat.dvd_refl _) with x|x
  · have a:=Nat.le_of_dvd dp x
    have b:=Nat.le_of_dvd (show 0<p by omega) (show d∣p from ⟨k,e⟩)
    exact Or.inr (by omega)
  · have a:=Nat.le_of_dvd kp x
    have b:=Nat.le_of_dvd (show 0<p by omega) (show k∣p from ⟨d,e.trans (Nat.mul_comm _ _)⟩)
    have same : k=p := by omega
    rw [same] at e
    exact Or.inl (Nat.eq_of_mul_eq_mul_right (by omega : 0<p) (by simpa only [Nat.one_mul] using e.symm : d*p=1*p))

private theorem inverse_algebra {q : Nat} [NeZero q] (a b u v : Fin q) : b*(u^2+u*v-v^2)=u*(a*v+b*u+b*v)-v*(a*u+b*v) := by grobner

theorem even_inverse {q i j : Nat} [NeZero q] (even : j%2=0) (neg : phase q (i+j)=(-1,0)) :
    (phase q i).2=(phase q j).2 := by
  let a:=(phase q i).1;let b:=(phase q i).2
  let u:=(phase q j).1;let v:=(phase q j).2
  have det (t : Nat) : (phase q (2*t)).1^2+(phase q (2*t)).1*(phase q (2*t)).2-(phase q (2*t)).2^2=1 := by
    induction t with
    | zero => change (1:Fin q)^2+1*0-0^2=1;grobner
    | succ t ih =>
      rw [show 2*(t+1)=2*t+2 by omega,ph_add q (2*t) 2,show phase q 2=(1,1) from rfl]
      dsimp only [mul] at ih ⊢;grobner
  have e:=det (j/2);rw [show 2*(j/2)=j by omega] at e
  change u^2+u*v-v^2=1 at e
  rw [ph_add] at neg
  have f:=congrArg Prod.fst neg;have g:=congrArg Prod.snd neg
  change a*u+b*v= -1 at f
  change a*v+b*u+b*v=0 at g
  change b=v
  calc
    b = b*(u^2+u*v-v^2) := by rw [e];grobner
    _ = u*(a*v+b*u+b*v)-v*(a*u+b*v) := inverse_algebra a b u v
    _ = v := by rw [g,f];grobner

private theorem square_terminal {c q : Nat} [NeZero q] (cp : 7≤c) (odd : c%2=1)
    (qp : 1<q) (hit : q∣fib (c*q+7)+8) :
    (phase q q=(0,1) → q∣fib (c+7)+8) ∧ (phase q q=(1,-1) → q∣fib (c-7)+8) := by
  constructor
  · intro split
    have eq : c*q+7=(q-1)*c+(c+7) := by
      have h : q-1+1=q := by omega
      grobner
    exact residue_transfer hit (by rw [eq,period (split_period qp split)])
  · intro inert
    have half : phase q (q+1)=(-1,0) := by
      rw [ph_add,inert,show phase q 1=(0,1) from rfl];apply Prod.ext <;> dsimp only [mul] <;> grobner
    apply residue_transfer hit;apply even_inverse (by omega)
    have idx : c*q+7+(c-7)=2*(q+1)*(c/2)+(q+1) := by
      have cs : 2*(c/2)+1=c := by omega
      have diff : c-7+7=c := by omega
      grobner
    rw [idx,period (inert_period inert),half]

private theorem split211 : phase 211 211≠(1,-1) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem square_cofactor {p q : Nat} (choice : p=3 ∨ p=13) (hq : PrimeFactor q)
    (odd : q%2=1) (hit : p^2*q∣fib (p^2*q+7)+8) : False := by
  have qp:=hq.1
  letI : NeZero q:=⟨by omega⟩
  have hqhit:=Nat.dvd_trans (Nat.dvd_mul_left q (p^2)) hit
  have opts:=roots hq
  rcases choice with h|h <;> subst p
  · have mod9:=terminal_residue (Nat.dvd_mul_right 9 q) hit (by decide : 0<24) (by decide +kernel)
    change ((A214791PrimePowers.state 9 ((9*q+7)%24)).1+8)%9=0 at mod9
    rw [show (9*q+7)%24=(9*(q%8)+7)%24 by omega] at mod9
    have tab : ∀ i : Fin 8,i.val%2=1 → ((A214791PrimePowers.state 9 ((9*i.val+7)%24)).1+8)%9=0 → i.val=3 := by decide +kernel
    have res : q%8=3 := tab ⟨q%8,Nat.mod_lt _ (by decide)⟩ (by change q%8%2=1;omega) mod9
    have cases:=square_terminal (c:=9) (by decide) (by decide) qp hqhit
    have small : q∣5 ∨ q∣995 ∨ q∣9 := by
      rcases opts with d|s|i
      · exact Or.inl d
      · have z:=cases.1 s;rw [←fib_power] at z;exact Or.inr (Or.inl z)
      · have z:=cases.2 i;rw [←fib_power] at z;exact Or.inr (Or.inr z)
    have sel : q∣5 ∨ q∣199 ∨ q∣9 := by
      rcases small with d|d|d
      · exact Or.inl d
      · rcases hq.2 5 199 d with x|x
        · exact Or.inl x
        · exact Or.inr (Or.inl x)
      · exact Or.inr (Or.inr d)
    have bound : q≤199 := by rcases sel with d|d|d <;> have :=Nat.le_of_dvd (by decide) d <;> omega
    have tab2 : ∀ i : Fin 200,1<i.val → i.val%8=3 → (i.val∣5 ∨ i.val∣199 ∨ i.val∣9) → i.val=3 := by decide +kernel
    have eq:=tab2 ⟨q,by omega⟩ qp res sel
    change q=3 at eq;subst q
    exact (by rw [←fib_power];decide +kernel : ¬3^2*3∣fib (3^2*3+7)+8) hit
  · have mod169:=terminal_residue (Nat.dvd_mul_right 169 q) hit (by decide : 0<364) (by decide +kernel)
    change ((A214791PrimePowers.state 169 ((169*q+7)%364)).1+8)%169=0 at mod169
    rw [show (169*q+7)%364=(169*(q%28)+7)%364 by omega] at mod169
    have tab : ∀ i : Fin 28,i.val%2=1 → ((A214791PrimePowers.state 169 ((169*i.val+7)%364)).1+8)%169=0 → i.val=15 := by decide +kernel
    have res : q%28=15 := tab ⟨q%28,Nat.mod_lt _ (by decide)⟩ (by change q%28%2=1;omega) mod169
    have three : q%4=3 := by omega
    have cases:=square_terminal (c:=169) (by decide) (by decide) qp hqhit
    rcases opts with five|split|inert
    · have bd:=Nat.le_of_dvd (by decide : 0<5) five;omega
    · have z:=cases.1 split;rw [←fib_power] at z
      rw [show (power (169+7)).2+8=2706074082469569338358691163510069165 by decide +kernel] at z
      exact root_obstruction (x:=1047719875027619403942473736537962137) hq three (by decide +kernel) z
    · have z:=cases.2 inert;rw [←fib_power] at z
      rw [show (power (169-7)).2+8=64776804192*49555652667603397244917 by decide +kernel] at z
      rcases hq.2 _ _ z with small|large
      · change q∣2^5*3^4*83*211*1427 at small
        have primePow (x k : Nat) (d:q∣x^k) : q∣x := by
          induction k with
          | zero => exact False.elim (by have :=Nat.dvd_one.mp d;omega)
          | succ k ih =>
            rw [Nat.pow_succ] at d;rcases hq.2 _ _ d with dx|dx
            · exact ih dx
            · exact dx
        have factors : q∣2 ∨ q∣3 ∨ q∣83 ∨ q∣211 ∨ q∣1427 := by
          rcases hq.2 _ _ small with u|v
          · rcases hq.2 _ _ u with u|v
            · rcases hq.2 _ _ u with u|v
              · rcases hq.2 _ _ u with u|v
                · exact Or.inl (primePow 2 5 u)
                · exact Or.inr (Or.inl (primePow 3 4 v))
              · exact Or.inr (Or.inr (Or.inl v))
            · exact Or.inr (Or.inr (Or.inr (Or.inl v)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr v)))
        have bd : q≤1427 := by rcases factors with d|d|d|d|d <;> have :=Nat.le_of_dvd (by decide) d <;> omega
        have only : ∀ i : Fin 1428, i.val%28=15 → (i.val∣2 ∨ i.val∣3 ∨ i.val∣83 ∨ i.val∣211 ∨ i.val∣1427) → i.val=211 := by decide +kernel
        have eq:=only ⟨q,by omega⟩ res factors;change q=211 at eq;subst q
        exact split211 inert
      · exact root_obstruction (x:=14305491317748295309159) hq three (by decide +kernel) large

private theorem pair_ident_final (t : Nat) : A214791PrimePowers.pair t=((power t).2,(power t).1+(power t).2) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [A214791PrimePowers.pair,power,ih]

private theorem power_factor {p i j : Nat} (le : i≤j) : p^i∣p^j := by
  refine ⟨p^(j-i),?_⟩
  have eq : j=i+(j-i) := by omega
  exact (congrArg (fun k : Nat=>p^k) eq).trans (Nat.pow_add p i (j-i))

private theorem pure_term (p j : Nat) (prime : IsPrimeN p) (f : firstHit (p^j) (p^j+7)) :
    IsPrimeN (p^j) := by
  cases j with
  | zero =>
    exact False.elim (f.2.2 1 (by decide) (by simp) (Nat.one_dvd _))
  | succ j =>
    cases j with
    | zero => simpa using prime
    | succ j =>
      have h : p^(j+2)∣(A214791PrimePowers.pair (p^(j+2)+7)).1+8 := by simpa only [pair_ident_final,fib_power] using f.2.1
      obtain ⟨i,pi,lt,hit⟩:=A214791PrimePowers.prime_power_excluded p (j+2) prime.1 (by omega) prime.2 h
      exact False.elim (f.2.2 i pi lt (by simpa only [pair_ident_final,fib_power] using hit))

set_option maxRecDepth 10000 in
/-- On the odd branch the first positive Fibonacci hit at n+7 forces n to be prime. -/
theorem odd_first_implies_prime (n : Nat) (odd : n%2=1) (first : firstHit n (n+7)) : IsPrimeN n := by
  obtain ⟨a,p,q,b,c,hp,hq,eq⟩:=odd_first_hit_shape n odd (Or.inl first)
  have notfive:=no_five odd first.2.1
  cases a with
  | succ a =>
    exact False.elim (notfive (Nat.dvd_trans (show 5∣5^(a+1) from ⟨5^a,by rw [Nat.pow_succ,Nat.mul_comm]⟩)
      (show 5^(a+1)∣n from ⟨p^b*q^c,eq⟩)))
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq
    have primes := divisor_prime hp
    have primeq := divisor_prime hq
    by_cases same : p=q
    · subst q;rw [←Nat.pow_add] at eq;subst n;exact pure_term p _ primes first
    cases b with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at eq
      subst n;exact pure_term q _ primeq first
    | succ b =>
      cases c with
      | zero =>
        simp only [Nat.pow_zero,Nat.mul_one] at eq
        subst n;exact pure_term p _ primes first
      | succ c =>
        have pb : p^(b+1)∣n := ⟨q^(c+1),eq⟩
        have qc : q^(c+1)∣n := ⟨p^(b+1),eq.trans (Nat.mul_comm _ _)⟩
        have pp : p∣n := Nat.dvd_trans (by simpa using power_factor (p:=p) (i:=1) (j:=b+1) (by omega)) pb
        have qq : q∣n := Nat.dvd_trans (by simpa using power_factor (p:=q) (i:=1) (j:=c+1) (by omega)) qc
        have oddbase (x : Nat) (d : x∣n) : x%2=1 := by
          by_cases ev:x%2=0
          · have bad:=Nat.dvd_trans (Nat.dvd_of_mod_eq_zero ev) d;omega
          · omega
        have po:=oddbase p pp;have qo:=oddbase q qq
        have cubes:=odd_first_hit_cube_free n odd first
        have small (r j : Nat) (pr : IsPrimeN r) (d : r^(j+1)∣n) : j=0 ∨ j=1 := by
          by_cases big : 3≤j+1
          · exact False.elim (cubes r pr (Nat.dvd_trans (power_factor big) d))
          · omega
        have exception (r : Nat) (pr : IsPrimeN r) (d : r^2∣n) : r=3 ∨ r=13 := by
          by_cases three:r=3
          · exact Or.inl three
          by_cases thirteen:r=13
          · exact Or.inr thirteen
          obtain ⟨i,pos,lt,h⟩:=odd_square_divisor_earlier pr ⟨three,thirteen⟩ odd d first.2.1
          exact False.elim (first.2.2 i pos lt h)
        rcases small p b primes pb with u|u <;> rcases small q c primeq qc with v|v <;> subst b <;> subst c
        · have finaleq : n=p*q := by simpa using eq
          clear eq;subst n
          by_cases lt : p<q
          · obtain ⟨i,pos,l,h⟩:=odd_semiprime_earlier lt primes primeq po qo first.2.1
            exact False.elim (first.2.2 i pos l h)
          · rw [Nat.mul_comm p q] at first
            obtain ⟨i,pos,l,h⟩:=odd_semiprime_earlier (p:=q) (q:=p) (by omega) primeq primes qo po first.2.1
            exact False.elim (first.2.2 i pos l h)
        · have finaleq : n=q^2*p := by simpa using eq.trans (Nat.mul_comm _ _)
          clear eq;subst n
          exact False.elim (square_cofactor (exception q primeq qc) hp po first.2.1)
        · have finaleq : n=p^2*q := by simpa using eq
          clear eq;subst n
          exact False.elim (square_cofactor (exception p primes pb) hq qo first.2.1)
        · have x:=exception p primes pb;have y:=exception q primeq qc
          rcases x with x|x <;> rcases y with y|y <;> subst p <;> subst q
          · exact False.elim (same rfl)
          · subst n;exact False.elim ((by rw [←fib_power];decide +kernel : ¬3^2*13^2∣fib (3^2*13^2+7)+8) first.2.1)
          · subst n;exact False.elim ((by rw [←fib_power];decide +kernel : ¬13^2*3^2∣fib (13^2*3^2+7)+8) first.2.1)
          · exact False.elim (same rfl)

end A214791TwicePrime
#print axioms A214791TwicePrime.odd_first_implies_prime

