import research.A214791EvenCofactors

/-!
# A short common Fibonacci period for integers with two distinct large prime factors

A prime p≥7 has a period of the form 4h with 7h≤4p. A period for p^e
scales by p at each lift. Two coprime groups of prime powers therefore
have a common period 4H with 49H≤16 times their product. This factor of
49/16 is what makes reflecting an odd first Fibonacci hit give a shorter hit.
-/
namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

def ReturnsN (m t : Nat) : Prop :=
  ∃ a b : Nat, (power t).1=1+m*a ∧ (power t).2=m*b

theorem ret_of_phase {m t : Nat} [NeZero m] (hm : 1<m) (ret : phase m t=(1,0)) : ReturnsN m t := by
  have x:=congrArg (fun z : Fin m × Fin m => z.1.val) ret
  have y:=congrArg (fun z : Fin m × Fin m => z.2.val) ret
  change (power t).1%m=1%m at x
  change (power t).2%m=0%m at y
  rw [Nat.mod_eq_of_lt hm] at x
  rw [Nat.zero_mod] at y
  refine ⟨(power t).1/m,(power t).2/m,?_,?_⟩
  · have h:=Nat.div_add_mod (power t).1 m;rw [x] at h;omega
  · have h:=Nat.div_add_mod (power t).2 m;rw [y] at h;omega

theorem phase_of_ret {m t : Nat} [NeZero m] (ret : ReturnsN m t) : phase m t=(1,0) := by
  obtain ⟨a,b,h,g⟩:=ret
  apply Prod.ext <;> apply Fin.ext
  · change (power t).1%m=1%m
    rw [h,Nat.add_mul_mod_self_left]
  · change (power t).2%m=0%m
    simp [g]

private theorem expand {m T a b : Nat} (ha : (power T).1=1+m*a) (hb : (power T).2=m*b) (k : Nat) :
    ∃ c d, (power (T*k)).1=1+k*m*a+m*m*c ∧ (power (T*k)).2=k*m*b+m*m*d := by
  induction k with
  | zero => exact ⟨0,0,by simp [power],by simp [power]⟩
  | succ k ih =>
    obtain ⟨c,d,hu,hv⟩:=ih
    refine ⟨c+a*(k*a+m*c)+b*(k*b+m*d),d+b*(k*a+m*c)+(a+b)*(k*b+m*d),?_,?_⟩
    all_goals rw [Nat.mul_succ,power_add];dsimp [product];rw [ha,hb,hu,hv];grobner

theorem ret_multiple {m T : Nat} (r : ReturnsN m T) (k : Nat) : ReturnsN m (T*k) := by
  obtain ⟨a,b,ha,hb⟩:=r
  obtain ⟨c,d,hu,hv⟩:=expand ha hb k
  exact ⟨k*a+m*c,k*b+m*d,by grobner,by grobner⟩

private theorem lift {m p T : Nat} (r : ReturnsN m T) (div : p∣m) : ReturnsN (m*p) (T*p) := by
  obtain ⟨a,b,ha,hb⟩:=r
  obtain ⟨c,d,hu,hv⟩:=expand ha hb p
  obtain ⟨s,hs⟩:=div
  exact ⟨a+s*c,b+s*d,by grobner,by grobner⟩

private theorem coprime_ret {a b T : Nat} (cop : a.Coprime b) (ra : ReturnsN a T) (rb : ReturnsN b T) :
    ReturnsN (a*b) T := by
  obtain ⟨u,v,h,g⟩:=ra
  obtain ⟨w,z,hb,gb⟩:=rb
  have adm : a ∣ (power T).1-1 := ⟨u,by omega⟩
  have bdm : b ∣ (power T).1-1 := ⟨w,by omega⟩
  obtain ⟨r,hr⟩:=cop.mul_dvd_of_dvd_of_dvd adm bdm
  obtain ⟨s,hs⟩:=cop.mul_dvd_of_dvd_of_dvd (show a∣(power T).2 from ⟨v,g⟩) (show b∣(power T).2 from ⟨z,gb⟩)
  exact ⟨r,s,by omega,hs⟩

private def IsPrimeN (p : Nat) : Prop := 1<p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p

private theorem choose_prime (m : Nat) (hm : 1<m) : ∃ p, IsPrimeN p ∧ p∣m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases reducible : ∃ d : Nat, d∣m ∧ 1<d ∧ d<m
    · obtain ⟨d,hd,lo,lt⟩:=reducible
      obtain ⟨p,hp,pd⟩:=ih d lt lo
      exact ⟨p,hp,Nat.dvd_trans pd hd⟩
    · refine ⟨m,⟨hm,?_⟩,Nat.dvd_refl _⟩
      intro d hd
      have lt:=Nat.le_of_dvd (show 0<m by omega) hd
      by_cases a : 1<d
      · by_cases b : d<m
        · exact False.elim (reducible ⟨d,hd,a,b⟩)
        · exact Or.inr (by omega)
      · by_cases z : d=0
        · subst d;simp at hd;omega
        · exact Or.inl (by omega)

private theorem cp_of_prime {p m : Nat} (prime : IsPrimeN p) (nd : ¬p∣m) : p.Coprime m := by
  rcases prime.2 _ (Nat.gcd_dvd_left p m) with h|h
  · exact h
  · exact False.elim (nd (h ▸ Nat.gcd_dvd_right p m))

private theorem euclid {p : Nat} (prime : IsPrimeN p) : PrimeFactor p := by
  refine ⟨prime.1,?_⟩
  intro x y h
  by_cases hx : p∣x
  · exact Or.inl hx
  · exact Or.inr ((cp_of_prime prime hx).dvd_of_dvd_mul_left h)

private theorem peel {p : Nat} (hp : 1<p) (m : Nat) (hm : 0<m) :
    ∃ e r, m=p^e*r ∧ ¬p∣r := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases div : p∣m
    · obtain ⟨q,hq⟩:=div
      have pos : 0<q := by by_cases z:q=0 <;> simp_all <;> omega
      have lt : q<m := by
        have h:=Nat.mul_lt_mul_of_pos_right hp pos;simpa [hq] using h
      obtain ⟨e,r,g,nr⟩:=ih q lt pos
      exact ⟨e+1,r,by rw [hq,g,Nat.pow_succ];grobner,nr⟩
    · exact ⟨0,m,by simp,div⟩

def Clean (m : Nat) := ¬2∣m ∧ ¬3∣m ∧ ¬5∣m

private theorem clean_div {m r : Nat} (ok : Clean m) (d : r∣m) : Clean r :=
  ⟨fun h=>ok.1 (Nat.dvd_trans h d), fun h=>ok.2.1 (Nat.dvd_trans h d),
    fun h=>ok.2.2 (Nat.dvd_trans h d)⟩

private theorem large_period {p : Nat} (prime : IsPrimeN p) (ok : Clean p) :
    ∃ h, 0<h ∧ ReturnsN p (4*h) ∧ 7*h≤4*p := by
  have pos:=prime.1
  obtain ⟨two,three,five⟩:=ok
  have large : 7≤p := by
    by_cases sm : p<7
    · have tab : ∀ i : Fin 7, 1<i.val → 2∣i.val ∨ 3∣i.val ∨ 5∣i.val := by decide +kernel
      rcases tab ⟨p,sm⟩ pos with h|h|h <;> contradiction
    · omega
  letI : NeZero p := ⟨by omega⟩
  rcases roots (euclid prime) with div|split|inert
  · have := Nat.le_of_dvd (by decide : 0<5) div;omega
  · refine ⟨(p-1)/2,by omega,?_,by omega⟩
    have ret:=ret_multiple (ret_of_phase pos (split_period pos split)) 2
    rwa [show 4*((p-1)/2)=(p-1)*2 by omega]
  · refine ⟨(p+1)/2,by omega,?_,by omega⟩
    rw [show 4*((p+1)/2)=2*(p+1) by omega]
    exact ret_of_phase pos (inert_period inert)

private theorem pp_period {p : Nat} (prime : IsPrimeN p) (ok : Clean p) (e : Nat) :
    ∃ h, 0<h ∧ ReturnsN (p^(e+1)) (4*h) ∧ 7*h≤4*p^(e+1) := by
  induction e with
  | zero => simpa using large_period prime ok
  | succ e ih =>
    obtain ⟨h,pos,r,bd⟩:=ih
    have div : p∣p^(e+1) := ⟨p^e,by rw [Nat.pow_succ,Nat.mul_comm]⟩
    have ret:=lift r div
    refine ⟨h*p,Nat.mul_pos pos (by have := prime.1;omega),?_,?_⟩
    · rwa [Nat.pow_succ p (e+1),← Nat.mul_assoc]
    · have ht:=Nat.mul_le_mul_right p bd
      rw [Nat.pow_succ p (e+1)]
      simpa only [Nat.mul_assoc] using ht

/-- A clean modulus is a prime power or has a substantially shorter period. -/
theorem clean_period (m : Nat) (hm : 1<m) (ok : Clean m) :
    ∃ h, 0<h ∧ ReturnsN m (4*h) ∧ 7*h≤4*m ∧
      ((∃ p e, PrimeFactor p ∧ m=p^(e+1)) ∨ 49*h≤16*m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨p,prime,div⟩:=choose_prime m hm
    obtain ⟨e,r,eq,nd⟩:=peel prime.1 m (by omega)
    cases e with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ div))
    | succ e =>
      let q:=p^(e+1)
      change m=q*r at eq
      have ph:=prime.1
      have qbig : 1<q := by
        have a:=Nat.pow_pos (show 0<p by omega) (n:=e)
        change 1<p^(e+1);rw [Nat.pow_succ];have b:=Nat.mul_le_mul_right p (show 1≤p^e by omega);omega
      have rpos : 0<r := by by_cases z:r=0 <;> simp_all <;> omega
      obtain ⟨u,pu,ru,bu⟩:=pp_period prime (clean_div ok div) e
      change ReturnsN q (4*u) at ru
      change 7*u≤4*q at bu
      by_cases one : r=1
      · have mq : m=q := by simpa [one] using eq
        rw [mq]
        exact ⟨u,pu,ru,bu,Or.inl ⟨p,e,euclid prime,rfl⟩⟩
      · have lt : r<m := by simpa [eq] using Nat.mul_lt_mul_of_pos_right qbig rpos
        have rd : r∣m := ⟨q,eq.trans (Nat.mul_comm _ _)⟩
        obtain ⟨v,pv,rv,bv,_⟩:=ih r lt (by omega) (clean_div ok rd)
        have cop:= (cp_of_prime prime nd).pow_left (e+1)
        have rqu:=ret_multiple ru v
        have rrv:=ret_multiple rv u
        rw [show 4*u*v=4*(u*v) by grobner] at rqu
        rw [show 4*v*u=4*(u*v) by grobner] at rrv
        have joined:= coprime_ret cop rqu rrv
        have product:=Nat.mul_le_mul bu bv
        have strong : 49*(u*v)≤16*m := by
          rw [eq]; simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using product
        refine ⟨u*v,Nat.mul_pos pu pv,eq ▸ joined,by omega,Or.inr strong⟩

private theorem coprime_clean {m : Nat} (ok : Clean m) : Nat.Coprime 2 m ∧ Nat.Coprime 10 m := by
  have prime (p : Nat) (choice : p=2 ∨ p=5) : IsPrimeN p := by
    have pos : 1<p := by rcases choice with h|h <;> omega
    refine ⟨pos,?_⟩
    intro d hd
    have bound:=Nat.le_of_dvd (show 0<p by omega) hd
    have tab : ∀ i : Fin 6, ∀ j : Fin 6, (j.val=2 ∨ j.val=5) → i.val∣j.val → i.val=1 ∨ i.val=j.val := by decide +kernel
    have pp : p<6 := by rcases choice with h|h <;> omega
    exact tab ⟨d,by omega⟩ ⟨p,pp⟩ choice hd
  have two:=cp_of_prime (prime 2 (Or.inl rfl)) ok.1
  have five:=cp_of_prime (prime 5 (Or.inr rfl)) ok.2.2
  exact ⟨two,two.mul_left five⟩

/-- For n equal to twice or ten times a clean m, the only exceptions to the
period bound are the single-prime-power cases. -/
theorem even_shape (base m : Nat) (b : base=2 ∨ base=10) (hm : 0<m) (ok : Clean m) :
    m=1 ∨ (∃ p j, PrimeFactor p ∧ m=p^(j+1)) ∨
      ∃ T, 0<T ∧ T%2=0 ∧ ReturnsN (base*m) T ∧ 49*T≤96*(base*m) := by
  by_cases one : m=1
  · exact Or.inl one
  obtain ⟨h,pos,r,_,split⟩:=clean_period m (by omega) ok
  rcases split with oneprime|short
  · exact Or.inr (Or.inl oneprime)
  apply Or.inr;apply Or.inr
  have cp:=coprime_clean ok
  rcases b with b|b <;> subst base
  · refine ⟨12*h,by omega,by omega,?_,by omega⟩
    have two : ReturnsN 2 3 := ret_of_phase (by decide) (by decide +kernel)
    have a:=ret_multiple two (4*h)
    have z:=ret_multiple r 3
    rw [show 3*(4*h)=12*h by omega] at a
    rw [show 4*h*3=12*h by omega] at z
    exact coprime_ret cp.1 a z
  · refine ⟨60*h,by omega,by omega,?_,by omega⟩
    have ten : ReturnsN 10 60 := ret_of_phase (by decide) (by decide +kernel)
    have z:=ret_multiple r 15
    rw [show 4*h*15=60*h by omega] at z
    exact coprime_ret cp.2 (ret_multiple ten h) z

theorem residue_transfer {n t i : Nat} [NeZero n] (hit : n∣fib t+8)
    (same : (phase n t).2=(phase n i).2) : n∣fib i+8 := by
  have h:=cast_zero hit
  apply divides_cast (fib i+8)
  change ((power t).2:Fin n)=((power i).2:Fin n) at same
  rw [fib_power,fib_power] at same
  simpa only [natCast_add,same] using h

/-- Reflection in an even period P<2t gives an earlier positive hit at an odd t. -/
theorem earlier_of_period {n t P : Nat} (nz : 0<n) (odd : t%2=1) (pp : 0<P)
    (even : P%2=0) (short : P<2*t) (ret : ReturnsN n P) (hit : n∣fib t+8) :
    ∃ i, 0<i ∧ i<t ∧ n∣fib i+8 := by
  letI : NeZero n := ⟨by omega⟩
  have rt:=phase_of_ret ret
  by_cases small : P≤t
  · have pos : 0<t%P := by
      by_cases z : t%P=0
      · have d:=Nat.dvd_of_mod_eq_zero z
        have dt:=Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even) d
        omega
      · omega
    exact ⟨t%P,pos,by have :=Nat.mod_lt t pp;omega,residue_transfer hit (congrArg Prod.snd (index_mod rt t))⟩
  · refine ⟨P-t,by omega,by omega,?_⟩
    apply residue_transfer hit
    exact inverse_odd t (P-t) (by omega) (by rw [show t+(P-t)=P by omega];exact rt)

private theorem modulus_check {n m T t : Nat} [NeZero m] (md : m∣n)
    (ret : phase m T=(1,0)) (hit : n∣fib t+8) :
    (phase m (t%T)).2+8=0 := by
  have h:=cast_zero (Nat.dvd_trans md hit)
  rw [natCast_add,← fib_power] at h
  change (phase m t).2+8=0 at h
  rwa [index_mod ret] at h

theorem plus_shape {n : Nat} (even : n%2=0) (hit : n∣fib (n+7)+8) :
    ∃ b m, (b=2 ∨ b=10) ∧ 0<m ∧ Clean m ∧ n=b*m := by
  have h2:=modulus_check (Nat.dvd_of_mod_eq_zero even) (show phase 2 3=(1,0) by decide +kernel) hit
  have tab : ∀ i : Fin 3, (phase 2 i.val).2+8=0 → i.val=0 := by decide +kernel
  have t:=tab ⟨(n+7)%3,Nat.mod_lt _ (by decide)⟩ h2
  change (n+7)%3=0 at t
  have nn : ¬4∣n := by
    intro d
    have h:=modulus_check d (show phase 4 6=(1,0) by decide +kernel) hit
    have idx : (n+7)%6=3 := by omega
    rw [idx] at h
    exact (by decide +kernel : (phase 4 3).2+8≠0) h
  have n25 : ¬25∣n := by
    intro d
    have h:=modulus_check d (show phase 25 100=(1,0) by decide +kernel) hit
    have idx : (n+7)%100=57 := by omega
    rw [idx] at h
    exact (by decide +kernel : (phase 25 57).2+8≠0) h
  by_cases five : 5∣n
  · refine ⟨10,n/10,Or.inr rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩
  · refine ⟨2,n/2,Or.inl rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩

/-- Every even A214791 candidate other than 26 has an earlier positive hit. -/
theorem even_earlier (n : Nat) (even : n%2=0) (neq : n≠26) (hit : n∣fib (n+7)+8) :
    ∃ i, 0<i ∧ i<n+7 ∧ n∣fib i+8 := by
  obtain ⟨b,m,bases,pos,ok,eq⟩:=plus_shape even hit
  rcases even_shape b m bases pos ok with one|⟨p,j,hp,hj⟩|⟨T,hT,ev,ret,short⟩
  · subst m;simp only [Nat.mul_one] at eq;subst n
    rcases bases with h|h <;> subst b
    · exact ⟨3,by decide,by decide,by decide +kernel⟩
    · exact False.elim ((by decide +kernel : ¬10∣fib (10+7)+8) hit)
  · subst m;subst n
    rcases bases with h|h <;> subst b
    · obtain ⟨h,e⟩:=twice_prime_power hp (by omega : 0<j+1) hit
      rw [h,e] at neq
      contradiction
    · exact False.elim (cofactor10 hp j hit)
  · rw [←eq] at ret short
    exact earlier_of_period (by omega) (by omega) hT ev (by omega) ret hit

end A214791TwicePrime
