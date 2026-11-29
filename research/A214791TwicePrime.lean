import Std

/-!
# Twice-prime indices in A214791
If 2p divides F_(2p+7)+8 and p is prime, then p=13.
The binomial identity F_(2n+t)=∑_k C(n,k)F_(k+t) plays the role of Frobenius.
-/
namespace A214791TwicePrime
open scoped Fin.NatCast
open Lean.Grind.Semiring

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1,k+1 => choose n k + choose n (k+1)

private theorem above (n k : Nat) (h : n<k) : choose n k=0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose,ih k (by omega),ih (k+1) (by omega)]

private theorem diagonal (n : Nat) : choose n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,ih,above n (n+1) (by omega)]

private theorem weighted (n k : Nat) :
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

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k+f k

private theorem sum_add (f g : Nat → Nat) (n : Nat) :
    total (fun k => f k+g k) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih];omega

private theorem drop (f : Nat → Nat) (n : Nat) :
    total f (n+1) = f 0 + total (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [show total f (n+2)=total f (n+1)+f (n+1) from rfl,ih,total];omega

def binomialFib (n t : Nat) := total (fun k => choose n k * fib (t+k)) (n+1)

private theorem sum_succ (n t : Nat) : binomialFib (n+1) t = binomialFib n t + binomialFib n (t+1) := by
  let left (k : Nat) := choose n k * fib (t+1+k)
  let right (k : Nat) := choose n (k+1) * fib (t+(k+1))
  have split (k : Nat) : choose (n+1) (k+1)*fib (t+(k+1)) = left k+right k := by
    simp [left,right,choose,Nat.add_assoc,Nat.add_mul,Nat.add_comm 1 k]
  have all : (fun k => choose (n+1) (k+1)*fib (t+(k+1)))=(fun k => left k+right k) := funext split
  have last : right n = 0 := by simp [right,above n (n+1) (by omega)]
  have middle : binomialFib n t=fib t+total right n := by
    unfold binomialFib;rw [drop];simp [right,choose]
  change total _ (n+2)=_
  rw [drop,all,sum_add,show total right (n+1)=total right n+right n from rfl,last,middle]
  change 1*fib (t+0)+(total left (n+1)+(total right n+0)) = fib t+total right n+total left (n+1)
  simp only [Nat.add_zero,Nat.one_mul]
  omega

theorem convolution (n t : Nat) : binomialFib n t = fib (2*n+t) := by
  induction n generalizing t with
  | zero => simp [binomialFib,total,choose]
  | succ n ih =>
    rw [sum_succ,ih,ih]
    have arg : 2*(n+1)+t=(2*n+t)+2 := by omega
    rw [arg,fib]
    simp [Nat.add_assoc]

def PrimeFactor (p : Nat) := 1<p ∧ ∀ x y : Nat, p∣x*y → p∣x ∨ p∣y

private theorem interior {p : Nat} (hp : PrimeFactor p) (k : Nat) (hk : 0<k) (lt : k<p) :
    p ∣ choose p k := by
  have w:=weighted (p-1) (k-1)
  rw [show p-1+1=p by omega,show k-1+1=k by omega] at w
  have h : p∣k*choose p k := ⟨choose (p-1) (k-1),w⟩
  rcases hp.2 _ _ h with bad|good
  · have := Nat.le_of_dvd hk bad;omega
  · exact good

private theorem middle_divides {p : Nat} (hp : PrimeFactor p) (t m : Nat) (hm : m<p) :
    p ∣ total (fun k => choose p (k+1)*fib (t+(k+1))) m := by
  induction m with
  | zero => exact Nat.dvd_zero p
  | succ m ih =>
    apply Nat.dvd_add (ih (by omega))
    exact Nat.dvd_mul_right_of_dvd (interior hp (m+1) (by omega) hm) _

/-- The congruence F_(2p+t) ≡ F_t + F_(p+t) for every prime p. -/
theorem frobenius {p : Nat} (hp : PrimeFactor p) (t : Nat) :
    fib (2*p+t)%p = (fib t+fib (p+t))%p := by
  rw [← convolution]
  unfold binomialFib
  rw [total,diagonal]
  have n := hp.1
  have split:=drop (fun k=>choose p k*fib (t+k)) (p-1)
  rw [show p-1+1=p by omega] at split
  rw [split]
  have hm:=middle_divides hp t (p-1) (by omega)
  rcases hm with ⟨u,hu⟩
  simp only [choose,Nat.add_zero,Nat.one_mul] at *
  rw [hu,Nat.add_comm t p]
  rw [Nat.add_right_comm, Nat.add_mul_mod_self_left]

private def power : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 => let (a,b):=power n; (b,a+b)

private theorem fib_power (n : Nat) : (power n).2 = fib n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    change (power n).2+(power (n+1)).2=fib n+fib (n+1)
    rw [fib_power n,fib_power (n+1)]

private def product (x y : Nat × Nat) : Nat × Nat :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)

private theorem power_add (i j : Nat) : power (i+j) = product (power i) (power j) := by
  induction j with
  | zero => simp [power,product]
  | succ j ih =>
    rw [Nat.add_succ]
    change ((power (i+j)).2,(power (i+j)).1+(power (i+j)).2)=_
    rw [ih]
    simp only [product,power]
    congr 1 <;> grobner

private theorem det_sq (p : Nat) [NeZero p] (n : Nat) :
    let a : Fin p := (power n).1
    let b : Fin p := (power n).2
    (a^2+a*b-b^2)^2=1 := by
  induction n with
  | zero => change (((1:Fin p)^2+1*0-0^2)^2)=1; grobner
  | succ n ih =>
    dsimp only [power] at *
    have eq : (((power n).1+(power n).2 : Nat):Fin p)=
      ((power n).1:Fin p)+((power n).2:Fin p) := natCast_add ..
    rw [eq]
    grobner

private theorem zero_product {p : Nat} [NeZero p] (hp : PrimeFactor p) (x y : Fin p)
    (eq : x*y=0) : x=0 ∨ y=0 := by
  have val := congrArg Fin.val eq
  have h : p ∣ x.val*y.val := Nat.dvd_of_mod_eq_zero (by simpa [Fin.val_mul] using val)
  rcases hp.2 _ _ h with h|h
  · exact Or.inl (Fin.ext (by simpa [Nat.mod_eq_of_lt x.isLt] using Nat.mod_eq_zero_of_dvd h))
  · exact Or.inr (Fin.ext (by simpa [Nat.mod_eq_of_lt y.isLt] using Nat.mod_eq_zero_of_dvd h))

private theorem cast_frobenius {p : Nat} [NeZero p] (hp : PrimeFactor p) (t : Nat) :
    (fib (2*p+t):Fin p)=(fib t:Fin p)+(fib (p+t):Fin p) := by
  rw [← natCast_add]
  apply Fin.ext
  exact frobenius hp t

private theorem algebra {p : Nat} [NeZero p] (hp : PrimeFactor p) (a b : Fin p)
    (u : a^2+b^2=a+1) (v : 2*a*b+b^2=b)
    (det : (a^2+a*b-b^2)^2=1) (hit : 13*a+21*b+21=0) :
    (5:Fin p)=0 ∨ (13:Fin p)=0 ∨ (42:Fin p)=0 := by
  have prod : b*(2*a+b-1)=0 := by clear u det hit hp; grobner
  rcases zero_product hp _ _ prod with hb|trace
  · left
    subst b
    have eq : a^2=a+1 := by clear det hit v prod hp; grobner
    have sq : (a^2)^2=1 := by clear hit v prod hp u eq; grobner
    clear det hit u v prod hp
    rw [eq] at sq
    have lin : 3*a+1=0 := by grobner
    have k : (3*a)^2=1 := by clear eq sq; grobner
    clear sq
    grobner
  · clear det prod v
    have prod : (5:Fin p)*(a*(a-1))=0 := by clear hp hit; grobner
    rcases zero_product hp _ _ prod with h|h
    · exact Or.inl h
    rcases zero_product hp _ _ h with zero|one
    · exact Or.inr (Or.inr (by clear u prod hp; grobner))
    · exact Or.inr (Or.inl (by clear u prod hp; grobner))

private theorem fib_succ (j : Nat) : fib (j+1)=(power j).1+(power j).2 := (fib_power (j+1)).symm

private theorem fib_seven (j : Nat) : fib (j+7)=13*(power j).1+21*(power j).2 := by
  rw [← fib_power,power_add,show power 7=(8,13) from rfl]
  simp only [product]
  grobner

private theorem cast_zero {p : Nat} [NeZero p] {x : Nat} (h : p∣x) : (x : Fin p)=0 :=
  Fin.ext (Nat.mod_eq_zero_of_dvd h)

private theorem divides_cast {p : Nat} [NeZero p] (x : Nat) (h : (x:Fin p)=0) : p∣x :=
  Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)

private theorem possible {p : Nat} (hp : PrimeFactor p) (hit : 2*p∣fib (2*p+7)+8) :
    p∣5 ∨ p∣13 ∨ p∣42 := by
  have hp1:=hp.1
  letI : NeZero p := ⟨by omega⟩
  let a : Fin p := (power p).1
  let b : Fin p := (power p).2
  have dbl : power (2*p) = product (power p) (power p) := by
    rw [show 2*p=p+p by omega,power_add]
  have h0 := cast_frobenius hp 0
  simp only [Nat.add_zero,← fib_power,dbl,show power 0=(1,0) from rfl,
    product,natCast_add,natCast_mul,natCast_zero] at h0
  have v : 2*a*b+b^2=b := by dsimp [a,b]; grobner
  have h1 := cast_frobenius hp 1
  simp only [fib_succ,dbl,show power 0=(1,0) from rfl,product,natCast_add,natCast_mul,natCast_one,natCast_zero] at h1
  have u : a^2+b^2=a+1 := by dsimp [a,b] at *; grobner
  have h7 := cast_frobenius hp 7
  have h := cast_zero (p:=p) (Nat.dvd_trans (show p∣2*p from Nat.dvd_mul_left p 2) hit)
  rw [natCast_add] at h
  rw [h7,show fib 7=13 from rfl,fib_seven] at h
  simp only [natCast_add,natCast_mul] at h
  have line : 13*a+21*b+21=0 := by dsimp [a,b]; grobner
  rcases algebra hp a b u v (det_sq p p) line with h|h|h
  · exact Or.inl (divides_cast _ h)
  · exact Or.inr (Or.inl (divides_cast _ h))
  · exact Or.inr (Or.inr (divides_cast _ h))

/-- The necessary Fibonacci congruence alone forces p=13; first-hit minimality is unnecessary. -/
theorem twice_prime {p : Nat} (hp : PrimeFactor p) (hit : 2*p∣fib (2*p+7)+8) : p=13 := by
  have upper : p≤42 := by
    rcases possible hp hit with h|h|h
    · have := Nat.le_of_dvd (by decide : 0<5) h; omega
    · have := Nat.le_of_dvd (by decide : 0<13) h; omega
    · exact Nat.le_of_dvd (by decide : 0<42) h
  have small : ∀ i : Fin 43, 1<i.val → 2*i.val ∣ (power (2*i.val+7)).2+8 → i.val=13 :=
    by decide +kernel
  apply small ⟨p,by omega⟩ hp.1
  simpa only [fib_power] using hit

end A214791TwicePrime
