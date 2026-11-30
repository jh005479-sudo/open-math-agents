import OMAStatements.S_oeis_a336893

/-!
# Growth and residue balance in the greedy coprime-concatenation sequence

David James Sycamore and Michael De Vlieger ask whether their greedy
sequence contains every positive integer. M. F. Hasler's November 2020
OEIS comment, crediting several OEIS editors, proves existence of the
next term by extending the concatenation to a prime. The original entry
is https://oeis.org/A336893 and @max-otc formalized it in #58201.

For a prefix with digit sum S, put k = floor(log_10(S+100))+3 and
K=10^k. Appending a k-digit block u (padded with zeros) followed by its
digitwise nines' complement adds (K-1)(u+1) after the decimal shift,
and increases the digit sum by exactly 9k. Use two blocks with widths
k and k+1 after a leading 1 or 2 chosen so the new total digit sum T is
coprime to 3. The blocks change the final concatenation in increments
A=(K-1)(10K)^2 and B=10K-1. The identity B*Q-10*A=9, where
Q=(10K)^2-9*(10K)-9, gives block coordinates u,v making the final
concatenation 1 modulo T. Moving (u,v) by i*(B,-A) leaves this
concatenation unchanged modulo T but changes Q*u+10*v by 9i. Thus all T
coordinate pairs are distinct. They fit in the blocks since T is at
most K. T exceeds S, which is at least the number of occupied positive
entries. A fresh admissible continuation therefore occurs in 4k+3 digits.

The entry at index n+1 is O(n^4 (log n)^4). The cumulative digit sum
has exact order n log n. For the lower bound, the generating function
for digit sums up to a power of ten bounds the count of exceptionally
sparse decimal strings. The number of terms congruent to 1 modulo 3
minus the number congruent to 2 is exactly the current digit sum modulo 3. The remaining hypotheses ask
for finitely many prefixes coprime after appending a specified target.
For a target m not divisible by 3, the threshold only counts smaller
positive competitors in residue classes 0 and m modulo 3. Unconditional
positive-integer coverage remains open.
-/

namespace ParallelDecimal
open OMA.S_oeis_a336893 Nat Finset

theorem dig_append (l:List ℕ) (x:ℕ) : digSum (l++[x])=digSum l+(Nat.digits 10 x).sum := by simp [digSum]
theorem cat_append (l:List ℕ) (x:ℕ) : cat (l++[x])=cat l*10^(Nat.digits 10 x).length+x := by simp [cat]

theorem tune_pair (T k C : ℕ) (tp:0< T) (small:T≤10^k) (three:¬3∣T) :
    ∃u v : ℕ → ℕ, (∀i, u i<10^k ∧ v i<10^(k+1) ∧
      ((C+(10^k-1)*(10^(k+1))^2*u i+(10^(k+1)-1)*v i:ℕ):ZMod T)=1) ∧
      ∀i<T,∀j<T,u i=u j → v i=v j → i=j := by
  let : NeZero T := ⟨tp.ne'⟩
  let K : ZMod T := 10^k
  let E : ZMod T := 10^(k+1)
  let A := (K-1)*E^2
  let B := E-1
  let Q := E^2-9*E-9
  have ee : E=10*K := by simp [E,K,pow_succ,mul_comm]
  have ident : B*Q-10*A=9 := by dsimp [B,Q,A];rw [ee];ring
  have cp : Nat.Coprime 9 T := by
    have c := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr three
    exact (by simpa using c.pow_left 2)
  obtain ⟨U,unit⟩ := (ZMod.isUnit_iff_coprime 9 T).mpr cp
  have un : (U:ZMod T)=9 := unit
  let w : ZMod T := ↑(U⁻¹)*(1-(C:ZMod T))
  have nine : 9*w=1-(C:ZMod T) := by rw [←un];dsimp [w];rw [←mul_assoc];simp
  let u (i:ℕ) : ZMod T := -10*w+B*i
  let v (i:ℕ) : ZMod T := Q*w-A*i
  have encode (i:ℕ) : A*u i+B*v i=9*w := by dsimp [u,v];linear_combination w*ident
  have decode (i:ℕ) : Q*u i+10*v i=9*i := by dsimp [u,v];linear_combination (i:ZMod T)*ident
  refine ⟨fun i => (u i).val,fun i => (v i).val,?_,?_⟩
  · intro i
    have ub := (ZMod.val_lt (u i)).trans_le small
    have vb := (ZMod.val_lt (v i)).trans_le (small.trans (Nat.pow_le_pow_right (by decide) (show k≤k+1 by omega)))
    refine ⟨ub,vb,?_⟩
    have one (n:ℕ) : 1≤10^n := Nat.one_le_pow _ _ (by decide)
    push_cast [Nat.cast_sub (one k),Nat.cast_sub (one (k+1))]
    simp only [ZMod.natCast_zmod_val]
    change (C:ZMod T)+A*u i+B*v i=1
    rw [add_assoc,encode,nine]
    ring
  · intro i il j jl eu ev
    have ueq : u i=u j := ZMod.val_injective _ eu
    have veq : v i=v j := ZMod.val_injective _ ev
    have e : 9*(i:ZMod T)=9*(j:ZMod T) := by rw [←decode,←decode,ueq,veq]
    rw [←un] at e
    have eqc : (i:ZMod T)=(j:ZMod T) := (Units.isUnit U).mul_left_cancel e
    simpa only [Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt jl] using (ZMod.natCast_eq_natCast_iff' i j T).mp eqc

set_option maxHeartbeats 2500000 in
theorem short_many (l : List ℕ) (n : ℕ) (floor:n≤ digSum l) :
    let k := Nat.log 10 (digSum l+100)+3
    ∃S:Finset ℕ,S.card=n+1 ∧ ∀v∈S,0< v ∧ (Nat.digits 10 v).length=4*k+3 ∧
      (digSum (l++[v])).Coprime (cat (l++[v])) := by
  let block (k u:ℕ) : List ℕ :=
    let v := Nat.digitsAppend 10 k u
    v.map (fun d => 9-d) ++ v

  have complement (v:List ℕ) (good:∀d∈v,d<10) :
      v.sum+(v.map (fun d=>9-d)).sum=9*v.length ∧
      Nat.ofDigits 10 v+Nat.ofDigits 10 (v.map (fun d=>9-d))+1=10^v.length := by
    induction v with
    | nil => simp
    | cons d l ih =>
      have dd := good d (by simp)
      have h := ih (by grind)
      simp only [List.sum_cons,List.map_cons,List.length_cons,Nat.ofDigits_cons,pow_succ]
      constructor <;> nlinarith [h.1,h.2,show d+(9-d)=9 by omega]

  have block_data {k u:ℕ} (small:u<10^k) :
      (block k u).length=2*k ∧ (∀d∈block k u,d<10) ∧
      (block k u).sum=9*k ∧ Nat.ofDigits 10 (block k u)=(10^k-1)*(u+1) := by
    let v := Nat.digitsAppend 10 k u
    have len : v.length=k := Nat.length_digitsAppend (by decide) _ small
    have ds (d) (h:d∈v) : d<10 := Nat.lt_of_mem_digitsAppend (by decide) k d h
    have val : Nat.ofDigits 10 v=u := by simp [v,Nat.digitsAppend,Nat.ofDigits_digits]
    obtain ⟨sum,number⟩ := complement v ds
    rw [len] at sum number
    rw [val] at number
    change (v.map (fun d=>9-d)++v).length=_ ∧ _ ∧ _ ∧ _
    refine ⟨by simp [len];omega,?_,?_,?_⟩
    · intro d mem
      change d∈(v.map (fun e=>9-e)++v) at mem
      rcases List.mem_append.mp mem with left|right
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp left;omega
      · exact ds d right
    · change (v.map (fun d=>9-d)++v).sum=_
      rw [List.sum_append];omega
    · change Nat.ofDigits 10 (v.map (fun d=>9-d)++v)=_
      rw [Nat.ofDigits_append,List.length_map,len,val]
      have bpos : 0<10^k := by positivity
      have diff : 10^k-1+1=10^k := by omega
      nlinarith

  let pack (x k u : ℕ) : ℕ := x*10^(2*k)+(10^k-1)*(u+1)

  have pack_data {x k u : ℕ} (xp:0<x) (small:u<10^k) :
      0<pack x k u ∧ (Nat.digits 10 (pack x k u)).length=(Nat.digits 10 x).length+2*k ∧
      (Nat.digits 10 (pack x k u)).sum=(Nat.digits 10 x).sum+9*k := by
    obtain ⟨len,ds,sum,val⟩ := block_data small
    have eqn : pack x k u=Nat.ofDigits 10 (block k u++Nat.digits 10 x) := by
      rw [Nat.ofDigits_append,len,val,Nat.ofDigits_digits];dsimp only [pack];ring
    have repr : Nat.digits 10 (pack x k u)=block k u++Nat.digits 10 x := by
      rw [eqn]
      apply Nat.digits_ofDigits _ (by decide)
      · intro d hd
        exact (List.mem_append.mp hd).elim (ds _) (Nat.digits_lt_base (by decide))
      · intro nonempty
        rw [List.getLast_append_of_right_ne_nil _ _ (Nat.digits_ne_nil_iff_ne_zero.mpr xp.ne')]
        exact Nat.getLast_digit_ne_zero _ xp.ne'
    refine ⟨by dsimp [pack];positivity,?_,?_⟩
    · rw [repr,List.length_append,len];omega
    · rw [repr,List.sum_append,sum];omega

  have pack_inject {x y k u v : ℕ} (kp:0<k) (us:u<10^k) (vs:v<10^k)
      (eqn:pack x k u=pack y k v) : x=y ∧ u=v := by
    let K := 10^k
    have large : 1<K := Nat.one_lt_pow (by omega) (by decide)
    have pos : 0<K^2 := by positivity
    have bound (t:ℕ) (h:t<K) : (K-1)*(t+1)<K^2 := by
      have sub : K-1<K := by omega
      exact (Nat.mul_le_mul_left _ (show t+1≤K by omega)).trans_lt (by nlinarith [Nat.mul_lt_mul_of_pos_right sub (by omega : 0<K)])
    change x*10^(2*k)+(10^k-1)*(u+1)=y*10^(2*k)+(10^k-1)*(v+1) at eqn
    have exp : 10^(2*k)=K^2 := by dsimp [K];rw [mul_comm,pow_mul]
    rw [exp] at eqn
    change x*K^2+(K-1)*(u+1)=y*K^2+(K-1)*(v+1) at eqn
    have eqxy : x=y := by
      have quo (a t:ℕ) (h:t<K) : (a*K^2+(K-1)*(t+1))/K^2=a := by rw [mul_comm a _,Nat.mul_add_div pos,Nat.div_eq_of_lt (bound t h)];simp
      have t := congrArg (fun z : ℕ => z/K^2) eqn
      simpa only [quo _ _ us,quo _ _ vs] using t
    subst y
    have t := Nat.eq_of_mul_eq_mul_left (by omega : 0<K-1) (Nat.add_left_cancel eqn)
    exact ⟨rfl,by omega⟩
  classical
  let X := digSum l+100
  let k := Nat.log 10 X+3
  have kp : 0< k := by dsimp [k];omega
  obtain ⟨h,ht,three⟩ : ∃h:ℕ,(h=1 ∨ h=2) ∧ ¬3∣digSum l+h+18*k+9 := by
    by_cases c : 3∣digSum l+1+18*k+9
    · exact ⟨2,Or.inr rfl,by omega⟩
    · exact ⟨1,Or.inl rfl,c⟩
  let T := digSum l+h+18*k+9
  have tp : 0< T := by dsimp [T];omega
  have tn : n<T := by dsimp [T];omega
  have XL : X<10^(Nat.log 10 X+1) := Nat.lt_pow_succ_log_self (by decide) _
  have scale : 10^k=100*10^(Nat.log 10 X+1) := by dsimp [k];ring
  have kbound := Nat.log_le_self 10 X
  have size : T≤10^k := by rw [scale];dsimp only [T,k,X] at *;omega
  let A := (10^k-1)*(10^(k+1))^2
  let C := cat l*10^(4*k+3)+h*10^(2*k)*(10^(k+1))^2+A+(10^(k+1)-1)
  obtain ⟨u,v,ok,inj⟩ := tune_pair T k C tp size three
  let f (i:ℕ) := pack (pack h k (u i)) (k+1) (v i)
  have hd : (Nat.digits 10 h).length=1 ∧ (Nat.digits 10 h).sum=h := by rcases ht with rfl|rfl <;> decide
  refine ⟨(range (n+1)).image f,?_,?_⟩
  · rw [Finset.card_image_of_injOn,card_range]
    intro i hi j hj eqn
    have il := mem_range.mp hi
    have jl := mem_range.mp hj
    have e := pack_inject (by omega : 0< k+1) (ok i).2.1 (ok j).2.1 eqn
    exact inj i (by omega) j (by omega) (pack_inject kp (ok i).1 (ok j).1 e.1).2 e.2
  · intro z mem
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    obtain ⟨p₁,l₁,s₁⟩ := pack_data (x:=h) (by omega) (ok i).1
    obtain ⟨p₂,l₂,s₂⟩ := pack_data p₁ (ok i).2.1
    have len : (Nat.digits 10 (f i)).length=4*k+3 := by dsimp [f];omega
    have sm : digSum (l++[f i])=T := by rw [dig_append];dsimp [f,T];omega
    refine ⟨p₂,len,?_⟩
    rw [sm,Nat.coprime_comm,←ZMod.isUnit_iff_coprime]
    have casting : (cat (l++[f i]):ZMod T)=1 := by
      rw [cat_append,len]
      have number : cat l*10^(4*k+3)+f i=C+(10^k-1)*(10^(k+1))^2*u i+(10^(k+1)-1)*v i := by
        dsimp [f,pack,C,A]
        rw [show 10^(2*(k+1))=(10^(k+1))^2 by rw [mul_comm,pow_mul]]
        ring
      rw [number]
      exact (ok i).2.2
    rw [casting]
    exact isUnit_one

theorem positive_count (l : List ℕ) :
    (l.filter (fun x => 0< x)).length≤digSum l := by
  induction l with
  | nil => simp [digSum]
  | cons x l ih =>
    by_cases xp : 0< x
    · have ds : 0<(Nat.digits 10 x).sum := by
        by_contra! zero
        have z : (Nat.digits 10 x).sum=0 := by omega
        have every := List.sum_eq_zero_iff.mp z
        have last := Nat.getLast_digit_ne_zero 10 xp.ne'
        have mem := List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr xp.ne' : Nat.digits 10 x≠[])
        exact last (every _ mem)
      simp only [List.filter_cons,decide_eq_true xp,ite_true,List.length_cons]
      change _ ≤ (Nat.digits 10 x).sum+digSum l
      omega
    · simp only [List.filter_cons,decide_eq_false xp,Bool.false_eq_true,ite_false]
      change _ ≤ (Nat.digits 10 x).sum+digSum l
      omega

theorem greedy_facts (l : List ℕ) :
    0< next l ∧ next l∉l ∧ (digSum (l++[next l])).Coprime (cat (l++[next l])) ∧
    (Nat.digits 10 (next l)).length≤4*(Nat.log 10 (digSum l+100)+3)+3 := by
  classical
  let occupied := l.filter (fun x => 0< x)
  obtain ⟨S,sc,vals⟩ := short_many l occupied.length (positive_count l)
  have ex : ∃v∈S,v∉l := by
    by_contra! no
    have sub : S⊆occupied.toFinset := fun v hv =>
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨no v hv,by simpa using (vals v hv).1⟩)
    have size := (card_le_card sub).trans (List.toFinset_card_le occupied)
    omega
  obtain ⟨v,hv,fresh⟩ := ex
  obtain ⟨vp,vl,vc⟩ := vals v hv
  let E := {x:ℕ | 0< x ∧ x∉l ∧ Nat.Coprime (digSum (l++[x])) (cat (l++[x]))}
  have ev : v∈E := ⟨vp,fresh,vc⟩
  have actual : next l∈E := Nat.sInf_mem ⟨_,ev⟩
  have le : next l≤ v := Nat.sInf_le ev
  exact ⟨actual.1,actual.2.1,actual.2.2,(Nat.le_length_digits_le 10 _ _ le).trans vl.le⟩

theorem hist_len (n : ℕ) : (L n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [L,ih]

theorem hist_clean (n : ℕ) : (L n).Nodup ∧ ∀v∈L n,0< v := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    obtain ⟨pos,newv,_,_⟩ := greedy_facts (L n)
    rw [L,List.nodup_append]
    refine ⟨⟨ih.1,by simp,?_⟩,?_⟩
    · intro x hx y hy e
      have yv := List.mem_singleton.mp hy
      exact newv (by simpa only [← yv, ← e] using hx)
    · intro v mem
      rcases List.mem_append.mp mem with old|last
      · exact ih.2 v old
      · simpa using (List.mem_singleton.mp last ▸ pos)

theorem sum_bounded (l:List ℕ) (h:∀d∈l,d≤9) : l.sum≤9*l.length := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (by grind)
    simp only [List.sum_cons,List.length_cons]
    omega

theorem increment (n:ℕ) :
    digSum (L (n+1)) ≤ digSum (L n)+9*(4*(Nat.log 10 (digSum (L n)+100)+3)+3) := by
  rw [L,dig_append]
  have bound := (greedy_facts (L n)).2.2.2
  have ds := sum_bounded (Nat.digits 10 (next (L n))) (fun d hd => by have := Nat.digits_lt_base (by decide : 1<10) hd;omega)
  omega

theorem quadratic (n:ℕ) : digSum (L n)≤1000*(n+1)^2 := by
  induction n with
  | zero => simp [L,digSum]
  | succ n ih =>
    have power : n+1≤10^n := by
      have low : n<2^n := Nat.lt_two_pow_self
      exact low.trans_le (Nat.pow_le_pow_left (by decide) _)
    have Lbound : digSum (L n)+100≤10^(4+2*n) := by
      rw [pow_add,mul_comm 2 n,pow_mul]
      have sq := Nat.pow_le_pow_left power 2
      norm_num
      nlinarith
    have logb := Nat.log_mono_right (b:=10) Lbound
    rw [Nat.log_pow (by decide)] at logb
    have rate := increment n
    nlinarith


theorem logarithm_bound (n : ℕ) :
    Nat.log 10 (digSum (L n)+100)≤2*Nat.log 10 (n+1)+6 := by
  let t := Nat.log 10 (n+1)
  have small : n+1<10^(t+1) := Nat.lt_pow_succ_log_self (by decide) _
  have sq := Nat.pow_le_pow_left small.le 2
  have bound : digSum (L n)+100≤1101*(n+1)^2 := by nlinarith [quadratic n]
  have large : 1101*(n+1)^2≤10^(2*t+6) := by
    rw [show 2*t+6=4+(t+1)*2 by omega,pow_add,pow_mul]
    norm_num
    nlinarith
  have logb := Nat.log_mono_right (b:=10) (bound.trans large)
  rwa [Nat.log_pow (by decide)] at logb

theorem digit_sum_rate (n : ℕ) :
    digSum (L n)≤n*(72*Nat.log 10 (n+1)+351) := by
  induction n with
  | zero => simp [L,digSum]
  | succ n ih =>
    have gap := increment n
    have low := logarithm_bound n
    have lm := Nat.log_mono_right (b:=10) (show n+1≤n+1+1 by omega)
    have step : digSum (L (n+1))≤(n+1)*(72*Nat.log 10 (n+1)+351) := by nlinarith
    exact step.trans (Nat.mul_le_mul_left _ (by omega))

theorem term_rate (n : ℕ) :
    a (n+1)<10^15*(n*(72*Nat.log 10 (n+1)+351)+100)^4 := by
  let X := digSum (L n)+100
  have xp : X≠0 := by dsimp [X];omega
  have bound : X≤n*(72*Nat.log 10 (n+1)+351)+100 := by dsimp [X];nlinarith [digit_sum_rate n]
  have len := (greedy_facts (L n)).2.2.2
  have lbound := Nat.lt_base_pow_length_digits (m:=next (L n)) (by decide : 1<10)
  have lp := lbound.trans_le (Nat.pow_le_pow_right (by decide : 0<10) len)
  change next (L n)<10^(4*(Nat.log 10 X+3)+3) at lp
  rw [show 4*(Nat.log 10 X+3)+3=15+Nat.log 10 X*4 by omega,pow_add,pow_mul] at lp
  exact lp.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.pow_log_le_self 10 xp).trans bound) _))

theorem congr_cat (l : List ℕ) : cat l ≡ digSum l [MOD 3] := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [cat_append,dig_append]
    have ten : (10:ℕ) ≡ 1 [MOD 3] := by decide
    simpa using (ih.mul (ten.pow (Nat.digits 10 x).length)).add (Nat.modEq_three_digits_sum x)

theorem no_three {l : List ℕ} (good:(digSum l).Coprime (cat l)) : ¬3∣digSum l := by
  intro dh
  have dv : 3∣cat l := Nat.modEq_zero_iff_dvd.mp ((congr_cat l).trans (Nat.modEq_zero_iff_dvd.mpr dh))
  have t := Nat.dvd_gcd dh dv
  rw [good.gcd_eq_one] at t
  omega

theorem first : next (L 0)=1 := by
  have one : 1∈{v:ℕ | 0< v ∧ v∉L 0 ∧ Nat.Coprime (digSum (L 0++[v])) (cat (L 0++[v]))} := by decide
  have le : next (L 0)≤1 := Nat.sInf_le one
  have := (greedy_facts (L 0)).1
  omega

theorem hist_map (n : ℕ) : L n=(List.range n).map (fun i => next (L i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [L,List.range_succ,List.map_append,List.map_singleton,←ih]

theorem distinct : Function.Injective (fun i => next (L i)) := by
  have diff (i j:ℕ) (lt:i< j) : next (L i)≠next (L j) := by
    intro e
    apply (greedy_facts (L j)).2.1
    rw [←e,hist_map]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩
  intro i j h
  rcases lt_trichotomy i j with lt|eqn|gt
  · exact False.elim (diff _ _ lt h)
  · exact eqn
  · exact False.elim (diff _ _ gt h.symm)

theorem counts (n : ℕ) :
    ((L n).filter (fun v => v%3=1)).length =
      ((L n).filter (fun v => v%3=2)).length + digSum (L n)%3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero =>
      have e : L 1=[1] := by change []++[next (L 0)]=[1];rw [first];rfl
      rw [e];decide
    | succ n =>
      let l := L (n+1)
      let x := next l
      have hprev := no_three ((greedy_facts (L n)).2.2.1)
      change ¬3∣digSum l at hprev
      have hnew := no_three ((greedy_facts l).2.2.1)
      rw [dig_append] at hnew
      have xr : x%3=(Nat.digits 10 x).sum%3 := Nat.modEq_three_digits_sum x
      change ((l++[x]).filter (fun v => v%3=1)).length = ((l++[x]).filter (fun v => v%3=2)).length + digSum (l++[x])%3
      change (l.filter (fun v => v%3=1)).length=(l.filter (fun v => v%3=2)).length+digSum l%3 at ih
      rw [dig_append,List.filter_append,List.filter_append,List.length_append,List.length_append]
      change ¬3∣digSum l+(Nat.digits 10 x).sum at hnew
      by_cases one:x%3=1 <;> by_cases two:x%3=2 <;> simp [one,two] <;> omega

theorem compatible_other {l : List ℕ} {x m : ℕ}
    (prev : ¬3∣digSum l) (xok:(digSum (l++[x])).Coprime (cat (l++[x])))
    (mok:(digSum (l++[m])).Coprime (cat (l++[m]))) (m3:m%3≠0) :
    x%3=0 ∨ x%3=m%3 := by
  have hx := no_three xok
  have hm := no_three mok
  rw [dig_append] at hx hm
  have xe : x%3=(Nat.digits 10 x).sum%3 := Nat.modEq_three_digits_sum x
  have me : m%3=(Nat.digits 10 m).sum%3 := Nat.modEq_three_digits_sum m
  omega

theorem finish
    (h₁ : ∀m : ℕ,0< m → m%3=0 → ∃S:Finset ℕ,m≤ S.card ∧ ∀n∈S,
      (digSum (L n++[m])).Coprime (cat (L n++[m])) )
    (h₂ : ∀m : ℕ,1< m → m%3≠0 → ∃S:Finset ℕ,
      ((Ico 1 m).filter (fun x => x%3=0 ∨ x%3=m%3)).card< S.card ∧
      ∀n∈S,0< n ∧ (digSum (L n++[m])).Coprime (cat (L n++[m])) ) :
    type_of% @OMA.S_oeis_a336893.main := by
  have cover (m:ℕ) (mp:0< m) : ∃i,next (L i)=m := by
    by_contra! absent
    have fresh (n:ℕ) : m∉L n := by
      rw [hist_map]
      intro mem
      obtain ⟨i,_,eqn⟩ := List.mem_map.mp mem
      exact absent i eqn
    have below (n:ℕ) (good:(digSum (L n++[m])).Coprime (cat (L n++[m]))) :
        next (L n)< m := by
      have e : m∈{v:ℕ | 0< v ∧ v∉L n ∧ (digSum (L n++[v])).Coprime (cat (L n++[v]))} :=
        ⟨mp,fresh _,good⟩
      have le : next (L n)≤ m := Nat.sInf_le e
      exact lt_of_le_of_ne le (absent n)
    by_cases m3:m%3=0
    · obtain ⟨S,size,all⟩ := h₁ m mp m3
      have cnt := @Finset.card_le_card_of_injOn ℕ ℕ S (Ico 1 m) (fun i => next (L i))
        (fun i hi => mem_Ico.mpr ⟨(greedy_facts _).1,below _ (all i hi)⟩) distinct.injOn
      rw [Nat.card_Ico] at cnt;omega
    · have large : 1< m := by
        by_contra! notbig
        have eqn : m=1 := by omega
        exact absent 0 (first.trans eqn.symm)
      obtain ⟨S,size,all⟩ := h₂ m large m3
      apply (not_le_of_gt size)
      apply Finset.card_le_card_of_injOn (fun i => next (L i)) _ distinct.injOn
      intro n hn
      obtain ⟨np,good⟩ := all n hn
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨(greedy_facts _).1,below _ good⟩,?_⟩
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
      exact compatible_other (no_three (greedy_facts (L t)).2.2.1)
        (greedy_facts _).2.2.1 good m3
  refine ⟨?_,?_,?_⟩
  · intro n hn
    exact (greedy_facts _).1
  · intro i hi j hj eqn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact Nat.ne_of_gt hi)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact Nat.ne_of_gt hj)
    exact congrArg Nat.succ (distinct (by simpa [a] using eqn))
  · intro m hm
    obtain ⟨i,eqn⟩ := cover m hm
    exact ⟨i+1,by simp,by simpa [a] using eqn⟩

theorem weighted_digits (k : ℕ) :
    (∑z ∈ range (10^k), (1/16:ℚ)^(Nat.digits 10 z).sum) =
    (∑d ∈ range 10,(1/16:ℚ)^d)^k := by
  let w (z:ℕ) := (1/16:ℚ)^(Nat.digits 10 z).sum
  let B := ∑d ∈ range 10,(1/16:ℚ)^d
  change (∑z ∈ range (10^k),w z)=B^k
  induction k with
  | zero => simp [w]
  | succ k ih =>
    have wd (y d:ℕ) (hd:d<10) : w (d+10*y)=w y*(1/16:ℚ)^d := by
      by_cases pair:d=0 ∧ y=0
      · rcases pair with ⟨rfl,rfl⟩;simp [w]
      · rw [show w (d+10*y)=(1/16:ℚ)^(Nat.digits 10 (d+10*y)).sum from rfl,
            Nat.digits_add 10 (by decide) _ _ hd (by omega),List.sum_cons,pow_add,mul_comm]
    calc
      (∑z ∈ range (10^(k+1)),w z) = ∑p ∈ (range (10^k)) ×ˢ (range 10),w p.1*(1/16:ℚ)^p.2 := by
        refine Finset.sum_bij' (fun z _ => (z/10,z%10)) (fun p _ => p.2+10*p.1) ?_ ?_ ?_ ?_ ?_
        · intro z hz
          rw [mem_range,pow_succ] at hz
          rw [mem_product,mem_range,mem_range];dsimp;omega
        · intro p hp
          obtain ⟨hq,hr⟩ := mem_product.mp hp
          rw [mem_range] at hq hr ⊢
          rw [pow_succ];omega
        · intro z hz;omega
        · rintro ⟨y,d⟩ hp
          have hd := mem_range.mp (mem_product.mp hp).2
          apply Prod.ext <;> dsimp at * <;> omega
        · intro z _
          simpa only [Nat.mod_add_div] using wd (z/10) (z%10) (by omega)
      _ = (∑ y ∈ range (10^k),w y)*B := by
        rw [sum_product,Finset.sum_mul]
        apply sum_congr rfl
        intro y _
        exact (Finset.mul_sum (range 10) (fun d => (1/16:ℚ)^d) (w y)).symm
      _ = B^(k+1) := by rw [ih,pow_succ]

set_option maxHeartbeats 1200000 in
theorem sparse_digits (t : ℕ) :
    #((range (10^(8*(t+5)))).filter (fun z => (Nat.digits 10 z).sum≤ t/4))≤32*4^t := by
  let s := t/4
  let D := range (10^(8*(t+5)))
  let S := D.filter (fun z => (Nat.digits 10 z).sum≤ s)
  let w (z:ℕ) := (1/16:ℚ)^(Nat.digits 10 z).sum
  let B := ∑d∈range 10,(1/16:ℚ)^d
  have one : ∀z∈S,(1:ℚ)≤16^s*w z := by
    intro z hz
    have ds := (mem_filter.mp hz).2
    have h : (16:ℚ)^(Nat.digits 10 z).sum ≤ 16^s := pow_le_pow_right₀ (by norm_num) ds
    dsimp only [w]
    rw [one_div,inv_pow,←div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr h
  have markov (E F:Finset ℕ) (sub:E⊆F) (one:∀z∈E,(1:ℚ)≤16^s*w z) :
      (E.card:ℚ)≤∑z∈F,16^s*w z := calc
    _ = ∑ _∈E,(1:ℚ) := by rw [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ∑ z∈E,16^s*w z := sum_le_sum one
    _ ≤ ∑ z∈F,16^s*w z := sum_le_sum_of_subset_of_nonneg sub (by intros;dsimp only [w];positivity)
  have total : (S.card:ℚ)≤16^s*B^(8*(t+5)) := by
    have h := markov S D (filter_subset ..) one
    rw [←mul_sum] at h
    exact h.trans_eq (congrArg (fun x:ℚ => 16^s*x) (weighted_digits _))
  have eight : B^8≤2 := by norm_num [B,Finset.sum_range_succ]
  rw [pow_mul] at total
  have scale : (16:ℚ)^s≤2^t := by
    calc
      (16:ℚ)^s = 2^(4*s) := by rw [pow_mul];norm_num
      _ ≤ 2^t := pow_le_pow_right₀ (by norm_num) (by dsimp [s];omega)
  have block := pow_le_pow_left₀ (by dsimp only [B];positivity : 0≤ B^8) eight (t+5)
  have upper := total.trans (mul_le_mul scale block (by positivity) (by positivity))
  have e : (2:ℚ)^t*2^(t+5)=(32:ℚ)*4^t := by rw [pow_add,show (4:ℚ)=2*2 by norm_num,mul_pow];ring
  rw [e] at upper
  exact_mod_cast upper

theorem sum_lower_rate (n : ℕ) (large : 5≤ Nat.log 10 (n+1)) :
    ((n-1)/2)*(Nat.log 10 (n+1)/4)≤ digSum (L n) := by
  let t := Nat.log 10 (n+1)
  let s := t/4
  let d (i:ℕ) := (Nat.digits 10 (next (L i))).sum
  let small := (range n).filter (fun i => d i≤ s)
  let big := (range n).filter (fun i => ¬d i≤ s)
  have ranks : 64*4^t≤10^t := by
    have step (t:ℕ) (lo:5≤ t) : 64*4^t≤10^t := by
      induction t,lo using Nat.le_induction with
      | base => norm_num
      | succ t _ ih =>
        rw [pow_succ,pow_succ]
        calc
          _ = 4*(64*4^t) := by ring
          _ ≤ 4*10^t := Nat.mul_le_mul_left _ ih
          _ ≤ _ := by omega
    exact step t large
  have cnt : small.card≤32*4^t := by
    apply le_trans _ (sparse_digits t)
    apply Finset.card_le_card_of_injOn (fun i => next (L i)) _ distinct.injOn
    intro i hi
    obtain ⟨ir,ds⟩ := mem_filter.mp hi
    have il := mem_range.mp ir
    have len := (greedy_facts (L i)).2.2.2
    have li := logarithm_bound i
    have it : Nat.log 10 (i+1)≤ t := Nat.log_mono_right (by omega)
    have bound : (Nat.digits 10 (next (L i))).length≤8*(t+5) := by omega
    have upper := Nat.lt_base_pow_length_digits (m:=next (L i)) (by decide : 1<10)
    exact mem_filter.mpr ⟨mem_range.mpr (upper.trans_le (Nat.pow_le_pow_right (by decide) bound)),ds⟩
  have partial_sum (k:ℕ) : (∑i∈range k,d i)=digSum (L k) := by
    induction k with
    | zero => simp [L,digSum]
    | succ k ih => rw [sum_range_succ,ih,L,dig_append]
  have r := Nat.pow_log_le_self 10 (by omega : n+1≠0)
  change 10^t≤ n+1 at r
  have total : small.card+big.card=n := by
    dsimp only [small,big]
    rw [card_filter_add_card_filter_not,card_range]
  have bsize : (n-1)/2≤ big.card := by omega
  calc
    ((n-1)/2)*(Nat.log 10 (n+1)/4) ≤ big.card*s := Nat.mul_le_mul_right _ bsize
    _ = ∑_∈big,s := by simp
    _ ≤ ∑i∈big,d i := sum_le_sum (by intro i hi;have := (mem_filter.mp hi).2;omega)
    _ ≤ ∑i∈range n,d i := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;omega)
    _ = digSum (L n) := partial_sum n

end ParallelDecimal

namespace OMA.R_oeis_a336893_R1
open OMA.S_oeis_a336893 Nat Finset

/-- A multiple of three is admissible at at least m distinct prefixes. -/
def H1 : Prop := ∀m : ℕ,0< m → m%3=0 → ∃S:Finset ℕ,m≤ S.card ∧ ∀n∈S,
      (digSum (L n++[m])).Coprime (cat (L n++[m])) 

/-- A nonmultiple greater than one is admissible at more positive prefixes
than it has possible positive competitors below it in the two compatible classes. -/
def H2 : Prop := ∀m : ℕ,1< m → m%3≠0 → ∃S:Finset ℕ,
      ((Ico 1 m).filter (fun x => x%3=0 ∨ x%3=m%3)).card< S.card ∧
      ∀n∈S,0< n ∧ (digSum (L n++[m])).Coprime (cat (L n++[m])) 

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336893.main := ParallelDecimal.finish

end OMA.R_oeis_a336893_R1
