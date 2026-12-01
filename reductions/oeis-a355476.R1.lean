import OMAStatements.S_oeis_a355476

/-!
# Recurrence in Sycamore's divisor-count sequence

David James Sycamore asks whether all integers at least two occur infinitely
often in A355476, and whether primes are first introduced in order after
the corresponding powers of two. The sequence applies the divisor-count
function to a new value x, and takes k*x on its k-th occurrence for k>=2.
See https://oeis.org/A355476 and Sudharsan Rajendiran's statement PR #65309.
Sycamore's OEIS entry and @goncalomsdias's desk note identify the prime
predecessor constraint: a new odd prime p is produced by the first visit
to a prime power r^(p-1).

Any one recurrent value is enough to make all values above one recurrent.
If m recurs, every positive multiple of m occurs. Extend m to a multiple u
whose number of divisors is a power of two, by raising its primorial to an
exponent one less than a power of two. As q ranges over large primes, uq
has a fixed power-of-two divisor count. This forces recurrence of a power
of two. Thus all sufficiently large powers of two occur, followed on their
first visits by every sufficiently large prime, and the first visits to
these primes produce arbitrarily late 2's. All even values now occur,
in particular 2^(v-1) for every v>=2. Every v therefore occurs, and first
visits to the different prime powers q^(v-1) make v recurrent.

Unconditionally, no uniform finite bound on multiplicities is possible.
Put B=K+2, T=(2*B^K)^2, M=B^(KT). Some value occurs more than K times
by the end of the first KM+1 entries. Under cap K each repeat increases
the current value by at most a factor B. On a new x>=T, the drop is at
least a factor B^K, since tau(x)<=2 sqrt(x). Let D(n) count distinct
values >=T in the first n entries, so n<=K(D(n)+T). The potential
val(n)*B^(K*D(n)) grows by at most B each step. This bounds every value
by M, so the cap permits at most KM entries, a contradiction. The range
thus contains whole blocks of multiples m,2m,...,Km for arbitrary K.

H1 asks for a single recurrent value. H2 concerns only first-arrival
ordering between specified prime powers. Whether the sequence satisfies
these two conditions remains open. Both conditions are necessary as well as
sufficient. Every distinct visited prime power r^(p-1) for odd prime p
produces p on exactly one of its outgoing transitions.
-/

namespace ParallelDivisorWalk
open OMA.S_oeis_a355476 Nat Finset

set_option maxHeartbeats 4000000 in
theorem walk_facts :
    (∀K:ℕ,let B := K+2; let T := (2*B^K)^2; let M := B^(K*T); ∃N:ℕ,N=K*M+1 ∧ ∃x:ℕ,K<((match N with | 0 => [] | s+1 => terms s) : List ℕ).count x) ∧
    (∀K:ℕ,∃n x:ℕ,K<((match n with | 0 => [] | s+1 => terms s) : List ℕ).count x) ∧
    (∀K:ℕ,∃m:ℕ,0< m ∧ ∀k:ℕ,1≤ k → k≤ K → ∃n:ℕ,a (n+1)=k*m) ∧
    (∀m:ℕ,0< m → ∃u s:ℕ,0< u ∧ m∣u ∧ u.divisors.card=2^s) ∧
    (∀x v:ℕ,0< x → (∀B:ℕ,∃i≥ B,a (i+1)=x) → 0< v → x∣v → ∃i:ℕ,a (i+1)=v) ∧
    (∀m:ℕ,0< m → (∀B:ℕ,∃i≥ B,a (i+1)=m) → (∀B:ℕ,∃i≥ B,a (i+1)=2)) ∧
    ((∃m:ℕ,(∀B:ℕ,∃i≥ B,a (i+1)=m)) ↔ ∀v:ℕ,2≤ v → Set.Infinite {n:ℕ | 1≤ n ∧ a n=v}) ∧
    (∀p n:ℕ,p.Prime → 2< p → a (n+1+1)=p → ∃r:ℕ,r.Prime ∧ a (n+1)=r^(p-1) ∧ ((match n with | 0 => [] | s+1 => terms s) : List ℕ).count (a (n+1))=0) ∧
    ((∀B:ℕ,∃p> B,p.Prime ∧ ∃i:ℕ,a (i+1)=p) ↔ (∃m:ℕ,(∀B:ℕ,∃i≥ B,a (i+1)=m))) ∧
    (∀p r:ℕ,p.Prime → 2< p → r.Prime → ((∃i:ℕ,a (i+1)=r^(p-1)) ↔ ∃! j:ℕ,a (j+1)=r^(p-1) ∧ a (j+1+1)=p)) ∧
    ((type_of% @OMA.S_oeis_a355476.main) ↔ (∃m:ℕ,(∀B:ℕ,∃i≥ B,a (i+1)=m)) ∧ (∀p q r n:ℕ,p.Prime → q.Prime → r.Prime → 2< p → p≤ q → a (n+1)=r^(q-1) → ∃i≤ n,a (i+1)=2^(p-1))) ∧
    ((∃m:ℕ,(∀B:ℕ,∃i≥ B,a (i+1)=m)) → (∀p q r n:ℕ,p.Prime → q.Prime → r.Prime → 2< p → p≤ q → a (n+1)=r^(q-1) → ∃i≤ n,a (i+1)=2^(p-1)) → type_of% @OMA.S_oeis_a355476.main) := by
  let past : ℕ → List ℕ := fun
    | 0 => []
    | n+1 => terms n

  let val (n:ℕ) : ℕ := a (n+1)
  let cnt (n x:ℕ) := (past n).count x

  have past_step (n:ℕ) : past (n+1)=val n::past n := by cases n <;> rfl

  have rule (n:ℕ) : val (n+1)=if cnt n (val n)=0 then (val n).divisors.card else (cnt n (val n)+1)*val n := by
    change OMA.S_oeis_a355476.next (past (n+1))=_
    rw [past_step]
    by_cases e:(past n).count (val n)=0 <;> simp [OMA.S_oeis_a355476.next,cnt,e]

  have positive (n:ℕ) : 0< val n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [rule];split_ifs
      · exact card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr ih.ne'⟩
      · positivity

  have count_step (n x:ℕ) : cnt (n+1) x=cnt n x+(if val n=x then 1 else 0) := by
    dsimp [cnt];rw [past_step];by_cases e:val n=x
    · simp [e]
    · simp [e]

  have mem_past (n x:ℕ) : x∈past n ↔ ∃i< n,val i=x := by
    induction n with
    | zero => simp [past]
    | succ n ih =>
      rw [past_step,List.mem_cons,ih]
      constructor
      · rintro (e|⟨i,hi,e⟩)
        · exact ⟨n,by omega,e.symm⟩
        · exact ⟨i,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        by_cases eqn:i=n
        · subst i;exact Or.inl e.symm
        · exact Or.inr ⟨i,by omega,e⟩

  have count_pos (n x:ℕ) : 0< cnt n x ↔ ∃i< n,val i=x := List.count_pos_iff.trans (mem_past ..)

  have count_monotone (x:ℕ) : Monotone (fun n => cnt n x) := by
    apply monotone_nat_of_le_succ;intro n;rw [count_step];omega

  have first_div (x:ℕ) (seen:∃i,val i=x) : ∃n,val n=x ∧ val (n+1)=x.divisors.card := by
    classical
    let n := Nat.find seen
    have e : val n=x := Nat.find_spec seen
    have fresh : cnt n x=0 := by
      by_contra! h
      obtain ⟨i,ib,eqn⟩ := (count_pos n x).mp (by omega)
      exact Nat.find_min seen ib eqn
    exact ⟨n,e,by rw [rule,e,fresh,if_pos rfl]⟩

  have counts_grow {x:ℕ} (often:∀B,∃i≥ B,val i=x) (k:ℕ) : ∃n,k≤ cnt n x := by
    induction k with
    | zero => exact ⟨0,by omega⟩
    | succ k ih =>
      obtain ⟨n,b⟩ := ih
      obtain ⟨j,jn,e⟩ := often n
      have c : cnt n x≤ cnt j x := count_monotone x jn
      exact ⟨j+1,by rw [count_step,e,if_pos rfl];omega⟩

  have finite_multiple {x k:ℕ} (h:∃n,k≤ cnt n x) (kb:2≤ k) : ∃j,val j=k*x := by
    classical
    let i := Nat.find h
    have ip : 0< i := by
      by_contra! notpos
      have iz : i=0 := by omega
      have lo : k≤ cnt i x := Nat.find_spec h
      rw [iz] at lo
      change k≤0 at lo
      omega
    obtain ⟨t,et⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
    have below : cnt t x< k := Nat.lt_of_not_ge (Nat.find_min h (show t< i by omega))
    have top : k≤ cnt (t+1) x := by have a : k≤ cnt i x := Nat.find_spec h;rw [et] at a;exact a
    rw [count_step] at top
    split_ifs at top with e
    · exact ⟨t+1,by rw [rule,e,if_neg (by omega : cnt t x≠0),show cnt t x+1=k by omega]⟩
    · omega

  have multiply_seen {x:ℕ} (often:∀B,∃i≥ B,val i=x) {k:ℕ} (kb:2≤ k) : ∃j,val j=k*x :=
    finite_multiple (counts_grow often k) kb

  have tau_sqrt (x:ℕ) : x.divisors.card≤2*x.sqrt := by
    classical
    by_cases xp:x=0
    · subst x;simp
    let code (d:ℕ) : Bool×ℕ := if d≤ x.sqrt then (true,d) else (false,x/d)
    have facts {d:ℕ} (hd:d∈x.divisors) : 0< d ∧ 0< x/d ∧ x/d*d=x := by
      obtain ⟨dv,_⟩ := Nat.mem_divisors.mp hd
      have dp := Nat.pos_of_dvd_of_pos dv (Nat.pos_of_ne_zero xp)
      exact ⟨dp,Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero xp) dv) dp,Nat.div_mul_cancel dv⟩
    have maps (d:ℕ) (dm:d∈x.divisors) : code d∈(univ : Finset Bool) ×ˢ Icc 1 x.sqrt := by
      have fd := facts dm
      dsimp [code];split_ifs with small
      · exact mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨fd.1,small⟩⟩
      · refine mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨fd.2.1,?_⟩⟩
        by_contra! large
        have mult := Nat.mul_le_mul (show x.sqrt+1≤ x/d by omega) (show x.sqrt+1≤ d by omega)
        have lim : x<(x.sqrt+1)*(x.sqrt+1) := Nat.lt_succ_sqrt x
        omega
    have inj : (↑x.divisors:Set ℕ).InjOn code := by
      intro d hd e he same
      have fd := facts hd
      have fe := facts he
      dsimp [code] at same
      split_ifs at same with dlow elow elow
      · exact congrArg Prod.snd same
      · simp at same
      · simp at same
      · have vals : x/d=x/e := congrArg Prod.snd same
        have both : x/d*d=x/d*e := fd.2.2.trans (vals ▸ fe.2.2.symm)
        exact Nat.eq_of_mul_eq_mul_left fd.2.1 both
    simpa using Finset.card_le_card_of_injOn code maps inj

  have shrink (x D:ℕ) (large:(2*D)^2≤ x) : x.divisors.card*D≤ x := by
    have lo : 2*D≤ x.sqrt := Nat.le_sqrt'.mpr large
    have up := Nat.sqrt_le x
    have bound := Nat.mul_le_mul_right D (tau_sqrt x)
    nlinarith [Nat.mul_le_mul_left x.sqrt lo]

  have tau_power {p:ℕ} (pp:p.Prime) (k:ℕ) : (p^k).divisors.card=k+1 := by
    simp [Nat.divisors_prime_pow pp]

  have tau_prime {p:ℕ} (pp:p.Prime) : p.divisors.card=2 := by
    simpa using tau_power pp 1

  have padded (m:ℕ) (mp:0< m) : ∃u s:ℕ,0< u ∧ m∣u ∧ u.divisors.card=2^s := by
    let r := primorial m
    let E := 2^m-1
    have epos : 0< E := by have := m.lt_two_pow_self;dsimp [E];omega
    have zero : r≠0 := primorial_ne_zero _
    have md : m∣r^m := (Nat.dvd_pow_self_iff mp.ne' zero).mpr (by
      intro p hp
      obtain ⟨pp,div,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pp,pp.dvd_primorial_iff.mpr (Nat.le_of_dvd mp div),zero⟩)
    have eplus : E+1=2^m := by dsimp [E];have := Nat.one_le_two_pow (n:=m);omega
    have cnt : (r^E).divisors.card=(2^m)^r.primeFactors.card := by
      rw [Nat.card_divisors (pow_ne_zero _ zero),Nat.primeFactors_pow r epos.ne']
      calc
        _ = ∏p∈r.primeFactors,2^m := by
          apply prod_congr rfl
          intro p hp
          obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
          have one := Nat.factorization_eq_one_of_squarefree (squarefree_primorial m) pp pd
          rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,one,mul_one,eplus]
        _ = _ := by simp
    exact ⟨r^E,m*r.primeFactors.card,Nat.pos_of_ne_zero (pow_ne_zero _ zero),
      md.trans (pow_dvd_pow _ (show m≤ E by dsimp [E];have := m.lt_two_pow_self;omega)),
      cnt.trans (pow_mul ..).symm⟩

  have seen_multiple {x v:ℕ} (_xp:0< x) (often:∀B,∃i≥ B,val i=x) (vp:0< v) (dv:x∣v) :
      ∃i,val i=v := by
    obtain ⟨k,e⟩ := dv
    by_cases k1:k=1
    · obtain ⟨i,_,eqn⟩ := often 0;exact ⟨i,by simpa only [e,k1,mul_one] using eqn⟩
    · have kn:k≠0 := by intro z;rw [e,z,mul_zero] at vp;omega
      simpa only [e,Nat.mul_comm x k] using multiply_seen often (show 2≤ k by omega)

  have image_often {m:ℕ} (inputs:∀B,∃x> B,(∃j,val j=x) ∧ x.divisors.card=m) :
      ∀B,∃j≥ B,val j=m := by
    intro B
    let bound := ∑i∈range B,val i
    obtain ⟨x,lb,seen,num⟩ := inputs bound
    obtain ⟨n,e,after⟩ := first_div _ seen
    have large : B≤ n := by
      by_contra! small
      have := Finset.single_le_sum (f:=val) (fun i _ => Nat.zero_le _) (mem_range.mpr small)
      change val n≤ bound at this
      omega
    exact ⟨n+1,by omega,after.trans num⟩

  have recover_two {m:ℕ} (mp:0< m) (often:∀B,∃i≥ B,val i=m) : ∀B,∃i≥ B,val i=2 := by
    obtain ⟨u,s,up,mu,du⟩ := padded m mp
    have twopow : ∀B,∃i≥ B,val i=2^(s+1) := by
      apply image_often
      intro B
      obtain ⟨q,lb,pq⟩ := Nat.exists_infinite_primes (B+u+1)
      have high : B< u*q := by have := Nat.le_mul_of_pos_left q up;omega
      have cop := pq.coprime_iff_not_dvd.mpr (fun h => (by have := Nat.le_of_dvd up h;omega : False))
      exact ⟨u*q,high,seen_multiple mp often (Nat.mul_pos up pq.pos) (mu.trans (dvd_mul_right ..)),by
        rw [cop.symm.card_divisors_mul,du,tau_prime pq,pow_succ]⟩
    apply image_often
    intro B
    obtain ⟨p,lb,pp⟩ := Nat.exists_infinite_primes (B+s+4)
    have ep : s+1≤ p-1 := by omega
    have power := seen_multiple (by positivity : 0<2^(s+1)) twopow (by positivity : 0<2^(p-1)) (pow_dvd_pow 2 ep)
    obtain ⟨n,_,later⟩ := first_div _ power
    refine ⟨p,by omega,⟨n+1,?_⟩,tau_prime pp⟩
    rw [later,tau_power Nat.prime_two];omega

  have propagate {m:ℕ} (mp:0< m) (often:∀B,∃i≥ B,val i=m) :
      ∀v:ℕ,2≤ v → ∀B,∃i≥ B,val i=v := by
    have twos := recover_two mp often
    have all (v:ℕ) (hv:2≤ v) : ∃i,val i=v := by
      have seen := seen_multiple (by decide : 0<2) twos (by positivity : 0<2^(v-1))
        (dvd_pow_self 2 (by omega : v-1≠0))
      obtain ⟨n,_,after⟩ := first_div _ seen
      exact ⟨n+1,by rw [after,tau_power Nat.prime_two];omega⟩
    intro v hv
    apply image_often
    intro B
    obtain ⟨p,lb,pp⟩ := Nat.exists_infinite_primes (B+2)
    have grow := Nat.le_self_pow (by omega : v-1≠0) p
    exact ⟨p^(v-1),by omega,all _ (by omega),by rw [tau_power pp];omega⟩

  have finite_visit_deadline (K:ℕ) :
      let B := K+2
      let T := (2*B^K)^2
      let M := B^(K*T)
      ∃N:ℕ,N=K*M+1 ∧ ∃x:ℕ,K< cnt N x := by
    classical
    let B := K+2
    let T := (2*B^K)^2
    let M := B^(K*T)
    let N := K*M+1
    let D (n:ℕ) := ((past n).toFinset.filter (fun x => T≤ x)).card
    have bp : 0< B := by dsimp [B];omega
    refine ⟨N,rfl,?_⟩
    by_contra! cap
    have capn (n:ℕ) (hn:n≤ N) (x:ℕ) : cnt n x≤ K :=
      le_trans (count_monotone x hn) (cap x)
    have length (n:ℕ) : (past n).length=n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [past_step,List.length_cons,ih]
    have total (n:ℕ) (hn:n≤ N) : n≤ K*(past n).toFinset.card := by
      have le := Finset.sum_le_sum (s:=(past n).toFinset) (fun x _ => capn n hn x)
      simpa only [cnt,List.sum_toFinset_count_eq_length,length,sum_const,smul_eq_mul,Nat.mul_comm _ K] using le
    have room (n:ℕ) (hn:n≤ N) : n≤ K*D n+K*T := by
      let S := (past n).toFinset
      have small : (S.filter (fun x => ¬T≤ x)).card≤ T := by
        have subset : S.filter (fun x => ¬T≤ x) ⊆ range T := by
          intro x hx;exact mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hx).2)
        simpa using Finset.card_le_card subset
      have part : D n+(S.filter (fun x => ¬T≤ x)).card=S.card := card_filter_add_card_filter_not ..
      have bound : S.card≤ D n+T := by omega
      simpa only [Nat.mul_add] using (total n hn).trans (Nat.mul_le_mul_left K bound)
    have energy (n:ℕ) (hn:n≤ N) : val n*B^(K*D n)≤ B^n := by
      induction n with
      | zero => simp [D,past,val,a,terms]
      | succ n ih =>
        have e := ih (by omega)
        have used := capn (n+1) hn (val n)
        rw [count_step,if_pos rfl] at used
        have increase : val (n+1)≤ B*val n := by
          rw [rule];split_ifs
          · exact (Nat.card_divisors_le_self _).trans (Nat.le_mul_of_pos_left _ bp)
          · exact Nat.mul_le_mul_right _ (by dsimp [B];omega)
        by_cases fresh:(val n)∉past n
        · by_cases high:T≤ val n
          · have zero : cnt n (val n)=0 := by
              by_contra! h;exact fresh (List.count_pos_iff.mp (Nat.pos_of_ne_zero h))
            have step : D (n+1)=D n+1 := by simp [D,past_step,Finset.filter_insert,high,fresh]
            have sh := shrink (val n) (B^K) high
            rw [rule,if_pos zero,step,Nat.mul_succ,pow_add]
            calc
              _ = ((val n).divisors.card*B^K)*B^(K*D n) := by ring
              _ ≤ val n*B^(K*D n) := Nat.mul_le_mul_right _ sh
              _ ≤ B^n := e
              _ ≤ B^(n+1) := Nat.pow_le_pow_right bp (by omega)
          · have step : D (n+1)=D n := by simp [D,past_step,Finset.filter_insert,high]
            rw [step,pow_succ]
            calc
              _ ≤ (B*val n)*B^(K*D n) := Nat.mul_le_mul_right _ increase
              _ = B*(val n*B^(K*D n)) := by ring
              _ ≤ B*B^n := Nat.mul_le_mul_left B e
              _ = _ := by ring
        · have seen : val n∈past n := by tauto
          have step : D (n+1)=D n := by simp [D,past_step,List.mem_toFinset.mpr seen]
          rw [step,pow_succ]
          calc
            _ ≤ (B*val n)*B^(K*D n) := Nat.mul_le_mul_right _ increase
            _ = B*(val n*B^(K*D n)) := by ring
            _ ≤ B*B^n := Nat.mul_le_mul_left B e
            _ = _ := by ring
    have maxval (i:ℕ) (hi:i≤ N) : val i≤ M := by
      have a := energy i hi
      have b := Nat.pow_le_pow_right bp (room i hi)
      rw [pow_add] at b
      exact Nat.le_of_mul_le_mul_right (by
        simpa only [M,Nat.mul_comm (B^(K*D i)) (B^(K*T))] using a.trans b) (pow_pos bp (K*D i))
    have small : (past N).toFinset.card≤ M := by
      have maps : (past N).toFinset⊆Icc 1 M := by
        intro x h
        obtain ⟨i,ib,e⟩ := (mem_past N x).mp (List.mem_toFinset.mp h)
        exact e ▸ mem_Icc.mpr ⟨positive _,maxval i ib.le⟩
      simpa only [Nat.card_Icc,Nat.add_sub_cancel] using Finset.card_le_card maps
    have impossible := (total N le_rfl).trans (Nat.mul_le_mul_left K small)
    dsimp [N] at impossible;omega

  have unbounded_visits (K:ℕ) : ∃n x,K< cnt n x := by
    obtain ⟨N,_,x,high⟩ := finite_visit_deadline K
    exact ⟨N,x,high⟩

  have only_two_ones (n:ℕ) (hn:2≤ n) : val n≠1 := by
    obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [e,rule]
    split_ifs with fresh
    · intro one
      have earlier : val i=1 := (Nat.divisors_card_eq_one_iff _).mp one
      have seen : 0< cnt i (val i) := (count_pos ..).mpr ⟨0,by omega,by rw [earlier];rfl⟩
      omega
    · have vp := positive i
      have larger := Nat.le_mul_of_pos_right (cnt i (val i)+1) vp
      omega

  have count_ones (n:ℕ) : cnt n 1≤2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      by_cases hb:2≤ n
      · simpa only [count_step,if_neg (only_two_ones n hb),add_zero] using ih
      · interval_cases n <;> decide

  have prime_tau_input {x p:ℕ} (xp:0< x) (pr:p.Prime) (eqn:x.divisors.card=p) :
      ∃r:ℕ,r.Prime ∧ x=r^(p-1) := by
    have xne:x≠1 := by intro h;exact pr.ne_one (eqn.symm.trans ((Nat.divisors_card_eq_one_iff _).mpr h))
    let r := x.minFac
    let e := x.factorization r
    let v := ordCompl[r] x
    have rp : r.Prime := Nat.minFac_prime xne
    have ep : 0< e := rp.factorization_pos_of_dvd xp.ne' (Nat.minFac_dvd _)
    have split : r^e*v=x := Nat.ordProj_mul_ordCompl_eq_self _ _
    have cop : Nat.Coprime (r^e) v := (Nat.coprime_ordCompl rp xp.ne').pow_left _
    have counts : (e+1)*v.divisors.card=p := by rw [←tau_power rp,cop.card_divisors_mul.symm,split,eqn]
    have hdiv : e+1∣p := ⟨v.divisors.card,counts.symm⟩
    have ex : p=e+1 := (pr.dvd_iff_eq (by omega : e+1≠1)).mp hdiv
    have one : v.divisors.card=1 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0< e+1)
      simpa only [mul_one,←ex] using counts
    have v1 : v=1 := (Nat.divisors_card_eq_one_iff _).mp one
    exact ⟨r,rp,by rw [←split,v1,mul_one,ex];simp⟩

  have prime_arrival {n p:ℕ} (pp:p.Prime) (odd:2< p) (atp:val (n+1)=p) :
      ∃r:ℕ,r.Prime ∧ val n=r^(p-1) ∧ cnt n (val n)=0 := by
    have vp := positive n
    by_cases fresh:cnt n (val n)=0
    · rw [rule,if_pos fresh] at atp
      obtain ⟨r,pr,e⟩ := prime_tau_input vp pp atp
      exact ⟨r,pr,e,fresh⟩
    · rw [rule,if_neg fresh] at atp
      have div : val n∣p := ⟨cnt n (val n)+1,by rw [←atp,Nat.mul_comm]⟩
      rcases pp.eq_one_or_self_of_dvd _ div with one|same
      · have lead : n<2 := by by_contra! h;exact only_two_ones _ h one
        have lo : cnt n 1≤1 := by interval_cases n <;> decide
        rw [one,mul_one] at atp;omega
      · have bound := Nat.mul_le_mul_right (val n) (show 2≤ cnt n (val n)+1 by omega)
        omega

  have first_power_output {p n:ℕ} (pp:p.Prime) (atp:val n=2^(p-1)) :
      ∃i≤ n,val i=2^(p-1) ∧ val (i+1)=p := by
    classical
    let h : ∃i,val i=2^(p-1) := ⟨n,atp⟩
    let j := Nat.find h
    have e : val j=2^(p-1) := Nat.find_spec h
    have fresh : cnt j (val j)=0 := by
      by_contra! nz
      obtain ⟨k,kb,eqn⟩ := (count_pos j _).mp (Nat.pos_of_ne_zero nz)
      exact Nat.find_min h kb (eqn.trans e)
    refine ⟨j,Nat.find_min' h atp,e,?_⟩
    rw [rule,if_pos fresh,e,tau_power Nat.prime_two]
    have := pp.two_le;omega

  have progressions (K:ℕ) : ∃m:ℕ,0< m ∧ ∀k:ℕ,1≤ k → k≤ K → ∃n,val n=k*m := by
    obtain ⟨s,m,large⟩ := unbounded_visits K
    obtain ⟨j,_,hit⟩ := (count_pos s m).mp (by omega)
    refine ⟨m,hit ▸ positive j,?_⟩
    intro k one cap
    by_cases k1:k=1
    · exact ⟨j,by simpa only [k1,one_mul] using hit⟩
    · exact finite_multiple ⟨s,by omega⟩ (by omega)

  have visits_iff (x:ℕ) :
      (∀B,∃i≥ B,val i=x) ↔ Set.Infinite {n:ℕ | 1≤ n ∧ a n=x} := by
    constructor
    · intro inf
      apply Set.infinite_of_forall_exists_gt
      intro b
      obtain ⟨i,ib,e⟩ := inf b
      exact ⟨i+1,⟨by omega,e⟩,by omega⟩
    · intro h b
      obtain ⟨i,⟨ip,e⟩,ib⟩ := h.exists_gt b
      exact ⟨i-1,by omega,by change a (i-1+1)=x;simpa only [Nat.sub_add_cancel ip] using e⟩

  have recurrence_iff :
      (∃m:ℕ,∀B,∃i≥ B,val i=m) ↔ ∀v:ℕ,2≤ v → Set.Infinite {n:ℕ | 1≤ n ∧ a n=v} := by
    constructor
    · rintro ⟨m,oft⟩ v hv
      obtain ⟨i,_,e⟩ := oft 0
      exact (visits_iff _).mp (propagate (e ▸ positive _) oft _ hv)
    · intro h;exact ⟨2,(visits_iff _).mpr (h _ (by decide))⟩

  have identify (rules:∀p q r n:ℕ,p.Prime → q.Prime → r.Prime → 2< p → p≤ q →
        val n=r^(q-1) → ∃i≤ n,val i=2^(p-1)) :
      (∀p q j:ℕ,p.Prime → q.Prime → p< q → 1≤ j → a j=q → ∃i,1≤ i ∧ i< j ∧ a i=p) ∧
      (∀p n:ℕ,p.Prime → p≠2 → 1≤ n → a n=p → (∀i,1≤ i → i< n → a i≠p) → a (n-1)=2^(p-1)) := by
    have previous {j q:ℕ} (jq:1≤ j) (pp:q.Prime) (qodd:2< q) (atq:a j=q) :
        ∃t r:ℕ,j=t+2 ∧ r.Prime ∧ val t=r^(q-1) := by
      have first : j≠1 := by intro e;subst j;change 1=q at atq;omega
      let t := j-2
      have ix : j=t+2 := by dsimp [t];omega
      have value : val (t+1)=q := by change a (t+1+1)=q;exact ix ▸ atq
      obtain ⟨r,rp,ar,_⟩ := prime_arrival pp qodd value
      exact ⟨t,r,ix,rp,ar⟩
    constructor
    · intro p q j pp qp order jp atq
      have bound := pp.two_le
      obtain ⟨t,r,ix,rp,ar⟩ := previous jp qp (by omega) atq
      by_cases small:p=2
      · have jj : 3< j := by
          by_contra! low
          interval_cases j <;> norm_num [a,terms,OMA.S_oeis_a355476.next] at atq <;> omega
        exact ⟨3,by decide,jj,by subst p;decide⟩
      · obtain ⟨w,wt,seen⟩ := rules p q r t pp qp rp (by omega) order.le ar
        obtain ⟨i,iw,powat,output⟩ := first_power_output pp seen
        have early : i< t := by
          by_contra! nope
          have it:i=t := by omega
          have atsame:val (t+1)=p := it ▸ output
          have atq' : val (t+1)=q := by change a (t+1+1)=q;exact ix ▸ atq
          omega
        exact ⟨i+2,by omega,by omega,output⟩
    · intro p n pp nottwo np atp earliest
      have ps := pp.two_le
      obtain ⟨t,r,ix,rp,ar⟩ := previous np pp (by omega) atp
      obtain ⟨w,wt,seen⟩ := rules p p r t pp pp rp (by omega) le_rfl ar
      obtain ⟨i,iw,powat,output⟩ := first_power_output pp seen
      have eqn : i=t := by
        by_contra! ne
        exact earliest (i+2) (by omega) (by omega) output
      rw [ix,show t+2-1=t+1 by omega]
      change val t=2^(p-1)
      exact eqn ▸ powat

  have finish (seed:∃m:ℕ,∀B,∃i≥ B,val i=m)
      (rules:∀p q r n:ℕ,p.Prime → q.Prime → r.Prime → 2< p → p≤ q →
        val n=r^(q-1) → ∃i≤ n,val i=2^(p-1)) : type_of% @OMA.S_oeis_a355476.main :=
    ⟨recurrence_iff.mp seed,identify rules⟩

  have primes_seed :
      (∀B:ℕ,∃p> B,p.Prime ∧ ∃i,val i=p) ↔ ∃m:ℕ,∀B,∃i≥ B,val i=m := by
    constructor
    · intro h
      refine ⟨2,image_often (fun B => ?_)⟩
      obtain ⟨p,lb,pp,seen⟩ := h B
      exact ⟨p,lb,seen,tau_prime pp⟩
    · intro seed B
      obtain ⟨p,lb,pp⟩ := Nat.exists_infinite_primes (B+1)
      have recurrent :=  (visits_iff p).mpr (recurrence_iff.mp seed p pp.two_le)
      obtain ⟨i,_,eqn⟩ := recurrent 0
      exact ⟨p,by omega,pp,i,eqn⟩

  have distinct_prime_predecessors {p:ℕ} (pp:p.Prime) (odd:2< p) {i j:ℕ} (lt:i< j)
      (later:val (j+1)=p) : val i≠val j := by
    obtain ⟨_,_,_,fresh⟩ := prime_arrival pp odd later
    intro same
    have past := (count_pos j (val j)).mpr ⟨i,lt,same⟩
    omega

  have unique_prime_source {p r:ℕ} (pp:p.Prime) (odd:2< p) (rp:r.Prime) :
      (∃i,val i=r^(p-1)) ↔ ∃! j,val j=r^(p-1) ∧ val (j+1)=p := by
    constructor
    · intro seen
      obtain ⟨i,iv,right⟩ := first_div _ seen
      have tau : (r^(p-1)).divisors.card=p := by rw [tau_power rp];omega
      have out := right.trans tau
      refine ⟨i,⟨iv,out⟩,?_⟩
      intro j other
      rcases lt_trichotomy j i with lt|same|gt
      · exact (distinct_prime_predecessors pp odd lt out (other.1.trans iv.symm)).elim
      · exact same
      · exact (distinct_prime_predecessors pp odd gt other.2 (iv.trans other.1.symm)).elim
    · rintro ⟨j,⟨valeq,_⟩,_⟩;exact ⟨j,valeq⟩

  have required_order (sol:type_of% @OMA.S_oeis_a355476.main) :
      ∀p q r n:ℕ,p.Prime → q.Prime → r.Prime → 2< p → p≤ q →
        val n=r^(q-1) → ∃i≤ n,val i=2^(p-1) := by
    classical
    intro p q r n pp qp rp ps order atq
    let V := r^(q-1)
    have h : ∃i,val i=V := ⟨n,atq⟩
    let t := Nat.find h
    have tv : val t=V := Nat.find_spec h
    have tn : t≤ n := Nat.find_min' h atq
    have newv : cnt t (val t)=0 := by
      by_contra! nz
      obtain ⟨j,jb,eqn⟩ := (count_pos t (val t)).mp (Nat.pos_of_ne_zero nz)
      exact Nat.find_min h jb (eqn.trans tv)
    have out : val (t+1)=q := by
      rw [rule,if_pos newv,tv]
      change (r^(q-1)).divisors.card=q
      rw [tau_power rp];have := qp.two_le;omega
    have exists_p : ∃s:ℕ,1≤ s ∧ s≤ t+2 ∧ a s=p := by
      rcases lt_or_eq_of_le order with lt|same
      · obtain ⟨i,ip,ib,e⟩ := sol.2.1 p q (t+2) pp qp lt (by omega) out
        exact ⟨i,ip,ib.le,e⟩
      · exact ⟨t+2,by omega,le_rfl,same ▸ out⟩
    let j := Nat.find exists_p
    obtain ⟨jpos,jbound,aj⟩ := Nat.find_spec exists_p
    have jp : 1≤ j := jpos
    have eqn : a j=p := aj
    have jb : j≤ t+2 := jbound
    have earliest (i:ℕ) (ip:1≤ i) (ib:i< j) (e:a i=p) : False :=
      Nat.find_min exists_p ib ⟨ip,by omega,e⟩
    have pred := sol.2.2 p j pp (by omega) jp eqn earliest
    have j2 : 2≤ j := by
      by_contra! fail
      have one : j=1 := by omega
      rw [one] at eqn
      change 1=p at eqn;omega
    refine ⟨j-2,by omega,?_⟩
    change a (j-2+1)=2^(p-1)
    rwa [show j-2+1=j-1 by omega]

  have exact_reduction :
      (type_of% @OMA.S_oeis_a355476.main) ↔
      (∃m:ℕ,∀B,∃i≥ B,val i=m) ∧
      (∀p q r n:ℕ,p.Prime → q.Prime → r.Prime → 2< p → p≤ q →
        val n=r^(q-1) → ∃i≤ n,val i=2^(p-1)) := by
    constructor
    · intro h;exact ⟨recurrence_iff.mpr h.1,required_order h⟩
    · rintro ⟨a,b⟩;exact finish a b

  exact ⟨finite_visit_deadline,unbounded_visits,progressions,padded,fun _ _ h => seen_multiple h,fun _ h => recover_two h,recurrence_iff,fun _ _ pp => prime_arrival pp,primes_seed,fun _ _ pp => unique_prime_source pp,exact_reduction,finish⟩

theorem multiplicity_deadline : ∀K:ℕ,let B := K+2; let T := (2*B^K)^2; let M := B^(K*T); ∃N:ℕ,N=K*M+1 ∧ ∃x:ℕ,K<((match N with | 0 => [] | s+1 => terms s) : List ℕ).count x :=
  walk_facts.1

theorem large_multiplicity : ∀K:ℕ,∃n x:ℕ,K<((match n with | 0 => [] | s+1 => terms s) : List ℕ).count x :=
  walk_facts.2.1

theorem multiplicative_progressions : ∀K:ℕ,∃m:ℕ,0< m ∧ ∀k:ℕ,1≤ k → k≤ K → ∃n:ℕ,a (n+1)=k*m :=
  walk_facts.2.2.1

theorem padded_divisor_count : ∀m:ℕ,0< m → ∃u s:ℕ,0< u ∧ m∣u ∧ u.divisors.card=2^s :=
  walk_facts.2.2.2.1

theorem recurrent_multiples : ∀x v:ℕ,0< x → (∀B:ℕ,∃i≥ B,a (i+1)=x) → 0< v → x∣v → ∃i:ℕ,a (i+1)=v :=
  walk_facts.2.2.2.2.1

theorem recurrent_two : ∀m:ℕ,0< m → (∀B:ℕ,∃i≥ B,a (i+1)=m) → (∀B:ℕ,∃i≥ B,a (i+1)=2) :=
  walk_facts.2.2.2.2.2.1

theorem recurrence_dichotomy : (∃m:ℕ,(∀B:ℕ,∃i≥ B,a (i+1)=m)) ↔ ∀v:ℕ,2≤ v → Set.Infinite {n:ℕ | 1≤ n ∧ a n=v} :=
  walk_facts.2.2.2.2.2.2.1

theorem odd_prime_predecessor : ∀p n:ℕ,p.Prime → 2< p → a (n+1+1)=p → ∃r:ℕ,r.Prime ∧ a (n+1)=r^(p-1) ∧ ((match n with | 0 => [] | s+1 => terms s) : List ℕ).count (a (n+1))=0 :=
  walk_facts.2.2.2.2.2.2.2.1

theorem unbounded_primes_iff : (∀B:ℕ,∃p> B,p.Prime ∧ ∃i:ℕ,a (i+1)=p) ↔ (∃m:ℕ,(∀B:ℕ,∃i≥ B,a (i+1)=m)) :=
  walk_facts.2.2.2.2.2.2.2.2.1

theorem prime_power_transition : ∀p r:ℕ,p.Prime → 2< p → r.Prime → ((∃i:ℕ,a (i+1)=r^(p-1)) ↔ ∃! j:ℕ,a (j+1)=r^(p-1) ∧ a (j+1+1)=p) :=
  walk_facts.2.2.2.2.2.2.2.2.2.1

theorem equivalent_conditions : (type_of% @OMA.S_oeis_a355476.main) ↔ (∃m:ℕ,(∀B:ℕ,∃i≥ B,a (i+1)=m)) ∧ (∀p q r n:ℕ,p.Prime → q.Prime → r.Prime → 2< p → p≤ q → a (n+1)=r^(q-1) → ∃i≤ n,a (i+1)=2^(p-1)) :=
  walk_facts.2.2.2.2.2.2.2.2.2.2.1

theorem sufficient_conditions : (∃m:ℕ,(∀B:ℕ,∃i≥ B,a (i+1)=m)) → (∀p q r n:ℕ,p.Prime → q.Prime → r.Prime → 2< p → p≤ q → a (n+1)=r^(q-1) → ∃i≤ n,a (i+1)=2^(p-1)) → type_of% @OMA.S_oeis_a355476.main :=
  walk_facts.2.2.2.2.2.2.2.2.2.2.2

end ParallelDivisorWalk

namespace OMA.R_oeis_a355476_R1
open OMA.S_oeis_a355476 Nat Finset

/-- At least one natural number returns arbitrarily late. -/
def H1 : Prop := ∃m:ℕ,(∀B:ℕ,∃i≥ B,a (i+1)=m)

/-- By the first appearance of any r^(q-1), the lower prescribed powers of two have occurred. -/
def H2 : Prop := ∀p q r n:ℕ,p.Prime → q.Prime → r.Prime → 2< p → p≤ q → a (n+1)=r^(q-1) → ∃i≤ n,a (i+1)=2^(p-1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355476.main := ParallelDivisorWalk.sufficient_conditions

end OMA.R_oeis_a355476_R1
