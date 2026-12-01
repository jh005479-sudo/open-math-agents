import OMAStatements.S_oeis_a357880

/-!
# Large terms and attainable running sums in OEIS A357880

Scott R. Shannon starts with 1,1 and chooses the smallest positive
increment for which the new running sum appears as a decimal substring
among the preceding terms. The conjecture asks whether every positive
integer occurs as an increment. Source: https://oeis.org/A357880.
The registered statement was contributed by @jarrettbranch.
@walterreade observed on the project desk that the entire concatenation
is larger than the running sum, so a legal increment always exists.

We prove a quantitative growth theorem. If a running sum is at least
10^(2K), then by that time some term has been at least 10^K, for
every positive K. In particular the increments are unbounded after
every cutoff. Indeed, if all the terms have at most K digits, then
every K consecutive digits of their concatenation contain a nonzero
digit: each positive term starts with one. Crossing 10^(2K) with a
step below 10^K would produce a running sum whose decimal expansion
contains K consecutive zeros, contrary to the substring rule.

Any integer already visible in the concatenation and at least the
present running sum is eventually attained as a running sum. Until
it is reached, the greedy rule can never jump beyond it. Consequently,
every nonzero-leading decimal word that appears anywhere is the prefix
of running sums at arbitrarily late indices. To see this, retain the
word and wait for a term whose number of digits exceeds the length of
the prefix preceding it. The enlarged suffix of the concatenation
is now longer than the preceding running sum, so it must eventually
be attained.

The open steps concern the difference set of the attained running
sums. Every integer at least 2 should arise as a difference, and the
difference of any two distinct running sums should itself be a term.
These two statements, taken together, are equivalent to the registered
surjectivity conjecture.
-/

namespace ParallelDigitSums
open OMA.S_oeis_a357880 Nat Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem arithmetic_of_running_sums :
    (∀n x:ℕ,x∈terms n → 0< x) ∧
    (StrictMono (fun n:ℕ => (terms n).sum)) ∧
    (∀n x:ℕ,(terms n).sum≤ x → List.IsInfix (digitsMSF x) (concatDigits (terms n)) → ∃j≥ n,(terms j).sum=x) ∧
    (∀K n:ℕ,0< K → 10^(2*K)≤(terms n).sum → ∃x∈terms n,10^K≤ x) ∧
    (∀K:ℕ,0< K → ∃x∈terms (10^(2*K)),10^K≤ x) ∧
    (∀N B:ℕ,∃k≥ N,B<(terms (k+1)).sum-(terms k).sum) ∧
    (∀m n:ℕ,0< m → List.IsInfix (digitsMSF m) (concatDigits (terms n)) → ∀B:ℕ,∃j≥ B,List.IsPrefix (digitsMSF m) (digitsMSF (terms j).sum)) ∧
    ((type_of% @OMA.S_oeis_a357880.main) ↔ (∀m:ℕ,2≤ m → ∃i j:ℕ,i< j ∧ (terms j).sum=(terms i).sum+m) ∧ (∀i j:ℕ,i< j → ∃n:ℕ,(terms j).sum-(terms i).sum∈terms n)) := by
  let whole (xs:List ℕ) : ℕ := Nat.ofDigits 10 (concatDigits xs).reverse

  have concat_cons (x:ℕ) (xs:List ℕ) : concatDigits (x::xs)=digitsMSF x++concatDigits xs := rfl

  have concat_append (xs ys:List ℕ) : concatDigits (xs++ys)=concatDigits xs++concatDigits ys := by
    simp [concatDigits]

  have whole_cons (x:ℕ) (xs:List ℕ) : whole (x::xs)=whole xs+10^(concatDigits xs).length*x := by
    simp only [whole,concat_cons,List.reverse_append,Nat.ofDigits_append,List.length_reverse,digitsMSF,List.reverse_reverse,Nat.ofDigits_digits]

  have whole_digits (l:List ℕ) : digitsMSF (whole l)=concatDigits l := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have len:(Nat.digits 10 (whole xs)).length=(concatDigits xs).length := by
        rw [←ih];simp [digitsMSF]
      rw [whole_cons,←len]
      unfold digitsMSF
      rw [←Nat.digits_append_digits (by decide : 0<10),List.reverse_append]
      exact congrArg (fun z => digitsMSF x++z) ih

  have whole_ge (xs:List ℕ) : xs.sum≤ whole xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have p:0<(10:ℕ)^(concatDigits xs).length := by positivity
      have b:=Nat.le_mul_of_pos_left x p
      rw [whole_cons,List.sum_cons];omega

  have full_candidate (l:List ℕ) (pos:∀x∈l,0< x) (len:2≤ l.length) :
      ∃m:ℕ,1≤ m ∧ List.IsInfix (digitsMSF (m+l.sum)) (concatDigits l) := by
    obtain ⟨x,y,l,rfl⟩ : ∃x y t,l=x::y::t := by
      cases l with
      | nil => simp at len
      | cons x xs => cases xs with
                     | nil => simp at len
                     | cons y t => exact ⟨x,y,t,rfl⟩
    have xx:=pos x (by simp)
    have yy:=pos y (by simp)
    have nonempty:digitsMSF y≠[] := by simpa [digitsMSF] using (Nat.digits_ne_nil_iff_ne_zero.mpr yy.ne' : Nat.digits 10 y≠[])
    have size:0<(concatDigits (y::l)).length := by
      rw [concat_cons,List.length_append]
      have := List.length_pos_iff.mpr nonempty
      omega
    have pow:1<(10:ℕ)^(concatDigits (y::l)).length := one_lt_pow₀ (by decide) size.ne'
    have prior:=whole_ge (y::l)
    have larger:(x::y::l).sum< whole (x::y::l) := by
      rw [List.sum_cons,whole_cons]
      nlinarith [Nat.mul_le_mul (show 2≤(10:ℕ)^(concatDigits (y::l)).length by omega) (show 1≤ x by omega)]
    let m:=whole (x::y::l)-(x::y::l).sum
    have equal:m+(x::y::l).sum=whole (x::y::l) := Nat.sub_add_cancel larger.le
    exact ⟨m,Nat.sub_pos_of_lt larger,by rw [equal,whole_digits]⟩

  let inc (n:ℕ) : ℕ := sInf {m:ℕ|1≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))}

  have step_hist (n:ℕ) : terms (n+1)=terms n++[inc n] := rfl

  have length_hist (n:ℕ) : (terms n).length=n+2 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step_hist,List.length_append,ih];rfl

  have members_pos (n:ℕ) : ∀x∈terms n,0< x := by
    induction n with
    | zero => simp [terms]
    | succ n ih =>
      have ex:=full_candidate (terms n) ih (by rw [length_hist];omega)
      have h:1≤ inc n ∧ List.IsInfix (digitsMSF (inc n+(terms n).sum)) (concatDigits (terms n)) := Nat.sInf_mem ex
      intro x hx
      rw [step_hist,List.mem_append,List.mem_singleton] at hx
      rcases hx with m|rfl
      · exact ih x m
      · exact h.1

  have selected (n:ℕ) :
      1≤ inc n ∧ List.IsInfix (digitsMSF (inc n+(terms n).sum)) (concatDigits (terms n)) :=
    Nat.sInf_mem (full_candidate (terms n) (members_pos n) (by rw [length_hist];omega))

  have least_step {n m:ℕ} (mp:1≤ m) (mem:List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))) :
      inc n≤ m := Nat.sInf_le (show 1≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n)) from ⟨mp,mem⟩)

  have hist_prefix {i j:ℕ} (ij:i≤ j) : List.IsPrefix (terms i) (terms j) := by
    induction j,ij using Nat.le_induction with
    | base => exact ⟨[],by simp⟩
    | succ j _ ih => obtain ⟨s,e⟩:=ih;exact ⟨s++[inc j],by rw [step_hist,←e,List.append_assoc]⟩

  have word_prefix {i j:ℕ} (ij:i≤ j) : List.IsPrefix (concatDigits (terms i)) (concatDigits (terms j)) := by
    obtain ⟨s,e⟩:=hist_prefix ij
    exact ⟨concatDigits s,by rw [←e,concat_append]⟩

  have sum_step (n:ℕ) : (terms (n+1)).sum=(terms n).sum+inc n := by simp [step_hist]
  have sum_inc : StrictMono (fun n:ℕ => (terms n).sum) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [sum_step]
    have h:=(selected n).1;omega

  have sum_lower (n:ℕ) : n+2≤(terms n).sum := by
    induction n with
    | zero => rfl
    | succ n ih => have h:=sum_inc (Nat.lt_succ_self n);change (terms n).sum<(terms (n+1)).sum at h;omega

  have visible_hits (n x:ℕ) (ahead:(terms n).sum≤ x)
      (visible:List.IsInfix (digitsMSF x) (concatDigits (terms n))) : ∃j≥ n,(terms j).sum=x := by
    have ex:∃j:ℕ,n≤ j ∧ x≤(terms j).sum := ⟨x+n,by omega,by have:=sum_lower (x+n);omega⟩
    let j:=Nat.find ex
    obtain ⟨lo,hi⟩:=Nat.find_spec ex
    change n≤ j at lo
    change x≤(terms j).sum at hi
    by_cases same:j=n
    · exact ⟨n,le_rfl,by rw [same] at hi;omega⟩
    obtain ⟨i,succ⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have early:(terms i).sum< x := by
      by_contra! reached
      exact Nat.find_min ex (by change i< j;omega) ⟨by omega,reached⟩
    have word:=visible.trans (word_prefix (show n≤ i by omega)).isInfix
    have sel:=least_step (m:=x-(terms i).sum) (by omega) (by rw [Nat.sub_add_cancel early.le];exact word)
    rw [succ,sum_step] at hi
    exact ⟨j,lo,by rw [succ,sum_step];omega⟩

  let separated (K:ℕ) (w:List ℕ) : Prop :=
    ∀i:ℕ,i+K≤ w.length → ∃j:ℕ,i≤ j ∧ j< i+K ∧ w[j]?≠some 0

  have append_separated {K:ℕ} {w v:List ℕ} (old:separated K w)
      (small:v.length≤ K) (first:v[0]?≠some 0) : separated K (w++v) := by
    intro i hi
    rw [List.length_append] at hi
    by_cases past:i+K≤ w.length
    · obtain ⟨j,lo,up,non⟩:=old i past
      exact ⟨j,lo,up,by rwa [List.getElem?_append_left (by omega)]⟩
    · exact ⟨w.length,by omega,by omega,by simpa only [List.getElem?_append_right (le_rfl),Nat.sub_self] using first⟩

  have digit_start {x:ℕ} (xp:0< x) : (digitsMSF x)[0]?≠some 0 := by
    rw [←List.head?_eq_getElem?,digitsMSF,List.head?_reverse]
    have hn : Nat.digits 10 x≠[] := Nat.digits_ne_nil_iff_ne_zero.mpr xp.ne'
    rw [List.getLast?_eq_some_getLast hn]
    exact fun h => Nat.getLast_digit_ne_zero 10 xp.ne' (Option.some.inj h)

  have separated_word (K:ℕ) (kp:0< K) (l:List ℕ) (positive:∀x∈l,0< x) (bounds:∀x∈l,x<10^K) :
      separated K (concatDigits l) := by
    induction l using List.reverseRecOn with
    | nil => intro i hi;change i+K≤0 at hi;omega
    | append_singleton l x ih =>
      rw [concat_append,show concatDigits [x]=digitsMSF x from by simp [concatDigits]]
      have prev:=ih (fun y h=> positive y (List.mem_append_left _ h)) (fun y h=> bounds y (List.mem_append_left _ h))
      have short:(digitsMSF x).length≤ K := by
        simpa [digitsMSF] using (Nat.digits_length_le_iff (by decide : 1<10) x).mpr (bounds x (by simp))
      exact append_separated prev short (digit_start (positive x (by simp)))

  have zeros_forbidden {K:ℕ} {w:List ℕ} (sep:separated K w) :
      ¬List.IsInfix (List.replicate K 0) w := by
    rintro ⟨u,v,e⟩
    subst w
    obtain ⟨j,jl,ju,non⟩:=sep u.length (by simp)
    apply non
    rw [List.append_assoc,List.getElem?_append_right jl,
        List.getElem?_append_left (by rw [List.length_replicate];omega),List.getElem?_replicate,if_pos (by omega)]

  have near_power (K r:ℕ) (small:r<10^K) :
      List.IsInfix (List.replicate K 0) (digitsMSF (10^(2*K)+r)) := by
    let low:=Nat.digitsAppend 10 K r
    let zeros:=List.replicate K (0:ℕ)
    let w:=low++zeros++[1]
    have len:low.length=K := Nat.length_digitsAppend (by decide : 1<10) K small
    have val:Nat.ofDigits 10 low=r := by simp [low,Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits]
    have bounded:∀x∈w,x<10 := by
      intro x h
      change x∈(low++zeros)++[1] at h
      simp only [List.mem_append,List.mem_singleton] at h
      rcases h with (ha|hb)|rfl
      · exact Nat.lt_of_mem_digitsAppend (by decide : 1<10) K x ha
      · have := (List.mem_replicate.mp hb).2;omega
      · decide
    have number:Nat.ofDigits 10 w=10^(2*K)+r := by
      change Nat.ofDigits 10 ((low++zeros)++[1])=_
      rw [Nat.ofDigits_append,Nat.ofDigits_append_replicate_zero,List.length_append,len,List.length_replicate,Nat.ofDigits_singleton,val]
      rw [show 2*K=K+K by omega]
      simp [add_comm]
    have digs:Nat.digits 10 (10^(2*K)+r)=w := by
      rw [←number,Nat.digits_ofDigits 10 (by decide) w bounded (fun h => by simp [w])]
    rw [digitsMSF,digs]
    exact ⟨[1],low.reverse,by simp [w,zeros,List.reverse_append]⟩

  have crossing (K n:ℕ) (kp:0< K) (reached:10^(2*K)≤(terms n).sum) : ∃x∈terms n,10^K≤ x := by
    classical
    by_contra! under
    let T:=10^(2*K)
    have init:2< T := by
      have z:2*K≠0 := by omega
      have h:=Nat.le_self_pow z 10
      dsimp [T];omega
    have ex:∃j:ℕ,T≤(terms j).sum := ⟨n,reached⟩
    let j:=Nat.find ex
    have hit:T≤(terms j).sum := Nat.find_spec ex
    have le:j≤ n := Nat.find_min' ex reached
    have nz:j≠0 := fun e=> by rw [e] at hit;change T≤2 at hit;omega
    obtain ⟨i,succ⟩:=Nat.exists_eq_succ_of_ne_zero nz
    have prev:(terms i).sum< T := lt_of_not_ge (Nat.find_min ex (by change i< j;omega))
    have ni:i≤ n := by omega
    have si:i+1≤ n := by omega
    have sub : ∀x∈terms i,x∈terms n := fun _ hx => (hist_prefix ni).subset hx
    have mem:inc i∈terms n := (hist_prefix si).subset (by rw [step_hist];simp)
    have small:=under (inc i) mem
    let r:=(terms j).sum-T
    have eq:T+r=(terms j).sum := Nat.add_sub_of_le hit
    have rsmall:r<10^K := by
      have step:(terms j).sum=(terms i).sum+inc i := succ ▸ sum_step i
      omega
    have inside:=near_power K r rsmall
    change List.IsInfix (List.replicate K 0) (digitsMSF (T+r)) at inside
    rw [eq,succ,sum_step,Nat.add_comm] at inside
    have z:=inside.trans (selected i).2
    exact zeros_forbidden (separated_word K kp (terms i) (members_pos i) (fun x hx=> under x (sub x hx))) z

  have first_large (K:ℕ) (kp:0< K) : ∃x∈terms (10^(2*K)),10^K≤ x :=
    crossing K _ kp (by have h:=sum_lower (10^(2*K));omega)

  have unbounded_terms (B:ℕ) : ∃n x:ℕ,x∈terms n ∧ B< x := by
    obtain ⟨x,hx,big⟩:=first_large (B+1) (by omega)
    have pow : B+1 < 2^(B+1) := Nat.lt_two_pow_self
    have incp:2^(B+1)≤10^(B+1) := Nat.pow_le_pow_left (by decide) _
    exact ⟨_,x,hx,by omega⟩

  have member_inc {n x:ℕ} (h:x∈terms n) : x=1 ∨ ∃i< n,inc i=x := by
    induction n with
    | zero => left;simpa [terms] using h
    | succ n ih =>
      rw [step_hist,List.mem_append,List.mem_singleton] at h
      rcases h with h|rfl
      · rcases ih h with eq|⟨i,hi,eq⟩
        · exact Or.inl eq
        · exact Or.inr ⟨i,by omega,eq⟩
      · exact Or.inr ⟨n,by omega,rfl⟩

  have large_increment (N B:ℕ) : ∃k≥ N,B< inc k := by
    obtain ⟨j,x,mem,big⟩:=unbounded_terms ((terms N).sum+B+1)
    rcases member_inc mem with eq|⟨k,_,e⟩
    · omega
    · refine ⟨k,?_,by omega⟩
      by_contra! small
      have late:k+1≤ N := by omega
      have here:x∈terms (k+1) := by rw [step_hist,←e];simp
      have bd:=List.le_sum_of_mem ((hist_prefix late).subset here)
      omega

  have digits_ok {n z:ℕ} (h:z∈digitsMSF n) : z<10 :=
    Nat.digits_lt_base (by decide) (by simpa [digitsMSF] using h)

  have stream_ok (l:List ℕ) : ∀z∈concatDigits l,z<10 := by
    intro z h
    obtain ⟨w,hw,inside⟩:=List.mem_flatten.mp h
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp hw
    exact digits_ok inside

  have canonical {w:List ℕ} (digits:∀z∈w,z<10) (nonempty:w≠[]) (first:w[0]?≠some 0) :
      ∃x:ℕ,digitsMSF x=w := by
    let x:=Nat.ofDigits 10 w.reverse
    refine ⟨x,?_⟩
    have eq:Nat.digits 10 x=w.reverse := by
      apply Nat.digits_ofDigits 10 (by decide) w.reverse (fun z hz=> digits z (by simpa using hz))
      intro ne
      rw [List.getLast_reverse]
      intro bad
      have some:w[0]?=some (w.head nonempty) := by rw [←List.head?_eq_getElem?,List.head?_eq_some_head nonempty]
      exact first (bad ▸ some)
    simp only [digitsMSF,eq,List.reverse_reverse]

  have prefix_recurs (m n:ℕ) (mp:0< m) (appears:List.IsInfix (digitsMSF m) (concatDigits (terms n))) :
      ∀B:ℕ,∃j≥ B,List.IsPrefix (digitsMSF m) (digitsMSF (terms j).sum) := by
    classical
    intro B
    obtain ⟨u,v,eq⟩:=appears
    obtain ⟨k,late,large⟩:=large_increment (max n B) (10^u.length)
    have nk:n≤ k := (le_max_left ..).trans late
    have bk:B≤ k := (le_max_right ..).trans late
    obtain ⟨s,ws⟩:=word_prefix nk
    let pre:=digitsMSF m
    let fresh:=digitsMSF (inc k)
    let w:=pre++v++s++fresh
    have cut:u++w=concatDigits (terms (k+1)) := by
      rw [step_hist,concat_append,←ws,←eq]
      simp [concatDigits,w,pre,fresh,List.append_assoc]
    have start:w[0]?≠some 0 := by
      have non:pre≠[] := by simpa [pre,digitsMSF] using (Nat.digits_ne_nil_iff_ne_zero.mpr mp.ne' : Nat.digits 10 m≠[])
      have l:0< pre.length := List.length_pos_iff.mpr non
      have split:w=pre++(v++s++fresh) := by simp [w,List.append_assoc]
      rw [split,List.getElem?_append_left l]
      exact digit_start mp
    have nonempty:w≠[] := by
      have hn : pre≠[] := by simpa [pre,digitsMSF] using (Nat.digits_ne_nil_iff_ne_zero.mpr mp.ne' : Nat.digits 10 m≠[])
      simp [w,hn]
    obtain ⟨y,dy⟩:=canonical (w:=w) (fun z h=> stream_ok (terms (k+1)) z (cut ▸ List.mem_append_right u h)) nonempty start
    have inside:List.IsInfix (digitsMSF y) (concatDigits (terms (k+1))) := ⟨u,[],by simpa using (dy ▸ cut)⟩
    have kdigits:(digitsMSF (terms (k+1)).sum).length≤(concatDigits (terms k)).length := by
      rw [sum_step,Nat.add_comm];exact (selected k).2.length_le
    have more:u.length< fresh.length := by
      simpa [fresh,digitsMSF] using (Nat.lt_digits_length_iff (by decide : 1<10) (inc k)).mpr large.le
    have length_old:(concatDigits (terms k)).length=u.length+pre.length+v.length+s.length := by
      rw [←ws,←eq];simp [pre,Nat.add_assoc]
    have big:(Nat.digits 10 (terms (k+1)).sum).length<(Nat.digits 10 y).length := by
      rw [show (Nat.digits 10 y).length=(digitsMSF y).length from by simp [digitsMSF],dy]
      simp only [digitsMSF,List.length_reverse] at kdigits
      simp only [w,List.length_append]
      omega
    have high:(terms (k+1)).sum< y := (Nat.lt_base_pow_length_digits (by decide : 1<10)).trans_le
      ((Nat.lt_digits_length_iff (by decide : 1<10) y).mp big)
    obtain ⟨j,jl,hit⟩:=visible_hits (k+1) y high.le inside
    refine ⟨j,by omega,?_⟩
    rw [hit,dy]
    exact ⟨v++s++fresh,by simp [w,pre,List.append_assoc]⟩

  have split_iff : (type_of% @OMA.S_oeis_a357880.main) ↔
      (∀m:ℕ,2≤ m → ∃i j:ℕ,i< j ∧ (terms j).sum=(terms i).sum+m) ∧
      (∀i j:ℕ,i< j → ∃n:ℕ,(terms j).sum-(terms i).sum∈terms n) := by
    constructor
    · intro all
      constructor
      · intro m hm
        obtain ⟨n,mem⟩:=all m (by omega)
        rcases member_inc mem with eq|⟨i,_,e⟩
        · omega
        · exact ⟨i,i+1,by omega,by rw [sum_step,e]⟩
      · intro i j lt
        have high:=sum_inc lt
        change (terms i).sum<(terms j).sum at high
        exact all _ (by omega)
    · rintro ⟨diff,realise⟩ m hm
      by_cases one:m=1
      · exact ⟨0,by simp [terms,one]⟩
      obtain ⟨i,j,lt,eq⟩:=diff m (by omega)
      have hit:=realise i j lt
      rwa [eq,Nat.add_sub_cancel_left] at hit

  exact ⟨members_pos,sum_inc,visible_hits,crossing,first_large,by intro N B; obtain ⟨k,h,e⟩ := large_increment N B; exact ⟨k,h,by rw [sum_step,Nat.add_sub_cancel_left];exact e⟩,prefix_recurs,split_iff⟩

theorem all_terms_positive : ∀n x:ℕ,x∈terms n → 0< x :=
  arithmetic_of_running_sums.1

theorem running_sums_strictly_increase : StrictMono (fun n:ℕ => (terms n).sum) :=
  arithmetic_of_running_sums.2.1

theorem visible_future_sums_are_attained : ∀n x:ℕ,(terms n).sum≤ x → List.IsInfix (digitsMSF x) (concatDigits (terms n)) → ∃j≥ n,(terms j).sum=x :=
  arithmetic_of_running_sums.2.2.1

theorem crossing_forces_a_large_term : ∀K n:ℕ,0< K → 10^(2*K)≤(terms n).sum → ∃x∈terms n,10^K≤ x :=
  arithmetic_of_running_sums.2.2.2.1

theorem explicit_unboundedness : ∀K:ℕ,0< K → ∃x∈terms (10^(2*K)),10^K≤ x :=
  arithmetic_of_running_sums.2.2.2.2.1

theorem arbitrarily_late_large_increments : ∀N B:ℕ,∃k≥ N,B<(terms (k+1)).sum-(terms k).sum :=
  arithmetic_of_running_sums.2.2.2.2.2.1

theorem visible_prefixes_recur : ∀m n:ℕ,0< m → List.IsInfix (digitsMSF m) (concatDigits (terms n)) → ∀B:ℕ,∃j≥ B,List.IsPrefix (digitsMSF m) (digitsMSF (terms j).sum) :=
  arithmetic_of_running_sums.2.2.2.2.2.2.1

theorem exact_reduction : (type_of% @OMA.S_oeis_a357880.main) ↔ (∀m:ℕ,2≤ m → ∃i j:ℕ,i< j ∧ (terms j).sum=(terms i).sum+m) ∧ (∀i j:ℕ,i< j → ∃n:ℕ,(terms j).sum-(terms i).sum∈terms n) :=
  arithmetic_of_running_sums.2.2.2.2.2.2.2

end ParallelDigitSums

namespace OMA.R_oeis_a357880_R1
open OMA.S_oeis_a357880 Nat Finset

/-- Every integer at least two occurs as a difference of running sums. -/
def H1 : Prop := ∀m:ℕ,2≤ m → ∃i j:ℕ,i< j ∧ (terms j).sum=(terms i).sum+m

/-- Every positive difference of running sums occurs as an increment. -/
def H2 : Prop := ∀i j:ℕ,i< j → ∃n:ℕ,(terms j).sum-(terms i).sum∈terms n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357880.main := fun h₁ h₂ => ParallelDigitSums.exact_reduction.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a357880_R1
