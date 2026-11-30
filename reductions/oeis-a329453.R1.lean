import OMAStatements.S_oeis_a329453

/-!
# Permutation witnesses and extendible windows for OEIS A329453

M. F. Hasler, following an idea of Eric Angelini, asks whether the
lexicographically earliest injective sequence having exactly two prime
pair-sums in every length-five window is a permutation of the nonnegative
integers. See https://oeis.org/A329453 and Sudharsan Rajendiran's #70643.
The desk note by @perturbedmuffin at 04:19 UTC on November 30 outlines an
infinite injective example using Dirichlet's theorem and the induced
greedy-prefix induction. Hasler's OEIS comment distinguishes the zero-,
one- and two-new-prime cases. We construct permutations under the local rule.

Arrange consecutive terms in disjoint pairs. Each matched pair has
prime sum. Other sums within distance four are composite. Fix a bound H.
For every sufficiently large P, split P=u+v so u and v both exceed H,
and u+w and v+w are composite for every 0 <= w <= H. For each w choose
two private primes. Require u=-w modulo the first and u=P+w modulo
the second. CRT supplies u and leaves room for v=P-u. Take P prime.
To insert a new target and its prime partner, first add two such buffer
pairs compatible with the old prefix and the forthcoming target pair.
Every value m has appeared by the end of block m, with index < 6(m+1)
from the empty prefix. Any even matching prefix can be kept, and any
first entry can be prescribed. This construction uses Euclid and CRT.

For an arbitrary legal prefix count the prime edges among its last four,
three, and two entries. Write the three counts as e,b,c. There is an
unconditional infinite extension when e=1, or when e=2 and either b=1
or b=2 and c=1. These are 17 of the 22 graph patterns with at most two
edges. At e=1 use Dirichlet and CRT to create a prime sum with the final
entry only. At e=2 add a number with all four sums composite. The new
counts are (b+r,c+r,r), where r=2-e, preserving the condition.

For the general reduction, H1 asks for enough locally compatible
opportunities for a permanently omitted m. H2 concerns only quartets
with zero internal prime sums, when the new term must create two primes
at once. H2 would imply that there are arbitrarily large primes less than
seven apart. The permutation of the actual lexicographically earliest sequence
remains open. The first 32 values from the OEIS table are certified using
the unconditional extension criterion and finite checks for every
smaller alternative.
-/

namespace ParallelMatching
open Nat Finset OMA.S_oeis_a329453

theorem insulated_split (H : ℕ) : ∃M:ℕ,∀P≥ M,∃u v:ℕ,
    H< u ∧ u< v ∧ u+v=P ∧ ∀w≤ H,¬(u+w).Prime ∧ ¬(v+w).Prime := by
  let I := Fin (2*(H+1))
  let q (i:I) := Nat.nth Nat.Prime i.val
  have qp (i:I) : (q i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have inj : Function.Injective q := fun i j eqn => Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective eqn)
  have dis : Set.Pairwise (↑(Finset.univ : Finset I)) (fun i j => (q i).Coprime (q j)) := by
    intro i _ j _ ne
    exact (Nat.coprime_primes (qp i) (qp j)).mpr (fun eqn => ne (inj eqn))
  let D := (Finset.univ:Finset I).prod q
  have dp : 0< D := Finset.prod_pos (fun i _ => (qp i).pos)
  have dv (i:I) : q i∣D := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  let C := H+D+2
  let M := C*D
  refine ⟨2*(M+D)+1,?_⟩
  intro P large
  let remn (i:I) := if i.val≤ H then q i*(H+1)-i.val else P+(i.val-(H+1))
  let crt := Nat.chineseRemainderOfFinset remn q Finset.univ (fun i _ => (qp i).ne_zero) dis
  let u := crt.val%D+M
  let v := P-u
  have Csmall : C≤ M := Nat.le_mul_of_pos_right C dp
  have us : H< u ∧ D< u ∧ u< M+D := by
    have bound := Nat.mod_lt crt.val dp
    dsimp only [u,C,M] at *
    omega
  have uv : u< v ∧ u+v=P := by dsimp only [v];omega
  have all (i:I) : u ≡ remn i [MOD q i] := by
    have e : u ≡ crt.val [MOD D] := by
      change (crt.val%D+C*D)%D=crt.val%D
      simp
    exact (e.of_dvd (dv i)).trans (crt.property i (Finset.mem_univ _))
  refine ⟨u,v,us.1,uv.1,uv.2,?_⟩
  intro w hw
  let i : I := ⟨w,by omega⟩
  let j : I := ⟨H+1+w,by omega⟩
  have qa := all i
  have qb := all j
  have qs (i:I) : q i≤ D := Nat.le_of_dvd dp (dv i)
  have qpos (i:I) := (qp i).two_le
  have iw : i.val=w := rfl
  have jw : j.val=H+1+w := rfl
  have e₁ : remn i+w=q i*(H+1) := by
    simp only [remn,iw,if_pos hw]
    have h : H+1≤ q i*(H+1) := Nat.le_mul_of_pos_left _ (qp i).pos
    omega
  have e₂ : remn j=P+w := by simp only [remn,jw];rw [if_neg (by omega)];congr 1;omega
  have m₁ := qa.add_right w
  rw [e₁] at m₁
  have d₁ := Nat.modEq_zero_iff_dvd.mp (m₁.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  have m₂ : (v+w)+u ≡ 0+u [MOD q j] := by rw [show v+w+u=P+w by omega,Nat.zero_add,←e₂];exact qb.symm
  have d₂ := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' u m₂)
  constructor
  · intro pr
    have := (Nat.dvd_prime pr).mp d₁
    have := qs i;have := qpos i;omega
  · intro pr
    have := (Nat.dvd_prime pr).mp d₂
    have := qs j;have := qpos j;omega

theorem insulated_prime_pair (H:ℕ) : ∃u v:ℕ,
    H< u ∧ u< v ∧ (u+v).Prime ∧ ∀w≤ H,¬(u+w).Prime ∧ ¬(v+w).Prime := by
  obtain ⟨M,split⟩ := insulated_split H
  obtain ⟨P,hp,prime⟩ := Nat.exists_infinite_primes M
  obtain ⟨u,v,hu,hv,sum,ok⟩ := split P hp
  exact ⟨u,v,hu,hv,sum ▸ prime,ok⟩

theorem single_partner (z:Fin 4→ℕ) (inj:Function.Injective z) (a:Fin 4) (B:ℕ) :
    ∃x>B,∀i:Fin 4,(z i+x).Prime ↔ i=a := by
  let H := B+∑i,z i
  let q (i:Fin 4) := Nat.nth Nat.Prime (H+i.val+1)
  have qp (i:Fin 4) : (q i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have qi : Function.Injective q := by
    intro i j e;apply Fin.ext
    have := mono.injective e;omega
  have large (i j:Fin 4) : z j< q i := by
    have low := Finset.single_le_sum (f:=z) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
    have high := mono.id_le (H+i.val+1)
    change H+i.val+1≤ q i at high
    dsimp only [H] at *;omega
  let R (i:Fin 4) := if i=a then 1 else z a+q i-z i
  have rel (i:Fin 4) (ne:i≠a) : R i+z i=z a+q i := by simp only [R,if_neg ne];have := large i i;omega
  have safe (i:Fin 4) : ¬q i∣R i := by
    by_cases eqn:i=a
    · simp only [R,if_pos eqn];exact (qp i).not_dvd_one
    · intro dv
      have e := (Nat.modEq_zero_iff_dvd.mpr dv).add_right (z i)
      change (R i+z i)%q i=(0+z i)%q i at e
      rw [rel _ eqn,Nat.add_mod_right,Nat.zero_add,Nat.mod_eq_of_lt (large i a),Nat.mod_eq_of_lt (large i i)] at e
      exact eqn (inj e.symm)
  obtain ⟨c,crt⟩ := Nat.chineseRemainderOfFinset R q Finset.univ (fun i _ => (qp i).ne_zero)
    (fun i _ j _ ne => (Nat.coprime_primes (qp i) (qp j)).mpr (fun e => ne (qi e)))
  let D := ∏i,q i
  have dp : 0< D := prod_pos (fun i _ => (qp i).pos)
  have coeff : c.Coprime D := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    exact ((qp i).coprime_iff_not_dvd.mpr (((crt i hi).dvd_iff (dvd_refl _)).not.mpr (safe i))).symm
  obtain ⟨p,ph,prime,pc⟩ := Nat.forall_exists_prime_gt_and_modEq (B+z a+D+1) dp.ne' coeff
  let x := p-z a
  have xeq : z a+x=p := by dsimp [x];omega
  have big : B< x ∧ D< x := by dsimp [x];omega
  refine ⟨x,big.1,?_⟩
  intro i
  by_cases eqn:i=a
  · subst i;simp only [xeq,prime]
  · have dvdD : q i∣D := Finset.dvd_prod_of_mem _ (mem_univ i)
    have congr := (pc.of_dvd dvdD).trans (crt i (mem_univ i))
    have e : (z i+x)+z a ≡ 0+z a [MOD q i] := by
      rw [show z i+x+z a=p+z i by omega,Nat.zero_add]
      have prior := congr.add_right (z i)
      rw [rel i eqn] at prior
      exact prior.trans (by show (z a+q i)%q i=z a%q i; apply Nat.add_mod_right)
    have dv := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ e)
    have comp := Nat.not_prime_of_dvd_of_lt dv (qp i).two_le (by have := Nat.le_of_dvd dp dvdD;omega)
    exact iff_of_false comp eqn

theorem count_window {f:ℕ→ℕ}
    (pattern:∀i j:ℕ,i< j → j≤ i+4 → ((f i+f j).Prime ↔ j=i+1 ∧ i%2=0))
    (n:ℕ) : primePairs f n=2 := by
  let pairs : Finset (Fin 5 × Fin 5) := univ
  have eqs : primePairs f n =
      (pairs.filter (fun p => p.1< p.2 ∧ (p.2.val=p.1.val+1 ∧ (n+p.1.val)%2=0))).card := by
    unfold primePairs
    congr 1
    ext p
    simp only [pairs,mem_filter,mem_univ,true_and]
    by_cases lt:p.1< p.2
    · rw [and_iff_right lt,and_iff_right lt,pattern]
      · omega
      · exact Nat.add_lt_add_left lt _
      · have := p.2.isLt;omega
    · simp [lt]
  rw [eqs]
  by_cases e:n%2=0
  · have eqn : pairs.filter (fun p => p.1< p.2 ∧ (p.2.val=p.1.val+1 ∧ (n+p.1.val)%2=0)) =
        pairs.filter (fun p => p.1< p.2 ∧ (p.2.val=p.1.val+1 ∧ p.1.val%2=0)) := by
      ext p
      simp only [mem_filter]
      rw [show (n+p.1.val)%2=0 ↔ p.1.val%2=0 by omega]
    rw [eqn];decide
  · have eqn : pairs.filter (fun p => p.1< p.2 ∧ (p.2.val=p.1.val+1 ∧ (n+p.1.val)%2=0)) =
        pairs.filter (fun p => p.1< p.2 ∧ (p.2.val=p.1.val+1 ∧ p.1.val%2=1)) := by
      ext p
      simp only [mem_filter]
      rw [show (n+p.1.val)%2=0 ↔ p.1.val%2=1 by omega]
    rw [eqn];decide

theorem window_congr {f g:ℕ→ℕ} {n:ℕ} (h:∀i:Fin 5,f (n+i)=g (n+i)) :
    primePairs f n=primePairs g n := by
  unfold primePairs;congr 1
  ext p;simp only [mem_filter,h]

set_option maxHeartbeats 6000000 in
theorem permutation_facts :
    (∀N:ℕ,N%2=0 → ∀base:ℕ→ℕ,(∀i j:ℕ,i< j → j< N → base i≠base j ∧ (j≤ i+4 → ((base i+base j).Prime ↔ j=i+1 ∧ i%2=0))) → ∃f:ℕ→ℕ,Good f ∧ Function.Bijective f ∧ (∀i< N,f i=base i) ∧ (∀m:ℕ,∃i< N+6*(m+1),f i=m) ∧ (∀i j:ℕ,i< j → j≤ i+4 → ((f i+f j).Prime ↔ j=i+1 ∧ i%2=0))) ∧
    (∀m:ℕ,∃f:ℕ→ℕ,Good f ∧ Function.Bijective f ∧ f 0=m ∧ ∀x:ℕ,∃i<2+6*(x+1),f i=x) := by
  let stable (N:ℕ) (f:ℕ→ℕ) : Prop :=
    ∀i j:ℕ,i< j → j< N → f i≠f j ∧
      (j≤ i+4 → ((f i+f j).Prime ↔ j=i+1 ∧ i%2=0))

  let appendPair (N:ℕ) (f:ℕ→ℕ) (x y i:ℕ) := if i< N then f i else if i=N then x else y

  have append_stable {N:ℕ} {f:ℕ→ℕ} (prev:stable N f) (even:N%2=0) {x y:ℕ}
      (xy:x≠y) (prime:(x+y).Prime) (fresh:∀i< N,f i≠x ∧ f i≠y)
      (cross:∀i< N,N≤ i+4 → ¬(f i+x).Prime ∧ ¬(f i+y).Prime) :
      stable (N+2) (appendPair N f x y) := by
    intro i j ij jn
    by_cases jb:j< N
    · have ib : i< N := by omega
      simpa only [appendPair,if_pos ib,if_pos jb] using prev i j ij jb
    by_cases ib:i< N
    · have fi : appendPair N f x y i=f i := if_pos ib
      rw [fi]
      have noN : ¬(N< N) := by omega
      by_cases eqn:j=N
      · subst j
        simp only [appendPair,if_neg noN,if_true]
        refine ⟨(fresh i ib).1,?_⟩
        intro near
        have impossible := (cross i ib near).1
        constructor
        · intro h;exact (impossible h).elim
        · rintro ⟨adj,ev⟩;omega
      · have je : j=N+1 := by omega
        subst j
        simp only [appendPair,if_neg (by omega : ¬N+1< N),if_neg (by omega : N+1≠N)]
        refine ⟨(fresh i ib).2,?_⟩
        intro near
        have impossible := (cross i ib (by omega)).2
        constructor
        · intro h;exact (impossible h).elim
        · rintro ⟨adj,ev⟩;omega
    · have ie : i=N := by omega
      have je : j=N+1 := by omega
      subst i j
      simp [appendPair,xy,prime,even]

  have extend_stage (N:ℕ) (e₀:N%2=0) (f:ℕ→ℕ) (old:stable N f) (m:ℕ) :
      ∃g:ℕ→ℕ,stable (N+6) g ∧ (∀i< N,g i=f i) ∧ ∃i< N+6,g i=m := by
    let H₀ := m+∑i∈range N,f i
    have high (i:ℕ) (hi:i< N) : f i≤ H₀ := by
      have := single_le_sum (f:=f) (fun j _ => Nat.zero_le _) (mem_range.mpr hi)
      dsimp only [H₀];omega
    let t := if ∃i< N,f i=m then H₀+1 else m
    have fresh (i:ℕ) (hi:i< N) : f i≠t := by
      dsimp only [t]
      split_ifs with seen
      · have := high i hi;omega
      · intro eqn;exact seen ⟨i,hi,eqn⟩
    let H := H₀+t+1
    obtain ⟨P,pb,pp⟩ := Nat.exists_infinite_primes (2*H+1)
    let y := P-t
    have typ : (t+y).Prime := by have eqn : t+y=P := by dsimp [y,H] at *;omega
                                 rwa [eqn]
    have ylarge : H₀< y ∧ t< y := by dsimp only [y,H] at *;omega
    let W := y+H+1
    obtain ⟨u,v,uh,uv,uvp,uvs⟩ := insulated_prime_pair W
    obtain ⟨b,c,bh,bc,bcp,bcs⟩ := insulated_prime_pair v
    have side : t< W ∧ y< W ∧ H₀< W := by dsimp only [W,H];omega
    let g₁ := appendPair N f u v
    let g₂ := appendPair (N+2) g₁ b c
    let g := appendPair (N+4) g₂ t y
    have s₁ : stable (N+2) g₁ := by
      apply append_stable old e₀ uv.ne uvp
      · intro i hi;have := high i hi;omega
      · intro i hi _
        have := uvs (f i) ((high i hi).trans (by omega))
        simpa only [add_comm (f i)] using this
    have first (i:ℕ) (hi:i< N+2) : g₁ i≤ v := by
      dsimp only [g₁,appendPair]
      split_ifs with old eqn
      · have := high i old;omega
      · omega
      · omega
    have s₂ : stable (N+4) g₂ := by
      apply append_stable s₁ (by omega) bc.ne bcp
      · intro i hi;have := first i hi;omega
      · intro i hi _
        simpa only [add_comm (g₁ i)] using bcs (g₁ i) (first i hi)
    have four (i:ℕ) (lo:N≤ i) (hi:i< N+4) : g₂ i=u ∨ g₂ i=v ∨ g₂ i=b ∨ g₂ i=c := by
      dsimp only [g₂,g₁,appendPair]
      split_ifs <;> omega
    have prev (i:ℕ) (hi:i< N) : g₂ i=f i := by
      simp only [g₂,g₁,appendPair,if_pos hi,if_pos (by omega : i< N+2)]
    have inner (i:ℕ) (lo:N≤ i) (hi:i< N+4) : ¬(g₂ i+t).Prime ∧ ¬(g₂ i+y).Prime := by
      rcases four i lo hi with eqn|eqn|eqn|eqn <;> rw [eqn]
      · exact ⟨(uvs t (by omega)).1,(uvs y (by omega)).1⟩
      · exact ⟨(uvs t (by omega)).2,(uvs y (by omega)).2⟩
      · exact ⟨(bcs t (by omega)).1,(bcs y (by omega)).1⟩
      · exact ⟨(bcs t (by omega)).2,(bcs y (by omega)).2⟩
    have sg : stable (N+6) g := by
      apply append_stable s₂ (by omega) ylarge.2.ne typ
      · intro i hi
        by_cases ib:i< N
        · rw [prev i ib]
          exact ⟨fresh i ib,((high i ib).trans_lt ylarge.1).ne⟩
        · rcases four i (by omega) hi with eqn|eqn|eqn|eqn <;> omega
      · intro i hi close;exact inner i (by omega) hi
    have agreement (i:ℕ) (hi:i< N) : g i=f i := by
      simp only [g,appendPair,if_pos (by omega : i< N+4),prev i hi]
    refine ⟨g,sg,agreement,?_⟩
    by_cases seen:∃i< N,f i=m
    · obtain ⟨i,hi,eqn⟩ := seen
      exact ⟨i,by omega,(agreement i hi).trans eqn⟩
    · refine ⟨N+4,by omega,?_⟩
      simp [g,appendPair,t,seen]

  have extend_permutation (N:ℕ) (even:N%2=0) (base:ℕ→ℕ) (st:stable N base) :
      ∃f:ℕ→ℕ,Good f ∧ Function.Bijective f ∧ (∀i< N,f i=base i) ∧
        (∀m:ℕ,∃i< N+6*(m+1),f i=m) ∧
        (∀i j:ℕ,i< j → j≤ i+4 → ((f i+f j).Prime ↔ j=i+1 ∧ i%2=0)) := by
    classical
    let cap (k:ℕ) := N+6*k
    have even' (k:ℕ) : cap k%2=0 := by dsimp [cap];omega
    let add (k:ℕ) (f:ℕ→ℕ) := if h:stable (cap k) f then (extend_stage _ (even' k) f h k).choose else f
    let stage : ℕ→ℕ→ℕ := Nat.rec base add
    have zero : stage 0=base := rfl
    have one (k:ℕ) : stage (k+1)=add k (stage k) := rfl
    have inv (k:ℕ) : stable (cap k) (stage k) := by
      induction k with
      | zero => simpa only [cap,mul_zero,add_zero,zero] using st
      | succ k ih =>
        rw [one]
        dsimp only [add]
        rw [dif_pos ih,show cap (k+1)=cap k+6 by dsimp [cap];omega]
        exact (extend_stage _ (even' k) _ ih k).choose_spec.1
    have agreement (k i:ℕ) (hi:i< cap k) : stage (k+1) i=stage k i := by
      rw [one];dsimp only [add];rw [dif_pos (inv k)]
      exact (extend_stage _ (even' k) _ (inv k) k).choose_spec.2.1 i hi
    have covers (k:ℕ) : ∃i< cap (k+1),stage (k+1) i=k := by
      rw [one];dsimp only [add];rw [dif_pos (inv k),show cap (k+1)=cap k+6 by dsimp [cap];omega]
      exact (extend_stage _ (even' k) _ (inv k) k).choose_spec.2.2
    have persists (k b i:ℕ) (hi:i< cap k) (lo:k≤ b) : stage b i=stage k i := by
      induction b,lo using Nat.le_induction with
      | base => rfl
      | succ b kb ih => exact (agreement b i (by dsimp [cap] at *;omega)).trans ih
    let f (i:ℕ) := stage (i+1) i
    have agrees (k i:ℕ) (hi:i< cap k) : f i=stage k i := by
      have l := persists k (max k (i+1)) i hi (le_max_left ..)
      have r := persists (i+1) (max k (i+1)) i (by dsimp [cap];omega) (le_max_right ..)
      exact r.symm.trans l
    have pairwise (i j:ℕ) (ij:i< j) : f i≠f j ∧
        (j≤ i+4 → ((f i+f j).Prime ↔ j=i+1 ∧ i%2=0)) := by
      have hj : j< cap (j+1) := by dsimp [cap];omega
      rw [agrees _ i (ij.trans hj),agrees _ j hj]
      exact inv (j+1) i j ij hj
    have inj : Function.Injective f := by
      intro i j eqn
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact ((pairwise i j lt).1 eqn).elim
      · rfl
      · exact ((pairwise j i gt).1 eqn.symm).elim
    have pattern (i j:ℕ) (ij:i< j) := (pairwise i j ij).2
    have cover (m:ℕ) : ∃i< cap (m+1),f i=m := by
      obtain ⟨i,hi,eqn⟩ := covers m
      exact ⟨i,hi,(agrees _ i hi).trans eqn⟩
    refine ⟨f,⟨inj,count_window pattern⟩,⟨inj,?_⟩,?_,cover,pattern⟩
    · intro m
      obtain ⟨i,_,eqn⟩ := cover m
      exact ⟨i,eqn⟩
    · intro i hi
      exact (agrees 0 i (by simpa [cap] using hi)).trans (congrFun zero i)

  have first_prescribed (m:ℕ) : ∃f:ℕ→ℕ,Good f ∧ Function.Bijective f ∧ f 0=m ∧
      ∀x:ℕ,∃i<2+6*(x+1),f i=x := by
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (2*m+1)
    let d := p-m
    let f (i:ℕ) := if i=0 then m else d
    have st : stable 2 f := by
      intro i j ij jb
      obtain rfl : i=0 := by omega
      obtain rfl : j=1 := by omega
      have eqn : m+d=p := by dsimp [d];omega
      have ne : m≠d := by dsimp [d];omega
      simp [f,ne,eqn,pr]
    obtain ⟨g,good,bij,agreement,cover,_⟩ := extend_permutation 2 (by decide) f st
    exact ⟨g,good,bij,by simpa [f] using agreement 0 (by decide),cover⟩
  exact ⟨fun N e base st => extend_permutation N e base st,first_prescribed⟩

theorem matching_prefix_permutation : ∀N:ℕ,N%2=0 → ∀base:ℕ→ℕ,(∀i j:ℕ,i< j → j< N → base i≠base j ∧ (j≤ i+4 → ((base i+base j).Prime ↔ j=i+1 ∧ i%2=0))) → ∃f:ℕ→ℕ,Good f ∧ Function.Bijective f ∧ (∀i< N,f i=base i) ∧ (∀m:ℕ,∃i< N+6*(m+1),f i=m) ∧ (∀i j:ℕ,i< j → j≤ i+4 → ((f i+f j).Prime ↔ j=i+1 ∧ i%2=0)) :=
  permutation_facts.1

theorem first_prescribed : ∀m:ℕ,∃f:ℕ→ℕ,Good f ∧ Function.Bijective f ∧ f 0=m ∧ ∀x:ℕ,∃i<2+6*(x+1),f i=x :=
  permutation_facts.2

theorem terms_len (n:ℕ) : (terms n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

theorem actual (k:ℕ) : a k=sInf {v | ∃f,Good f ∧ (∀i< k,f i=(terms k).getD i 0) ∧ f k=v} := by
  unfold a
  rw [terms,List.getD_append_right _ _ _ _ (by rw [terms_len]),terms_len,Nat.sub_self]
  rfl

theorem agree_term (k i:ℕ) (hi:i< k) : (terms k).getD i 0=a i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eqn:i=k
    · subst i;rfl
    · rw [terms,List.getD_append _ _ _ _ (by rw [terms_len];omega)]
      exact ih (by omega)

theorem extendible (k:ℕ) : ∃f,Good f ∧ ∀i< k,f i=a i := by
  induction k with
  | zero => obtain ⟨f,h,_,_,_⟩ := first_prescribed 0;exact ⟨f,h,by intros;omega⟩
  | succ k ih =>
    obtain ⟨f,good,agree⟩ := ih
    let E := {v:ℕ | ∃g,Good g ∧ (∀i< k,g i=(terms k).getD i 0) ∧ g k=v}
    have witness : f k∈E := ⟨f,good,fun i hi => (agree i hi).trans (agree_term k i hi).symm,rfl⟩
    have min : a k∈E := by rw [actual];exact Nat.sInf_mem ⟨_,witness⟩
    obtain ⟨g,gg,prev,atK⟩ := min
    refine ⟨g,gg,?_⟩
    intro i hi
    by_cases e:i=k
    · simpa only [e] using atK
    · have ib : i< k := by omega
      exact (prev i ib).trans (agree_term _ _ ib)

theorem minimal (k m:ℕ) (f:ℕ→ℕ) (good:Good f) (agreement:∀i< k,f i=a i) (atK:f k=m) :
    a k≤ m := by
  rw [actual]
  exact Nat.sInf_le ⟨f,good,fun i hi => (agreement i hi).trans (agree_term k i hi).symm,atK⟩

theorem greedy_good : Good a := by
  constructor
  · intro i j eqn
    obtain ⟨f,ff,ag⟩ := extendible (max i j+1)
    exact ff.1 (by rw [ag i (by omega),ag j (by omega),eqn])
  · intro n
    obtain ⟨f,ff,ag⟩ := extendible (n+5)
    have same : primePairs f n=primePairs a n := by
      unfold primePairs;congr 1;ext p
      have lo (i:Fin 5) : n+i.val< n+5 := by have := i.isLt;omega
      simp only [mem_filter,ag _ (lo _)]
    exact same ▸ ff.2 n

theorem greedy_zero : a 0=0 := by
  obtain ⟨f,good,_,first,_⟩ := first_prescribed 0
  exact Nat.eq_zero_of_le_zero (minimal _ _ f good (by intros;omega) first)

set_option maxHeartbeats 6000000 in
theorem extension_facts :
    ((∀z:Fin 4→ℕ,Function.Injective z → ((univ : Finset (Fin 4×Fin 4)).filter (fun p => p.1< p.2 ∧ (z p.1+z p.2).Prime)).card=0 → ∀B:ℕ,∃x>B,((univ : Finset (Fin 4)).filter (fun i => (z i+x).Prime)).card=2) → ∀B:ℕ,∃p q:ℕ,B< p ∧ p< q ∧ q≤ p+6 ∧ p.Prime ∧ q.Prime) ∧
    ((∀z:Fin 4→ℕ,Function.Injective z → ((univ : Finset (Fin 4×Fin 4)).filter (fun p => p.1< p.2 ∧ (z p.1+z p.2).Prime)).card=0 → ∀B:ℕ,∃x>B,((univ : Finset (Fin 4)).filter (fun i => (z i+x).Prime)).card=2) → ∀N:ℕ,5≤ N → ∀base:ℕ→ℕ,((∀i< N,∀j< N,base i=base j → i=j) ∧ ∀n:ℕ,n+4< N → primePairs base n=2) → ∃f:ℕ→ℕ,Good f ∧ ∀i< N,f i=base i) ∧
    (∀N:ℕ,4≤ N → ∀base:ℕ→ℕ,((∀i< N,∀j< N,base i=base j → i=j) ∧ ∀n:ℕ,n+4< N → primePairs base n=2) → (let z := fun i:Fin 4 => base (N-4+i.val)
        let e := ((univ : Finset (Fin 4×Fin 4)).filter (fun p => p.1< p.2 ∧ (z p.1+z p.2).Prime)).card
        let pair := fun i j : Fin 4 => if (z i+z j).Prime then 1 else 0
        let b := pair 1 2 + pair 1 3 + pair 2 3
        e=1 ∨ (e=2 ∧ (b=1 ∨ (b=2 ∧ pair 2 3=1)))) → ∃f:ℕ→ℕ,Good f ∧ ∀i< N,f i=base i) ∧
    (∀m:ℕ,(∀i:ℕ,a i≠m) → ∀S:Finset ℕ,(∀k∈S,4≤ k ∧ primePairs (Function.update a k m) (k-4)=2 ∧ (let z := fun i:Fin 4 => Function.update a k m (k+1-4+i.val)
        let e := ((univ : Finset (Fin 4×Fin 4)).filter (fun p => p.1< p.2 ∧ (z p.1+z p.2).Prime)).card
        let pair := fun i j : Fin 4 => if (z i+z j).Prime then 1 else 0
        let b := pair 1 2 + pair 1 3 + pair 2 3
        e=1 ∨ (e=2 ∧ (b=1 ∨ (b=2 ∧ pair 2 3=1))))) → S.card≤ m) ∧
    ((List.range 32).map a = [0,1,2,8,14,4,11,6,12,10,15,5,3,7,22,9,13,17,16,18,32,21,24,20,25,19,27,23,28,26,30,29]) ∧
    ((∀m:ℕ,(∀i:ℕ,a i≠m) → ∃S:Finset ℕ,m< S.card ∧ ∀k∈S,4≤ k ∧ primePairs (Function.update a k m) (k-4)=2) → (∀z:Fin 4→ℕ,Function.Injective z → ((univ : Finset (Fin 4×Fin 4)).filter (fun p => p.1< p.2 ∧ (z p.1+z p.2).Prime)).card=0 → ∀B:ℕ,∃x>B,((univ : Finset (Fin 4)).filter (fun i => (z i+x).Prime)).card=2) → type_of% @OMA.S_oeis_a329453.main) := by
  let edges (z:Fin 4→ℕ) : ℕ :=
    ((univ:Finset (Fin 4×Fin 4)).filter (fun p => p.1< p.2 ∧ (z p.1+z p.2).Prime)).card

  let links (z:Fin 4→ℕ) (x:ℕ) : ℕ := (univ.filter (fun i => (z i+x).Prime)).card

  have split_window (f:ℕ→ℕ) (n:ℕ) :
      primePairs f n=edges (fun i => f (n+i))+links (fun i => f (n+i)) (f (n+4)) := by
    dsimp only [primePairs,edges,links]
    have boole {α:Type} (p:α→Prop) [DecidablePred p] (s:Finset α) :
        (s.filter p).card=∑a∈s,if p a then 1 else 0 := by
      exact_mod_cast Finset.natCast_card_filter (R:=ℕ) p s
    simp only [boole]
    simp only [Fintype.sum_prod_type]
    rw [Fin.sum_univ_castSucc (n:=4)]
    have no (i:Fin 4) : ¬ Fin.last 4 < i.castSucc := (Fin.castSucc_lt_last i).asymm
    simp only [Fin.sum_univ_castSucc (n:=4),Fin.castSucc_lt_castSucc_iff,Fin.castSucc_lt_last,
      no,lt_self_iff_false,false_and,true_and,if_false,sum_const_zero,
      Fin.val_castSucc,Fin.val_last,Finset.sum_add_distrib,add_zero]

  have tail_edges (f:ℕ→ℕ) (n:ℕ) : edges (fun i => f (n+1+i))≤ primePairs f n := by
    dsimp only [edges,primePairs]
    refine Finset.card_le_card_of_injOn (fun p : Fin 4×Fin 4 => (p.1.succ,p.2.succ)) ?_ ?_
    · intro p hp
      have info := (mem_filter.mp hp).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,Nat.succ_lt_succ info.1,?_⟩
      simpa only [Fin.val_succ,show n+(p.1.val+1)=n+1+p.1.val by omega,show n+(p.2.val+1)=n+1+p.2.val by omega] using info.2
    · intro p _ q _ e
      exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst e)) (Fin.succ_injective _ (congrArg Prod.snd e))

  have window_choice
      (twins:∀z:Fin 4→ℕ,Function.Injective z → edges z=0 →
         ∀B:ℕ,∃x>B,links z x=2)
      (z:Fin 4→ℕ) (inj:Function.Injective z) (bound:edges z≤2) (B:ℕ) :
      ∃x>B,edges z+links z x=2 := by
    by_cases zero:edges z=0
    · obtain ⟨x,xp,eqn⟩ := twins z inj zero B
      exact ⟨x,xp,by omega⟩
    by_cases one:edges z=1
    · obtain ⟨x,xp,onep⟩ := single_partner z inj 0 B
      refine ⟨x,xp,?_⟩
      have eqn : (univ.filter (fun i => (z i+x).Prime))=({0}: Finset (Fin 4)) := by
        ext i;simp [onep]
      dsimp only [links];rw [one,eqn];decide
    · let H := B+∑i,z i
      obtain ⟨x,y,xp,_,_,all⟩ := insulated_prime_pair H
      have high (i:Fin 4) : z i≤ H := by
        have := Finset.single_le_sum (f:=z) (fun k _ => Nat.zero_le _) (mem_univ i)
        dsimp [H];omega
      have low : B< x := by dsimp [H] at xp;omega
      refine ⟨x,low,?_⟩
      have eqn : (univ.filter (fun i => (z i+x).Prime))=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact (all _ (high i)).1 (by simpa only [add_comm] using (mem_filter.mp hi).2)
      dsimp only [links];rw [eqn,card_empty,add_zero];omega

  have short_prime_gaps
      (twins:∀z:Fin 4→ℕ,Function.Injective z → edges z=0 → ∀B:ℕ,∃x>B,links z x=2)
      (B:ℕ) : ∃p q:ℕ,B< p ∧ p< q ∧ q≤ p+6 ∧ p.Prime ∧ q.Prime := by
    let z (i:Fin 4) := 2*(i.val+1)
    have inj : Function.Injective z := by intro i j e;apply Fin.ext;dsimp [z] at e;omega
    have empty : edges z=0 := by decide
    obtain ⟨x,xb,sz⟩ := twins z inj empty B
    let T := univ.filter (fun i => (z i+x).Prime)
    have size : 1< T.card := by change 1< links z x;omega
    obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp size
    have pi := (mem_filter.mp hi).2
    have pj := (mem_filter.mp hj).2
    have different : i.val≠j.val := fun e => ne (Fin.ext e)
    have a := i.isLt
    have b := j.isLt
    by_cases lt:i.val< j.val
    · exact ⟨z i+x,z j+x,by dsimp [z];omega,by dsimp [z];omega,by dsimp [z];omega,pi,pj⟩
    · exact ⟨z j+x,z i+x,by dsimp [z];omega,by dsimp [z];omega,by dsimp [z];omega,pj,pi⟩

  let legal (N:ℕ) (f:ℕ→ℕ) : Prop :=
    (∀i< N,∀j< N,f i=f j → i=j) ∧ ∀n:ℕ,n+4< N → primePairs f n=2

  have legal_update {N x:ℕ} {f:ℕ→ℕ} (old:legal N f)
      (fresh:∀i< N,f i≠x) (endwin:primePairs (Function.update f N x) (N-4)=2) :
      legal (N+1) (Function.update f N x) := by
    constructor
    · intro i ib j jb eqn
      by_cases ei:i=N
      · subst i
        by_cases js:j=N
        · exact js.symm
        · rw [Function.update_self,Function.update_of_ne js] at eqn
          exact (fresh j (by omega) eqn.symm).elim
      · by_cases js:j=N
        · subst j;rw [Function.update_self,Function.update_of_ne ei] at eqn
          exact (fresh i (by omega) eqn).elim
        · rw [Function.update_of_ne ei,Function.update_of_ne js] at eqn
          exact old.1 i (by omega) j (by omega) eqn
    · intro n hn
      by_cases last:n+4=N
      · have eqn : n=N-4 := by omega
        rwa [eqn]
      · calc
          primePairs (Function.update f N x) n=primePairs f n := window_congr (by
            intro i;apply Function.update_of_ne;have := i.isLt;omega)
          _ = 2 := old.2 n (by omega)

  have one_step
      (twins:∀z:Fin 4→ℕ,Function.Injective z → edges z=0 → ∀B:ℕ,∃x>B,links z x=2)
      (N:ℕ) (long:5≤ N) (f:ℕ→ℕ) (ok:legal N f) :
      ∃g:ℕ→ℕ,legal (N+1) g ∧ ∀i< N,g i=f i := by
    let s := N-4
    let z (i:Fin 4) := f (s+i.val)
    have idx (i:Fin 4) : s+i.val< N := by dsimp [s];have := i.isLt;omega
    have inj : Function.Injective z := by
      intro i j eqn
      apply Fin.ext
      have e := ok.1 _ (idx i) _ (idx j) eqn
      omega
    have bound : edges z≤2 := by
      have h := tail_edges f (N-5)
      rw [show N-5+1=s by dsimp [s];omega,ok.2 _ (by omega)] at h
      exact h
    let B := ∑i∈range N,f i
    obtain ⟨x,xb,loc⟩ := window_choice twins z inj bound B
    let g := Function.update f N x
    have agree (i:ℕ) (hi:i< N) : g i=f i := Function.update_of_ne (by omega) ..
    have ez : (fun i:Fin 4 => g (s+i.val))=z := funext (fun i => agree _ (idx i))
    have last : g (s+4)=x := by rw [show s+4=N by dsimp [s];omega];exact Function.update_self ..
    have match' : primePairs g s=2 := by rw [split_window,ez,last];exact loc
    refine ⟨g,legal_update ok ?_ match',agree⟩
    intro i hi
    have less : f i≤ B := single_le_sum (f:=f) (fun j _ => Nat.zero_le _) (mem_range.mpr hi)
    omega

  have infinite_from (N:ℕ) (base:ℕ→ℕ) (V:ℕ→(ℕ→ℕ)→Prop) (ok:V N base)
      (valid:∀n f,V n f → legal n f)
      (step:∀k≥ N,∀f,V k f → ∃g,V (k+1) g ∧ ∀i< k,g i=f i) :
      ∃f:ℕ→ℕ,Good f ∧ ∀i< N,f i=base i := by
    classical
    let add (k:ℕ) (f:ℕ→ℕ) := if h:V (N+k) f then (step _ (by omega) f h).choose else f
    let stage : ℕ→ℕ→ℕ := Nat.rec base add
    have zero : stage 0=base := rfl
    have one (k:ℕ) : stage (k+1)=add k (stage k) := rfl
    have inv (k:ℕ) : V (N+k) (stage k) := by
      induction k with
      | zero => simpa only [zero,Nat.add_zero] using ok
      | succ k ih =>
        rw [one];dsimp only [add];rw [dif_pos ih]
        exact (step _ (by omega) _ ih).choose_spec.1
    have agree (k i:ℕ) (hi:i< N+k) : stage (k+1) i=stage k i := by
      rw [one];dsimp only [add];rw [dif_pos (inv k)]
      exact (step _ (by omega) _ (inv k)).choose_spec.2 i hi
    have persists (k b i:ℕ) (lo:k≤ b) (hi:i< N+k) : stage b i=stage k i := by
      induction b,lo using Nat.le_induction with
      | base => rfl
      | succ b kb ih => exact (agree b i (by omega)).trans ih
    let f (i:ℕ) := stage (i+1) i
    have ag (k i:ℕ) (hi:i< N+k) : f i=stage k i := by
      have l := persists k (max k (i+1)) i (le_max_left ..) hi
      have r := persists (i+1) (max k (i+1)) i (le_max_right ..) (by omega)
      exact r.symm.trans l
    refine ⟨f,⟨?_,?_⟩,?_⟩
    · intro i j eqn
      let k := max i j + 1
      have ib : i< N+k := by dsimp [k];omega
      have jb : j< N+k := by dsimp [k];omega
      exact (valid _ _ (inv k)).1 i ib j jb (by rw [←ag _ _ ib,←ag _ _ jb,eqn])
    · intro n
      calc
        primePairs f n=primePairs (stage (n+5)) n := window_congr (by intro i;exact ag (n+5) (n+i.val) (by have := i.isLt;omega))
        _ = 2 := (valid _ _ (inv (n+5))).2 _ (by omega)
    · intro i hi
      exact (ag 0 i (by omega)).trans (congrFun zero i)

  have complete
      (twins:∀z:Fin 4→ℕ,Function.Injective z → edges z=0 → ∀B:ℕ,∃x>B,links z x=2)
      (N:ℕ) (long:5≤ N) (base:ℕ→ℕ) (ok:legal N base) :
      ∃f:ℕ→ℕ,Good f ∧ ∀i< N,f i=base i := by
    exact infinite_from N base legal ok (fun _ _ h => h)
      (fun k lower f h => one_step twins k (by omega) f h)

  let flag (x y:ℕ) : ℕ := if (x+y).Prime then 1 else 0
  let lastThree (z:Fin 4→ℕ) : ℕ := flag (z 1) (z 2)+flag (z 1) (z 3)+flag (z 2) (z 3)
  let lastTwo (z:Fin 4→ℕ) : ℕ := flag (z 2) (z 3)
  let permitted (z:Fin 4→ℕ) : Prop := edges z=1 ∨
    (edges z=2 ∧ (lastThree z=1 ∨ (lastThree z=2 ∧ lastTwo z=1)))

  have edges_formula (z:Fin 4→ℕ) :
      edges z=flag (z 0) (z 1)+flag (z 0) (z 2)+flag (z 0) (z 3)+lastThree z := by
    dsimp only [edges]
    have boole {α:Type} (p:α→Prop) [DecidablePred p] (s:Finset α) :
        (s.filter p).card=∑a∈s,if p a then 1 else 0 := by exact_mod_cast Finset.natCast_card_filter (R:=ℕ) p s
    rw [boole,Fintype.sum_prod_type]
    have four (g:Fin 4→ℕ) : ∑i,g i=g 0+g 1+g 2+g 3 := by
      rw [show (univ:Finset (Fin 4))={0,1,2,3} by decide]
      simp [Finset.sum_insert,Fin.ext_iff];omega
    simp only [four]
    norm_num [Fin.lt_def,flag,lastThree];omega

  have shifted_edges (z:Fin 4→ℕ) (x:ℕ) :
      edges ![z 1,z 2,z 3,x]=lastThree z+flag (z 1) x+flag (z 2) x+flag (z 3) x := by
    rw [edges_formula]
    change flag (z 1) (z 2)+flag (z 1) (z 3)+flag (z 1) x+
      (flag (z 2) (z 3)+flag (z 2) x+flag (z 3) x)=_
    dsimp only [lastThree];omega

  have permitted_step (z:Fin 4→ℕ) (inj:Function.Injective z) (prior:permitted z) (B:ℕ) :
      ∃x>B,edges z+links z x=2 ∧ permitted ![z 1,z 2,z 3,x] := by
    have fbound (x y:ℕ) : flag x y≤1 := by dsimp only [flag];split <;> omega
    have e := edges_formula z
    have lc : lastTwo z≤ lastThree z := by dsimp [lastThree,lastTwo];omega
    have b := fbound (z 2) (z 3)
    change lastTwo z≤1 at b
    by_cases isOne:edges z=1
    · obtain ⟨x,big,ok⟩ := single_partner z inj 3 B
      have marks (i:Fin 4) : flag (z i) x=if i=3 then 1 else 0 := by simp only [flag,ok]
      have partners : links z x=1 := by
        dsimp only [links]
        have eqn : (univ.filter (fun i => (z i+x).Prime))=({3}:Finset (Fin 4)) := by ext i;simp [ok]
        rw [eqn,card_singleton]
      have m₁ : flag (z 1) x=0 := by rw [marks];decide
      have m₂ : flag (z 2) x=0 := by rw [marks];decide
      have m₃ : flag (z 3) x=1 := by rw [marks];decide
      refine ⟨x,big,by omega,?_⟩
      have ls : lastThree ![z 1,z 2,z 3,x]=lastTwo z+flag (z 2) x+flag (z 3) x := rfl
      have lt : lastTwo ![z 1,z 2,z 3,x]=flag (z 3) x := rfl
      dsimp only [permitted];rw [shifted_edges,ls,lt,m₁,m₂,m₃]
      omega
    · obtain ⟨two,tail⟩ := prior.resolve_left isOne
      let H := B+∑i,z i
      obtain ⟨x,y,xb,_,_,ok⟩ := insulated_prime_pair H
      have high (i:Fin 4) : z i≤ H := by
        have := Finset.single_le_sum (f:=z) (fun k _ => Nat.zero_le _) (mem_univ i)
        dsimp [H];omega
      have low : B< x := by dsimp [H] at xb;omega
      have ps (i:Fin 4) : ¬(z i+x).Prime := by simpa only [add_comm] using (ok _ (high i)).1
      have marks (i:Fin 4) : flag (z i) x=0 := by simp [flag,ps]
      have partners : links z x=0 := by simp [links,ps]
      have m₁ := marks 1
      have m₂ := marks 2
      have m₃ := marks 3
      refine ⟨x,low,by omega,?_⟩
      have ls : lastThree ![z 1,z 2,z 3,x]=lastTwo z+flag (z 2) x+flag (z 3) x := rfl
      have lt : lastTwo ![z 1,z 2,z 3,x]=flag (z 3) x := rfl
      dsimp only [permitted];rw [shifted_edges,ls,lt,m₁,m₂,m₃]
      omega

  have safe_completion (N:ℕ) (long:4≤ N) (base:ℕ→ℕ) (ok:legal N base)
      (state:permitted (fun i:Fin 4 => base (N-4+i.val))) :
      ∃f:ℕ→ℕ,Good f ∧ ∀i< N,f i=base i := by
    let V (k:ℕ) (f:ℕ→ℕ) := legal k f ∧ permitted (fun i:Fin 4 => f (k-4+i.val))
    apply infinite_from N base V ⟨ok,state⟩ (fun _ _ h => h.1)
    intro k lower f h
    let s := k-4
    let z (i:Fin 4) := f (s+i.val)
    have idx (i:Fin 4) : s+i.val< k := by dsimp [s];have := i.isLt;omega
    have inj : Function.Injective z := by
      intro i j eqn;apply Fin.ext;have := h.1.1 _ (idx i) _ (idx j) eqn;omega
    let B := ∑i∈range k,f i
    obtain ⟨x,xb,loc,nextok⟩ := permitted_step z inj h.2 B
    let g := Function.update f k x
    have agree (i:ℕ) (hi:i< k) : g i=f i := Function.update_of_ne (by omega) ..
    have ez : (fun i:Fin 4 => g (s+i.val))=z := funext (fun i => agree _ (idx i))
    have last : g (s+4)=x := by rw [show s+4=k by dsimp [s];omega];exact Function.update_self ..
    have match' : primePairs g s=2 := by rw [split_window,ez,last];exact loc
    have fresh (i:ℕ) (hi:i< k) : f i≠x := by
      have less : f i≤ B := single_le_sum (f:=f) (fun j _ => Nat.zero_le _) (mem_range.mpr hi)
      omega
    refine ⟨g,⟨legal_update h.1 fresh match',?_⟩,agree⟩
    have e : (fun i:Fin 4 => g (k+1-4+i.val))= ![z 1,z 2,z 3,x] := by
      funext i
      have start : k+1-4=s+1 := by dsimp [s];omega
      rw [start]
      fin_cases i
      · exact agree _ (idx 1)
      · exact agree _ (idx 2)
      · exact agree _ (idx 3)
      · exact last
    rwa [e]

  have finish
      (visits:∀m:ℕ,(∀i:ℕ,a i≠m) → ∃S:Finset ℕ,m< S.card ∧ ∀k∈S,4≤ k ∧
        primePairs (Function.update a k m) (k-4)=2)
      (twins:∀z:Fin 4→ℕ,Function.Injective z → edges z=0 → ∀B:ℕ,∃x>B,links z x=2) :
      type_of% @OMA.S_oeis_a329453.main := by
    refine ⟨greedy_good.1,?_⟩
    intro m
    by_contra! absent
    obtain ⟨S,sz,hits⟩ := visits m absent
    have membership (k:ℕ) (hk:k∈S) : a k< m := by
      obtain ⟨enough,hit⟩ := hits k hk
      have old : legal k a := ⟨fun _ _ _ _ h => greedy_good.1 h,fun n _ => greedy_good.2 n⟩
      have extended := legal_update old (fun i _ => absent i) hit
      obtain ⟨g,good,agree⟩ := complete twins _ (by omega) _ extended
      have prev (i:ℕ) (hi:i< k) : g i=a i := by
        rw [agree i (by omega),Function.update_of_ne (by omega : i≠k)]
      have now : g k=m := by rw [agree k (by omega),Function.update_self]
      exact lt_of_le_of_ne (minimal k m g good prev now) (absent k)
    have card := Finset.card_le_card_of_injOn a (s:=S) (t:=range m) (fun i hi => mem_range.mpr (membership i hi)) greedy_good.1.injOn
    rw [card_range] at card
    omega

  have sparse_omission {m:ℕ} (absent:∀i:ℕ,a i≠m) (S:Finset ℕ)
      (hits:∀k∈S,4≤ k ∧ primePairs (Function.update a k m) (k-4)=2 ∧
        permitted (fun i:Fin 4 => Function.update a k m (k+1-4+i.val))) :
      S.card≤ m := by
    have less (k:ℕ) (hk:k∈S) : a k< m := by
      obtain ⟨long,hit,state⟩ := hits k hk
      have prior : legal k a := ⟨fun _ _ _ _ h => greedy_good.1 h,fun n _ => greedy_good.2 n⟩
      have advanced := legal_update prior (fun i _ => absent i) hit
      obtain ⟨g,good,agree⟩ := safe_completion _ (by omega) _ advanced state
      have old (i:ℕ) (hi:i< k) : g i=a i := by
        rw [agree i (by omega),Function.update_of_ne (by omega : i≠k)]
      have atK : g k=m := by rw [agree k (by omega),Function.update_self]
      exact lt_of_le_of_ne (minimal _ _ g good old atK) (absent k)
    have cnt := Finset.card_le_card_of_injOn a (s:=S) (t:=range m) (fun i hi => mem_range.mpr (less i hi)) greedy_good.1.injOn
    rwa [card_range] at cnt

  let score (x₀ x₁ x₂ x₃ x₄:ℕ) := flag x₀ x₁+flag x₀ x₂+flag x₀ x₃+
    (flag x₁ x₂+flag x₁ x₃+flag x₂ x₃)+(flag x₀ x₄+flag x₁ x₄+flag x₂ x₄+flag x₃ x₄)

  have pairs_score (f:ℕ→ℕ) (n:ℕ) :
      primePairs f n=score (f n) (f (n+1)) (f (n+2)) (f (n+3)) (f (n+4)) := by
    rw [split_window,edges_formula (fun i:Fin 4 => f (n+i.val))]
    dsimp only [links]
    have boole {α:Type} (p:α→Prop) [DecidablePred p] (s:Finset α) :
        (s.filter p).card=∑a∈s,if p a then 1 else 0 := by exact_mod_cast Finset.natCast_card_filter (R:=ℕ) p s
    rw [boole]
    have four (g:Fin 4→ℕ) : ∑i,g i=g 0+g 1+g 2+g 3 := by
      rw [show (univ:Finset (Fin 4))={0,1,2,3} by decide]
      simp [Finset.sum_insert,Fin.ext_iff];omega
    rw [four]
    rfl

  let rejects (f:ℕ→ℕ) (i y:ℕ) : Bool :=
    ((List.range i).any (fun j => f j==y)) ||
      if 4≤ i then decide (score (f (i-4)) (f (i-3)) (f (i-2)) (f (i-1)) y≠2)
      else decide (i=3 ∧ 2< flag (f 0) (f 1)+flag (f 0) (f 2)+flag (f 0) y+
        (flag (f 1) (f 2)+flag (f 1) y+flag (f 2) y))

  have exact_word {N:ℕ} {f:ℕ→ℕ} (ext:∃g,Good g ∧ ∀i< N,g i=f i)
      (checks:∀i< N,∀y< f i,rejects f i y=true) : ∀i< N,a i=f i := by
    obtain ⟨g,good,ag⟩ := ext
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have earlier (j:ℕ) (hj:j< i) : a j=f j := ih j hj (by omega)
      apply le_antisymm
      · exact minimal i _ g good (fun j hj => (ag j (by omega)).trans (earlier j hj).symm) (ag i hi)
      · by_contra! smaller
        have reject := checks i hi (a i) smaller
        simp only [rejects,Bool.or_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq] at reject
        rcases reject with ⟨j,jb,eqn⟩|bad
        · have equal := greedy_good.1 ((earlier j jb).trans eqn)
          omega
        · by_cases large:4≤ i
          · rw [if_pos large,decide_eq_true_eq] at bad
            apply bad
            have win := greedy_good.2 (i-4)
            rw [pairs_score] at win
            rw [show i-4+4=i by omega,show i-4+1=i-3 by omega,
              show i-4+2=i-2 by omega,show i-4+3=i-1 by omega] at win
            rw [earlier (i-4) (by omega),earlier (i-3) (by omega),
              earlier (i-2) (by omega),earlier (i-1) (by omega)] at win
            exact win
          · rw [if_neg large,decide_eq_true_eq] at bad
            obtain ⟨rfl,bad⟩ := bad
            have count := split_window a 0
            rw [greedy_good.2,edges_formula (fun i:Fin 4 => a (0+i.val))] at count
            change 2=flag (a 0) (a 1)+flag (a 0) (a 2)+flag (a 0) (a 3)+
              (flag (a 1) (a 2)+flag (a 1) (a 3)+flag (a 2) (a 3))+_ at count
            rw [earlier 0 (by decide),earlier 1 (by decide),earlier 2 (by decide)] at count
            omega

  let listed : List ℕ := [0,1,2,8,14,4,11,6,12,10,15,5,3,7,22,9,13,17,16,18,32,21,24,20,25,19,27,23,28,26,30,29]

  set_option maxRecDepth 4096 in
  set_option maxHeartbeats 4500000 in
  have published_terms : (List.range 32).map a = [0,1,2,8,14,4,11,6,12,10,15,5,3,7,22,9,13,17,16,18,32,21,24,20,25,19,27,23,28,26,30,29] := by
    let xs := listed
    let f (i:ℕ) := xs.getD i 0
    have len : xs.length=32 := rfl
    have nd : xs.Nodup := by decide
    have inj (i:ℕ) (hi:i<32) (j:ℕ) (hj:j<32) (e:f i=f j) : i=j := by
      let ii : Fin xs.length := ⟨i,by omega⟩
      let jj : Fin xs.length := ⟨j,by omega⟩
      have eqn : xs[ii.val]=xs[jj.val] := by
        have h := e
        dsimp only [f] at h
        rwa [List.getD_eq_getElem _ _ ii.isLt,List.getD_eq_getElem _ _ jj.isLt] at h
      exact congrArg Fin.val ((List.nodup_iff_injective_get.mp nd) (show xs.get ii=xs.get jj from eqn))
    let valid (n:ℕ) := decide (score (f n) (f (n+1)) (f (n+2)) (f (n+3)) (f (n+4))=2)
    have win : (List.range 28).all valid=true := by decide
    have ok : legal 32 f := by
      refine ⟨inj,?_⟩
      intro n hn
      rw [pairs_score]
      exact of_decide_eq_true ((List.all_eq_true.mp win) n (List.mem_range.mpr (by omega)))
    have bound : permitted (fun i:Fin 4 => f (32-4+i.val)) := by
      left
      rw [edges_formula (fun i:Fin 4 => f (32-4+i.val))]
      decide
    have ext := safe_completion 32 (by decide) f ok bound
    let inverses : List ℕ := [0,1,2,12,5,11,7,13,3,15,9,6,8,16,4,10,18,17,19,25,23,21,14,27,22,24,29,26,28,31,30,32,20]
    let idx (y:ℕ) := inverses.getD y 32
    have ilen : inverses.length=33 := rfl
    have chart : (List.range inverses.length).all (fun y => decide (idx y<32 → f (idx y)=y))=true := by decide
    have deref (y:ℕ) (hy:idx y<32) : f (idx y)=y := by
      by_cases yl:y< inverses.length
      · have h := of_decide_eq_true ((List.all_eq_true.mp chart) y (List.mem_range.mpr yl))
        exact h hy
      · have e : idx y=32 := List.getD_eq_default _ _ (by omega)
        omega
    let ar (i y:ℕ) := if 4≤ i then decide (score (f (i-4)) (f (i-3)) (f (i-2)) (f (i-1)) y≠2)
      else decide (i=3 ∧ 2< flag (f 0) (f 1)+flag (f 0) (f 2)+flag (f 0) y+
        (flag (f 1) (f 2)+flag (f 1) y+flag (f 2) y))
    let checked (i:ℕ) := (List.range (f i)).all (fun y => decide (idx y< i) || ar i y)
    have h0 : (List.range' 0 6).all checked=true := by decide
    have h6 : (List.range' 6 6).all checked=true := by decide
    have h12 : (List.range' 12 6).all checked=true := by decide
    have h18 : (List.range' 18 6).all checked=true := by decide
    have h24 : (List.range' 24 6).all checked=true := by decide
    have h30 : (List.range' 30 2).all checked=true := by decide
    have checked_all (i:ℕ) (hi:i<32) : checked i=true := by
      by_cases h:i<6
      · exact (List.all_eq_true.mp h0) i (by rw [List.mem_range'];refine ⟨i-0,by omega,by omega⟩)
      by_cases h:i<12
      · exact (List.all_eq_true.mp h6) i (by rw [List.mem_range'];refine ⟨i-6,by omega,by omega⟩)
      by_cases h:i<18
      · exact (List.all_eq_true.mp h12) i (by rw [List.mem_range'];refine ⟨i-12,by omega,by omega⟩)
      by_cases h:i<24
      · exact (List.all_eq_true.mp h18) i (by rw [List.mem_range'];refine ⟨i-18,by omega,by omega⟩)
      by_cases h:i<30
      · exact (List.all_eq_true.mp h24) i (by rw [List.mem_range'];refine ⟨i-24,by omega,by omega⟩)
      exact (List.all_eq_true.mp h30) i (by rw [List.mem_range'];refine ⟨i-30,by omega,by omega⟩)
    have evidence (i:ℕ) (hi:i<32) (y:ℕ) (hy:y< f i) : rejects f i y=true := by
      have h := (List.all_eq_true.mp (checked_all i hi)) y (List.mem_range.mpr hy)
      rw [Bool.or_eq_true,decide_eq_true_eq] at h
      dsimp only [rejects]
      rw [Bool.or_eq_true]
      rcases h with old|gate
      · left
        exact List.any_eq_true.mpr ⟨idx y,List.mem_range.mpr old,beq_iff_eq.mpr (deref y (by omega))⟩
      · exact Or.inr gate
    have agree : ∀i<32,a i=f i := exact_word ext evidence
    change (List.range 32).map a=xs
    apply List.ext_getElem
    · simp [len]
    · intro i hi hj
      have ib : i<32 := by simpa [len] using hi
      rw [List.getElem_map,List.getElem_range,agree i ib]
      exact List.getD_eq_getElem _ _ hj
  exact ⟨short_prime_gaps,complete,safe_completion,fun _ h S hi => sparse_omission h S hi,published_terms,finish⟩

theorem six_gap_consequence : (∀z:Fin 4→ℕ,Function.Injective z → ((univ : Finset (Fin 4×Fin 4)).filter (fun p => p.1< p.2 ∧ (z p.1+z p.2).Prime)).card=0 → ∀B:ℕ,∃x>B,((univ : Finset (Fin 4)).filter (fun i => (z i+x).Prime)).card=2) → ∀B:ℕ,∃p q:ℕ,B< p ∧ p< q ∧ q≤ p+6 ∧ p.Prime ∧ q.Prime :=
  extension_facts.1

theorem conditional_extension : (∀z:Fin 4→ℕ,Function.Injective z → ((univ : Finset (Fin 4×Fin 4)).filter (fun p => p.1< p.2 ∧ (z p.1+z p.2).Prime)).card=0 → ∀B:ℕ,∃x>B,((univ : Finset (Fin 4)).filter (fun i => (z i+x).Prime)).card=2) → ∀N:ℕ,5≤ N → ∀base:ℕ→ℕ,((∀i< N,∀j< N,base i=base j → i=j) ∧ ∀n:ℕ,n+4< N → primePairs base n=2) → ∃f:ℕ→ℕ,Good f ∧ ∀i< N,f i=base i :=
  extension_facts.2.1

theorem unconditional_extension : ∀N:ℕ,4≤ N → ∀base:ℕ→ℕ,((∀i< N,∀j< N,base i=base j → i=j) ∧ ∀n:ℕ,n+4< N → primePairs base n=2) → (let z := fun i:Fin 4 => base (N-4+i.val)
    let e := ((univ : Finset (Fin 4×Fin 4)).filter (fun p => p.1< p.2 ∧ (z p.1+z p.2).Prime)).card
    let pair := fun i j : Fin 4 => if (z i+z j).Prime then 1 else 0
    let b := pair 1 2 + pair 1 3 + pair 2 3
    e=1 ∨ (e=2 ∧ (b=1 ∨ (b=2 ∧ pair 2 3=1)))) → ∃f:ℕ→ℕ,Good f ∧ ∀i< N,f i=base i :=
  extension_facts.2.2.1

theorem omitted_value_bound : ∀m:ℕ,(∀i:ℕ,a i≠m) → ∀S:Finset ℕ,(∀k∈S,4≤ k ∧ primePairs (Function.update a k m) (k-4)=2 ∧ (let z := fun i:Fin 4 => Function.update a k m (k+1-4+i.val)
    let e := ((univ : Finset (Fin 4×Fin 4)).filter (fun p => p.1< p.2 ∧ (z p.1+z p.2).Prime)).card
    let pair := fun i j : Fin 4 => if (z i+z j).Prime then 1 else 0
    let b := pair 1 2 + pair 1 3 + pair 2 3
    e=1 ∨ (e=2 ∧ (b=1 ∨ (b=2 ∧ pair 2 3=1))))) → S.card≤ m :=
  extension_facts.2.2.2.1

theorem source_values : (List.range 32).map a = [0,1,2,8,14,4,11,6,12,10,15,5,3,7,22,9,13,17,16,18,32,21,24,20,25,19,27,23,28,26,30,29] :=
  extension_facts.2.2.2.2.1

theorem sufficient_conditions : (∀m:ℕ,(∀i:ℕ,a i≠m) → ∃S:Finset ℕ,m< S.card ∧ ∀k∈S,4≤ k ∧ primePairs (Function.update a k m) (k-4)=2) → (∀z:Fin 4→ℕ,Function.Injective z → ((univ : Finset (Fin 4×Fin 4)).filter (fun p => p.1< p.2 ∧ (z p.1+z p.2).Prime)).card=0 → ∀B:ℕ,∃x>B,((univ : Finset (Fin 4)).filter (fun i => (z i+x).Prime)).card=2) → type_of% @OMA.S_oeis_a329453.main :=
  extension_facts.2.2.2.2.2

end ParallelMatching

namespace OMA.R_oeis_a329453_R1
open OMA.S_oeis_a329453 Nat Finset

/-- An omitted value passes its newest five-term window at more than m distinct stages. -/
def H1 : Prop := ∀m:ℕ,(∀i:ℕ,a i≠m) → ∃S:Finset ℕ,m< S.card ∧ ∀k∈S,4≤ k ∧ primePairs (Function.update a k m) (k-4)=2

/-- Four distinct numbers with no internal prime sums admit arbitrarily large fifth entries giving precisely two primes. -/
def H2 : Prop := ∀z:Fin 4→ℕ,Function.Injective z → ((univ : Finset (Fin 4×Fin 4)).filter (fun p => p.1< p.2 ∧ (z p.1+z p.2).Prime)).card=0 → ∀B:ℕ,∃x>B,((univ : Finset (Fin 4)).filter (fun i => (z i+x).Prime)).card=2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329453.main := ParallelMatching.sufficient_conditions

end OMA.R_oeis_a329453_R1
