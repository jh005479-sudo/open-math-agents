import OMAStatements.S_oeis_a329414

/-!
# Finite tests for continuation of a two-prime-sum sequence

Eric Angelini and Jean-Marc Falcoz require exactly two prime pair sums in
every window of six distinct positive integers. M. F. Hasler conjectured that
the lexicographically earliest globally valid sequence contains every positive
integer. See https://oeis.org/A329414 and Sudharsan Rajendiran's statement
in project PR #64470. The OEIS program tests local admissibility. The
registered lexicographic order compares complete infinite sequences.

Represent the two prime pairs in a window by edges directed from the older
to the newer index. If their older endpoints are different, at most one edge
leaves when the window advances. An arbitrarily large new term can make all
five sums composite, or make exactly the sum with one prescribed old value
prime. In the latter case, choose an older endpoint unused by the surviving
edge. The resulting state again has distinct older endpoints.

For an offset a and a finite set S, choose a prime P larger than all offsets.
The product D of P-a+y over y in S other than a is coprime to P. Dirichlet's
theorem supplies arbitrarily large primes q congruent to P modulo D. Then
x=q-a has x+a prime, while x+y is strictly larger than, and divisible by,
P-a+y for every other y. An auxiliary a outside S gives zero prime sums.

If the older endpoints coincide at c, its two different later partners put c
among the earliest four positions. At the window starting at c the same edges
are still present. In the next window both new edges end at the newest vertex,
hence their older endpoints differ. Consequently four more locally legal
terms suffice to certify infinite extension of any prefix of length at least
six. We prove existence and uniqueness of the globally least infinite
sequence, and prove that every globally extendible prefix extends to a valid
permutation of the positive integers. Indeed one can place any designated
missing positive value within eleven new terms (from length six on). At a
window with distinct older endpoints, append six new terms chosen to avoid
prime sums with m and never target the first new position as an older
endpoint. When that position leaves, no edge is removed, so m can be inserted
as the seventh new term. Iterating the construction covers all positives.
The proof also gives a local test for each lexicographic choice and a bound on eligible
positions for a permanently omitted integer. The two remaining conditions ask for local candidate positions and for a
four-step continuation when all such placements have a shared older endpoint.
-/

namespace ParallelEdges
open OMA.S_oeis_a329414 Nat Finset

set_option maxHeartbeats 4000000 in
theorem window_theorems :
    (∀S:Finset ℕ,∀a B:ℕ,∃x> B,∀y∈S,(x+y).Prime ↔ y=a) ∧
    (∀s:ℕ→ℕ,∀N:ℕ,6≤ N → ((∃t:ℕ→ℕ,IsValid t ∧ (∀j< N,s j=t j)) ↔ ∃u:ℕ→ℕ,(let N:=N+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2) ∧ (∀j< N,s j=u j))) ∧
    (∃!s:ℕ→ℕ,IsLexEarliest s) ∧
    (∀s:ℕ→ℕ,∀i m:ℕ,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2)) ↔ ∃t:ℕ→ℕ,IsValid t ∧ (∀j< i,s j=t j) ∧ t i=m) ∧
    (∀s:ℕ→ℕ,IsLexEarliest s → ∀i m:ℕ,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2)) → s i≤ m) ∧
    (∀s:ℕ→ℕ,∀m:ℕ,IsLexEarliest s → (∀i,s i≠m) → ∀T:Finset ℕ,(∀i∈T,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2))) → T.card≤ m-1) ∧
    (∀s:ℕ→ℕ,∀N:ℕ,(∃v:ℕ→ℕ,IsValid v ∧ (∀j< N,s j=v j)) ↔ ∃t:ℕ→ℕ,IsValid t ∧ (∀j< N,s j=t j) ∧ ∀m:ℕ,0< m → ∃i,t i=m) ∧
    (∀s:ℕ→ℕ,∀N m:ℕ,6≤ N → 0< m → (∀i< N,s i≠m) → (∃v:ℕ→ℕ,IsValid v ∧ (∀j< N,s j=v j)) → ∃t:ℕ→ℕ,IsValid t ∧ (∀j< N,s j=t j) ∧ ∃i:ℕ,N≤ i ∧ i< N+11 ∧ t i=m) ∧
    ((type_of% @OMA.S_oeis_a329414.main) ↔ ∃s:ℕ→ℕ,IsValid s ∧ (∀m:ℕ,0< m → ∃i,s i=m) ∧ ∀t:ℕ→ℕ,IsValid t → (∀m:ℕ,0< m → ∃i,t i=m) → ¬LexLt t s) ∧
    (∀s:ℕ→ℕ,∀i m:ℕ,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ let N:=max 6 (i+1); (let N:=max 6 (i+1); (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2) ∧ ∀c v w:ℕ,N-6≤ c → c< v → v< N → c< w → w< N → (u c+u v).Prime → (u c+u w).Prime → v=w) → (∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2))) ∧
    ((type_of% @OMA.S_oeis_a329414.main) ↔ (∀s:ℕ→ℕ,IsLexEarliest s → ∀m:ℕ,0< m → ∀B:ℕ,(∀i< B,s i≠m) → ∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2)))) ∧
    ((type_of% @OMA.S_oeis_a329414.main) ↔ (∀s:ℕ→ℕ,IsLexEarliest s → ∀m:ℕ,0< m → ∀B:ℕ,(∀i< B,s i≠m) → ∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1); (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2))) ∧ (∀s:ℕ→ℕ,IsLexEarliest s → ∀m:ℕ,0< m → ∀B:ℕ,(∀i< B,s i≠m) → (∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1); (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2))) → (¬∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ let N:=max 6 (i+1); (let N:=max 6 (i+1); (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2) ∧ ∀c v w:ℕ,N-6≤ c → c< v → v< N → c< w → w< N → (u c+u v).Prime → (u c+u w).Prime → v=w)) → ∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2)))) := by
  have prescribed (S:Finset ℕ) (a B:ℕ) :
      ∃x> B,∀y∈S,(x+y).Prime ↔ y=a := by
    let U:=S.sup id
    have bound {y:ℕ} (m:y∈S) : y≤ U := Finset.le_sup (f:=id) m
    obtain ⟨P,large,pp⟩:=Nat.exists_infinite_primes (U+a+3)
    let d (y:ℕ):=P-a+y
    let foreign:=S.erase a
    let D:=∏y∈foreign,d y
    have dp (y:ℕ):1< d y:=by dsimp [d];omega
    have positive:0< D:=Finset.prod_pos (fun i _ => (dp i).trans' Nat.zero_lt_one)
    have cp:P.Coprime D:=by
      apply Nat.coprime_prod_right_iff.mpr
      intro y mem
      have ne:=Finset.ne_of_mem_erase mem
      have yb:=bound (Finset.mem_of_mem_erase mem)
      apply pp.coprime_iff_not_dvd.mpr
      rintro ⟨t,et⟩
      have range:d y<2*P:=by dsimp [d];omega
      have t1:t≤1:=by
        by_contra! hi
        have :=Nat.mul_le_mul_left P hi
        omega
      have gt:=dp y
      rcases (by omega : t=0 ∨ t=1) with z|one
      · rw [z,mul_zero] at et;omega
      · rw [one,mul_one] at et;dsimp [d] at et;omega
    obtain ⟨q,big,pq,res⟩:=Nat.forall_exists_prime_gt_and_modEq (P+B+a+1) positive.ne' cp
    have divD:D∣q-P:=(Nat.modEq_iff_dvd' (by omega : P≤ q)).mp res.symm
    refine ⟨q-a,by omega,?_⟩
    intro y my
    constructor
    · intro qy
      by_contra ne
      have mem:y∈foreign:=Finset.mem_erase.mpr ⟨ne,my⟩
      have div:d y∣q-P:=(Finset.dvd_prod_of_mem d mem).trans divD
      have same:q-a+y=q-P+d y:=by dsimp [d];omega
      have divides:d y∣q-a+y:=same ▸ dvd_add div (dvd_refl _)
      have eqn: q-a+y=d y:=(qy.dvd_iff_eq (by have:=dp y;omega)).mp divides
      dsimp [d] at eqn;omega
    · intro e;rw [e,Nat.sub_add_cancel (by omega : a≤ q)];exact pq

  let edges (s:ℕ→ℕ) (k:ℕ) : Finset (ℕ×ℕ) :=
    ((Ico k (k+6)) ×ˢ (Ico k (k+6))).filter (fun e=> e.1< e.2 ∧ (s e.1+s e.2).Prime)

  let retained (s:ℕ→ℕ) (k:ℕ) := (edges s k).filter (fun e=> k< e.1)

  let good (G:Finset (ℕ×ℕ)) := ∀u∈G,∀v∈G,u.1=v.1 → u=v

  let agree (N:ℕ) (s t:ℕ→ℕ) := ∀i< N,s i=t i

  let legal (N:ℕ) (s:ℕ→ℕ) := (∀i< N,0< s i) ∧ (∀i< N,∀j< N,s i=s j → i=j) ∧
    ∀k,k+6≤ N → primeSums s k=2

  have membership {s k i j} : (i,j)∈edges s k ↔ k≤ i ∧ i< j ∧ j< k+6 ∧ (s i+s j).Prime := by
    simp only [edges,mem_filter,mem_product,mem_Ico];constructor
    · rintro ⟨⟨⟨ki,_⟩,⟨_,jb⟩⟩,ij,pr⟩;exact ⟨ki,ij,jb,pr⟩
    · rintro ⟨ki,ij,jb,pr⟩;exact ⟨⟨⟨ki,by omega⟩,⟨by omega,jb⟩⟩,ij,pr⟩

  have card_edges (s:ℕ→ℕ) (k:ℕ) : (edges s k).card=primeSums s k := by
    let F (e:ℕ×ℕ) : ℕ×ℕ := (k+e.1,k+e.2)
    let Q:=((range 6) ×ˢ (range 6)).filter (fun e:ℕ×ℕ=> e.1< e.2 ∧ (s (k+e.1)+s (k+e.2)).Prime)
    have eqn:edges s k=Q.image F:=by
      ext ⟨i,j⟩;rw [membership,mem_image];constructor
      · rintro ⟨ki,ij,jb,pr⟩
        have ii:k+(i-k)=i:=by omega
        have jj:k+(j-k)=j:=by omega
        refine ⟨(i-k,j-k),?_,?_⟩
        · simp only [Q,mem_filter,mem_product,mem_range,ii,jj];exact ⟨⟨by omega,by omega⟩,by omega,pr⟩
        · exact Prod.ext ii jj
      · rintro ⟨⟨a,b⟩,m,e⟩
        obtain ⟨rfl,rfl⟩:=Prod.mk.inj (show (k+a,k+b)=(i,j) from e)
        simp only [Q,mem_filter,mem_product,mem_range] at m
        exact ⟨by omega,by omega,by omega,m.2.2⟩
    have inj:Function.Injective F:=by rintro ⟨i,j⟩ ⟨u,v⟩ h;exact Prod.ext (Nat.add_left_cancel (Prod.mk.inj h).1) (Nat.add_left_cancel (Prod.mk.inj h).2)
    rw [eqn,Finset.card_image_of_injective _ inj];rfl

  have edge_congr {s t k N} (ag:agree N s t) (endN:k+6≤ N) : edges s k=edges t k := by
    ext ⟨i,j⟩;rw [membership,membership];constructor <;> rintro ⟨ki,ij,jb,p⟩
    · exact ⟨ki,ij,jb,by rwa [←ag i (by omega),←ag j (by omega)]⟩
    · exact ⟨ki,ij,jb,by rwa [ag i (by omega),ag j (by omega)]⟩

  have within_good {G H:Finset (ℕ×ℕ)} (ok:good G) (inc:H⊆G) : good H :=
    fun u um v vm eqn=> ok u (inc um) v (inc vm) eqn

  have retained_size {s k} (two:(edges s k).card=2) (ok:good (edges s k)) :
      (retained s k).card=1 ∨ (retained s k).card=2 := by
    let gone:=(edges s k).filter (fun e=>¬k< e.1)
    have small:gone.card≤1:=by
      apply Finset.card_le_one.mpr
      rintro ⟨u₁,u₂⟩ um ⟨v₁,v₂⟩ vm
      have a:=mem_filter.mp um;have b:=mem_filter.mp vm
      have mu:=membership.mp a.1;have mv:=membership.mp b.1
      exact ok _ a.1 _ b.1 (by omega)
    have add:=Finset.card_filter_add_card_filter_not (s:=edges s k) (fun e=> k< e.1)
    change (retained s k).card+gone.card=_ at add;omega

  have end_decomposition (s:ℕ→ℕ) (k:ℕ) :
      edges s (k+1)=retained s k ∪ ((Ioo k (k+6)).filter (fun i=>(s i+s (k+6)).Prime)).image (fun i=>(i,k+6)) := by
    ext ⟨i,j⟩
    simp only [mem_union,retained,mem_filter,membership,mem_image,mem_Ioo,Prod.mk.injEq]
    constructor
    · rintro ⟨ki,ij,jb,pr⟩
      by_cases e:j=k+6
      · right;subst j;exact ⟨i,⟨⟨by omega,ij⟩,pr⟩,rfl,rfl⟩
      · exact Or.inl ⟨⟨by omega,ij,by omega,pr⟩,by omega⟩
    · rintro (⟨⟨ki,ij,jb,pr⟩,hs⟩|⟨u,⟨⟨lo,hi⟩,pr⟩,rfl,rfl⟩)
      · exact ⟨by omega,ij,by omega,pr⟩
      · exact ⟨by omega,hi,by omega,pr⟩

  have agree_down {s t i j} (e:agree j s t) (le:i≤ j) : agree i s t := fun n h=> e n (h.trans_le le)

  have legal_transfer {s t N} (v:legal N s) (ag:agree N s t) : legal N t := by
    refine ⟨fun i hi=> ag i hi ▸ v.1 i hi,?_,?_⟩
    · intro i hi j hj eqn;exact v.2.1 i hi j hj (by rwa [ag i hi,ag j hj])
    · intro k hk;rw [←card_edges,←edge_congr ag hk,card_edges];exact v.2.2 k hk

  have legal_down {s M N} (v:legal N s) (le:M≤ N) : legal M s :=
    ⟨fun i h=> v.1 i (h.trans_le le),fun i hi j hj=> v.2.1 i (hi.trans_le le) j (hj.trans_le le),fun k h=> v.2.2 k (h.trans le)⟩

  have append_pattern {s k} (v:legal (k+6) s) (r m:ℕ) (fresh:∀j< k+6,s j≠m) :
      ∃t:ℕ→ℕ,agree (k+6) s t ∧ 0< t (k+6) ∧ (∀j< k+6,s j< t (k+6)) ∧ m< t (k+6) ∧ ¬(m+t (k+6)).Prime ∧
        edges t (k+1)=retained s k ∪ (if r∈Ioo k (k+6) then {(r,k+6)} else ∅) := by
    let S:=insert m ((Ioo k (k+6)).image s)
    let B:=(range (k+6)).sup s
    have ub (i:ℕ) (hi:i< k+6) : s i≤ B := Finset.le_sup (f:=s) (mem_range.mpr hi)
    let a:=if r∈Ioo k (k+6) then s r else B+m+1
    obtain ⟨x,large,pr⟩:=prescribed S a (B+m)
    let t:=Function.update s (k+6) x
    have ag:agree (k+6) s t := fun j hj=>(Function.update_of_ne (by omega : j≠k+6) x s).symm
    have last:t (k+6)=x:=Function.update_self ..
    have anti:¬(m+x).Prime:=by
      rw [add_comm,pr _ (mem_insert_self ..)]
      dsimp [a];split
      · rename_i hr;exact (fresh r (mem_Ioo.mp hr).2).symm
      · omega
    refine ⟨t,ag,by rw [last];omega,fun j hj=> by rw [last];have :=ub j hj;omega,by rw [last];omega,by rwa [last],?_⟩
    have retainedEq:retained t k=retained s k := by simp only [retained,←edge_congr ag le_rfl]
    rw [end_decomposition,retainedEq]
    congr 1
    have matchp (i:ℕ) (hi:i∈Ioo k (k+6)) : (t i+t (k+6)).Prime ↔ i=r := by
      have ib:=(mem_Ioo.mp hi).2
      rw [←ag i ib,last,add_comm,pr _ (mem_insert_of_mem (mem_image.mpr ⟨i,hi,rfl⟩))]
      by_cases hr:r∈Ioo k (k+6)
      · simp only [a,if_pos hr];exact ⟨v.2.1 i ib r (mem_Ioo.mp hr).2,fun h=> congrArg s h⟩
      · simp only [a,if_neg hr];constructor
        · intro e;have:=ub i ib;omega
        · intro e;exact (hr (e ▸ hi)).elim
    ext ⟨i,j⟩;rw [mem_image];by_cases hr:r∈Ioo k (k+6)
    · simp only [if_pos hr,mem_singleton,Prod.mk.injEq,mem_filter]
      constructor
      · rintro ⟨y,⟨hy,py⟩,rfl,rfl⟩;exact ⟨(matchp y hy).mp py,rfl⟩
      · rintro ⟨rfl,rfl⟩;exact ⟨i,⟨hr,(matchp i hr).mpr rfl⟩,rfl,rfl⟩
    · simp only [if_neg hr,notMem_empty,iff_false,mem_filter]
      rintro ⟨y,⟨hy,py⟩,_⟩;exact hr ((matchp y hy).mp py ▸ hy)

  have complete_avoiding {s k} (v:legal (k+6) s) (ok:good (edges s k)) (h m:ℕ)
      (avoid:∀u∈edges s k,u.1≠h) (fresh:∀j< k+6,s j≠m) :
      ∃t:ℕ→ℕ,agree (k+6) s t ∧ legal (k+7) t ∧ good (edges t (k+1)) ∧
        (∀u∈edges t (k+1),u.1≠h) ∧ m< t (k+6) ∧ ¬(m+t (k+6)).Prime := by
    have two:(edges s k).card=2 := (card_edges ..).trans (v.2.2 k le_rfl)
    have rg:good (retained s k):=within_good ok (Finset.filter_subset ..)
    have select:∃r:ℕ,let G:=retained s k ∪ (if r∈Ioo k (k+6) then {(r,k+6)} else ∅); G.card=2 ∧ good G ∧ ∀u∈G,u.1≠h := by
      rcases retained_size two ok with one|both
      · obtain ⟨u,ue⟩:=Finset.card_eq_one.mp one
        let r:=if k+1≠u.1 ∧ k+1≠h then k+1 else if k+2≠u.1 ∧ k+2≠h then k+2 else k+3
        have facts:r∈Ioo k (k+6) ∧ u.1≠r ∧ r≠h:=by
          rw [mem_Ioo];dsimp [r];split <;> first | omega | (split <;> omega)
        obtain ⟨hr,ne,rh⟩:=facts
        have um:u∈retained s k:=by rw [ue];exact mem_singleton_self _
        have uh:=avoid u ((mem_filter.mp um).1)
        have neq:u≠(r,k+6):=fun e=> ne (congrArg Prod.fst e)
        refine ⟨r,?_⟩;simp only [ue,if_pos hr,singleton_union]
        refine ⟨by simp [neq],?_,?_⟩
        · intro a ha b hb eqn
          simp only [mem_insert,mem_singleton] at ha hb
          rcases ha with e|e <;> rcases hb with f|f <;> subst a <;> subst b <;> first | rfl | exact (ne eqn).elim | exact (ne eqn.symm).elim
        · intro a ha;simp only [mem_insert,mem_singleton] at ha;rcases ha with rfl|rfl <;> assumption
      · have old:∀u∈retained s k,u.1≠h:=fun u um=> avoid u ((mem_filter.mp um).1)
        exact ⟨k+6,by simpa only [mem_Ioo,lt_irrefl,and_false,if_false,union_empty] using And.intro both (And.intro rg old)⟩
    obtain ⟨r,count,gr,away⟩:=select
    obtain ⟨t,ag,last,greater,larger,anti,shape⟩:=append_pattern v r m fresh
    rewrite [←shape] at count gr away
    have tv:=legal_transfer v ag
    refine ⟨t,ag,⟨?_,?_,?_⟩,gr,away,larger,anti⟩
    · intro i hi;rcases (by omega : i< k+6 ∨ i=k+6) with lo|rfl
      · exact tv.1 i lo
      · exact last
    · intro i hi j hj e
      rcases (by omega : i< k+6 ∨ i=k+6) with lo|rfl <;> rcases (by omega : j< k+6 ∨ j=k+6) with lo'|rfl
      · exact tv.2.1 i lo j lo' e
      · have h:=greater i lo;rw [ag i lo] at h;omega
      · have h:=greater j lo';rw [ag j lo'] at h;omega
      · rfl
    · intro i hi;rcases (by omega : i+6≤ k+6 ∨ i=k+1) with lo|rfl
      · exact tv.2.2 i lo
      · exact (card_edges ..).symm.trans count

  have complete_step {s k} (v:legal (k+6) s) (ok:good (edges s k)) :
      ∃t:ℕ→ℕ,agree (k+6) s t ∧ legal (k+7) t ∧ good (edges t (k+1)) := by
    have avoid:∀u∈edges s k,u.1≠k+6:=by rintro ⟨i,j⟩ um;have:=membership.mp um;change i≠k+6;omega
    obtain ⟨t,ag,leg,g,_⟩:=complete_avoiding v ok (k+6) 0 avoid (fun j jb=>(v.1 j jb).ne')
    exact ⟨t,ag,leg,g⟩

  have valid_iff_legal (s:ℕ→ℕ) : IsValid s ↔ ∀N,legal N s := by
    constructor
    · intro v N;exact ⟨fun i _=> v.1 i,fun _ _ _ _ eqn=> v.2.1 eqn,fun k _=> v.2.2 k⟩
    · intro h
      refine ⟨fun i=>(h (i+1)).1 i (by omega),?_,fun i=>(h (i+6)).2.2 i le_rfl⟩
      intro i j e;exact (h (i+j+1)).2.1 i (by omega) j (by omega) e

  have extend_good {s k} (v:legal (k+6) s) (ok:good (edges s k)) :
      ∃t:ℕ→ℕ,IsValid t ∧ agree (k+6) s t := by
    classical
    let State (n:ℕ):= {f:ℕ→ℕ // legal (k+n+6) f ∧ good (edges f (k+n))}
    have step (n:ℕ) (c:State n):∃d:State (n+1),agree (k+n+6) c.1 d.1:=by
      obtain ⟨u,ag,leg,g⟩:=complete_step c.2.1 c.2.2
      exact ⟨⟨u,leg,g⟩,ag⟩
    let advance (n:ℕ) (c:State n):State (n+1):=Classical.choose (step n c)
    let run:(n:ℕ)→State n:=Nat.rec (motive:=State) ⟨s,v,ok⟩ (fun n c=> advance n c)
    have one (n:ℕ):agree (k+n+6) (run n).1 (run (n+1)).1:=Classical.choose_spec (step n (run n))
    have chain (a b:ℕ) (le:a≤ b):agree (k+a+6) (run a).1 (run b).1:=by
      induction b,le using Nat.le_induction with
      | base => exact fun _ _=> rfl
      | succ b le ih => exact fun i ib=>(ih i ib).trans (one b i (by omega))
    let final (i:ℕ):=(run i).1 i
    have lim (n:ℕ):agree (k+n+6) (run n).1 final:=by
      intro i hi
      rcases le_total i n with le|le
      · exact (chain i n le i (by omega)).symm
      · exact chain n i le i hi
    refine ⟨final,(valid_iff_legal final).mpr ?_,lim 0⟩
    intro N
    exact legal_down (legal_transfer (run N).2.1 (lim N)) (by omega)

  have hit_good {s k} (h:legal (k+10) s) : ∃j:ℕ,k≤ j ∧ j≤ k+4 ∧ good (edges s j) := by
    classical
    by_cases start:good (edges s k)
    · exact ⟨k,le_rfl,by omega,start⟩
    · unfold good at start;push Not at start
      obtain ⟨⟨c,a⟩,ca,⟨d,b⟩,db,cd,diff⟩:=start
      change c=d at cd;subst d
      have ha:=membership.mp ca;have hb:=membership.mp db
      have ab:a≠b:=fun eqn=> diff (by rw [eqn])
      have early:c≤ k+3:=by omega
      have m1:(c,a)∈edges s c:=membership.mpr ⟨le_rfl,ha.2.1,by omega,ha.2.2.2⟩
      have m2:(c,b)∈edges s c:=membership.mpr ⟨le_rfl,hb.2.1,by omega,hb.2.2.2⟩
      have count:(edges s c).card=2:=(card_edges ..).trans (h.2.2 c (by omega))
      have exactE:({(c,a),(c,b)}:Finset (ℕ×ℕ))=edges s c:=by
        apply Finset.eq_of_subset_of_card_le
        · intro u um;simp only [mem_insert,mem_singleton] at um;rcases um with rfl|rfl <;> assumption
        · rw [count];simp [ab]
      have empty:retained s c=∅:=by
        ext u;simp only [retained];rw [←exactE];simp only [mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false]
        rintro ⟨rfl|rfl,hc⟩ <;> exact Nat.lt_irrefl _ hc
      refine ⟨c+1,by omega,by omega,?_⟩
      rw [end_decomposition,empty,empty_union]
      intro u um v vm eqn
      obtain ⟨i,_,rfl⟩:=mem_image.mp um
      obtain ⟨j,_,rfl⟩:=mem_image.mp vm
      exact Prod.ext eqn rfl

  have four_steps (s:ℕ→ℕ) (N:ℕ) (six:6≤ N) :
      (∃v:ℕ→ℕ,IsValid v ∧ agree N s v) ↔ ∃t:ℕ→ℕ,legal (N+4) t ∧ agree N s t := by
    constructor
    · rintro ⟨v,h,ag⟩;exact ⟨v,(valid_iff_legal v).mp h _,ag⟩
    · rintro ⟨t,leg,ag⟩
      obtain ⟨k,rfl⟩ : ∃k:ℕ,N=k+6 := ⟨N-6,by omega⟩
      obtain ⟨j,kj,jb,ok⟩:=hit_good (k:=k) leg
      obtain ⟨u,vu,same⟩:=extend_good (legal_down leg (by omega : j+6≤ k+6+4)) ok
      exact ⟨u,vu,fun i ib=>(ag i ib).trans (same i (by omega))⟩

  have exists_valid : ∃s:ℕ→ℕ,IsValid s := by
    let w (n:ℕ):= ![1,2,3,7,13,19] (⟨n%6,Nat.mod_lt _ (by decide)⟩:Fin 6)
    have list:edges w 0={(0,1),(1,2)}:=by decide
    have wl:legal 6 w:=by
      refine ⟨?_,?_,?_⟩
      · intro i hi;interval_cases i <;> decide
      · intro i hi j hj eqn;interval_cases i <;> interval_cases j <;> first | rfl | (revert eqn;decide)
      · intro k hk;have eqn:k=0:=by omega
        rw [eqn,←card_edges,list];decide
    have wg:good (edges w 0):=by
      rw [list];intro u hu v hv eqn
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | rfl | (revert eqn;decide)
    obtain ⟨s,sv,_⟩:=extend_good (k:=0) wl wg
    exact ⟨s,sv⟩

  have exists_least : ∃s:ℕ→ℕ,IsLexEarliest s := by
    classical
    obtain ⟨z,zv⟩:=exists_valid
    let State:={t:ℕ→ℕ // IsValid t}
    have step (n:ℕ) (v:State):∃u:State,agree n v.1 u.1 ∧
        ∀t:State,agree n v.1 t.1 → u.1 n≤ t.1 n:=by
      let P (x:ℕ):=∃t:State,agree n v.1 t.1 ∧ t.1 n=x
      have ex:∃x,P x:=⟨v.1 n,v,fun _ _=> rfl,rfl⟩
      obtain ⟨u,ug,ue⟩:=Nat.find_spec ex
      exact ⟨u,ug,fun t tg=> ue ▸ Nat.find_min' ex (show P (t.1 n) from ⟨t,tg,rfl⟩)⟩
    let run:ℕ→State:=Nat.rec ⟨z,zv⟩ (fun n c=> Classical.choose (step n c))
    have one (n:ℕ):agree n (run n).1 (run (n+1)).1 := (Classical.choose_spec (step n (run n))).1
    have least (n:ℕ) (t:State) (e:agree n (run n).1 t.1) : (run (n+1)).1 n≤ t.1 n := (Classical.choose_spec (step n (run n))).2 t e
    have chain (a b:ℕ) (ab:a≤ b) : agree a (run a).1 (run b).1:=by
      induction b,ab using Nat.le_induction with
      | base=> exact fun _ _=> rfl
      | succ b le ih=> exact fun i ib=>(ih i ib).trans (one b i (by omega))
    let final (i:ℕ):=(run (i+1)).1 i
    have lim (n:ℕ):agree n (run n).1 final:=by
      intro i hi;exact (chain (i+1) n (by omega) i (by omega)).symm
    refine ⟨final,⟨(valid_iff_legal final).mpr ?_,?_⟩⟩
    · intro n;exact legal_transfer ((valid_iff_legal _).mp (run n).2 n) (lim n)
    · intro t vt lt;obtain ⟨i,ag,le⟩:=lt
      exact le.not_ge (least i ⟨t,vt⟩ (fun j jb=>(lim i j jb).trans (ag j jb).symm))

  have unique_least : ∃!s:ℕ→ℕ,IsLexEarliest s := by
    classical
    obtain ⟨s,hs⟩:=exists_least
    refine ⟨s,hs,?_⟩;intro t ht
    by_contra diff
    have ex:∃i:ℕ,t i≠s i:=by by_contra! eqn;exact diff (funext eqn)
    let j:=Nat.find ex
    have ne:t j≠s j:=Nat.find_spec ex
    have pre (i:ℕ) (lo:i< j):t i=s i:=by by_contra bad;exact (Nat.find_min ex lo) bad
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact hs.2 t ht.1 ⟨j,pre,lt⟩
    · exact ht.2 s hs.1 ⟨j,fun i lo=>(pre i lo).symm,gt⟩

  let opportunity (s:ℕ→ℕ) (i m:ℕ):= ∃u:ℕ→ℕ,agree i s u ∧ u i=m ∧ legal (max 6 (i+1)+4) u

  have opportunity_iff {s i m} : opportunity s i m ↔ ∃t:ℕ→ℕ,IsValid t ∧ agree i s t ∧ t i=m := by
    constructor
    · rintro ⟨u,ag,hit,leg⟩
      obtain ⟨t,vt,same⟩:=(four_steps u (max 6 (i+1)) (le_max_left ..)).mpr ⟨u,leg,fun _ _=> rfl⟩
      have bound:=le_max_right 6 (i+1)
      exact ⟨t,vt,fun j jb=>(ag j jb).trans (same j (by omega)),(same i (by omega)).symm.trans hit⟩
    · rintro ⟨t,v,ag,e⟩;exact ⟨t,ag,e,(valid_iff_legal t).mp v _⟩

  have local_min {s} (lex:IsLexEarliest s) {i m:ℕ} (allowed:opportunity s i m) : s i≤ m := by
    obtain ⟨t,v,ag,e⟩:=opportunity_iff.mp allowed
    by_contra! small
    exact lex.2 t v ⟨i,fun j jb=>(ag j jb).symm,e ▸ small⟩

  have omission {s m} (lex:IsLexEarliest s) (absent:∀i,s i≠m) (T:Finset ℕ)
      (opp:∀i∈T,opportunity s i m) : T.card≤ m-1 := by
    have map (i:ℕ) (mem:i∈T):s i∈Ico 1 m := mem_Ico.mpr ⟨lex.1.1 i,lt_of_le_of_ne (local_min lex (opp i mem)) (absent i)⟩
    simpa only [Nat.card_Ico] using Finset.card_le_card_of_injOn s map lex.1.2.1.injOn

  have equivalent : (type_of% @OMA.S_oeis_a329414.main) ↔
      ∀s:ℕ→ℕ,IsLexEarliest s → ∀m:ℕ,0< m → ∀B:ℕ,(∀i< B,s i≠m) → ∃i≥ B,opportunity s i m := by
    constructor
    · intro full s lex m mp B missing
      obtain ⟨i,eqn⟩:=full s lex m mp
      have late:B≤ i:=by by_contra! small;exact missing i small eqn
      exact ⟨i,late,opportunity_iff.mpr ⟨s,lex.1,fun _ _=> rfl,eqn⟩⟩
    · intro h s lex m mp
      by_contra! excluded
      have esc:∀K:ℕ,∃T:ℕ,∀i≥ T,K< s i:=by
        intro K;induction K with
        | zero=> exact ⟨0,fun i _=> lex.1.1 i⟩
        | succ K ih=>
          obtain ⟨T,e⟩:=ih
          by_cases old:∃j,s j=K+1
          · obtain ⟨j,p⟩:=old
            refine ⟨max T (j+1),?_⟩;intro i ib
            have :=e i ((le_max_left ..).trans ib)
            have diff:s i≠K+1:=fun eqn=>(by omega : i≠j) (lex.1.2.1 (eqn.trans p.symm))
            omega
          · exact ⟨T,fun i ib=> by have :=e i ib;have ne:s i≠K+1:=fun eqn=> old ⟨i,eqn⟩;omega⟩
      obtain ⟨B,large⟩:=esc m
      obtain ⟨i,ib,opp⟩:=h s lex m mp B (fun j _=> excluded j)
      exact (large i ib).not_ge (local_min lex opp)

  let directly_extendible (s:ℕ→ℕ) (i m:ℕ):= ∃u:ℕ→ℕ,agree i s u ∧ u i=m ∧
     let N:=max 6 (i+1); legal N u ∧
       ∀c v w:ℕ,N-6≤ c → c< v → v< N → c< w → w< N → (u c+u v).Prime → (u c+u w).Prime → v=w

  let locally_eligible (s:ℕ→ℕ) (i m:ℕ):=∃u:ℕ→ℕ,agree i s u ∧ u i=m ∧ legal (max 6 (i+1)) u

  have directly_suffices {s i m} (p:directly_extendible s i m) : opportunity s i m := by
    obtain ⟨u,ag,hit,valid,condition⟩:=p
    let N:=max 6 (i+1)
    have six:6≤ N:=le_max_left ..
    have ib:i< N:=lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right ..)
    have size:N-6+6=N:=by omega
    have goodG:good (edges u (N-6)):=by
      rintro ⟨a,b⟩ e ⟨c,d⟩ f eqn
      change a=c at eqn;subst c
      have le:=membership.mp e;have ri:=membership.mp f
      exact Prod.ext rfl (condition a b d le.1 le.2.1 (by simpa only [size] using le.2.2.1) ri.2.1 (by simpa only [size] using ri.2.2.1) le.2.2.2 ri.2.2.2)
    obtain ⟨t,vt,same⟩:=extend_good (k:=N-6) (size.symm ▸ valid) goodG
    rw [size] at same
    exact opportunity_iff.mpr ⟨t,vt,fun j jb=>(ag j jb).trans (same j (jb.trans ib)),(same i ib).symm.trans hit⟩

  have bare_necessary {s i m} (p:opportunity s i m) : locally_eligible s i m := by
    obtain ⟨u,ag,e,v⟩:=p;exact ⟨u,ag,e,legal_down v (by omega)⟩

  have two_conditions : (type_of% @OMA.S_oeis_a329414.main) ↔
      (∀s:ℕ→ℕ,IsLexEarliest s → ∀m:ℕ,0< m → ∀B:ℕ,(∀i< B,s i≠m) → ∃i≥ B,locally_eligible s i m) ∧
      (∀s:ℕ→ℕ,IsLexEarliest s → ∀m:ℕ,0< m → ∀B:ℕ,(∀i< B,s i≠m) →
        (∃i≥ B,locally_eligible s i m) → (¬∃i≥ B,directly_extendible s i m) → ∃i≥ B,opportunity s i m) := by
    constructor
    · intro full;have e:=equivalent.mp full
      constructor
      · intro s lex m mp B abs;obtain ⟨i,ib,op⟩:=e s lex m mp B abs;exact ⟨i,ib,bare_necessary op⟩
      · intro s lex m mp B abs _ _;exact e s lex m mp B abs
    · rintro ⟨often,recover⟩;apply equivalent.mpr
      intro s lex m mp B abs
      by_cases easy:∃i≥ B,directly_extendible s i m
      · obtain ⟨i,ib,ok⟩:=easy;exact ⟨i,ib,directly_suffices ok⟩
      · exact recover s lex m mp B abs (often s lex m mp B abs) easy

  have insert_seventh {s k m} (val:legal (k+6) s) (ok:good (edges s k)) (mp:0< m)
      (abs:∀i< k+6,s i≠m) :
      ∃t:ℕ→ℕ,agree (k+6) s t ∧ legal (k+13) t ∧ good (edges t (k+7)) ∧ t (k+12)=m := by
    classical
    let h:=k+6
    have build (n:ℕ):∃t:ℕ→ℕ,agree h s t ∧ legal (k+n+6) t ∧ good (edges t (k+n)) ∧
        (∀e∈edges t (k+n),e.1≠h) ∧ (∀i< k+n+6,t i≠m) ∧ ∀i,h≤ i → i< k+n+6 → ¬(m+t i).Prime := by
      induction n with
      | zero=>
        have out:∀e∈edges s k,e.1≠h:=by
          rintro ⟨i,j⟩ member;have em:=membership.mp member;change i≠k+6;omega
        exact ⟨s,fun _ _=> rfl,val,ok,out,abs,fun i ge lt=> False.elim ((Nat.not_lt_of_ge ge) lt)⟩
      | succ n ih=>
        obtain ⟨t,ag,v,g,avoid,missing,anti⟩:=ih
        obtain ⟨u,ag',leg,g',avoid',large,nextAnti⟩:=complete_avoiding v g h m avoid missing
        refine ⟨u,fun i ib=>(ag i ib).trans (ag' i (by dsimp [h] at ib;omega)),leg,g',avoid',?_,?_⟩
        · intro i ib;rcases (by omega : i< k+n+6 ∨ i=k+n+6) with small|rfl
          · rw [←ag' i small];exact missing i small
          · exact large.ne'
        · intro i ge ib;rcases (by omega : i< k+n+6 ∨ i=k+n+6) with small|rfl
          · rw [←ag' i small];exact anti i ge small
          · exact nextAnti
    obtain ⟨t,ag,leg,g,avoid,missing,anti⟩:=build 6
    let u:=Function.update t (k+12) m
    have old:agree (k+12) t u :=fun i ib=>(Function.update_of_ne (by omega : i≠k+12) m t).symm
    have last:u (k+12)=m:=Function.update_self ..
    have oldLegal:=legal_transfer leg old
    have et:edges u (k+6)=edges t (k+6):=(edge_congr old le_rfl).symm
    have same:retained u (k+6)=edges t (k+6):=by
      simp only [retained,et];apply Finset.filter_eq_self.mpr
      rintro ⟨i,j⟩ e
      have lo:=(membership.mp e).1
      exact lt_of_le_of_ne lo (Ne.symm (avoid _ e))
    have empty:((Ioo (k+6) (k+6+6)).filter (fun i=>(u i+u (k+6+6)).Prime))=∅:=by
      ext i;simp only [mem_filter,mem_Ioo,notMem_empty,iff_false]
      rintro ⟨⟨lo,hi⟩,prime⟩;rw [last,←old i hi,add_comm] at prime
      exact anti i lo.le hi prime
    have result:edges u (k+7)=edges t (k+6):=by rw [end_decomposition,same,empty,image_empty,union_empty]
    refine ⟨u,fun i ib=>(ag i ib).trans (old i (by omega)),⟨?_,?_,?_⟩,result ▸ g,last⟩
    · intro i ib;rcases (by omega : i< k+12 ∨ i=k+12) with small|rfl
      · exact oldLegal.1 i small
      · exact last ▸ mp
    · intro i ib j jb e
      rcases (by omega : i< k+12 ∨ i=k+12) with lo|rfl <;> rcases (by omega : j< k+12 ∨ j=k+12) with lo'|rfl
      · exact oldLegal.2.1 i lo j lo' e
      · exact (missing i lo ((old i lo).trans (e.trans last))).elim
      · exact (missing j lo' ((old j lo').trans (e.symm.trans last))).elim
      · rfl
    · intro i ib;by_cases lo:i+6≤ k+12
      · exact oldLegal.2.2 i lo
      · have atLast:i=k+7:=by omega
        rw [atLast,←card_edges,result,card_edges];exact leg.2.2 _ le_rfl

  have permutation_good {s k} (v:legal (k+6) s) (g:good (edges s k)) :
      ∃t:ℕ→ℕ,IsValid t ∧ agree (k+6) s t ∧ ∀m:ℕ,0< m → ∃i,t i=m := by
    classical
    let State (n:ℕ):={f:ℕ→ℕ // legal (k+7*n+6) f ∧ good (edges f (k+7*n))}
    have step (n:ℕ) (c:State n):∃d:State (n+1),agree (k+7*n+6) c.1 d.1 ∧ ∃i< k+7*(n+1)+6,d.1 i=n+1:=by
      let B:=(range (k+7*n+6)).sup c.1
      have big:∀i< k+7*n+6,c.1 i≠B+1:=by
        intro i ib;have :=Finset.le_sup (f:=c.1) (mem_range.mpr ib);change c.1 i≤ B at this;omega
      by_cases seen:∃i< k+7*n+6,c.1 i=n+1
      · obtain ⟨t,ag,leg,g',_⟩:=insert_seventh c.2.1 c.2.2 (Nat.succ_pos B) big
        obtain ⟨i,ib,e⟩:=seen
        let v':State (n+1):=⟨t,by rw [show k+7*(n+1)+6=k+7*n+13 by omega];exact leg,by rw [show k+7*(n+1)=k+7*n+7 by omega];exact g'⟩
        exact ⟨v',ag,i,by omega,(ag i ib).symm.trans e⟩
      · have abs:∀i< k+7*n+6,c.1 i≠n+1:=fun i ib e=> seen ⟨i,ib,e⟩
        obtain ⟨t,ag,leg,g',hit⟩:=insert_seventh c.2.1 c.2.2 (Nat.succ_pos n) abs
        let v':State (n+1):=⟨t,by rw [show k+7*(n+1)+6=k+7*n+13 by omega];exact leg,by rw [show k+7*(n+1)=k+7*n+7 by omega];exact g'⟩
        exact ⟨v',ag,k+7*n+12,by omega,hit⟩
    let run:(n:ℕ)→State n:=Nat.rec (motive:=State) ⟨s,v,g⟩ (fun n c=> Classical.choose (step n c))
    have one (n:ℕ):agree (k+7*n+6) (run n).1 (run (n+1)).1:=(Classical.choose_spec (step n (run n))).1
    have hits (n:ℕ):∃i< k+7*(n+1)+6,(run (n+1)).1 i=n+1:=(Classical.choose_spec (step n (run n))).2
    have chain (a b:ℕ) (le:a≤ b):agree (k+7*a+6) (run a).1 (run b).1:=by
      induction b,le using Nat.le_induction with
      | base=> exact fun _ _=> rfl
      | succ b le ih=> exact fun i ib=>(ih i ib).trans (one b i (by omega))
    let final (i:ℕ):=(run i).1 i
    have lim (n:ℕ):agree (k+7*n+6) (run n).1 final:=by
      intro i hi;rcases le_total i n with le|le
      · exact (chain i n le i (by omega)).symm
      · exact chain n i le i hi
    refine ⟨final,(valid_iff_legal _).mpr (fun N=> legal_down (legal_transfer (run N).2.1 (lim N)) (by omega)),lim 0,?_⟩
    intro m mp;obtain ⟨n,rfl⟩:∃n:ℕ,m=n+1:=⟨m-1,by omega⟩
    obtain ⟨i,ib,hit⟩:=hits n;exact ⟨i,(lim (n+1) i ib).symm.trans hit⟩

  have eleven_terms (s:ℕ→ℕ) (N m:ℕ) (six:6≤ N) (mp:0< m) (missing:∀i< N,s i≠m)
      (admissible:∃v:ℕ→ℕ,IsValid v ∧ agree N s v) :
      ∃t:ℕ→ℕ,IsValid t ∧ agree N s t ∧ ∃i:ℕ,N≤ i ∧ i< N+11 ∧ t i=m := by
    obtain ⟨v,vv,ag⟩:=admissible
    obtain ⟨k,rfl⟩:∃k:ℕ,N=k+6:=⟨N-6,by omega⟩
    obtain ⟨j,lo,hi,g⟩:=hit_good (k:=k) ((valid_iff_legal _).mp vv (k+10))
    by_cases old:∃i< j+6,v i=m
    · obtain ⟨i,ib,e⟩:=old
      have after:k+6≤ i:=by by_contra! before;exact missing i before ((ag i before).trans e)
      exact ⟨v,vv,ag,i,after,by omega,e⟩
    · have absent:∀i< j+6,v i≠m:=fun i ib e=> old ⟨i,ib,e⟩
      obtain ⟨u,uv,ul,ug,hit⟩:=insert_seventh ((valid_iff_legal _).mp vv (j+6)) g mp absent
      obtain ⟨t,tv,ut⟩:=extend_good (k:=j+7) ul ug
      exact ⟨t,tv,fun i ib=>(ag i ib).trans ((uv i (by omega)).trans (ut i (by omega))),j+12,by omega,by omega,(ut _ (by omega)).symm.trans hit⟩

  have permutation_dense (s:ℕ→ℕ) (N:ℕ) :
      (∃v:ℕ→ℕ,IsValid v ∧ agree N s v) ↔
      ∃t:ℕ→ℕ,IsValid t ∧ agree N s t ∧ ∀m:ℕ,0< m → ∃i,t i=m := by
    constructor
    · rintro ⟨v,h,ag⟩
      obtain ⟨j,nj,jb,ok⟩:=hit_good (k:=N) ((valid_iff_legal v).mp h (N+10))
      obtain ⟨t,vt,same,surj⟩:=permutation_good ((valid_iff_legal v).mp h (j+6)) ok
      exact ⟨t,vt,fun i ib=>(ag i ib).trans (same i (by omega)),surj⟩
    · rintro ⟨t,v,ag,_⟩;exact ⟨t,v,ag⟩

  have density_order (s:ℕ→ℕ) : IsLexEarliest s ↔ IsValid s ∧
      ∀t:ℕ→ℕ,IsValid t → (∀m:ℕ,0< m → ∃i,t i=m) → ¬LexLt t s := by
    constructor
    · intro lex;exact ⟨lex.1,fun t vt _=> lex.2 t vt⟩
    · rintro ⟨sv,minimum⟩;refine ⟨sv,?_⟩
      intro v vv smaller;obtain ⟨i,ag,lt⟩:=smaller
      obtain ⟨t,vt,same,onto⟩:=(permutation_dense v (i+1)).mp ⟨v,vv,fun _ _=> rfl⟩
      exact minimum t vt onto ⟨i,fun j jb=>(same j (by omega)).symm.trans (ag j jb),by rwa [←same i (by omega)]⟩

  have least_permutation_iff : (type_of% @OMA.S_oeis_a329414.main) ↔
      ∃s:ℕ→ℕ,IsValid s ∧ (∀m:ℕ,0< m → ∃i,s i=m) ∧
        ∀t:ℕ→ℕ,IsValid t → (∀m:ℕ,0< m → ∃i,t i=m) → ¬LexLt t s := by
    constructor
    · intro full;obtain ⟨s,hs⟩:=exists_least
      exact ⟨s,hs.1,full s hs,((density_order s).mp hs).2⟩
    · rintro ⟨s,sv,surj,least⟩ t lex
      have sleast:=(density_order s).mpr ⟨sv,least⟩
      obtain ⟨z,zv,unique⟩:=unique_least
      have eqn:t=s:=(unique t lex).trans (unique s sleast).symm
      exact eqn ▸ surj

  exact ⟨prescribed,four_steps,unique_least,fun _ _ _ => opportunity_iff,fun _ lex _ _ => local_min lex,fun _ _ => omission,permutation_dense,eleven_terms,least_permutation_iff,fun _ _ _ => directly_suffices,equivalent,two_conditions⟩

theorem prescribed_prime_sum : ∀S:Finset ℕ,∀a B:ℕ,∃x> B,∀y∈S,(x+y).Prime ↔ y=a :=
  window_theorems.1

theorem four_term_extension : ∀s:ℕ→ℕ,∀N:ℕ,6≤ N → ((∃t:ℕ→ℕ,IsValid t ∧ (∀j< N,s j=t j)) ↔ ∃u:ℕ→ℕ,(let N:=N+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2) ∧ (∀j< N,s j=u j)) :=
  window_theorems.2.1

theorem unique_lexicographic_sequence : ∃!s:ℕ→ℕ,IsLexEarliest s :=
  window_theorems.2.2.1

theorem finite_candidate_test : ∀s:ℕ→ℕ,∀i m:ℕ,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2)) ↔ ∃t:ℕ→ℕ,IsValid t ∧ (∀j< i,s j=t j) ∧ t i=m :=
  window_theorems.2.2.2.1

theorem least_viable_choice : ∀s:ℕ→ℕ,IsLexEarliest s → ∀i m:ℕ,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2)) → s i≤ m :=
  window_theorems.2.2.2.2.1

theorem omitted_value_bound : ∀s:ℕ→ℕ,∀m:ℕ,IsLexEarliest s → (∀i,s i≠m) → ∀T:Finset ℕ,(∀i∈T,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2))) → T.card≤ m-1 :=
  window_theorems.2.2.2.2.2.1

theorem permutation_completion : ∀s:ℕ→ℕ,∀N:ℕ,(∃v:ℕ→ℕ,IsValid v ∧ (∀j< N,s j=v j)) ↔ ∃t:ℕ→ℕ,IsValid t ∧ (∀j< N,s j=t j) ∧ ∀m:ℕ,0< m → ∃i,t i=m :=
  window_theorems.2.2.2.2.2.2.1

theorem bounded_insertion : ∀s:ℕ→ℕ,∀N m:ℕ,6≤ N → 0< m → (∀i< N,s i≠m) → (∃v:ℕ→ℕ,IsValid v ∧ (∀j< N,s j=v j)) → ∃t:ℕ→ℕ,IsValid t ∧ (∀j< N,s j=t j) ∧ ∃i:ℕ,N≤ i ∧ i< N+11 ∧ t i=m :=
  window_theorems.2.2.2.2.2.2.2.1

theorem minimum_among_permutations : (type_of% @OMA.S_oeis_a329414.main) ↔ ∃s:ℕ→ℕ,IsValid s ∧ (∀m:ℕ,0< m → ∃i,s i=m) ∧ ∀t:ℕ→ℕ,IsValid t → (∀m:ℕ,0< m → ∃i,t i=m) → ¬LexLt t s :=
  window_theorems.2.2.2.2.2.2.2.2.1

theorem direct_candidate : ∀s:ℕ→ℕ,∀i m:ℕ,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ let N:=max 6 (i+1); (let N:=max 6 (i+1); (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2) ∧ ∀c v w:ℕ,N-6≤ c → c< v → v< N → c< w → w< N → (u c+u v).Prime → (u c+u w).Prime → v=w) → (∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2)) :=
  window_theorems.2.2.2.2.2.2.2.2.2.1

theorem opportunity_characterization : (type_of% @OMA.S_oeis_a329414.main) ↔ (∀s:ℕ→ℕ,IsLexEarliest s → ∀m:ℕ,0< m → ∀B:ℕ,(∀i< B,s i≠m) → ∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2))) :=
  window_theorems.2.2.2.2.2.2.2.2.2.2.1

theorem exact_reduction : (type_of% @OMA.S_oeis_a329414.main) ↔ (∀s:ℕ→ℕ,IsLexEarliest s → ∀m:ℕ,0< m → ∀B:ℕ,(∀i< B,s i≠m) → ∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1); (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2))) ∧ (∀s:ℕ→ℕ,IsLexEarliest s → ∀m:ℕ,0< m → ∀B:ℕ,(∀i< B,s i≠m) → (∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1); (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2))) → (¬∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ let N:=max 6 (i+1); (let N:=max 6 (i+1); (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2) ∧ ∀c v w:ℕ,N-6≤ c → c< v → v< N → c< w → w< N → (u c+u v).Prime → (u c+u w).Prime → v=w)) → ∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2))) :=
  window_theorems.2.2.2.2.2.2.2.2.2.2.2

end ParallelEdges

namespace OMA.R_oeis_a329414_R1
open OMA.S_oeis_a329414 Nat Finset

/-- Every missing positive value can eventually complete a locally valid window. -/
def H1 : Prop := ∀s:ℕ→ℕ,IsLexEarliest s → ∀m:ℕ,0< m → ∀B:ℕ,(∀i< B,s i≠m) → ∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1); (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2))

/-- If all available candidate windows have a repeated older endpoint, some candidate admits four further legal terms. -/
def H2 : Prop := ∀s:ℕ→ℕ,IsLexEarliest s → ∀m:ℕ,0< m → ∀B:ℕ,(∀i< B,s i≠m) → (∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1); (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2))) → (¬∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ let N:=max 6 (i+1); (let N:=max 6 (i+1); (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2) ∧ ∀c v w:ℕ,N-6≤ c → c< v → v< N → c< w → w< N → (u c+u v).Prime → (u c+u w).Prime → v=w)) → ∃i≥ B,(∃u:ℕ→ℕ,(∀j< i,s j=u j) ∧ u i=m ∧ (let N:=max 6 (i+1)+4; (∀j< N,0< u j) ∧ (∀i< N,∀j< N,u i=u j → i=j) ∧ ∀k,k+6≤ N → primeSums u k=2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329414.main := fun h1 h2 => ParallelEdges.exact_reduction.mpr ⟨h1,h2⟩

end OMA.R_oeis_a329414_R1
