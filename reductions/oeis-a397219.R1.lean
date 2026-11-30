import OMAStatements.S_oeis_a397219

/-!
# Quantitative multiple coverage in Shannon's EKG-like Pascal triangle

Scott R. Shannon asks if every integer at least two occurs when the triangle
is filled greedily with fresh integers sharing a factor with each earlier
neighbor. See https://oeis.org/A397219 and the statement by Sudharsan
Rajendiran in #83158. The A397219 desk note by @7fff-zip (20:10 UTC on
November 30) gives the qualitative left-edge argument for unbounded
multiples and the recurrent-edge-prime implication. We formalize those
results and turn the edge argument into a uniform finite bound.

Fix m>0 and M, and put K=M+max(M,m^2). By the end of row 3(K+1),
a value greater than M divisible by m has appeared (the top is row 0).
Suppose otherwise. Write L for successive left-edge values and r for the
least prime factor of L. The next left-edge value is at most M+r*m:
take the first multiple of r*m above M. If that next entry exceeds K,
then r>m and r*m>M, so the next value is at most r*m itself.
Three consecutive next entries above K would give three consecutive
least factors above m. Each of the first two transitions must then end
at a prime dividing the previous entry: stripping any common prime
leaves a cofactor at most m and hence equal to one. The two resulting
primes would be equal. Thus each block of three transitions has an
output at most K. The K+1 blocks force a repeated positive output.

A new prime divisor p first occurs in a squarefree entry p*d with at most
four prime factors. Every r*d with 1 <= r < p is already used. For the
four-factor bound choose one common prime from each of at most three
earlier neighbors. Any prime factor besides those and p could be
removed while retaining an unused admissible candidate.

Whenever a pure power p^e occurs, every smaller multiple of p (at least
two) already occurred. Therefore the remaining target reduces to occurrence
of each prime and propagation from p^e to p^(e+1). The conjecture that each
integer occurs as an actual value remains open.
-/

namespace ParallelPascal
open OMA.S_oeis_a397219 Nat Finset

set_option maxHeartbeats 2500000 in
theorem coverage_facts :
    (∀N : ℕ,(build N).Nodup ∧ ∀x∈build N,2≤ x) ∧
    (∀m M : ℕ,0< m → ∃i : ℕ,1≤ i ∧ i≤ idx (3*(M+max M (m^2)+1)+1) 0 ∧ m∣a i ∧ M< a i) ∧
    (∀N x : ℕ,x∈build N → ∀q : ℕ,q.Prime → q∣x → ∀p : ℕ,p.Prime → p< q → ∃y∈build N,p∣y) ∧
    (∀N p d : ℕ,N≠0 → p.Prime → (∀x∈build N,¬p∣x) → a (N+1)=p*d →
        Squarefree (a (N+1)) ∧ (a (N+1)).primeFactors.card≤4 ∧ d∈build N ∧ ∀r : ℕ,0< r → r< p → r*d∈build N) ∧
    (∀N p e m : ℕ,p.Prime → a (N+1)=p^e → 2≤ m → p∣m → m< a (N+1) → m∈build N) ∧
    (∀p m : ℕ,p.Prime → p∣m → 2≤ m → (∀B : ℕ,∃n≥ B,p∣a (idx n 0+1)) → ∃i : ℕ,1≤ i ∧ a i=m) ∧
    (∀n : ℕ,(a (idx n 0+1)).minFac∈build (idx (n+1) 0+1)) ∧
    ((∀p : ℕ,p.Prime → ∃i : ℕ,1≤ i ∧ a i=p) → (∀p e : ℕ,p.Prime → 1≤ e → (∃i : ℕ,1≤ i ∧ a i=p^e) → ∃j : ℕ,1≤ j ∧ a j=p^(e+1)) → (type_of% @OMA.S_oeis_a397219.main)) := by
  let tri (n : ℕ) := n*(n+1)/2

  have tri_succ (n : ℕ) : tri (n+1)=tri n+(n+1) := by
    have eqn : (n+1)*(n+1+1)=n*(n+1)+(n+1)*2 := by ring
    simp only [tri,eqn,Nat.add_mul_div_right _ _ (by decide : 0<2)]

  have tri_mono : StrictMono tri := strictMono_nat_of_lt_succ (fun n => by rw [tri_succ];omega)

  have row_edge (n : ℕ) : row (tri n)=n := by
    unfold row
    apply Nat.findGreatest_eq_iff.mpr
    exact ⟨tri_mono.id_le n,fun _ => le_rfl,fun m hm _ => (tri_mono hm).not_ge⟩

  have col_edge (n : ℕ) : col (tri n)=0 := by
    rw [col,row_edge];exact Nat.sub_self _

  let v (N : ℕ) : ℕ := if N=0 then 2 else OMA.S_oeis_a397219.next (build N) (row N) (col N)

  have shape (N : ℕ) : build N=(List.range N).map v := by
    induction N with
    | zero => rfl
    | succ N ih =>
      change build N++[v N]=_
      rw [List.range_succ,List.map_append,ih]
      rfl

  have original (N : ℕ) : a (N+1)=v N := by
    rw [a,shape,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp)]
    simp

  have mem (N x : ℕ) : x∈build N ↔ ∃i< N,v i=x := by
    rw [shape,List.mem_map]
    simp only [List.mem_range]

  let parents (n k : ℕ) : List ℕ :=
    (if k< n then [idx (n-1) k] else [])++
    (if 0< k then [idx (n-1) (k-1),idx n (k-1)] else [])

  let Good (N x : ℕ) : Prop :=
    1≤ x ∧ x∉build N ∧ ∀t∈parents (row N) (col N),1< Nat.gcd x ((build N).getD t 0)

  have rule (N : ℕ) (nz : N≠0) (ex : ∃x,Good N x) :
      Good N (v N) ∧ ∀x,Good N x → v N≤ x := by
    have expr : v N=sInf {k : ℕ | Good N k} := by
      change (if N=0 then 2 else OMA.S_oeis_a397219.next (build N) (row N) (col N)) = _
      rw [if_neg nz,OMA.S_oeis_a397219.next]
      apply congrArg (fun S : Set ℕ => sInf S)
      ext x
      simp only [Set.mem_ofPred_eq,Good,parents]
      split <;> split <;> simp_all
    rw [expr]
    exact ⟨Nat.sInf_mem ex,fun x hx => Nat.sInf_le hx⟩

  have parent_exists (N : ℕ) (nz : N≠0) : ∃t,t∈parents (row N) (col N) := by
    have pos : 1≤ row N := Nat.le_findGreatest (by omega : 1≤ N) (by simpa using (show 1≤ N by omega))
    dsimp only [parents]
    by_cases z : col N=0
    · simp [z,show 0< row N by omega]
    · have hp : 0< col N := by omega
      exact ⟨idx (row N-1) (col N-1),List.mem_append_right _ (by simp [hp])⟩

  have getD_mem_zero (l : List ℕ) (t : ℕ) : l.getD t 0=0 ∨ l.getD t 0∈l := by
    rw [List.getD_eq_getElem?_getD]
    by_cases h : t< l.length
    · right;rw [List.getElem?_eq_getElem h];exact List.getElem_mem _
    · left;rw [List.getElem?_eq_none (by omega)];rfl

  have witness (N : ℕ) (old : ∀x∈build N,2≤ x) : ∃x,Good N x := by
    let l := build N
    let t := l.prod*(l.sum+2)
    have prodpos : 0< l.prod := List.prod_pos (fun x hx => by have := old x hx;omega)
    have high : l.sum< t := by
      have low := Nat.le_mul_of_pos_left (l.sum+2) prodpos
      change l.sum< l.prod*(l.sum+2);omega
    refine ⟨t,by omega,fun ht => high.not_ge (List.le_sum_of_mem ht),?_⟩
    intro k hk
    rcases getD_mem_zero l k with z|seen
    · change 1< Nat.gcd t (l.getD k 0)
      rw [z,Nat.gcd_zero_right]
      have low := Nat.le_mul_of_pos_left (l.sum+2) prodpos
      change 1< l.prod*(l.sum+2);omega
    · have dv := dvd_trans (List.dvd_prod seen) (dvd_mul_right l.prod (l.sum+2))
      change 1< Nat.gcd t (l.getD k 0)
      rw [Nat.gcd_eq_right dv]
      exact old _ seen

  have history (N : ℕ) : (build N).Nodup ∧ ∀x∈build N,2≤ x := by
    induction N with
    | zero => exact ⟨List.nodup_nil,by simp [build]⟩
    | succ N ih =>
      obtain ⟨nd,old⟩ := ih
      change (build N++[v N]).Nodup ∧ _
      have law : 2≤ v N ∧ v N∉build N := by
        by_cases eq : N=0
        · subst N;decide
        obtain ⟨ok,_⟩ := rule N eq (witness N old)
        obtain ⟨k,hk⟩ := parent_exists N eq
        have gt := ok.2.2 k hk
        have le := Nat.gcd_le_left ((build N).getD k 0) (show 0< v N from ok.1)
        exact ⟨gt.trans_le le,ok.2.1⟩
      refine ⟨List.nodup_append.mpr ⟨nd,by simp,fun x hx y hy eqn => law.2 ((eqn.trans (List.mem_singleton.mp hy)) ▸ hx)⟩,?_⟩
      intro x hx
      change x∈build N++[v N] at hx
      rcases List.mem_append.mp hx with prev|last
      · exact old _ prev
      · simpa only [List.mem_singleton.mp last] using law.1

  have actual (N : ℕ) (nz : N≠0) : Good N (v N) ∧ ∀x,Good N x → v N≤ x :=
    rule N nz (witness N (history N).2)

  have positive (i : ℕ) : 2≤ v i := (history (i+1)).2 _ ((mem _ _).mpr ⟨i,by omega,rfl⟩)

  have distinct : Function.Injective v := by
    intro i j eqn
    let B := max i j+1
    have nd := (history B).1
    rw [shape] at nd
    have ii : i∈List.range B := List.mem_range.mpr (by have := le_max_left i j;dsimp [B];omega)
    have jj : j∈List.range B := List.mem_range.mpr (by have := le_max_right i j;dsimp [B];omega)
    exact (List.nodup_map_iff_inj_on List.nodup_range).mp nd i ii j jj eqn

  have large (x : ℕ) : ∃K,∀i≥ K,x< v i := by
    classical
    have f : {i : ℕ|v i≤ x}.Finite := (Set.finite_Iic x).preimage distinct.injOn
    let k := f.toFinset.sup id
    refine ⟨k+1,?_⟩
    intro i hi
    by_contra! small
    have bd : i≤ k := Finset.le_sup (f:=id) (f.mem_toFinset.mpr (show v i≤ x from small))
    omega

  have edge (n : ℕ) : 1 < Nat.gcd (v (tri (n+1))) (v (tri n)) ∧
      ∀k : ℕ,1≤ k → k∉build (tri (n+1)) → 1< Nat.gcd k (v (tri n)) → v (tri (n+1))≤ k := by
    have gt : tri n< tri (n+1) := tri_mono (by omega)
    have parents0 : parents (row (tri (n+1))) (col (tri (n+1)))=[tri n] := by
      rw [row_edge,col_edge];simp [parents,idx,tri]
    have pick : (build (tri (n+1))).getD (tri n) 0=v (tri n) := by
      rw [shape,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using gt)]
      simp
    obtain ⟨law,least⟩ := actual (tri (n+1)) (by omega)
    have g := law.2.2 (tri n) (by rw [parents0];simp)
    rw [pick] at g
    refine ⟨g,?_⟩
    intro k kp miss shares
    apply least
    refine ⟨kp,miss,?_⟩
    rw [parents0]
    intro t ht
    rw [List.mem_singleton.mp ht,pick]
    exact shares

  have shares {p x y : ℕ} (pp : p.Prime) (px : p∣x) (py : p∣y) (yp : 0< y) :
      1< Nat.gcd x y :=
    pp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ yp) (Nat.dvd_gcd px py))

  have common {x y : ℕ} (h : 1< Nat.gcd x y) : ∃p : ℕ,p.Prime ∧ p∣x ∧ p∣y := by
    apply Nat.Prime.not_coprime_iff_dvd.mp
    intro eqn;change Nat.gcd x y=1 at eqn;omega

  have collapse {x y m : ℕ} (yp : 2≤ y) (xy : 1< Nat.gcd y x)
      (ub : y≤ x.minFac*m) (large : m< y.minFac) : y.Prime ∧ y∣x := by
    obtain ⟨p,pp,py,px⟩ := common xy
    obtain ⟨c,pc⟩ := py
    have minp := Nat.minFac_le_of_dvd pp.two_le px
    have cap : c≤ m := Nat.le_of_mul_le_mul_left ((pc ▸ ub).trans (Nat.mul_le_mul_right m minp)) pp.pos
    have cp : 0< c := by
      by_contra! eqn
      have cz : c=0 := by omega
      rw [cz,mul_zero] at pc
      omega
    have one : c=1 := by
      by_contra! z
      have cpprime := Nat.minFac_prime z
      have cy : c∣y := pc ▸ dvd_mul_left c p
      have bound := Nat.minFac_le_of_dvd cpprime.two_le (dvd_trans (Nat.minFac_dvd c) cy)
      have cmin := Nat.minFac_le cp
      omega
    have eqn : y=p := by simpa [one] using pc
    exact eqn ▸ ⟨pp,px⟩

  have multiple_bound (m M : ℕ) (mp : 0< m) :
      ∃i< tri (3*(M+max M (m^2)+1)+1),m∣v i ∧ M< v i := by
    classical
    let K := M+max M (m^2)
    let R := 3*(K+1)
    let L := fun n => v (tri n)
    let r := fun n => (L n).minFac
    have pos (n : ℕ) : 2≤ L n := positive (tri n)
    have rp (n : ℕ) : (r n).Prime := Nat.minFac_prime (by have := pos n;omega)
    have rd (n : ℕ) : r n∣L n := Nat.minFac_dvd _
    classical
    by_contra! none
    have absent (j x : ℕ) (jr : j< R) (mx : m∣x) (high : M< x) : x∉build (tri (j+1)) := by
      intro old
      obtain ⟨i,hi,vi⟩ := (mem _ _).mp old
      have step : tri (j+1)≤ tri (R+1) := tri_mono.monotone (by omega)
      have forbid := none i (hi.trans_le step) (vi ▸ mx)
      rw [vi] at forbid;omega
    have alt (j : ℕ) (jr : j< R) : L (j+1)≤ M+r j*m := by
      let D := r j*m
      have dp : 0< D := Nat.mul_pos (rp j).pos mp
      let t := (M/D+1)*D
      have high : M< t := by
        dsimp [t]
        have := Nat.mod_lt M dp
        have := Nat.mod_add_div M D
        rw [Nat.add_mul,one_mul,Nat.mul_comm (M/D) D];omega
      have lo : t≤ M+D := by
        dsimp [t];rw [Nat.add_mul,one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self M D) D
      have mt : m∣t := dvd_trans (dvd_mul_left m (r j)) (dvd_mul_left D _)
      have rt : r j∣t := dvd_trans (dvd_mul_right (r j) m) (dvd_mul_left D _)
      have z := (edge j).2 t (by omega) (absent j t jr mt high) (shares (rp j) rt (rd j) (lt_of_lt_of_le (by decide : 0<2) (pos j)))
      exact z.trans lo
    have big (j : ℕ) (jr : j< R) (large : K< L (j+1)) : m< r j ∧ M< r j*m := by
      have b := alt j jr
      have b1 : M+M≤ K := Nat.add_le_add_left (le_max_left _ _) _
      have b2 : M+m*m≤ K := by dsimp [K];rw [pow_two];exact Nat.add_le_add_left (le_max_right _ _) _
      constructor
      · by_contra! opp
        have := Nat.mul_le_mul_right m opp
        omega
      · omega
    have narrow (j : ℕ) (jr : j< R) (wide : M< r j*m) : L (j+1)≤ r j*m :=
      (edge j).2 _ (by omega) (absent j _ jr (dvd_mul_left m _) wide)
        (shares (rp j) (dvd_mul_right _ _) (rd j) (lt_of_lt_of_le (by decide : 0<2) (pos j)))
    have triples (j : ℕ) (jR : j+2< R) : ∃k : ℕ,j≤ k ∧ k< j+3 ∧ L (k+1)≤ K := by
      by_contra! clear
      have h0 := big j (by omega) (clear j (by omega) (by omega))
      have h1 := big (j+1) (by omega) (clear (j+1) (by omega) (by omega))
      have h2 := big (j+2) jR (clear (j+2) (by omega) (by omega))
      have c1 := collapse (pos (j+1)) (edge j).1 (narrow j (by omega) h0.2) h1.1
      have c2 := collapse (pos (j+2)) (edge (j+1)).1 (narrow (j+1) (by omega) h1.2) h2.1
      have same : L (j+2)=L (j+1) := (c1.1.eq_one_or_self_of_dvd _ c2.2).resolve_left c2.1.ne_one
      have eqn := tri_mono.injective (distinct same)
      omega
    have witnessAt (i : Fin (K+1)) : ∃k : ℕ,3*i≤ k ∧ k<3*i+3 ∧ L (k+1)≤ K :=
      triples (3*i) (by dsimp [R];have := i.isLt;omega)
    let index := fun i : Fin (K+1) => (witnessAt i).choose
    have ix (i : Fin (K+1)) : 3*(i:ℕ)≤ index i ∧ index i<3*(i:ℕ)+3 ∧ L (index i+1)≤ K := (witnessAt i).choose_spec
    let f (i : Fin (K+1)) : Fin K := ⟨L (index i+1)-1,by have := (ix i).2.2;have := pos (index i+1);omega⟩
    have fi : Function.Injective f := by
      intro i j eqn
      have vals := congrArg Fin.val eqn
      change L (index i+1)-1=L (index j+1)-1 at vals
      have pi := pos (index i+1)
      have pj := pos (index j+1)
      have slic : L (index i+1)=L (index j+1) := by omega
      have same := tri_mono.injective (distinct slic)
      have ii := ix i
      have jj := ix j
      apply Fin.ext
      omega
    have ct := Fintype.card_le_of_injective f fi
    simp at ct

  have valid_parent (N t : ℕ) (ht : t∈parents (row N) (col N)) : t< N := by
    by_cases z : N=0
    · subst N;simp [parents,row,col,Nat.findGreatest] at ht
    let n := row N
    let k := col N
    have hbase : tri n≤ N := Nat.findGreatest_spec (P:=fun a => tri a≤ N) (Nat.zero_le N) (by simp [tri])
    have coord : tri n+k=N := Nat.add_sub_of_le hbase
    have ge : 1≤n := Nat.le_findGreatest (by omega : 1≤N) (by simpa using (show 1≤N by omega))
    have older : tri (n-1)< tri n := tri_mono (by omega)
    change t∈parents n k at ht
    dsimp only [parents] at ht
    rcases List.mem_append.mp ht with above|left
    · split at above
      · have eqn := List.mem_singleton.mp above
        change t=tri (n-1)+k at eqn
        omega
      · contradiction
    · split at left
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at left
        change t=tri (n-1)+(k-1) ∨ t=tri n+(k-1) at left
        omega
      · contradiction

  have parent_mem {N t : ℕ} (ht : t∈parents (row N) (col N)) : (build N).getD t 0∈build N := by
    have size : (build N).length=N := by simp [shape]
    have bound : t<(build N).length := by rw [size];exact valid_parent N t ht
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
    exact List.getElem_mem _

  have first_cofactors {N q d : ℕ} (nz : N≠0) (qp : q.Prime)
      (fresh : ∀x∈build N,¬q∣x) (eqn : v N=q*d) :
      d∈build N ∧ ∀r : ℕ,0< r → r< q → r*d∈build N := by
    obtain ⟨ok,least⟩ := actual N nz
    have tp : 0< v N := ok.1
    have dp := pos_of_mul_pos_right (eqn ▸ tp : 0< q*d) (Nat.zero_le _)
    have bridge (t : ℕ) (ht : t∈parents (row N) (col N)) :
        ∃p : ℕ,p.Prime ∧ p∣d ∧ p∣(build N).getD t 0 := by
      obtain ⟨p,pp,pv,pa⟩ := common (ok.2.2 t ht)
      rw [eqn] at pv
      have nq : ¬p∣q := by
        intro pq
        exact fresh _ (parent_mem ht) (((qp.eq_one_or_self_of_dvd p pq).resolve_left pp.ne_one) ▸ pa)
      exact ⟨p,pp,(pp.dvd_mul.mp pv).resolve_left nq,pa⟩
    have all (r : ℕ) (rp : 0< r) (small : r< q) : r*d∈build N := by
      by_contra miss
      have candidate : Good N (r*d) := by
        refine ⟨Nat.mul_pos rp dp,miss,?_⟩
        intro t ht
        obtain ⟨p,pp,pd,pt⟩ := bridge t ht
        have y := (history N).2 _ (parent_mem ht)
        exact shares pp (dvd_mul_of_dvd_right pd r) pt (by omega)
      have low := least _ candidate
      have lt := Nat.mul_lt_mul_of_pos_right small dp
      omega
    exact ⟨by simpa only [one_mul] using all 1 (by decide) qp.one_lt,all⟩

  have prime_order (N : ℕ) : ∀x∈build N,∀q : ℕ,q.Prime → q∣x →
      ∀p : ℕ,p.Prime → p< q → ∃y∈build N,p∣y := by
    induction N with
    | zero => simp [build]
    | succ N ih =>
      intro x hx q qp qx p pp lt
      change x∈build N++[v N] at hx
      have carry (y : ℕ) (hy : y∈build N) : y∈build (N+1) := List.mem_append_left _ hy
      rcases List.mem_append.mp hx with prev|last
      · obtain ⟨y,hy,py⟩ := ih x prev q qp qx p pp lt
        exact ⟨y,carry _ hy,py⟩
      have xv := List.mem_singleton.mp last
      have qv := xv ▸ qx
      by_cases nz : N=0
      · subst N
        have q2 : q∣2 := qv
        have := Nat.le_of_dvd (by decide : 0<2) q2
        have := pp.two_le;omega
      by_cases old : ∃z∈build N,q∣z
      · obtain ⟨z,hz,qz⟩ := old
        obtain ⟨y,hy,py⟩ := ih z hz q qp qz p pp lt
        exact ⟨y,carry _ hy,py⟩
      push Not at old
      obtain ⟨d,eqn⟩ := qv
      exact ⟨p*d,carry _ ((first_cofactors nz qp old eqn).2 p pp.pos lt),dvd_mul_right _ _⟩

  have new_squarefree {N p : ℕ} (nz : N≠0) (pp : p.Prime) (pt : p∣v N)
      (old : ∀x∈build N,¬p∣x) : Squarefree (v N) := by
    let t := v N
    let R := ∏q∈t.primeFactors,q
    obtain ⟨law,least⟩ := actual N nz
    have tp : 0< t := law.1
    have rd : R∣t := t.prod_primeFactors_dvd
    have rp : 0< R := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    have same : R.primeFactors=t.primeFactors := Nat.primeFactors_prod_primeFactors t
    have carries (q : ℕ) (pq : q.Prime) (qt : q∣t) : q∣R := by
      have : q∈R.primeFactors := same ▸ pq.mem_primeFactors qt tp.ne'
      exact Nat.dvd_of_mem_primeFactors this
    have wr : Good N R := by
      refine ⟨rp,fun h => old R h (carries p pp pt),?_⟩
      intro x hx
      obtain ⟨q,hq,qt,qx⟩ := common (law.2.2 x hx)
      have pos := (history N).2 _ (parent_mem hx)
      exact shares hq (carries q hq qt) qx (by omega)
    have eq := le_antisymm (least _ wr) (Nat.le_of_dvd tp rd)
    rw [eq]
    apply (squarefree_primorial t).squarefree_of_dvd
    rw [primorial_eq_prod_primesLE]
    apply Finset.prod_dvd_prod_of_subset
    exact fun q hq => Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd tp (Nat.dvd_of_mem_primeFactors hq),Nat.prime_of_mem_primeFactors hq⟩

  have parents_card (n k : ℕ) : (parents n k).toFinset.card≤3 := by
    have l : (parents n k).length≤3 := by dsimp only [parents];split <;> split <;> simp
    exact (List.toFinset_card_le _).trans l

  have new_support {N p : ℕ} (nz : N≠0) (pp : p.Prime) (pt : p∣v N)
      (old : ∀x∈build N,¬p∣x) : (v N).primeFactors.card≤4 := by
    classical
    let t := v N
    let J := (parents (row N) (col N)).toFinset
    let f (j : ℕ) := (Nat.gcd t ((build N).getD j 0)).minFac
    obtain ⟨law,least⟩ := actual N nz
    have pos : 0< t := law.1
    have small (j : ℕ) (hj : j∈J) : (f j).Prime ∧ f j∣t ∧ f j∣(build N).getD j 0 := by
      have share : 1< Nat.gcd t ((build N).getD j 0) := law.2.2 j (List.mem_toFinset.mp hj)
      have fp : (f j).Prime := Nat.minFac_prime (by omega)
      have fg := Nat.minFac_dvd (Nat.gcd t ((build N).getD j 0))
      exact ⟨fp,dvd_trans fg (Nat.gcd_dvd_left _ _),dvd_trans fg (Nat.gcd_dvd_right _ _)⟩
    have sub : t.primeFactors ⊆ insert p (J.image f) := by
      intro r hr
      classical
      by_contra! outside
      have ne : p≠r := by intro eqn;exact outside (by simp [eqn])
      have rd := Nat.dvd_of_mem_primeFactors hr
      obtain ⟨d,td⟩ := rd
      have dp := pos_of_mul_pos_right (td ▸ pos : 0< r*d) (Nat.zero_le _)
      have rp := Nat.prime_of_mem_primeFactors hr
      have strip (q : ℕ) (qp : q.Prime) (qt : q∣t) (qr : q≠r) : q∣d := by
        rw [td] at qt
        exact (qp.dvd_mul.mp qt).resolve_left (fun h => qr ((rp.eq_one_or_self_of_dvd q h).resolve_left qp.ne_one))
      have pd := strip p pp pt ne
      have cand : Good N d := by
        refine ⟨dp,fun h => old d h pd,?_⟩
        intro j hj
        have jm : j∈J := List.mem_toFinset.mpr hj
        obtain ⟨fp,ft,fx⟩ := small j jm
        have fr : f j≠r := fun eqn => outside (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,jm,eqn⟩))
        have y := (history N).2 _ (parent_mem hj)
        exact shares fp (strip _ fp ft fr) fx (by omega)
      have low := least _ cand
      have high := Nat.mul_lt_mul_of_pos_right rp.one_lt dp
      rw [one_mul] at high
      change t≤ d at low;omega
    have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have img := Finset.card_image_le (s:=J) (f:=f)
    have count : J.card≤3 := parents_card _ _
    change t.primeFactors.card≤4
    omega

  have prime_power_closes {N p e m : ℕ} (pp : p.Prime) (eqn : v N=p^e)
      (mp : 2≤ m) (pd : p∣m) (below : m< v N) : m∈build N := by
    by_contra miss
    have nz : N≠0 := by
      intro eq;subst N;change m<2 at below;omega
    obtain ⟨law,least⟩ := actual N nz
    have cand : Good N m := by
      refine ⟨by omega,miss,?_⟩
      intro t ht
      obtain ⟨s,sp,sv,sy⟩ := common (law.2.2 t ht)
      have sq : s∣p := sp.dvd_of_dvd_pow (eqn ▸ sv)
      have se := (pp.eq_one_or_self_of_dvd s sq).resolve_left sp.ne_one
      have pos := (history N).2 _ (parent_mem ht)
      exact shares pp pd (se ▸ sy) (by omega)
    have cap := least _ cand
    omega

  have edge_covers {p m : ℕ} (pp : p.Prime) (pd : p∣m) (mp : 2≤ m)
      (often : ∀B : ℕ,∃n≥ B,p∣v (tri n)) : ∃i,v i=m := by
    classical
    classical
    by_contra! none
    obtain ⟨B,after⟩ := large m
    obtain ⟨n,late,div⟩ := often B
    have miss : m∉build (tri (n+1)) := by
      intro h
      obtain ⟨k,_,eqn⟩ := (mem _ _).mp h
      exact none k eqn
    have pos := positive (tri n)
    have cap := (edge n).2 m (by omega) miss (shares pp pd div (by omega))
    have gt := after (tri (n+1)) (late.trans ((Nat.le_succ n).trans (tri_mono.id_le _)))
    omega

  have edge_min_prime (n : ℕ) : (v (tri n)).minFac∈build (tri (n+1)+1) := by
    let r := (v (tri n)).minFac
    have vp := positive (tri n)
    have rp : r.Prime := Nat.minFac_prime (by omega)
    have rd : r∣v (tri n) := Nat.minFac_dvd _
    by_cases old : r∈build (tri (n+1))
    · exact List.mem_append_left _ old
    have cap := (edge n).2 r rp.pos old (shares rp dvd_rfl rd (by omega))
    obtain ⟨q,qp,qnext,qprev⟩ := common (edge n).1
    have lower : r≤ q := Nat.minFac_le_of_dvd qp.two_le qprev
    have nextpos := positive (tri (n+1))
    have bound := Nat.le_of_dvd (by omega : 0< v (tri (n+1))) qnext
    have eqn : r=v (tri (n+1)) := by omega
    exact (mem _ _).mpr ⟨tri (n+1),by omega,eqn.symm⟩

  have finish
      (primes : ∀p : ℕ,p.Prime → ∃i : ℕ,1≤ i ∧ a i=p)
      (propagate : ∀p e : ℕ,p.Prime → 1≤ e →
        (∃i : ℕ,1≤ i ∧ a i=p^e) → ∃j : ℕ,1≤ j ∧ a j=p^(e+1)) :
      type_of% @OMA.S_oeis_a397219.main := by
    intro m mp
    let p := m.minFac
    have pp : p.Prime := Nat.minFac_prime (by omega)
    have pd : p∣m := Nat.minFac_dvd _
    have powers (k : ℕ) : ∃i : ℕ,1≤ i ∧ a i=p^(k+1) := by
      induction k with
      | zero => simpa using primes p pp
      | succ k ih => exact propagate p (k+1) pp (by omega) ih
    obtain ⟨i,hi,vi⟩ := powers m
    cases i with
    | zero => omega
    | succ i =>
      rw [original] at vi
      have large : m< v i := by
        have high : m+1< p^(m+1) := Nat.lt_pow_self pp.one_lt
        omega
      obtain ⟨j,_,eqn⟩ := (mem _ _).mp (prime_power_closes pp vi mp pd large)
      exact ⟨j+1,by omega,by rwa [original]⟩
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact history
  · intro m M mp
    obtain ⟨i,hi,div,low⟩ := multiple_bound m M mp
    refine ⟨i+1,by omega,?_,by rwa [original],by rwa [original]⟩
    change i+1≤ tri (3*(M+max M (m^2)+1)+1)+0
    omega
  · exact prime_order
  · intro N p d nz pp fresh eqn
    rw [original] at eqn ⊢
    have pt : p∣v N := eqn ▸ dvd_mul_right p d
    exact ⟨new_squarefree nz pp pt fresh,new_support nz pp pt fresh,first_cofactors nz pp fresh eqn⟩
  · intro N p e m pp val mp pd lt
    rw [original] at val lt
    exact prime_power_closes pp val mp pd lt
  · intro p m pp div mp often
    have edgeHits (B : ℕ) : ∃n≥ B,p∣v (tri n) := by
      obtain ⟨n,lo,hit⟩ := often B
      rw [original] at hit
      simpa only [idx,Nat.add_zero,tri] using (show ∃k≥ B,p∣v (idx k 0) from ⟨n,lo,hit⟩)
    obtain ⟨i,hit⟩ := edge_covers pp div mp edgeHits
    exact ⟨i+1,by omega,by rwa [original]⟩
  · intro n
    rw [original]
    simpa only [idx,Nat.add_zero,tri] using edge_min_prime n
  · exact finish

theorem distinct_history : ∀N : ℕ,(build N).Nodup ∧ ∀x∈build N,2≤ x :=
  coverage_facts.1

theorem multiple_deadline : ∀m M : ℕ,0< m → ∃i : ℕ,1≤ i ∧ i≤ idx (3*(M+max M (m^2)+1)+1) 0 ∧ m∣a i ∧ M< a i :=
  coverage_facts.2.1

theorem ordered_prime_divisors : ∀N x : ℕ,x∈build N → ∀q : ℕ,q.Prime → q∣x → ∀p : ℕ,p.Prime → p< q → ∃y∈build N,p∣y :=
  coverage_facts.2.2.1

theorem fresh_prime_value : ∀N p d : ℕ,N≠0 → p.Prime → (∀x∈build N,¬p∣x) → a (N+1)=p*d →
    Squarefree (a (N+1)) ∧ (a (N+1)).primeFactors.card≤4 ∧ d∈build N ∧ ∀r : ℕ,0< r → r< p → r*d∈build N :=
  coverage_facts.2.2.2.1

theorem power_forces_multiples : ∀N p e m : ℕ,p.Prime → a (N+1)=p^e → 2≤ m → p∣m → m< a (N+1) → m∈build N :=
  coverage_facts.2.2.2.2.1

theorem edge_recurrence_forces_multiples : ∀p m : ℕ,p.Prime → p∣m → 2≤ m → (∀B : ℕ,∃n≥ B,p∣a (idx n 0+1)) → ∃i : ℕ,1≤ i ∧ a i=m :=
  coverage_facts.2.2.2.2.2.1

theorem edge_minimal_factor : ∀n : ℕ,(a (idx n 0+1)).minFac∈build (idx (n+1) 0+1) :=
  coverage_facts.2.2.2.2.2.2.1

theorem sufficient_conditions : (∀p : ℕ,p.Prime → ∃i : ℕ,1≤ i ∧ a i=p) → (∀p e : ℕ,p.Prime → 1≤ e → (∃i : ℕ,1≤ i ∧ a i=p^e) → ∃j : ℕ,1≤ j ∧ a j=p^(e+1)) → (type_of% @OMA.S_oeis_a397219.main) :=
  coverage_facts.2.2.2.2.2.2.2

end ParallelPascal

namespace OMA.R_oeis_a397219_R1
open OMA.S_oeis_a397219 ParallelPascal Nat

/-- Every prime occurs as an actual value. -/
def H1 : Prop := ∀p : ℕ,p.Prime → ∃i : ℕ,1≤ i ∧ a i=p

/-- Occurrence of one positive power of a prime implies occurrence of the next. -/
def H2 : Prop := ∀p e : ℕ,p.Prime → 1≤ e → (∃i : ℕ,1≤ i ∧ a i=p^e) → ∃j : ℕ,1≤ j ∧ a j=p^(e+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397219.main :=
  sufficient_conditions

end OMA.R_oeis_a397219_R1
