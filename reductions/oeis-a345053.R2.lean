import OMAStatements.S_oeis_a345053

/-!
# Affine prime slices of the inverse of A011772

For Antti Karttunen’s A345053, Chai Wah Wu conjectures that its odd zeros
have only a few possible factorizations. The exceptional shape 49p is
completely determined here. For prime p, it works exactly for p = 2,
p = 3, or p congruent to 53 modulo 98. Dirichlet’s theorem then gives
arbitrarily large odd zeros. On every odd prime power the inverse is
nonzero, with residue 2^e modulo p at p^(e+1).

For each fixed cofactor k, the inverse b(kp) is an integer affine function
of the prime p on each reduced residue class modulo 2k. Two distinct zeros
in a class force the whole class to vanish. To see the affine dependence,
list the triangular candidates as p-1, p, 2p-1, 2p and so on. Acceptance
modulo 2k depends only on the residue class. Splitting the divisors of kp
into d and dp for d dividing k transfers the affine formula to the inverse.

The remaining hypotheses concern integers with squareful odd part and the
single possible integer root of each affine function on inadmissible
cofactors. The latter hypothesis also excludes identically-zero functions
on those classes.

Source https://oeis.org/A345053 . Chai Wah Wu proved the powers-of-two
family in the OEIS entry. The CRT perspective and the prime-power
generating function were discussed by @perturbedmuffin in the project desk.
The earlier reduction #151197 splits the target by parity.
-/

namespace ParallelA345053

open OMA.S_oeis_a345053 Finset

set_option maxHeartbeats 1500000 in
theorem arithmetic_facts :
    (∀ (k r : ℕ), 0 < k → ∃ u v : ℕ, 0 < u ∧ v ≤ 1 ∧
        ∀ p : ℕ, p.Prime → (2*k).Coprime p → p%(2*k)=r → a (k*p)=u*p-v) ∧
    (∀ k : ℕ, 0 < k → ∀ r : ℕ, ∃ U V : ℤ,
        ∀ p : ℕ, p.Prime → (2*k).Coprime p → p%(2*k)=r → b (k*p)=U*p+V) ∧
    (∀ (k r : ℕ), 0 < k → (∀ p : ℕ, p.Prime → (2*k).Coprime p → p%(2*k)=r → b (k*p)=0) ∨
        (∀ p q : ℕ, p.Prime → q.Prime → (2*k).Coprime p → (2*k).Coprime q →
          p%(2*k)=r → q%(2*k)=r → b (k*p)=0 → b (k*q)=0 → p=q)) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ e : ℕ, (b (p^(e+1)):ZMod p)=2^e) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ e : ℕ, b (p^e) ≠ 0) ∧
    (∀ p : ℕ, p.Prime → (b (49*p)=0 ↔ p=2 ∨ p=3 ∨ p%98=53)) ∧
    (∀ N : ℕ, ∃ n : ℕ, N < n ∧ Odd n ∧ b n=0) ∧
    ((type_of% @OMA.S_oeis_a345053.main) ↔ (∀ n : ℕ, 0 < n →
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p^2 ∣ n) →
      (∀ (p e : ℕ), p.Prime → p ≠ 2 → n ≠ p^e) → b n=0 → ((∃ i : ℕ, n=2^i) ∨ (∃ i p : ℕ, p.Prime ∧ n=2^i*p) ∨
      (∃ i p q : ℕ, p.Prime ∧ q.Prime ∧ n=2^i*p*q) ∨ (∃ p : ℕ, p.Prime ∧ n=7^2*p))) ∧ (∀ k r : ℕ, 0 < k → ¬((∃ i : ℕ, k=2^i) ∨ (∃ i q : ℕ, q.Prime ∧ k=2^i*q) ∨ k=49) →
      r < 2*k → r.Coprime (2*k) → ∃ U V : ℤ,
        (∀ p : ℕ, p.Prime → (2*k).Coprime p → p%(2*k)=r → b (k*p)=U*p+V) ∧
        (U=0 → V ≠ 0) ∧
        (∀ p : ℕ, U ≠ 0 → (p:ℤ)=(-V)/U → p.Prime → (2*k).Coprime p →
          p%(2*k)=r → U*p+V ≠ 0))) := by
  let cand (p t : ℕ) : ℕ := (t/2+1)*p - (1-t%2)

  have ceven (p j : ℕ) : cand p (2*j) = (j+1)*p-1 := by simp [cand]

  have codd (p j : ℕ) : cand p (2*j+1) = (j+1)*p := by
    have q : (2*j+1)/2=j := by omega
    have r : (2*j+1)%2=1 := by omega
    simp [cand,q,r]

  have cpos {p : ℕ} (hp : 2 ≤ p) (t : ℕ) : 0 < cand p t := by
    have : p ≤ (t/2+1)*p := Nat.le_mul_of_pos_left p (by omega)
    dsimp only [cand]; omega

  have cstrict {p : ℕ} (hp : 2 ≤ p) : StrictMono (cand p) := by
    apply strictMono_nat_of_lt_succ
    intro t; rcases Nat.even_or_odd t with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [← two_mul,ceven,codd]
      have : 0 < (j+1)*p := Nat.mul_pos (by omega) (by omega)
      omega
    · rw [codd,show 2*j+1+1=2*(j+1) by omega,ceven]
      simp only [Nat.add_mul,one_mul]; omega

  have cdiv {p : ℕ} (hp : 2 ≤ p) (t : ℕ) : p ∣ cand p t * (cand p t+1) := by
    rcases Nat.even_or_odd t with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [← two_mul,ceven]
      have : 0 < (j+1)*p := Nat.mul_pos (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ (j+1)*p)]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    · rw [codd]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

  have codes {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m*(m+1)) :
      ∃ t, cand p t=m := by
    rcases hp.dvd_mul.mp hd with ⟨j,h⟩ | ⟨j,h⟩
    · cases j with
      | zero => simp at h; omega
      | succ j => exact ⟨2*j+1,by rw [codd,h,Nat.mul_comm]⟩
    · cases j with
      | zero => simp at h
      | succ j =>
        refine ⟨2*j,?_⟩
        rw [ceven,Nat.mul_comm]; omega

  let pred (k p t : ℕ) : Prop := 2*k ∣ cand p t*(cand p t+1)

  have pred_change {k p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : p ≡ q [MOD 2*k]) (t : ℕ) :
      pred k p t ↔ pred k q t := by
    have h1 : 1-t%2 ≤ (t/2+1)*p := by
      have := Nat.le_mul_of_pos_left p (by omega : 0<t/2+1); omega
    have h2 : 1-t%2 ≤ (t/2+1)*q := by
      have := Nat.le_mul_of_pos_left q (by omega : 0<t/2+1); omega
    have cc : cand p t ≡ cand q t [MOD 2*k] := Nat.ModEq.sub_right h1 h2 (h.mul_left _)
    exact (cc.mul (cc.add_right 1)).dvd_iff dvd_rfl

  have pred_exists {k q : ℕ} (hk : 0 < k) (hq : 2 ≤ q) : ∃ t, pred k q t := by
    refine ⟨2*(2*k-1),?_⟩
    dsimp only [pred]; rw [ceven,Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]
    have pos : 0 < 2*k*q := by positivity
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k*q)]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

  have triangular (m n : ℕ) : n ∣ m*(m+1)/2 ↔ 2*n ∣ m*(m+1) := by
    exact Nat.dvd_div_iff_mul_dvd (Nat.two_dvd_mul_add_one m)

  have value_from_code {k p r t : ℕ} (hk : 0 < k) (hp : p.Prime)
      (hcop : (2*k).Coprime p) (hr : 2 ≤ r) (modr : p ≡ r [MOD 2*k])
      (good : pred k r t) (first : ∀ j < t, ¬pred k r j) : a (k*p)=cand p t := by
    have eqn (j : ℕ) := pred_change hp.two_le hr modr j
    have gcd := hcop.mul_dvd_of_dvd_of_dvd ((eqn t).mpr good) (cdiv hp.two_le t)
    have inSet : cand p t ∈ {m : ℕ | 0 < m ∧ k*p ∣ m*(m+1)/2} :=
      ⟨cpos hp.two_le _,(triangular _ _).mpr (by simpa [Nat.mul_assoc] using gcd)⟩
    unfold a; apply le_antisymm (Nat.sInf_le inSet)
    apply le_csInf ⟨_,inSet⟩;intro m hm
    have both := (triangular _ _).mp hm.2
    have pd : p ∣ m*(m+1) := dvd_trans (by exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _) both
    obtain ⟨j,rfl⟩ := codes hp hm.1 pd
    apply (cstrict hp.two_le).monotone
    by_contra! bad
    apply first j bad
    apply (eqn j).mp
    exact dvd_trans (by rw [← Nat.mul_assoc]; exact dvd_mul_right _ _) both

  have affine_a (k r : ℕ) (hk : 0 < k) : ∃ u v : ℕ, 0 < u ∧ v ≤ 1 ∧
      ∀ p : ℕ, p.Prime → (2*k).Coprime p → p % (2*k)=r →
        a (k*p)=u*p-v := by
    let q := r+2*k
    have hq : 2 ≤ q := by dsimp [q]; omega
    have ex := pred_exists hk hq
    classical
    let t := Nat.find ex
    refine ⟨t/2+1,1-t%2,by omega,by omega,?_⟩
    intro p hp hc hr
    have hm : p ≡ q [MOD 2*k] := by
      unfold Nat.ModEq;dsimp [q];rw [Nat.add_mod_right]
      have hb := Nat.mod_lt p (by omega : 0<2*k)
      rw [Nat.mod_eq_of_lt (by omega : r < 2*k)]
      exact hr
    exact value_from_code hk hp hc hq hm (Nat.find_spec ex) (fun j hj => Nat.find_min ex hj)

  have aone : a 1=1 := by
    have ht : 1 ∈ {m : ℕ | 0 < m ∧ 1 ∣ m*(m+1)/2} := by decide
    exact le_antisymm (Nat.sInf_le ht) (le_csInf ⟨_,ht⟩ fun _ hm => hm.1)

  have bore (n : ℕ) (h : 1 < n) : b n = -(∑ d ∈ n.properDivisors, b d * (a (n/d) : ℤ)) := by
    rw [b.eq_1,dif_neg (not_le.mpr h)]
    rw [sum_attach _ (fun d => b d * (a (n/d):ℤ))]

  have conv_zero (n : ℕ) (h : 1 < n) :
      (∑ d ∈ n.divisors, b d * (a (n/d):ℤ)) = 0 := by
    rw [← Nat.cons_self_properDivisors (by omega : n ≠ 0),sum_cons,Nat.div_self (by omega),aone]
    simp only [Nat.cast_one,mul_one]
    exact eq_neg_iff_add_eq_zero.mp (bore n h)

  have sum_mul_prime {k p : ℕ} (hp : p.Prime) (hc : k.Coprime p) (f : ℕ → ℤ) :
      ∑ d ∈ (k*p).divisors, f d = ∑ d ∈ k.divisors, (f d+f (d*p)) := by
    rw [hc.divisors_mul,sum_map]
    change (∑ z ∈ (k.divisors ×ˢ p.divisors).attach, f (z.val.1*z.val.2))=_
    rw [sum_attach _ (fun z : ℕ×ℕ => f (z.1*z.2)),sum_product,hp.divisors]
    simp [Ne.symm hp.ne_one]

  have lifted_inverse {k p : ℕ} (hk : 0 < k) (hp : p.Prime) (hc : k.Coprime p) :
      b (k*p) =
        -(∑ d ∈ k.divisors, b d * (a ((k/d)*p) : ℤ)) -
        ∑ d ∈ k.properDivisors, b (d*p) * (a (k/d) : ℤ) := by
    have hkp : 1 < k*p := by nlinarith [hp.two_le]
    have zero := conv_zero _ hkp
    rw [sum_mul_prime hp hc] at zero
    have shift : ∀ d ∈ k.divisors, k*p/d = (k/d)*p := by
      intro d hd
      rw [mul_comm k p,Nat.mul_div_assoc _ (Nat.mem_divisors.mp hd).1,Nat.mul_comm]
    calc
      b (k*p) = b (k*p) + (∑ d ∈ k.properDivisors, b (d*p)*(a (k/d):ℤ))
            - (∑ d ∈ k.properDivisors, b (d*p)*(a (k/d):ℤ)) := by ring
      _ = (∑ d ∈ k.divisors, b (d*p)*(a (k/d):ℤ))
            - (∑ d ∈ k.properDivisors, b (d*p)*(a (k/d):ℤ)) := by
          congr 1
          rw [← Nat.cons_self_properDivisors (by omega : k ≠ 0),sum_cons,Nat.div_self hk,aone]
          simp
      _ = _ := by
          congr 1
          apply eq_neg_iff_add_eq_zero.mpr
          rw [← sum_add_distrib]
          calc
            _ = ∑ d ∈ k.divisors, (b d*(a (k*p/d):ℤ) + b (d*p)*(a (k*p/(d*p)):ℤ)) := by
              apply sum_congr rfl
              intro d hd
              rw [shift d hd,Nat.mul_div_mul_right _ _ hp.pos,add_comm]
            _ = 0 := zero

  have affine_b (k : ℕ) (hk : 0 < k) (r : ℕ) : ∃ U V : ℤ,
      ∀ p : ℕ, p.Prime → (2*k).Coprime p → p%(2*k)=r →
        b (k*p)=U*(p:ℤ)+V := by
    induction k using Nat.strong_induction_on generalizing r with
    | h k ih =>
      classical
      have lowerA : ∀ d ∈ k.divisors, ∃ U V : ℤ, ∀ p : ℕ, p.Prime →
          (2*k).Coprime p → p%(2*k)=r → (a ((k/d)*p):ℤ)=U*p+V := by
        intro d hd
        have hdiv := (Nat.mem_divisors.mp hd).1
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        have epos : 0 < k/d := Nat.div_pos (Nat.le_of_dvd hk hdiv) hd0
        have edvd : 2*(k/d) ∣ 2*k := Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd hdiv)
        obtain ⟨u,v,hu,hv,hA⟩ := affine_a (k/d) (r%(2*(k/d))) epos
        refine ⟨u,-(v:ℤ),fun p hp hc hr => ?_⟩
        have rr : p % (2*(k/d)) = r % (2*(k/d)) := by
          rw [← hr,Nat.mod_mod_of_dvd _ edvd]
        rw [hA p hp (hc.coprime_dvd_left edvd) rr,Nat.cast_sub (by nlinarith [hp.two_le])]
        push_cast;ring
      have lowerB : ∀ d ∈ k.properDivisors, ∃ U V : ℤ, ∀ p : ℕ, p.Prime →
          (2*k).Coprime p → p%(2*k)=r → b (d*p)=U*p+V := by
        intro d hd
        obtain ⟨hdiv,hlt⟩ := Nat.mem_properDivisors.mp hd
        have edvd := Nat.mul_dvd_mul_left 2 hdiv
        obtain ⟨u,v,hB⟩ := ih d hlt (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hdiv,hk.ne'⟩)) (r%(2*d))
        refine ⟨u,v,fun p hp hc hr => hB p hp (hc.coprime_dvd_left edvd) ?_⟩
        rw [← hr,Nat.mod_mod_of_dvd _ edvd]
      choose! u v hA using lowerA
      choose! w z hB using lowerB
      refine ⟨-(∑ d ∈ k.divisors, b d * u d) - ∑ d ∈ k.properDivisors, w d * (a (k/d):ℤ),
        -(∑ d ∈ k.divisors, b d * v d) - ∑ d ∈ k.properDivisors, z d * (a (k/d):ℤ),?_⟩
      intro p hp hc hr
      rw [lifted_inverse hk hp (hc.coprime_dvd_left (dvd_mul_left _ _))]
      have aSum : (∑ d ∈ k.divisors, b d * (a ((k/d)*p):ℤ)) =
          (∑ d ∈ k.divisors, b d*u d)*p + ∑ d ∈ k.divisors, b d*v d := by
        rw [sum_mul,← sum_add_distrib];apply sum_congr rfl
        intro d hd;rw [hA d hd p hp hc hr];ring
      have bSum : (∑ d ∈ k.properDivisors, b (d*p)*(a (k/d):ℤ)) =
          (∑ d ∈ k.properDivisors, w d*(a (k/d):ℤ))*p +
          ∑ d ∈ k.properDivisors, z d*(a (k/d):ℤ) := by
        rw [sum_mul,← sum_add_distrib];apply sum_congr rfl
        intro d hd;rw [hB d hd p hp hc hr];ring
      rw [aSum,bSum];ring

  have fiber_rigidity {k r : ℕ} (hk : 0 < k) :
      (∀ p : ℕ, p.Prime → (2*k).Coprime p → p%(2*k)=r → b (k*p)=0) ∨
      (∀ p q : ℕ, p.Prime → q.Prime → (2*k).Coprime p → (2*k).Coprime q →
        p%(2*k)=r → q%(2*k)=r → b (k*p)=0 → b (k*q)=0 → p=q) := by
    obtain ⟨U,V,hA⟩ := affine_b k hk r
    by_cases both : U=0 ∧ V=0
    · left; intro p hp hc hr; simp [hA p hp hc hr,both.1,both.2]
    right
    intro p q hp hq cp cq rp rq zp zq
    rw [hA p hp cp rp] at zp
    rw [hA q hq cq rq] at zq
    have vanish : U*((p:ℤ)-q)=0 := by linear_combination zp-zq
    rcases mul_eq_zero.mp vanish with hu | he
    · exact (both ⟨hu,by simpa [hu] using zp⟩).elim
    · exact_mod_cast sub_eq_zero.mp he

  have a_power {p e : ℕ} (hp : p.Prime) (ho : p ≠ 2) (he : 0 < e) : a (p^e)=p^e-1 := by
    let N := p^e
    have hN : 1 < N := Nat.one_lt_pow he.ne' hp.one_lt
    have oddN : Odd N := (hp.odd_of_ne_two ho).pow
    have h1 : N-1+1=N := by omega
    have valid : N-1 ∈ {m : ℕ | 0 < m ∧ N ∣ m*(m+1)/2} := by
      refine ⟨by omega,(triangular _ _).mpr ?_⟩
      obtain ⟨x,hx⟩ := oddN
      rw [h1,show N-1=2*x by omega]
      exact ⟨x,by ring⟩
    apply le_antisymm (Nat.sInf_le valid)
    apply le_csInf ⟨_,valid⟩
    intro m hm
    have divall : N ∣ m*(m+1) :=
      dvd_trans (dvd_mul_left _ _) ((triangular _ _).mp hm.2)
    by_cases hpm : p ∣ m
    · have cop : p.Coprime (m+1) := hp.coprime_iff_not_dvd.mpr (by
          intro hbad
          have := Nat.dvd_sub hbad hpm
          simp [hp.not_dvd_one] at this)
      have hd := (cop.pow_left e).dvd_of_dvd_mul_right divall
      have := Nat.le_of_dvd hm.1 hd
      omega
    · have cop := hp.coprime_iff_not_dvd.mpr hpm
      have hd := (cop.pow_left e).dvd_of_dvd_mul_left divall
      have := Nat.le_of_dvd (by omega : 0 < m+1) hd
      omega

  have b_one : b 1=1 := by rw [b.eq_1];decide

  have bp_sum {p : ℕ} (hp : p.Prime) (ho : p≠2) (e : ℕ) (he : 0<e) :
      (b (p^e):ZMod p)=∑ j ∈ range e, (b (p^j):ZMod p) := by
    have gt := Nat.one_lt_pow he.ne' hp.one_lt
    have raw := bore (p^e) gt
    rw [Nat.properDivisors_prime_pow hp,sum_map] at raw
    simp only [Function.Embedding.coeFn_mk] at raw
    rw [raw]
    push_cast
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have lt := mem_range.mp hj
    rw [Nat.pow_div lt.le hp.pos,a_power hp ho (by omega)]
    rw [Nat.cast_sub (show 1 ≤ p^(e-j) from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))]
    push_cast
    simp [zero_pow (by omega : e-j ≠ 0)]

  have bp_mod {p : ℕ} (hp : p.Prime) (ho : p≠2) (e : ℕ) :
      (b (p^(e+1)):ZMod p) = 2^e := by
    induction e with
    | zero => rw [bp_sum hp ho 1 (by decide)]; simp [b_one]
    | succ e ih =>
      rw [bp_sum hp ho (e+1+1) (by omega),sum_range_succ,← bp_sum hp ho (e+1) (by omega),ih,pow_succ]
      ring

  have prime_power_nonzero {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (e : ℕ) : b (p^e) ≠ 0 := by
    cases e with
    | zero => simp [b_one]
    | succ e =>
      have hfact : Fact p.Prime := ⟨hp⟩
      have hpgt : 2 < p := by have := hp.two_le; omega
      have hn : (2:ZMod p)≠0 := by
        change ((2:ℕ):ZMod p) ≠ 0
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun h => (Nat.not_le_of_gt hpgt) (Nat.le_of_dvd (by decide) h)
      intro hz
      have hm := bp_mod hp ho e
      rw [hz,Int.cast_zero] at hm
      exact (pow_ne_zero e hn) hm.symm

  have atrial (n m : ℕ) (hm : 0 < m) (hit : n ∣ m*(m+1)/2)
      (earlier : ∀ i : Fin m, 0 < i.val → ¬n ∣ i.val*(i.val+1)/2) : a n=m := by
    have valid : m ∈ {x : ℕ | 0 < x ∧ n ∣ x*(x+1)/2} := ⟨hm,hit⟩
    refine le_antisymm (Nat.sInf_le valid) (le_csInf ⟨_,valid⟩ ?_)
    intro x hx
    by_contra! h
    exact earlier ⟨x,h⟩ hx.1 hx.2

  have fixed_values : a 7=6 ∧ a 49=48 ∧ b 7 = -6 ∧ b 49 = -12 ∧ b 98=0 := by
    have a2 : a 2 = 3 := atrial 2 3 (by decide) (by decide) (by decide +kernel)
    have a7 : a 7 = 6 := atrial 7 6 (by decide) (by decide) (by decide +kernel)
    have a14 : a 14 = 7 := atrial 14 7 (by decide) (by decide) (by decide +kernel)
    have a49 : a 49 = 48 := atrial 49 48 (by decide) (by decide) (by decide +kernel)
    have a98 : a 98 = 48 := atrial 98 48 (by decide) (by decide) (by decide +kernel)
    have b2 : b 2 = -3 := by
      rw [bore 2 (by decide),show (2:ℕ).properDivisors={1} by decide]
      norm_num [b_one,aone,a2]
    have b7 : b 7 = -6 := by
      rw [bore 7 (by decide),show (7:ℕ).properDivisors={1} by decide]
      norm_num [b_one,aone,a2,a7,b2]
    have b14 : b 14 = 29 := by
      rw [bore 14 (by decide),show (14:ℕ).properDivisors={1,2,7} by decide]
      norm_num [b_one,aone,a2,a7,a14,b2,b7]
    have b49 : b 49 = -12 := by
      rw [bore 49 (by decide),show (49:ℕ).properDivisors={1,7} by decide]
      norm_num [b_one,aone,a2,a7,a14,a49,b2,b7,b14]
    have b98 : b 98 = 0 := by
      rw [bore 98 (by decide),show (98:ℕ).properDivisors={1,2,7,14,49} by decide]
      norm_num [b_one,aone,a2,a7,a14,a49,a98,b2,b7,b14,b49]
    exact ⟨a7,a49,b7,b49,b98⟩

  have a_oddprime {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) : a p=p-1 := by
    simpa using a_power (e:=1) hp ho (by decide)

  have bprime {p : ℕ} (hp : p.Prime) : b p = -(a p : ℤ) := by
    rw [bore p hp.one_lt,hp.properDivisors];simp [b_one]

  have formula49 {p : ℕ} (hp : p.Prime) (h7 : p ≠ 7) :
      b (49*p) = -(a (49*p):ℤ)+12*(a (7*p):ℤ)-12*(a p:ℤ) := by
    have cop : Nat.Coprime 7 p := (Nat.coprime_primes (by decide) hp).mpr (Ne.symm h7)
    have sq : Nat.Coprime 49 p := by simpa using cop.pow_left 2
    obtain ⟨a7,a49,b7,b49,_⟩ := fixed_values
    have seven := lifted_inverse (by decide : 0 < 7) hp cop
    rw [show (7:ℕ).divisors={1,7} by decide,show (7:ℕ).properDivisors={1} by decide] at seven
    norm_num [b_one,bprime hp,a7,b7] at seven
    rw [lifted_inverse (by decide : 0 < 49) hp sq,
      show (49:ℕ).divisors={1,7,49} by decide,show (49:ℕ).properDivisors={1,7} by decide]
    norm_num [b_one,bprime hp,a7,a49,b7,b49,seven]; ring

  let table7 (r : ℕ) : ℕ :=
    ([0,0,5,3,2,4,1,0,0,5,3,2,4,1,
      0,0,5,3,2,4,1,0,0,5,3,2,4,1,
      0,0,5,3,2,4,1,0,0,5,3,2,4,1,
      0,0,5,3,2,4,1,0,0,5,3,2,4,1,
      0,0,5,3,2,4,1,0,0,5,3,2,4,1,
      0,0,5,3,2,4,1,0,0,5,3,2,4,1,
      0,0,5,3,2,4,1,0,0,5,3,2,4,1] : List ℕ)[r]?.getD 0

  let table49 (r : ℕ) : ℕ :=
    ([0,0,47,31,23,18,15,12,11,20,8,16,7,29,
      12,25,5,45,37,35,43,12,39,33,3,2,32,38,
      12,42,34,36,44,4,24,12,28,6,17,9,21,10,
      12,14,19,22,30,46,1,0,0,47,31,23,18,15,
      12,11,20,8,16,7,29,12,25,5,45,37,35,43,
      12,39,33,3,2,32,38,12,42,34,36,44,4,24,
      12,28,6,17,9,21,10,12,14,19,22,30,46,1] : List ℕ)[r]?.getD 0

  let slope (r : ℕ) : ℤ :=
    -(((table49 r/2+1 : ℕ):ℤ)) +12*((table7 r/2+1:ℕ):ℤ)-12

  let constant (r : ℕ) : ℤ :=
    ((1-table49 r%2:ℕ):ℤ)-12*((1-table7 r%2:ℕ):ℤ)+12

  have cast_cand {p : ℕ} (hp : p.Prime) (t : ℕ) :
      (cand p t:ℤ)=((t/2+1:ℕ):ℤ)*p-((1-t%2:ℕ):ℤ) := by
    dsimp only [cand]; rw [Nat.cast_sub (by have := Nat.le_mul_of_pos_left p (by omega : 0<t/2+1); have := hp.two_le; omega)]
    push_cast; rfl

  have explicit49 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h7 : p ≠ 7) :
      b (49*p)=slope (p%98)*p+constant (p%98) := by
    let r := p%98
    have rr : r < 98 := Nat.mod_lt _ (by decide)
    have cop2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2)
    have cop7 : Nat.Coprime 7 p := (Nat.coprime_primes (by decide) hp).mpr (Ne.symm h7)
    have c98 : Nat.Coprime (2*49) p := cop2.mul_left (by simpa using cop7.pow_left 2)
    have c14 := cop2.mul_left cop7
    have mod98 : p ≡ r+98 [MOD 98] := by simp [Nat.ModEq,r]
    have mod14 := Nat.ModEq.of_dvd (by decide : 14 ∣ 98) mod98
    have tableSpec : ∀ i : Fin 98,
        (pred 7 (i.val+98) (table7 i) ∧ ∀ j ∈ range (table7 i), ¬pred 7 (i.val+98) j) ∧
        (pred 49 (i.val+98) (table49 i) ∧ ∀ j ∈ range (table49 i), ¬pred 49 (i.val+98) j) := by
      dsimp only [pred,cand,table7,table49]; decide +kernel
    obtain ⟨hA,hB⟩ := tableSpec ⟨r,rr⟩
    have A := value_from_code (by decide : 0 < 7) hp c14 (by omega : 2 ≤ r+98) mod14 hA.1
      (fun j hj => hA.2 j (mem_range.mpr hj))
    have B := value_from_code (by decide : 0 < 49) hp c98 (by omega : 2 ≤ r+98) mod98 hB.1
      (fun j hj => hB.2 j (mem_range.mpr hj))
    rw [formula49 hp h7,A,B,cast_cand hp,cast_cand hp,a_oddprime hp h2,Nat.cast_sub (show 1 ≤ p by have := hp.two_le; omega)]
    change _ = slope r*p+constant r
    dsimp only [slope,constant]
    simp only [Nat.cast_one]
    ring

  have forty_nine (p : ℕ) (hp : p.Prime) :
      b (49*p)=0 ↔ p=2 ∨ p=3 ∨ p%98=53 := by
    by_cases h2 : p=2
    · subst p; exact iff_of_true fixed_values.2.2.2.2 (by simp)
    by_cases h7 : p=7
    · subst p
      have hn := prime_power_nonzero (show Nat.Prime 7 by decide) (by decide) 3
      simpa using hn
    rw [explicit49 hp h2 h7]
    let r := p%98
    have oddr : r%2=1 := by have := hp.eq_two_or_odd.resolve_left h2;dsimp [r];omega
    have rr : r < 98 := Nat.mod_lt _ (by decide)
    have cert : ∀ i : Fin 98, i.val%2=1 →
        (((slope i=0 ∧ constant i=0) ↔ i.val=53) ∧ (constant i).natAbs ≤ 13) := by dsimp only [slope,constant,table7,table49]; decide +kernel
    obtain ⟨eqs,bound⟩ := cert ⟨r,rr⟩ oddr
    change slope r*(p:ℤ)+constant r=0 ↔ _
    by_cases tiny : p ≤ 13
    · have chk : ∀ i : Fin 14, i.val.Prime → i.val ≠ 2 → i.val ≠ 7 →
          (slope (i.val%98)*(i.val:ℤ)+constant (i.val%98)=0 ↔ i.val=2 ∨ i.val=3 ∨ i.val%98=53) := by dsimp only [slope,constant,table7,table49]; decide +kernel
      exact chk ⟨p,by omega⟩ hp h2 h7
    constructor
    · intro hz
      have ha : slope r*(p:ℤ) = -constant r := by linarith
      have hb := congrArg Int.natAbs ha
      simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at hb
      have uz : slope r=0 := by
        by_contra h
        have pos : 0 < (slope r).natAbs := Int.natAbs_pos.mpr h
        have l := Nat.le_mul_of_pos_left p pos
        exact tiny (l.trans (hb.le.trans bound))
      exact Or.inr (Or.inr (eqs.mp ⟨uz,by simpa [uz] using hz⟩))
    · rintro (hp2 | hp3 | hmod)
      · contradiction
      · omega
      · obtain ⟨h,c⟩ := eqs.mpr hmod
        simp [h,c]

  have infinitely_many_odd_zeros : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Odd n ∧ b n=0 := by
    intro N
    obtain ⟨p,hn,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq N (q:=98) (a:=53) (by decide) (by decide)
    have r : p%98=53 := hmod
    refine ⟨49*p,by omega,?_,(forty_nine p hp).mpr (Or.inr (Or.inr r))⟩
    exact (by decide : Odd 49).mul (hp.odd_of_ne_two (by omega))

  let shapes (n : ℕ) : Prop :=
    (∃ i : ℕ, n=2^i) ∨ (∃ i p : ℕ, p.Prime ∧ n=2^i*p) ∨
    (∃ i p q : ℕ, p.Prime ∧ q.Prime ∧ n=2^i*p*q) ∨ (∃ p : ℕ, p.Prime ∧ n=7^2*p)

  let good_cofactor (k : ℕ) : Prop :=
    (∃ i : ℕ, k=2^i) ∨ (∃ i q : ℕ, q.Prime ∧ k=2^i*q) ∨ k=49

  have cofactor_iff {k p : ℕ} (hp : p.Prime) (hc : (2*k).Coprime p) :
      shapes (k*p) ↔ good_cofactor k := by
    have hnp := hp.coprime_iff_not_dvd.mp hc.coprime_mul_left.symm
    have hn2 := hp.coprime_iff_not_dvd.mp hc.coprime_mul_right.symm
    have hpow (i : ℕ) : ¬p ∣ 2^i := fun h => hn2 (hp.dvd_of_dvd_pow h)
    have selfd : p ∣ k*p := dvd_mul_left _ _
    constructor
    · rintro (⟨i,h⟩ | ⟨i,q,hq,h⟩ | ⟨i,q,s,hq,hs,h⟩ | ⟨q,hq,h⟩)
      · exact (hpow i (h ▸ selfd)).elim
      · have hd := (hp.dvd_mul.mp (h ▸ selfd)).resolve_left (hpow i)
        have eq := (Nat.dvd_prime hq).mp hd
        rcases eq with hp1 | rfl
        · exact (hp.ne_one hp1).elim
        · exact Or.inl ⟨i,Nat.eq_of_mul_eq_mul_right hp.pos h⟩
      · rcases hp.dvd_mul.mp (h ▸ selfd) with hd | hd
        · have hd' := (hp.dvd_mul.mp hd).resolve_left (hpow i)
          rcases (Nat.dvd_prime hq).mp hd' with hp1 | rfl
          · exact (hp.ne_one hp1).elim
          · exact Or.inr (Or.inl ⟨i,s,hs,Nat.eq_of_mul_eq_mul_right hp.pos (by simpa [mul_assoc,mul_left_comm,mul_comm] using h)⟩)
        · rcases (Nat.dvd_prime hs).mp hd with hp1 | rfl
          · exact (hp.ne_one hp1).elim
          · exact Or.inr (Or.inl ⟨i,q,hq,Nat.eq_of_mul_eq_mul_right hp.pos h⟩)
      · rcases hp.dvd_mul.mp (h ▸ selfd) with hd | hd
        · have d7 := hp.dvd_of_dvd_pow hd
          rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp d7 with hp1 | eq
          · exact (hp.ne_one hp1).elim
          · subst p
            have eq : k=7*q := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 7) (by nlinarith [h])
            exact (hnp (eq ▸ dvd_mul_right _ _)).elim
        · rcases (Nat.dvd_prime hq).mp hd with hp1 | rfl
          · exact (hp.ne_one hp1).elim
          · exact Or.inr (Or.inr (Nat.eq_of_mul_eq_mul_right hp.pos h))
    · rintro (⟨i,rfl⟩ | ⟨i,q,hq,rfl⟩ | rfl)
      · exact Or.inr (Or.inl ⟨i,p,hp,rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i,q,p,hq,hp,rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨p,hp,rfl⟩))

  let deep : Prop := ∀ n : ℕ, 0 < n →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p^2 ∣ n) →
    (∀ (p e : ℕ), p.Prime → p ≠ 2 → n ≠ p^e) → b n=0 → shapes n

  let root_tests : Prop := ∀ k r : ℕ, 0 < k → ¬good_cofactor k →
    r < 2*k → r.Coprime (2*k) → ∃ U V : ℤ,
      (∀ p : ℕ, p.Prime → (2*k).Coprime p → p%(2*k)=r → b (k*p)=U*p+V) ∧
      (U=0 → V ≠ 0) ∧
      (∀ p : ℕ, U ≠ 0 → (p:ℤ)=(-V)/U → p.Prime → (2*k).Coprime p →
        p%(2*k)=r → U*p+V ≠ 0)

  have root_quotient {U V : ℤ} {p : ℕ} (hn : U ≠ 0) (hz : U*p+V=0) :
      (p:ℤ)=(-V)/U := by
    have h : -V=U*p := by linarith
    rw [h,Int.mul_ediv_cancel_left _ hn]

  have residue_split : (type_of% @OMA.S_oeis_a345053.main) ↔ deep ∧ root_tests := by
    constructor
    · intro h
      refine ⟨fun n hpos _ _ hz => h n hpos hz,?_⟩
      intro k r hk hbad hr hcop
      obtain ⟨U,V,hA⟩ := affine_b k hk r
      refine ⟨U,V,hA,?_,?_⟩
      · intro hu hv
        obtain ⟨p,_,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q:=2*k) (a:=r) (by omega) hcop
        have hcp : (2*k).Coprime p := by
          change Nat.gcd (2*k) p=1
          rw [Nat.gcd_comm,hm.gcd_eq,hcop]
        have hpr : p%(2*k)=r := Eq.trans hm (Nat.mod_eq_of_lt hr)
        have z := hA p hp hcp hpr
        rw [hu,hv,zero_mul,zero_add] at z
        exact hbad ((cofactor_iff hp hcp).mp (h _ (Nat.mul_pos hk hp.pos) z))
      · intro p _ _ hp hcp hrp hz
        exact hbad ((cofactor_iff hp hcp).mp (h _ (Nat.mul_pos hk hp.pos) ((hA p hp hcp hrp).trans hz)))
    · rintro ⟨hD,hR⟩ n hn hz
      by_cases d : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p^2 ∣ n
      · apply hD n hn d _ hz
        intro p e hp h2 eq;subst n
        exact prime_power_nonzero hp h2 e hz
      push Not at d
      obtain ⟨p,hp,h2,hd,hsq⟩ := d
      obtain ⟨k,he⟩ := hd
      rw [mul_comm] at he
      subst n
      have hk : 0 < k := Nat.pos_of_mul_pos_right hn
      have hnp : ¬p ∣ k := by
        rintro ⟨u,rfl⟩;apply hsq;exact ⟨u,by ring⟩
      have hcp : (2*k).Coprime p := ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2)).mul_left (hp.coprime_iff_not_dvd.mpr hnp).symm
      apply (cofactor_iff hp hcp).mpr
      by_contra hbad
      let r := p%(2*k)
      have hr : r < 2*k := Nat.mod_lt _ (by omega)
      have hc : r.Coprime (2*k) := by
        change Nat.gcd (p%(2*k)) (2*k)=1
        rw [← Nat.gcd_rec (2*k) p]
        exact hcp
      obtain ⟨U,V,hA,hzero,hroot⟩ := hR k r hk hbad hr hc
      have eq := (hA p hp hcp rfl).symm.trans hz
      by_cases hu : U=0
      · exact (hzero hu) (by simpa [hu] using eq)
      · exact hroot p hu (root_quotient hu eq) hp hcp rfl eq
  exact ⟨fun k r h => affine_a k r h,
    affine_b,
    fun _ _ => fiber_rigidity,
    fun _ => bp_mod,
    fun _ => prime_power_nonzero,
    forty_nine,
    infinitely_many_odd_zeros,
    residue_split⟩

theorem triangular_prime_slice : ∀ (k r : ℕ), 0 < k → ∃ u v : ℕ, 0 < u ∧ v ≤ 1 ∧
    ∀ p : ℕ, p.Prime → (2*k).Coprime p → p%(2*k)=r → a (k*p)=u*p-v :=
  arithmetic_facts.1

theorem inverse_prime_slice : ∀ k : ℕ, 0 < k → ∀ r : ℕ, ∃ U V : ℤ,
    ∀ p : ℕ, p.Prime → (2*k).Coprime p → p%(2*k)=r → b (k*p)=U*p+V :=
  arithmetic_facts.2.1

theorem zero_slice : ∀ (k r : ℕ), 0 < k → (∀ p : ℕ, p.Prime → (2*k).Coprime p → p%(2*k)=r → b (k*p)=0) ∨
    (∀ p q : ℕ, p.Prime → q.Prime → (2*k).Coprime p → (2*k).Coprime q →
      p%(2*k)=r → q%(2*k)=r → b (k*p)=0 → b (k*q)=0 → p=q) :=
  arithmetic_facts.2.2.1

theorem odd_prime_power_residue : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ e : ℕ, (b (p^(e+1)):ZMod p)=2^e :=
  arithmetic_facts.2.2.2.1

theorem odd_prime_power_nonzero : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ e : ℕ, b (p^e) ≠ 0 :=
  arithmetic_facts.2.2.2.2.1

theorem exceptional_shape : ∀ p : ℕ, p.Prime → (b (49*p)=0 ↔ p=2 ∨ p=3 ∨ p%98=53) :=
  arithmetic_facts.2.2.2.2.2.1

theorem odd_zeros_unbounded : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Odd n ∧ b n=0 :=
  arithmetic_facts.2.2.2.2.2.2.1

theorem reduction_iff : (type_of% @OMA.S_oeis_a345053.main) ↔ (∀ n : ℕ, 0 < n →
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p^2 ∣ n) →
  (∀ (p e : ℕ), p.Prime → p ≠ 2 → n ≠ p^e) → b n=0 → ((∃ i : ℕ, n=2^i) ∨ (∃ i p : ℕ, p.Prime ∧ n=2^i*p) ∨
  (∃ i p q : ℕ, p.Prime ∧ q.Prime ∧ n=2^i*p*q) ∨ (∃ p : ℕ, p.Prime ∧ n=7^2*p))) ∧ (∀ k r : ℕ, 0 < k → ¬((∃ i : ℕ, k=2^i) ∨ (∃ i q : ℕ, q.Prime ∧ k=2^i*q) ∨ k=49) →
  r < 2*k → r.Coprime (2*k) → ∃ U V : ℤ,
    (∀ p : ℕ, p.Prime → (2*k).Coprime p → p%(2*k)=r → b (k*p)=U*p+V) ∧
    (U=0 → V ≠ 0) ∧
    (∀ p : ℕ, U ≠ 0 → (p:ℤ)=(-V)/U → p.Prime → (2*k).Coprime p →
      p%(2*k)=r → U*p+V ≠ 0)) :=
  arithmetic_facts.2.2.2.2.2.2.2

end ParallelA345053

namespace OMA.R_oeis_a345053_R2

open OMA.S_oeis_a345053 ParallelA345053

/-- Remaining zeros with squareful odd part, outside the settled odd prime powers. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p^2 ∣ n) →
    (∀ (p e : ℕ), p.Prime → p ≠ 2 → n ≠ p^e) → b n=0 → ((∃ i : ℕ, n=2^i) ∨ (∃ i p : ℕ, p.Prime ∧ n=2^i*p) ∨
    (∃ i p q : ℕ, p.Prime ∧ q.Prime ∧ n=2^i*p*q) ∨ (∃ p : ℕ, p.Prime ∧ n=7^2*p))

/-- Exclude a whole zero class or its single integer root on inadmissible cofactors. -/
def H2 : Prop :=
  ∀ k r : ℕ, 0 < k → ¬((∃ i : ℕ, k=2^i) ∨ (∃ i q : ℕ, q.Prime ∧ k=2^i*q) ∨ k=49) →
    r < 2*k → r.Coprime (2*k) → ∃ U V : ℤ,
      (∀ p : ℕ, p.Prime → (2*k).Coprime p → p%(2*k)=r → b (k*p)=U*p+V) ∧
      (U=0 → V ≠ 0) ∧
      (∀ p : ℕ, U ≠ 0 → (p:ℤ)=(-V)/U → p.Prime → (2*k).Coprime p →
        p%(2*k)=r → U*p+V ≠ 0)

theorem necessary (h : type_of% @OMA.S_oeis_a345053.main) : H1 ∧ H2 :=
  reduction_iff.mp h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345053.main :=
  fun h1 h2 => reduction_iff.mpr ⟨h1,h2⟩

end OMA.R_oeis_a345053_R2
