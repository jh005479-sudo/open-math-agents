import OMAStatements.S_oeis_a274260
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal divergence for primes with a unique forbidden closepacking residue

R. Michael Perry's greedy sequence starts at zero. Its next term is the least
larger offset that still leaves one residue missing modulo every prime.
Perry asked whether the entire sequence omits exactly one residue modulo each
prime. He called the first prefix realizing all other residues the exhaustion
number of that prime. See OEIS A135311, A274260 and A274261, and R. Michael
Perry, "A Number Sequence Relating to the Closepacking of Primes" (1982),
https://oeis.org/A274260/a274260.pdf. The registered statement credits
@Alienchisel.

Write E for the primes having exactly one permanently missing residue, and
C(X) for the number of offsets smaller than X. We prove unconditionally that
the sum of the reciprocals of primes in E diverges. Given any finite set F
of exhausted primes, another finite set disjoint from F contributes at least
one half to that reciprocal sum. Finite exhaustion is equivalent to the
existence of a prefix meeting p-1 residue classes.

Every skipped x is blocked by some prime p. Adding x to its preceding prefix
would fill every residue modulo p. This makes x mod p the unique global hole
and gives p at most one more than the number of preceding offsets. To see
C(X) has density zero, choose finitely many prime moduli and translate their
missing residues to zero using the Chinese remainder theorem. In each full
period at most the totient of the product survives. The divergent reciprocal
sum of all primes makes the surviving proportion arbitrarily small.

Let M be the product of the primes in F. Multiples Mt with t< T avoid every
previously selected forbidden class since zero is an offset. At most C(MT)
of these multiples occur. Every remaining multiple has a blocking prime q
outside F with q at most C(MT)+1. It blocks at most T/q+1 choices because
M is coprime to q. The rounding errors contribute at most C(MT)+2. Thus the
new reciprocal mass is at least one half for sufficiently large T.

The two remaining questions are whether all primes eventually have at most
two missing residues, and whether a prefix with exactly two missing residues
always advances to one. Their conjunction is equivalent to Perry's conjecture.
-/

namespace ParallelPerry
open OMA.S_oeis_a274260 Nat Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem closepacking_theorems :
    (∀n:ℕ,0∈greedyOffsets n ∧ IsAdmissible (greedyOffsets n)) ∧
    (∀n:ℕ,(greedyOffsets n).card=n+1) ∧
    (∀p:ℕ,p.Prime → ∃r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r)) ∧
    (∀p:ℕ,p.Prime → ((p.Prime ∧ ∃!r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r)) ↔ ∃n:ℕ,((greedyOffsets n).image (fun x:ℕ => x%p)).card+1=p)) ∧
    (∀x X:ℕ,¬(∃n:ℕ,x∈greedyOffsets n) → x< X → ∃p:ℕ,(p.Prime ∧ ∃!r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r)) ∧ ((x%p)< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠(x%p)) ∧ p≤((range (X)).filter (fun y:ℕ => (∃n:ℕ,y∈greedyOffsets n))).card+1) ∧
    (∀K:ℕ,∃D:ℕ,∀X:ℕ,K*((range (X)).filter (fun y:ℕ => (∃n:ℕ,y∈greedyOffsets n))).card≤ X+D) ∧
    (∀F:Finset ℕ,(∀p∈F,(p.Prime ∧ ∃!r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r))) → ∀T:ℕ,∃G:Finset ℕ,(∀q∈G,(q.Prime ∧ ∃!r:ℕ,(r< q ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%q≠r)) ∧ q∉F) ∧ (T:ℝ)≤2*(((range ((∏p∈F,p)*T)).filter (fun y:ℕ => (∃n:ℕ,y∈greedyOffsets n))).card:ℝ)+2+T*(∑q∈G,(1:ℝ)/q)) ∧
    (∀F:Finset ℕ,(∀p∈F,(p.Prime ∧ ∃!r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r))) → ∃G:Finset ℕ,(∀q∈G,(q.Prime ∧ ∃!r:ℕ,(r< q ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%q≠r)) ∧ q∉F) ∧ 1/2≤∑q∈G,(1:ℝ)/q) ∧
    (∀K:ℕ,∃F:Finset ℕ,(∀p∈F,(p.Prime ∧ ∃!r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r))) ∧ (K:ℝ)≤∑p∈F,(1:ℝ)/p) ∧
    (¬Summable (Set.indicator {p:ℕ | (p.Prime ∧ ∃!r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r))} (fun p:ℕ => (1:ℝ)/p))) ∧
    ((type_of% @OMA.S_oeis_a274260.main) ↔ (∀p:ℕ,p.Prime → ∃n:ℕ,p≤((greedyOffsets n).image (fun x:ℕ => x%p)).card+2) ∧ (∀p n:ℕ,p.Prime → ((greedyOffsets n).image (fun x:ℕ => x%p)).card+2=p → ∃m:ℕ,n≤ m ∧ ((greedyOffsets m).image (fun x:ℕ => x%p)).card+1=p)) := by
  classical
  let res (s : Finset ℕ) (p : ℕ) : Finset ℕ := s.image (fun x => x % p)

  have mem_res {s : Finset ℕ} {p r : ℕ} :
      r ∈ res s p ↔ ∃ x ∈ s, x % p = r := Finset.mem_image

  have res_small {s : Finset ℕ} {p : ℕ} (hp : 0< p) :
      res s p ⊆ range p := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := mem_res.mp hr
    exact mem_range.mpr (Nat.mod_lt _ hp)

  have res_le {s : Finset ℕ} {p : ℕ} : (res s p).card ≤ s.card :=
    card_image_le

  have omitted_of_small {s : Finset ℕ} {p : ℕ} (h : s.card< p) :
      ∃r,p> r ∧ ∀x∈s,x%p≠r := by
    classical
    by_contra! hn
    have hs : range p ⊆ res s p := by
      intro r hr
      exact mem_res.mpr (hn r (mem_range.mp hr))
    have hc := card_le_card hs
    rw [card_range] at hc
    have hb := res_le (s:=s) (p:=p)
    omega

  have next_exists {s : Finset ℕ} (h0 : 0∈s) (hs : IsAdmissible s) :
      ∃x:ℕ,(∀y∈s,y< x) ∧ IsAdmissible (insert x s) := by
    classical
    let x := (s.sup id+1) * (s.card+1).factorial
    have high : ∀y∈s,y< x := by
      intro y hy
      have hy' : y≤ s.sup id := le_sup (f:=id) hy
      have hfac := Nat.factorial_pos (s.card+1)
      dsimp [x]
      nlinarith
    refine ⟨x,high,?_⟩
    intro p hp
    by_cases h : p≤ s.card+1
    · obtain ⟨r,hr,ha⟩ := hs p hp
      have hd : p∣x := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) _
      refine ⟨r,hr,?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · rw [Nat.mod_eq_zero_of_dvd hd]
        simpa using ha 0 h0
      · exact ha _ hy
    · exact omitted_of_small (lt_of_le_of_lt (card_insert_le _ _) (by omega))

  have next_spec {s : Finset ℕ} (h0 : 0∈s) (hs : IsAdmissible s) :
      (∀y∈s,y< nextOffset s) ∧ IsAdmissible (insert (nextOffset s) s) := by
    classical
    have he := next_exists h0 hs
    simp only [nextOffset,dif_pos he]
    exact Nat.find_spec he

  have next_min {s : Finset ℕ} {x : ℕ} (hx : (∀y∈s,y< x) ∧ IsAdmissible (insert x s)) :
      nextOffset s≤ x := by
    classical
    have he : ∃x:ℕ,(∀y∈s,y< x) ∧ IsAdmissible (insert x s) := ⟨x,hx⟩
    simp only [nextOffset,dif_pos he]
    exact Nat.find_min' he hx

  have good (n : ℕ) : 0∈greedyOffsets n ∧ IsAdmissible (greedyOffsets n) := by
    induction n with
    | zero =>
      refine ⟨by simp [greedyOffsets],fun p hp => ⟨1,hp.one_lt,?_⟩⟩
      simp [greedyOffsets]
    | succ n ih =>
      exact ⟨mem_insert_of_mem ih.1,(next_spec ih.1 ih.2).2⟩

  have chain : Monotone greedyOffsets :=
    monotone_nat_of_le_succ fun _ => subset_insert _ _

  let val : ℕ → ℕ := fun n => match n with
    | 0 => 0
    | j+1 => nextOffset (greedyOffsets j)

  have last_mem (n : ℕ) : val n∈greedyOffsets n := by
    cases n with
    | zero => exact (good 0).1
    | succ n => exact mem_insert_self _ _

  have last_bound {n x : ℕ} (h : x∈greedyOffsets n) : x≤ val n := by
    cases n with
    | zero =>
      have e : x=0 := by simpa [greedyOffsets] using h
      simp [e,val]
    | succ n =>
      rcases mem_insert.mp h with he|he
      · exact he.le
      · exact ((next_spec (good n).1 (good n).2).1 _ he).le

  have growing : StrictMono val := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (next_spec (good n).1 (good n).2).1 _ (last_mem n)

  have prefix_size (n : ℕ) : (greedyOffsets n).card=n+1 := by
    induction n with
    | zero => simp [greedyOffsets]
    | succ n ih =>
      have hf : nextOffset (greedyOffsets n)∉greedyOffsets n := by
        intro h
        exact Nat.lt_irrefl _ ((next_spec (good n).1 (good n).2).1 _ h)
      simp [greedyOffsets,card_insert_of_notMem hf,ih]

  let present (x : ℕ) : Prop := ∃n,x∈greedyOffsets n

  let missing (p r : ℕ) : Prop := r< p ∧ ∀n,∀x∈greedyOffsets n,x%p≠r

  let exhausted (p : ℕ) : Prop := p.Prime ∧ ∃!r,missing p r

  let count (X : ℕ) : ℕ := by
    classical
    exact ((range X).filter present).card

  have bounded_residues {p : ℕ} (S : Finset ℕ)
      (hs : ∀r∈S,∃n,r∈res (greedyOffsets n) p) :
      ∃n,S⊆res (greedyOffsets n) p := by
    classical
    have mono : ∀{i j : ℕ},i≤ j → res (greedyOffsets i) p⊆res (greedyOffsets j) p := by
      intro i j hij r hr
      obtain ⟨x,hx,he⟩ := mem_res.mp hr
      exact mem_res.mpr ⟨x,chain hij hx,he⟩
    induction S using Finset.induction_on with
    | empty => exact ⟨0,Finset.empty_subset _⟩
    | @insert r S hr ih =>
      obtain ⟨a,ha⟩ := hs r (mem_insert_self _ _)
      obtain ⟨b,hb⟩ := ih (fun u hu => hs u (mem_insert_of_mem hu))
      refine ⟨max a b,Finset.insert_subset_iff.mpr ⟨mono (le_max_left ..) ha,?_⟩⟩
      exact hb.trans (mono (le_max_right ..))

  have visible {p r : ℕ} (hr : r< p) :
      ¬missing p r ↔ ∃n,r∈res (greedyOffsets n) p := by
    classical
    constructor
    · intro h
      by_contra! hn
      apply h
      refine ⟨hr,fun n x hx e => hn n (mem_res.mpr ⟨x,hx,e⟩)⟩
    · rintro ⟨n,hn⟩ hm
      obtain ⟨x,hx,e⟩ := mem_res.mp hn
      exact hm.2 n x hx e

  have global_hole {p : ℕ} (hp : p.Prime) : ∃r,missing p r := by
    classical
    by_contra! hn
    obtain ⟨n,hfull⟩ := bounded_residues (range p)
      (fun r hr => (visible (mem_range.mp hr)).mp (hn r))
    obtain ⟨r,hr,he⟩ := (good n).2 p hp
    obtain ⟨x,hx,eq⟩ := mem_res.mp (hfull (mem_range.mpr hr))
    exact he x hx eq

  have missing_not_mem {p r : ℕ} (h : missing p r) (n : ℕ) :
      r∉res (greedyOffsets n) p := by
    intro hr
    obtain ⟨x,hx,e⟩ := mem_res.mp hr
    exact h.2 n x hx e

  have saturation {p : ℕ} (hp : p.Prime) :
      exhausted p ↔ ∃n,(res (greedyOffsets n) p).card+1=p := by
    classical
    constructor
    · rintro ⟨_,r,hr,hu⟩
      obtain ⟨n,hn⟩ := bounded_residues ((range p).erase r) (fun u h => by
        have hu' := mem_erase.mp h
        exact (visible (mem_range.mp hu'.2)).mp (fun hm => hu'.1 (hu u hm)))
      have eq : res (greedyOffsets n) p=(range p).erase r := by
        apply Subset.antisymm _ hn
        intro u hu'
        exact mem_erase.mpr ⟨fun e => missing_not_mem hr n (e ▸ hu'), res_small hp.pos hu'⟩
      refine ⟨n,?_⟩
      rw [eq,card_erase_of_mem (mem_range.mpr hr.1),card_range]
      have := hp.pos
      omega
    · rintro ⟨n,hn⟩
      obtain ⟨r,hr⟩ := global_hole hp
      have hs : res (greedyOffsets n) p⊆(range p).erase r := by
        intro u hu
        exact mem_erase.mpr ⟨fun e => missing_not_mem hr n (e ▸ hu), res_small hp.pos hu⟩
      have eq := Finset.eq_of_subset_of_card_le hs (by
        rw [card_erase_of_mem (mem_range.mpr hr.1),card_range]
        omega)
      refine ⟨hp,r,hr,fun u hu => ?_⟩
      by_contra h
      apply missing_not_mem hu n
      rw [eq]
      exact mem_erase.mpr ⟨h,mem_range.mpr hu.1⟩

  have prefix_card_lt {p n : ℕ} (hp : p.Prime) :
      (res (greedyOffsets n) p).card< p := by
    obtain ⟨r,hr⟩ := global_hole hp
    have hs : res (greedyOffsets n) p⊆(range p).erase r := by
      intro u hu
      exact mem_erase.mpr ⟨fun e => missing_not_mem hr n (e ▸ hu),res_small hp.pos hu⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem (mem_range.mpr hr.1),card_range] at hc
    have := hp.pos
    omega

  have unique_iff_split :
      (type_of% @OMA.S_oeis_a274260.main) ↔
        (∀p,p.Prime → ∃n,p≤(res (greedyOffsets n) p).card+2) ∧
        (∀p n,p.Prime → (res (greedyOffsets n) p).card+2=p →
          ∃m,n≤ m ∧ (res (greedyOffsets m) p).card+1=p) := by
    classical
    constructor
    · intro h
      constructor
      · intro p hp
        obtain ⟨n,hn⟩ := (saturation hp).mp ⟨hp,h p hp⟩
        exact ⟨n,by omega⟩
      · intro p n hp _
        obtain ⟨j,hj⟩ := (saturation hp).mp ⟨hp,h p hp⟩
        refine ⟨max j n,le_max_right ..,?_⟩
        have hg : res (greedyOffsets j) p⊆res (greedyOffsets (max j n)) p := by
          intro r hr
          obtain ⟨x,hx,e⟩ := mem_res.mp hr
          exact mem_res.mpr ⟨x,chain (le_max_left ..) hx,e⟩
        have hb := card_le_card hg
        have hc := prefix_card_lt (n:=max j n) hp
        omega
    · rintro ⟨h₁,h₂⟩ p hp
      apply ((saturation hp).mpr ?_).2
      obtain ⟨n,hn⟩ := h₁ p hp
      have hlt := prefix_card_lt (n:=n) hp
      by_cases h : (res (greedyOffsets n) p).card+1=p
      · exact ⟨n,h⟩
      · obtain ⟨m,_,hm⟩ := h₂ p n hp (by omega)
        exact ⟨m,hm⟩

  have predecessor {x : ℕ} (hx : ¬present x) :
      ∃n,val n< x ∧ x< val (n+1) := by
    classical
    have he : ∃n,x< val n := ⟨x+1,lt_of_lt_of_le (Nat.lt_succ_self x) (growing.le_apply (x:=x+1))⟩
    let j := Nat.find he
    have hit : x< val j := Nat.find_spec he
    have nz : j≠0 := by
      intro e
      rw [e] at hit
      change x<0 at hit
      omega
    have ej : j-1+1=j := by omega
    refine ⟨j-1,?_,ej ▸ hit⟩
    have lo : ¬x< val (j-1) := Nat.find_min he (by change j-1< j;omega)
    have ne : val (j-1)≠x := by
      intro e
      exact hx ⟨j-1,e ▸ last_mem (j-1)⟩
    omega

  have blocker {x X : ℕ} (hx : ¬present x) (hxX : x< X) :
      ∃p,exhausted p ∧ missing p (x%p) ∧ p≤ count X+1 := by
    classical
    obtain ⟨n,hn,hxnext⟩ := predecessor hx
    have bad : ¬IsAdmissible (insert x (greedyOffsets n)) := by
      intro ha
      have hc := next_min (s:=greedyOffsets n) (x:=x) ⟨fun y hy => lt_of_le_of_lt (last_bound hy) hn,ha⟩
      change x< nextOffset (greedyOffsets n) at hxnext
      omega
    simp only [IsAdmissible] at bad
    push Not at bad
    obtain ⟨p,hp,hfull⟩ := bad
    obtain ⟨r,hr⟩ := global_hole hp
    have force : ∀u,missing p u → x%p=u := by
      intro u hu
      obtain ⟨y,hy,ey⟩ := hfull u hu.1
      rcases mem_insert.mp hy with e|e
      · simpa [e] using ey
      · exact False.elim (hu.2 n y e ey)
    have exc : exhausted p := ⟨hp,r,hr,fun u hu => (force u hu).symm.trans (force r hr)⟩
    refine ⟨p,exc,(force r hr) ▸ hr,?_⟩
    have hs : range p⊆res (insert x (greedyOffsets n)) p := by
      intro u hu
      exact mem_res.mpr (hfull u (mem_range.mp hu))
    have hc := card_le_card hs
    rw [card_range] at hc
    have hb := res_le (s:=insert x (greedyOffsets n)) (p:=p)
    have hi := card_insert_le x (greedyOffsets n)
    have hsub : greedyOffsets n⊆(range X).filter present := by
      intro y hy
      exact mem_filter.mpr ⟨mem_range.mpr ((last_bound hy).trans_lt (hn.trans hxX)),⟨n,hy⟩⟩
    have hcard : (greedyOffsets n).card≤ count X := card_le_card hsub
    omega

  have zero_safe {p : ℕ} : ¬missing p 0 := by
    intro h
    exact h.2 0 0 (good 0).1 (Nat.zero_mod _)

  have multiples_cover (F : Finset ℕ) (_hf : ∀p∈F,exhausted p) :
      ∀ t X : ℕ,(∏p∈F,p)*t< X → ¬present ((∏p∈F,p)*t) →
        ∃q,exhausted q ∧ q∉F ∧ missing q (((∏p∈F,p)*t)%q) ∧ q≤ count X+1 := by
    intro t X ht h
    obtain ⟨q,hq,hm,hb⟩ := blocker h ht
    refine ⟨q,hq,?_,hm,hb⟩
    intro hi
    have hd : q∣(∏p∈F,p)*t := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun p:ℕ => p) hi) _
    exact zero_safe (Nat.mod_eq_zero_of_dvd hd ▸ hm)

  have big_prime_sum (K : ℕ) :
      ∃F : Finset ℕ,(∀p∈F,p.Prime) ∧ (K:ℝ)≤∑p∈F,(1:ℝ)/p := by
    classical
    by_contra! hn
    apply not_summable_one_div_on_primes
    apply summable_of_sum_le (c:=(K:ℝ))
    · intro n
      exact Set.indicator_nonneg (fun p _ => by positivity) _
    · intro s
      let F := s.filter Nat.Prime
      have hb := hn F (fun p hp => (mem_filter.mp hp).2)
      have eq : ∑p∈s,Set.indicator {p:ℕ|p.Prime} (fun q:ℕ => (1:ℝ)/q) p =
          ∑p∈F,(1:ℝ)/p := by
        simp only [Set.indicator_apply,Set.mem_ofPred_eq,F,Finset.sum_filter]
      exact eq.trans_le hb.le

  have product_ratio (F : Finset ℕ) (hf : ∀p∈F,p.Prime) :
      (1+∑p∈F,(1:ℝ)/p)*((∏p∈F,p).totient:ℝ)≤(∏p∈F,p:ℕ) := by
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | @insert p S hn ih =>
      have hp := hf p (mem_insert_self ..)
      have hs : ∀q∈S,q.Prime := fun q hq => hf q (mem_insert_of_mem hq)
      have cop : p.Coprime (∏q∈S,q) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun e => hn (e ▸ hq)))
      have prev := ih hs
      rw [Finset.sum_insert hn,Finset.prod_insert hn,Nat.totient_mul cop,Nat.totient_prime hp]
      push_cast
      have hp1 := hp.one_lt
      have ppos : (0:ℝ)< p := by positivity
      have ppred : ((p-1:ℕ):ℝ)=(p:ℝ)-1 := by
        rw [Nat.cast_sub (by omega : 1≤ p)]
        norm_num
      rw [ppred]
      have hspos : (0:ℝ)≤∑q∈S,(1:ℝ)/q := Finset.sum_nonneg (fun q _ => by positivity)
      have hinv := one_div_nonneg.mpr ppos.le
      have hmul : (1/(p:ℝ))*p=1 := div_mul_cancel₀ _ ppos.ne'
      have hpart : (1+(1/(p:ℝ)+(∑q∈S,(1:ℝ)/q)))*((p:ℝ)-1) ≤
          p*(1+∑q∈S,(1:ℝ)/q) := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hpart (Nat.cast_nonneg (∏q∈S,q).totient)
      have hpv := mul_le_mul_of_nonneg_left prev ppos.le
      rw [Nat.cast_prod] at hpv
      apply le_trans _ hpv
      convert hm using 1 <;> ring

  have small_totient (K : ℕ) :
      ∃F:Finset ℕ, (∀p∈F,p.Prime) ∧ K*(∏p∈F,p).totient≤∏p∈F,p := by
    obtain ⟨F,hf,hs⟩ := big_prime_sum K
    refine ⟨F,hf,?_⟩
    have hb := product_ratio F hf
    have hh : (K:ℝ)*((∏p∈F,p).totient:ℝ)≤ ((∏p∈F,p:ℕ):ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith : (K:ℝ)≤1+∑p∈F,(1:ℝ)/p) (by positivity)).trans hb
    exact_mod_cast hh

  have shift_sieve (F:Finset ℕ) (hf:∀p∈F,p.Prime) :
      ∃z:ℕ,∀x,present x → (∏p∈F,p).Coprime (x+z) := by
    classical
    let r : ℕ→ℕ := fun p => if h:p.Prime then Classical.choose (global_hole h) else 0
    have rh p (hp:p.Prime) : missing p (r p) := by
      simp only [r,dif_pos hp]
      exact Classical.choose_spec (global_hole hp)
    let z := Nat.chineseRemainderOfFinset (fun p => p-r p) id F
      (fun p h => (hf p h).ne_zero)
      (fun p hp q hq ne => (Nat.coprime_primes (hf p hp) (hf q hq)).mpr ne)
    refine ⟨z.val,fun x hx => Nat.coprime_prod_left_iff.mpr (fun p hp => ?_)⟩
    have pp := hf p hp
    apply pp.coprime_iff_not_dvd.mpr
    intro hd
    have hz : z.val ≡ p-r p [MOD p] := z.property p hp
    have hr := rh p pp
    have er : r p + (p-r p) = p := by have := hr.1; omega
    have zr : r p+z.val ≡ 0 [MOD p] := (hz.add_left (r p)).trans (by
      rw [er]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    have eq : x ≡ r p [MOD p] := Nat.ModEq.add_right_cancel' z.val ((Nat.modEq_zero_iff_dvd.mpr hd).trans zr.symm)
    obtain ⟨i,hi⟩ := hx
    apply hr.2 i x hi
    exact Eq.trans eq (Nat.mod_eq_of_lt hr.1)

  have sieve_count (M z : ℕ) (hM : 0< M) (hs : ∀x,present x → M.Coprime (x+z)) (X : ℕ) :
      count X≤ M.totient*((X+z)/M+1) := by
    classical
    let A := (range X).filter present
    let B := (range M).filter (Nat.Coprime M)
    let D := range ((X+z)/M+1)
    let enc := fun x:ℕ => ((x+z)%M,(x+z)/M)
    have hmap : Set.MapsTo enc (A:Set ℕ) ((Finset.product B D : Finset (ℕ×ℕ)):Set (ℕ×ℕ)) := by
      intro x hx
      have hx' := mem_filter.mp hx
      have hc := hs x hx'.2
      have hmod : M.Coprime ((x+z)%M) := by
        change M.gcd ((x+z)%M)=1
        rw [Nat.gcd_comm,← Nat.gcd_rec]
        exact hc
      change ((x+z)%M,(x+z)/M)∈Finset.product B D
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hM),hmod⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.add_le_add_right (mem_range.mp hx'.1).le _)))⟩
    have hinj : (A:Set ℕ).InjOn enc := by
      intro x _ y _ e
      have e₁ : (x+z)%M=(y+z)%M := congrArg Prod.fst e
      have e₂ : (x+z)/M=(y+z)/M := congrArg Prod.snd e
      have e₃ := Nat.mod_add_div (x+z) M
      rw [e₁,e₂,Nat.mod_add_div] at e₃
      omega
    have h := card_le_card_of_injOn (s:=A) (t:=Finset.product B D) enc hmap hinj
    rw [Finset.product_eq_sprod,card_product] at h
    have hf : B.card=M.totient := by
      rw [Nat.totient_eq_card_coprime]
    rw [hf] at h
    simpa only [A,count,D,card_range] using h

  have zero_density (K : ℕ) : ∃D,∀X,K*count X≤ X+D := by
    obtain ⟨F,hf,hsmall⟩ := small_totient K
    let M := ∏p∈F,p
    have pos : 0< M := Finset.prod_pos (fun p hp => (hf p hp).pos)
    obtain ⟨z,hz⟩ := shift_sieve F hf
    refine ⟨z+M,?_⟩
    intro X
    have ha := sieve_count M z pos hz X
    have hb : K*M.totient≤ M := hsmall
    calc
      K*count X ≤ K*(M.totient*((X+z)/M+1)) := Nat.mul_le_mul_left _ ha
      _ = (K*M.totient)*((X+z)/M+1) := (Nat.mul_assoc ..).symm
      _ ≤ M*((X+z)/M+1) := Nat.mul_le_mul_right _ hb
      _ ≤ X+(z+M) := by
        have h := Nat.mul_div_le (X+z) M
        rw [Nat.mul_add,Nat.mul_one]
        omega

  have progression_class (M q T : ℕ) (hc : q.Coprime M) (hq : exhausted q) :
      ((range T).filter (fun t => missing q ((M*t)%q))).card≤ T/q+1 := by
    classical
    let S := (range T).filter (fun t => missing q ((M*t)%q))
    let D := range (T/q+1)
    have maps : Set.MapsTo (fun t:ℕ => t/q) (S:Set ℕ) (D:Set ℕ) := by
      intro t ht
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp ht).1).le))
    have inj : (S:Set ℕ).InjOn (fun t:ℕ => t/q) := by
      intro a ha b hb eq
      have h₁ := (mem_filter.mp ha).2
      have h₂ := (mem_filter.mp hb).2
      have e : (M*a)%q=(M*b)%q := hq.2.unique h₁ h₂
      have em : a%q=b%q := Nat.ModEq.cancel_left_of_coprime hc e
      have h := Nat.mod_add_div a q
      change a/q=b/q at eq
      rw [em,eq,Nat.mod_add_div] at h
      omega
    simpa only [D,Finset.card_range] using card_le_card_of_injOn (fun t:ℕ => t/q) maps inj

  have finite_cover (F:Finset ℕ) (hf:∀p∈F,exhausted p) (T:ℕ) :
      ∃G:Finset ℕ,(∀q∈G,exhausted q ∧ q∉F) ∧
        (T:ℝ)≤2*(count ((∏p∈F,p)*T):ℝ)+2+T*(∑q∈G,(1:ℝ)/q) := by
    classical
    let M := ∏p∈F,p
    let X := M*T
    have hM : 0< M := Finset.prod_pos (fun p hp => (hf p hp).1.pos)
    let G := (range (count X+2)).filter (fun q => exhausted q ∧ q∉F)
    let V := (range T).filter (fun t => present (M*t))
    let W := (range T).filter (fun t => ¬present (M*t))
    let L := fun q => (range T).filter (fun t => missing q ((M*t)%q))
    have gc : G.card≤ count X+2 := by
      simpa only [card_range] using card_le_card (filter_subset (fun q => exhausted q ∧ q∉F) (range (count X+2)))
    have hg : ∀q∈G,exhausted q ∧ q∉F := fun _ h => (mem_filter.mp h).2
    have hv : V.card≤ count X := by
      apply card_le_card_of_injOn (fun t:ℕ => M*t) (t:=(range X).filter present)
      · intro t ht
        have h := mem_filter.mp ht
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp h.1) hM),h.2⟩
      · intro a _ b _ eq
        exact Nat.eq_of_mul_eq_mul_left hM eq
    have hw : W⊆G.biUnion L := by
      intro t ht
      have h := mem_filter.mp ht
      have lt : M*t< X := Nat.mul_lt_mul_of_pos_left (mem_range.mp h.1) hM
      obtain ⟨q,hq,nh,hole,bnd⟩ := multiples_cover F hf t X lt h.2
      exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_range.mpr (by omega),hq,nh⟩,mem_filter.mpr ⟨h.1,hole⟩⟩
    have hclass (q : ℕ) (qg : q∈G) : (L q).card≤ T/q+1 := by
      have g := hg q qg
      have cop : q.Coprime M := Nat.coprime_prod_right_iff.mpr (fun p hp =>
        (Nat.coprime_primes g.1.1 (hf p hp).1).mpr (fun e => g.2 (e ▸ hp)))
      exact progression_class M q T cop g.1
    have all_count : T≤ count X+∑q∈G,(T/q+1) := by
      have joint : V.card+W.card=T := by
        simpa only [card_range] using (card_filter_add_card_filter_not (s:=range T) (fun t => present (M*t)))
      have unionbound : W.card≤∑q∈G,(L q).card := (card_le_card hw).trans card_biUnion_le
      have termbound := Finset.sum_le_sum hclass
      omega
    rw [Finset.sum_add_distrib] at all_count
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at all_count
    change T≤ count X+((∑q∈G,T/q)+G.card) at all_count
    have castdiv : (∑q∈G,((T/q:ℕ):ℝ))≤∑q∈G,((T:ℝ)/q) :=
      Finset.sum_le_sum (fun q _ => Nat.cast_div_le)
    have ca : (T:ℝ)≤(count X:ℝ)+(∑q∈G,((T/q:ℕ):ℝ))+(G.card:ℝ) := by
      exact_mod_cast (by omega : T≤(count X+∑q∈G,T/q)+G.card)
    have cg : (G.card:ℝ)≤(count X:ℝ)+2 := by exact_mod_cast gc
    have eq : ∑q∈G,((T:ℝ)/q)=(T:ℝ)*∑q∈G,(1:ℝ)/q := by
      rw [Finset.mul_sum]
      simp only [mul_one_div]
    rw [eq] at castdiv
    refine ⟨G,hg,?_⟩
    change (T:ℝ)≤2*(count X:ℝ)+2+T*∑q∈G,(1:ℝ)/q
    linarith

  have new_mass (F:Finset ℕ) (hf:∀p∈F,exhausted p) :
      ∃G:Finset ℕ,(∀q∈G,exhausted q ∧ q∉F) ∧ 1/2≤∑q∈G,(1:ℝ)/q := by
    classical
    let M := ∏p∈F,p
    have mpos : 0< M := Finset.prod_pos (fun p hp => (hf p hp).1.pos)
    obtain ⟨D,hd⟩ := zero_density (8*M)
    let T := 8*(D+3)
    obtain ⟨G,hg,cover⟩ := finite_cover F hf T
    refine ⟨G,hg,?_⟩
    have hden := hd (M*T)
    have small : 8*count (M*T)≤ T+D := by
      have a : 8*M*count (M*T)≤ M*(T+D) := by nlinarith [Nat.mul_le_mul_right D (show 1≤ M by omega)]
      have b : M*(8*count (M*T))≤ M*(T+D) := by
        simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using a
      exact Nat.le_of_mul_le_mul_left b mpos
    have tt : T=8*(D+3) := rfl
    have cc : (8:ℝ)*(count (M*T):ℝ)≤(T:ℝ)+D := by exact_mod_cast small
    have ct : (T:ℝ)=8*((D:ℝ)+3) := by exact_mod_cast tt
    change (T:ℝ)≤2*(count (M*T):ℝ)+2+T*(∑q∈G,(1:ℝ)/q) at cover
    by_contra! bad
    have pos : (0:ℝ)< T := by have := Nat.cast_nonneg (α:=ℝ) D; linarith
    nlinarith [mul_lt_mul_of_pos_left bad pos]

  have harmonic_mass (k:ℕ) :
      ∃F:Finset ℕ,(∀p∈F,exhausted p) ∧ (k:ℝ)/2≤∑p∈F,(1:ℝ)/p := by
    classical
    induction k with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨F,hf,hk⟩ := ih
      obtain ⟨G,hg,hl⟩ := new_mass F hf
      have d : Disjoint F G := Finset.disjoint_left.mpr (fun ⦃p⦄ h₁ h₂ => (hg p h₂).2 h₁)
      refine ⟨F∪G,fun p h => (mem_union.mp h).elim (hf p) (fun h => (hg p h).1),?_⟩
      rw [Finset.sum_union d]
      push_cast
      linarith

  have unbounded_reciprocals (K:ℕ) :
      ∃F:Finset ℕ,(∀p∈F,exhausted p) ∧ (K:ℝ)≤∑p∈F,(1:ℝ)/p := by
    obtain ⟨F,hf,hm⟩ := harmonic_mass (2*K)
    exact ⟨F,hf,by push_cast at hm; linarith⟩

  have divergence :
      ¬Summable (Set.indicator {p:ℕ | exhausted p} (fun p:ℕ => (1:ℝ)/p)) := by
    classical
    intro h
    obtain ⟨K,hK⟩ := exists_nat_gt (∑' p,Set.indicator {p:ℕ | exhausted p} (fun q:ℕ => (1:ℝ)/q) p)
    obtain ⟨F,hf,hb⟩ := unbounded_reciprocals K
    have le := h.sum_le_tsum F (fun n _ => Set.indicator_nonneg (fun j _ => by positivity) _)
    have eq : ∑p∈F,Set.indicator {p:ℕ | exhausted p} (fun q:ℕ => (1:ℝ)/q) p=∑p∈F,(1:ℝ)/p := by
      apply Finset.sum_congr rfl
      intro p hp
      exact Set.indicator_of_mem (s:={q:ℕ|exhausted q}) (hf p hp) (fun q:ℕ => (1:ℝ)/q)
    rw [eq] at le
    exact (hb.trans le).not_gt hK

  exact ⟨good,prefix_size,fun _ => global_hole,fun _ => saturation,fun _ _ => blocker,zero_density,finite_cover,new_mass,unbounded_reciprocals,divergence,unique_iff_split⟩

theorem admissible_prefixes : ∀n:ℕ,0∈greedyOffsets n ∧ IsAdmissible (greedyOffsets n) :=
  closepacking_theorems.1

theorem prefix_cardinality : ∀n:ℕ,(greedyOffsets n).card=n+1 :=
  closepacking_theorems.2.1

theorem globally_missing_residue : ∀p:ℕ,p.Prime → ∃r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r) :=
  closepacking_theorems.2.2.1

theorem finite_exhaustion : ∀p:ℕ,p.Prime → ((p.Prime ∧ ∃!r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r)) ↔ ∃n:ℕ,((greedyOffsets n).image (fun x:ℕ => x%p)).card+1=p) :=
  closepacking_theorems.2.2.2.1

theorem skipped_offset_blocker : ∀x X:ℕ,¬(∃n:ℕ,x∈greedyOffsets n) → x< X → ∃p:ℕ,(p.Prime ∧ ∃!r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r)) ∧ ((x%p)< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠(x%p)) ∧ p≤((range (X)).filter (fun y:ℕ => (∃n:ℕ,y∈greedyOffsets n))).card+1 :=
  closepacking_theorems.2.2.2.2.1

theorem offsets_have_zero_density : ∀K:ℕ,∃D:ℕ,∀X:ℕ,K*((range (X)).filter (fun y:ℕ => (∃n:ℕ,y∈greedyOffsets n))).card≤ X+D :=
  closepacking_theorems.2.2.2.2.2.1

theorem finite_covering_bound : ∀F:Finset ℕ,(∀p∈F,(p.Prime ∧ ∃!r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r))) → ∀T:ℕ,∃G:Finset ℕ,(∀q∈G,(q.Prime ∧ ∃!r:ℕ,(r< q ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%q≠r)) ∧ q∉F) ∧ (T:ℝ)≤2*(((range ((∏p∈F,p)*T)).filter (fun y:ℕ => (∃n:ℕ,y∈greedyOffsets n))).card:ℝ)+2+T*(∑q∈G,(1:ℝ)/q) :=
  closepacking_theorems.2.2.2.2.2.2.1

theorem reciprocal_mass_outside : ∀F:Finset ℕ,(∀p∈F,(p.Prime ∧ ∃!r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r))) → ∃G:Finset ℕ,(∀q∈G,(q.Prime ∧ ∃!r:ℕ,(r< q ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%q≠r)) ∧ q∉F) ∧ 1/2≤∑q∈G,(1:ℝ)/q :=
  closepacking_theorems.2.2.2.2.2.2.2.1

theorem unbounded_exhausted_prime_reciprocals : ∀K:ℕ,∃F:Finset ℕ,(∀p∈F,(p.Prime ∧ ∃!r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r))) ∧ (K:ℝ)≤∑p∈F,(1:ℝ)/p :=
  closepacking_theorems.2.2.2.2.2.2.2.2.1

theorem divergent_exhausted_prime_reciprocals : ¬Summable (Set.indicator {p:ℕ | (p.Prime ∧ ∃!r:ℕ,(r< p ∧ ∀n:ℕ,∀v∈greedyOffsets n,v%p≠r))} (fun p:ℕ => (1:ℝ)/p)) :=
  closepacking_theorems.2.2.2.2.2.2.2.2.2.1

theorem exact_reduction : (type_of% @OMA.S_oeis_a274260.main) ↔ (∀p:ℕ,p.Prime → ∃n:ℕ,p≤((greedyOffsets n).image (fun x:ℕ => x%p)).card+2) ∧ (∀p n:ℕ,p.Prime → ((greedyOffsets n).image (fun x:ℕ => x%p)).card+2=p → ∃m:ℕ,n≤ m ∧ ((greedyOffsets m).image (fun x:ℕ => x%p)).card+1=p) :=
  closepacking_theorems.2.2.2.2.2.2.2.2.2.2

end ParallelPerry

namespace OMA.R_oeis_a274260_R1
open OMA.S_oeis_a274260 Nat Finset
open scoped Classical

/-- Every prime eventually has at most two absent residue classes. -/
def H1 : Prop := ∀p:ℕ,p.Prime → ∃n:ℕ,p≤((greedyOffsets n).image (fun x:ℕ => x%p)).card+2

/-- Any prefix missing exactly two classes for a prime eventually fills one of them. -/
def H2 : Prop := ∀p n:ℕ,p.Prime → ((greedyOffsets n).image (fun x:ℕ => x%p)).card+2=p → ∃m:ℕ,n≤ m ∧ ((greedyOffsets m).image (fun x:ℕ => x%p)).card+1=p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274260.main := fun h₁ h₂ => ParallelPerry.exact_reduction.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a274260_R1
