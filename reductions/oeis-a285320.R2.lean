import OMAStatements.S_oeis_a285320

/-!
# A one-step sieve and the terminal components of Karttunen’s squarefree iteration

The map f encodes every prime factor by a power of two determined by the
prime's rank. On squarefree inputs, the inverse g takes the product of the
primes selected by the binary digits of its argument. Consequently the
points with first stopping time k are exactly the kth inverse images
g^[k](z) of the non-squarefree integers z, with unique root z. Every finite
stopping time occurs infinitely often. Each such reverse chain tends to
infinity. Zero is itself non-squarefree.

Every block of 901800900 consecutive starts has at least 623109060 that
stop in zero or one step (over 69.09 percent). For a one-step survivor,
the start is squarefree and divisible by 2 or 3: otherwise every summand
in f is a multiple of 4. Its residues modulo 36,25,49,121,169 have at most
12*24*48*120*168 choices. The Chinese remainder theorem gives the bound.

An infinite squarefree orbit is either periodic from the start or tends
to infinity. Ruling out either kind is a separate open branch.

Credit: @jh005479-sudo. Original sequence and conjecture: Antti Karttunen,
OEIS A285320. The inverse is A019565; A109162 is the particular reverse
chain from zero. @kenja-b also noted the squarefree bijection on the desk.
Registry statement by @max-otc; the previous reduction #125064 split the
finite window from its tail.
-/

namespace ParallelA285320

open OMA.S_oeis_a285320 Finset Function Filter
open scoped BigOperators Classical

theorem karttunen_facts :
    ((∀ n : ℕ,Squarefree ((fun n : ℕ => ∏ p ∈ n.bitIndices.toFinset.image (Nat.nth Nat.Prime),p) n) ∧ f ((fun n : ℕ => ∏ p ∈ n.bitIndices.toFinset.image (Nat.nth Nat.Prime),p) n)=n) ∧
        (∀ n : ℕ,Squarefree n → (fun n : ℕ => ∏ p ∈ n.bitIndices.toFinset.image (Nat.nth Nat.Prime),p) (f n)=n)) ∧
    (∀ n k : ℕ,(¬Squarefree (f^[k] n) ∧ ∀ j < k,Squarefree (f^[j] n)) ↔
        ∃! z : ℕ,¬Squarefree z ∧ (fun n : ℕ => ∏ p ∈ n.bitIndices.toFinset.image (Nat.nth Nat.Prime),p)^[k] z=n) ∧
    (∀ z : ℕ,¬Squarefree z → Filter.Tendsto (fun j : ℕ => (fun n : ℕ => ∏ p ∈ n.bitIndices.toFinset.image (Nat.nth Nat.Prime),p)^[j] z) Filter.atTop Filter.atTop) ∧
    (∀ k : ℕ,Set.Infinite {n : ℕ | ¬Squarefree (f^[k] n) ∧ ∀ j < k,Squarefree (f^[j] n)}) ∧
    (∀ A : ℕ,623109060 ≤ ((Finset.Ico A (A+901800900)).filter (fun n : ℕ => ∃ k ≤ 1,f^[k] n=0 ∨ ¬Squarefree (f^[k] n))).card) ∧
    (∀ A N : ℕ,623109060*(N/901800900) ≤ ((Finset.Ico A (A+N)).filter (fun n : ℕ => ∃ k ≤ 1,f^[k] n=0 ∨ ¬Squarefree (f^[k] n))).card) ∧
    (∀ n : ℕ,(∀ j : ℕ,Squarefree (f^[j] n)) →
        (∃ k : ℕ,0 < k ∧ f^[k] n=n) ∨ Filter.Tendsto (fun j : ℕ => f^[j] n) Filter.atTop Filter.atTop) ∧
    ((type_of% @OMA.S_oeis_a285320.main) ↔ ∀ n : ℕ,∃ k z : ℕ,¬Squarefree z ∧ (fun n : ℕ => ∏ p ∈ n.bitIndices.toFinset.image (Nat.nth Nat.Prime),p)^[k] z=n) ∧
    ((type_of% @OMA.S_oeis_a285320.main) ↔ (∀ n : ℕ,(∃ k : ℕ,0 < k ∧ f^[k] n=n) → ∃ j : ℕ,¬Squarefree (f^[j] n)) ∧ (∀ n : ℕ,Filter.Tendsto (fun j : ℕ => f^[j] n) Filter.atTop Filter.atTop → ∃ j : ℕ,¬Squarefree (f^[j] n))) := by
  classical
  let rank (p : ℕ) := p.primeCounting-1

  let primeAt := Nat.nth Nat.Prime

  have rank_prime {p : ℕ} (hp : p.Prime) : rank p=Nat.primeCounting' p := by
    unfold rank Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ,if_pos hp]
    omega

  have rank_at (i : ℕ) : rank (primeAt i)=i := by
    unfold primeAt
    rw [rank_prime (Nat.prime_nth_prime i),Nat.primeCounting'_nth_eq]

  have at_rank {p : ℕ} (hp : p.Prime) : primeAt (rank p)=p := by
    rw [rank_prime hp]
    exact Nat.nth_count hp

  let chosen (n : ℕ) := n.bitIndices.toFinset.image primeAt

  let g (n : ℕ) := ∏ p ∈ chosen n,p

  have chosen_primes (n : ℕ) (p : ℕ) (h : p ∈ chosen n) : p.Prime := by
    obtain ⟨j,_,rfl⟩:=mem_image.mp h
    exact Nat.prime_nth_prime j

  have g_sq (n : ℕ) : Squarefree (g n) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (chosen_primes n p hp) (chosen_primes n q hq)).mpr ne)
    · intro p hp
      exact (chosen_primes n p hp).squarefree

  have f_repr {n : ℕ} (hn : Squarefree n) : f n=∑ p ∈ n.primeFactors,2^(rank p) := by
    unfold f Finsupp.sum
    change (∑ p ∈ n.primeFactors,n.factorization p*2^(rank p))=_
    apply sum_congr rfl
    intro p hp
    obtain ⟨pp,dvd,_⟩:=Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_eq_one_of_squarefree hn pp dvd,one_mul]

  have bits_of_f {n : ℕ} (hn : Squarefree n) : (f n).bitIndices.toFinset=n.primeFactors.image rank := by
    have inj : Set.InjOn rank (↑n.primeFactors) := by
      intro p hp q hq e
      rw [←at_rank (Nat.mem_primeFactors.mp hp).1,←at_rank (Nat.mem_primeFactors.mp hq).1,e]
    have eq : f n=∑ i ∈ n.primeFactors.image rank,2^i := by
      rw [f_repr hn,sum_image]
      exact inj
    rw [eq,toFinset_bitIndices_sum_two_pow]

  have f_g (n : ℕ) : f (g n)=n := by
    have bs:=bits_of_f (g_sq n)
    have factors : (g n).primeFactors=chosen n:=Nat.primeFactors_prod (chosen_primes n)
    rw [factors] at bs
    unfold chosen at bs
    rw [Finset.image_image] at bs
    have eq : rank ∘ primeAt=id:=funext rank_at
    rw [eq,image_id] at bs
    rw [←Finset.sum_toFinset_bitIndices_two_pow (f (g n)),bs,Finset.sum_toFinset_bitIndices_two_pow]

  have g_f {n : ℕ} (hn : Squarefree n) : g (f n)=n := by
    have ch : chosen (f n)=n.primeFactors := by
      unfold chosen
      rw [bits_of_f hn,image_image]
      ext p
      constructor
      · rintro hp
        obtain ⟨q,hq,e⟩:=mem_image.mp hp
        change primeAt (rank q)=p at e
        rw [at_rank (Nat.mem_primeFactors.mp hq).1] at e
        exact e ▸ hq
      · intro hp
        exact mem_image.mpr ⟨p,hp,at_rank (Nat.mem_primeFactors.mp hp).1⟩
    unfold g
    rw [ch,Nat.prod_primeFactors_of_squarefree hn]

  have at_stops (k z : ℕ) : f^[k] (g^[k] z)=z := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply' g,iterate_succ_apply f,f_g,ih]

  have before_stops {j k : ℕ} (lt : j < k) (z : ℕ) : Squarefree (f^[j] (g^[k] z)) := by
    obtain ⟨u,eq⟩ : ∃ u,k=j+(u+1):=⟨k-j-1,by omega⟩
    rw [eq,iterate_add_apply,at_stops,iterate_succ_apply' g]
    exact g_sq _

  have certifies (z k : ℕ) :
      f^[k] (g^[k] z)=z ∧ ∀ j < k,Squarefree (f^[j] (g^[k] z)) :=
    ⟨at_stops _ _,fun _ lt => before_stops lt _⟩

  have different (k : ℕ) : Set.Infinite {n : ℕ | ¬Squarefree (f^[k] n) ∧
      ∀ j < k,Squarefree (f^[j] n)} := by
    let U:=fun i : ℕ => g^[k] (4*i)
    have inj : Injective U := by
      intro i j eq
      have same:=congrArg (f^[k]) eq
      change f^[k] (g^[k] (4*i))=f^[k] (g^[k] (4*j)) at same
      rw [at_stops,at_stops] at same
      omega
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩
    have nz : ¬Squarefree (4*i) := fun sq =>
      Nat.squarefree_iff_prime_squarefree.mp sq 2 Nat.prime_two (show 2*2 ∣ 4*i from dvd_mul_right _ _)
    exact ⟨by simpa only [U,at_stops] using nz,fun j lt => before_stops lt _⟩

  have co_six (n : ℕ) (two : ¬2 ∣ n) (three : ¬3 ∣ n) : 4 ∣ f n := by
    unfold f Finsupp.sum
    apply Finset.dvd_sum
    intro p hp
    change p∈n.primeFactors at hp
    obtain ⟨pp,dvd,_⟩:=Nat.mem_primeFactors.mp hp
    have ge : 5 ≤ p:=by
      by_contra! small
      interval_cases p <;> first | exact two dvd | exact three dvd | norm_num at pp
    have count : 3 ≤ p.primeCounting := by
      have sm : Nat.primeCounting 5=3:=by decide
      exact sm ▸ Nat.monotone_primeCounting ge
    apply dvd_mul_of_dvd_right _ _
    exact pow_dvd_pow 2 (show 2 ≤ p.primeCounting-1 by omega)

  have stops_fast {n : ℕ} (h : ¬Squarefree n ∨ (¬2∣n ∧ ¬3∣n)) :
      ∃ k ≤ 1, f^[k] n=0 ∨ ¬ Squarefree (f^[k] n) := by
    rcases h with sq|⟨t,r⟩
    · exact ⟨0,by decide,Or.inr sq⟩
    · exact ⟨1,by decide,Or.inr (fun sq => Nat.squarefree_iff_prime_squarefree.mp sq 2 Nat.prime_two (co_six n t r))⟩

  let quick (n : ℕ) : Prop := ∃ k ≤ 1,f^[k] n=0 ∨ ¬Squarefree (f^[k] n)

  have interval_eq {A M x y : ℕ} (hx : x ∈ Ico A (A+M)) (hy : y ∈ Ico A (A+M))
      (eq : x ≡ y [MOD M]) : x=y := by
    obtain ⟨xl,xh⟩:=Finset.mem_Ico.mp hx
    obtain ⟨yl,yh⟩:=Finset.mem_Ico.mp hy
    have congr : (x-A)%M=(y-A)%M:=Nat.ModEq.sub_right xl yl eq
    rw [Nat.mod_eq_of_lt (show x-A < M by omega),Nat.mod_eq_of_lt (show y-A < M by omega)] at congr
    omega

  have uniform_sieve (A : ℕ) :
      623109060 ≤ ((Ico A (A+901800900)).filter quick).card := by
    classical
    let domain:=Ico A (A+901800900)
    let possible:=domain.filter (fun x => ¬quick x)
    let small : Finset ℕ:=(range 36).filter (fun r => (2∣r ∨ 3∣r) ∧ ¬4∣r ∧ ¬9∣r)
    let nonzero:=fun r : ℕ => (range r).erase 0
    let target:=(((small ×ˢ nonzero 25) ×ˢ nonzero 49) ×ˢ nonzero 121) ×ˢ nonzero 169
    let vec:=fun x : ℕ => ((((x%36,x%25),x%49),x%121),x%169)
    have maps : Set.MapsTo vec possible target := by
      intro x hx
      change x ∈ domain.filter (fun u => ¬quick u) at hx
      have blocked : ¬quick x:=(mem_filter.mp hx).2
      have sq : Squarefree x := by
        by_contra h
        exact blocked (stops_fast (Or.inl h))
      have two_or_three : 2∣x ∨ 3∣x := by
        by_contra! h
        exact blocked (stops_fast (Or.inr h))
      have forbid (p : ℕ) (hp : p.Prime) : ¬p*p ∣ x:=Nat.squarefree_iff_prime_squarefree.mp sq p hp
      have smallm : x%36 ∈ small := by
        have t:=forbid 2 (by decide)
        have r:=forbid 3 (by decide)
        apply mem_filter.mpr
        exact ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),by omega⟩
      have nz (m : ℕ) (hp : m.Prime) : x%(m*m) ∈ nonzero (m*m) := by
        rw [Finset.mem_erase,mem_range]
        exact ⟨fun e => forbid m hp (Nat.dvd_of_mod_eq_zero e),Nat.mod_lt _ (Nat.mul_pos hp.pos hp.pos)⟩
      change ((((x%36,x%25),x%49),x%121),x%169) ∈ (((small ×ˢ nonzero 25) ×ˢ nonzero 49) ×ˢ nonzero 121) ×ˢ nonzero 169
      simp only [mem_product]
      exact ⟨⟨⟨⟨smallm,nz 5 (by decide)⟩,nz 7 (by decide)⟩,nz 11 (by decide)⟩,nz 13 (by decide)⟩
    have inj : Set.InjOn vec possible := by
      intro x hx y hy eq
      change x ∈ domain.filter (fun u => ¬quick u) at hx
      change y ∈ domain.filter (fun u => ¬quick u) at hy
      have hx : x ∈ Ico A (A+901800900):=(mem_filter.mp hx).1
      have hy : y ∈ Ico A (A+901800900):=(mem_filter.mp hy).1
      dsimp only [vec] at eq
      simp only [Prod.mk.injEq] at eq
      have t : x ≡ y [MOD 36*25]:=(Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp eq.1.1.1
      have u : x ≡ y [MOD 900*49]:=(Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨t,eq.1.1.2⟩
      have v : x ≡ y [MOD 44100*121]:=(Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨u,eq.1.2⟩
      have w : x ≡ y [MOD 5336100*169]:=(Nat.modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨v,eq.2⟩
      exact interval_eq hx hy w
    have bound:=card_le_card_of_injOn vec maps inj
    have base : small.card=12:=by decide +kernel
    have nc (m : ℕ) (hm : 0 < m) : (nonzero m).card=m-1 := by
      rw [Finset.card_erase_of_mem (mem_range.mpr hm),card_range]
    change possible.card ≤ target.card at bound
    dsimp only [target] at bound
    simp only [card_product,base,nc 25 (by decide),nc 49 (by decide),nc 121 (by decide),nc 169 (by decide)] at bound
    have parts:=card_filter_add_card_filter_not (s:=domain) quick
    change ((Ico A (A+901800900)).filter quick).card+possible.card=(Ico A (A+901800900)).card at parts
    rw [Nat.card_Ico] at parts
    omega

  have all_intervals (A N : ℕ) : 623109060*(N/901800900) ≤ ((Ico A (A+N)).filter quick).card := by
    classical
    let hits:=fun B M : ℕ => ((Ico B (B+M)).filter quick).card
    have add (B I J : ℕ) : hits B I+hits (B+I) J=hits B (I+J) := by
      simp only [hits,card_filter]
      rw [Finset.sum_Ico_consecutive _ (by omega) (by omega),Nat.add_assoc]
    have count (q : ℕ) : 623109060*q ≤ hits A (901800900*q) := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ,Nat.mul_succ,←add]
        exact Nat.add_le_add ih (uniform_sieve _)
    have inc : (Ico A (A+901800900*(N/901800900))).filter quick ⊆ (Ico A (A+N)).filter quick := by
      exact filter_subset_filter _ (Ico_subset_Ico le_rfl (Nat.add_le_add_left (Nat.mul_div_le _ _) _))
    exact (count _).trans (card_le_card inc)

  let alive (n : ℕ) := ∀ j,Squarefree (f^[j] n)

  have undo {n : ℕ} (safe : alive n) (i : ℕ) : g^[i] (f^[i] n)=n := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply' f,iterate_succ_apply g,g_f (safe i),ih]

  have dynamics {n : ℕ} (safe : alive n) :
      (∃ k : ℕ,0 < k ∧ f^[k] n=n) ∨ Tendsto (fun j : ℕ => f^[j] n) atTop atTop := by
    by_cases inj : Injective (fun j : ℕ => f^[j] n)
    · right
      apply tendsto_atTop.mpr
      intro m
      have fin : {j : ℕ | f^[j] n ≤ m}.Finite := (Set.finite_Iic m).preimage inj.injOn
      let B:=fin.toFinset.sup id
      apply eventually_atTop.mpr
      refine ⟨B+1,fun j lt => ?_⟩
      by_contra! small
      have bound : j ≤ B:=Finset.le_sup (f:=id) (fin.mem_toFinset.mpr small.le)
      omega
    left
    have rep : ∃ i j : ℕ,i<j ∧ f^[i] n=f^[j] n := by
      by_contra! no
      apply inj
      intro i j eq
      rcases lt_trichotomy i j with lt|e|gt
      · exact False.elim (no i j lt eq)
      · exact e
      · exact False.elim (no j i gt eq.symm)
    obtain ⟨i,j,lt,eq⟩:=rep
    let d:=j-i
    have add : d+i=j:=by dsimp [d];omega
    have safe' : alive (f^[d] n) := by
      intro t
      rw [←iterate_add_apply]
      exact safe _
    have rep' : f^[i] n=f^[i] (f^[d] n) := by
      rw [←iterate_add_apply,Nat.add_comm,add,eq]
    have same:=congrArg (g^[i]) rep'
    rw [undo safe,undo safe'] at same
    exact ⟨d,by dsimp [d];omega,same.symm⟩

  have prefix_undo {n : ℕ} (i : ℕ) (safe : ∀ j < i,Squarefree (f^[j] n)) :
      g^[i] (f^[i] n)=n := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply' f,iterate_succ_apply g,g_f (safe i (by omega)),ih (fun j lt => safe j (by omega))]

  have tower (n k : ℕ) :
      (¬Squarefree (f^[k] n) ∧ ∀ j < k,Squarefree (f^[j] n)) ↔
        ∃! z : ℕ, ¬Squarefree z ∧ g^[k] z=n := by
    constructor
    · rintro ⟨stop,safe⟩
      refine ⟨f^[k] n,⟨stop,prefix_undo k safe⟩,?_⟩
      rintro z ⟨_,eq⟩
      rw [←eq,at_stops]
    · rintro ⟨z,⟨stop,eq⟩,_⟩
      rw [←eq,at_stops]
      exact ⟨stop,fun j lt => before_stops lt _⟩

  have reverse_distinct {z : ℕ} (terminal : ¬Squarefree z) : Injective (fun i : ℕ => g^[i] z) := by
    have diff (i j : ℕ) (lt : i < j) : g^[i] z ≠ g^[j] z := by
      intro eq
      have sq:=before_stops lt z
      rw [←eq,at_stops] at sq
      exact terminal sq
    intro i j eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact False.elim (diff i j lt eq)
    · exact same
    · exact False.elim (diff j i gt eq.symm)

  have inverse_escape {z : ℕ} (terminal : ¬Squarefree z) : Tendsto (fun j : ℕ => g^[j] z) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    have fin : {j : ℕ | g^[j] z ≤ m}.Finite := (Set.finite_Iic m).preimage (reverse_distinct terminal).injOn
    let B:=fin.toFinset.sup id
    apply eventually_atTop.mpr
    refine ⟨B+1,fun j lt => ?_⟩
    by_contra! small
    have bound : j ≤ B:=Finset.le_sup (f:=id) (fin.mem_toFinset.mpr small.le)
    omega

  have root_criterion : (type_of% @OMA.S_oeis_a285320.main) ↔
      ∀ n : ℕ,∃ k z : ℕ,¬Squarefree z ∧ g^[k] z=n := by
    constructor
    · intro full n
      have hit : ∃ j : ℕ, ¬ Squarefree (f^[j] n) := by
        obtain ⟨j,zero|bad⟩:=full n
        · exact ⟨j,zero ▸ not_squarefree_zero⟩
        · exact ⟨j,bad⟩
      let k:=Nat.find hit
      have safe : ∀ j < k,Squarefree (f^[j] n) := by
        intro j lt
        by_contra bad
        exact Nat.find_min hit lt bad
      obtain ⟨z,hz,_⟩:=(tower n k).mp ⟨Nat.find_spec hit,safe⟩
      exact ⟨k,z,hz⟩
    · intro cover n
      obtain ⟨k,z,bad,eq⟩:=cover n
      exact ⟨k,Or.inr (by rw [←eq,at_stops];exact bad)⟩

  have cycle_escape : (type_of% @OMA.S_oeis_a285320.main) ↔
      (∀ n : ℕ,(∃ k : ℕ,0 < k ∧ f^[k] n=n) → ∃ j : ℕ,¬Squarefree (f^[j] n)) ∧
      (∀ n : ℕ,Tendsto (fun j : ℕ => f^[j] n) atTop atTop → ∃ j : ℕ,¬Squarefree (f^[j] n)) := by
    constructor
    · intro h
      have ends (n : ℕ) : ∃ j : ℕ, ¬ Squarefree (f^[j] n) := by
        obtain ⟨j,z|s⟩:=h n
        · exact ⟨j,z ▸ not_squarefree_zero⟩
        · exact ⟨j,s⟩
      exact ⟨fun n _ => ends n,fun n _ => ends n⟩
    · rintro ⟨cyc,esc⟩ n
      by_contra! h
      have aliveN : alive n:=fun j => (h j).2
      rcases dynamics aliveN with c|e
      · obtain ⟨j,bad⟩:=cyc n c
        exact bad (aliveN j)
      · obtain ⟨j,bad⟩:=esc n e
        exact bad (aliveN j)
  exact ⟨⟨fun n => ⟨g_sq n,f_g n⟩,fun _ => g_f⟩,
    tower,
    fun _ => inverse_escape,
    different,
    (fun A => by convert uniform_sieve A using 1; congr 1; ext x; simp only [Finset.mem_filter,quick]),
    (fun A N => by convert all_intervals A N using 1; congr 1; ext x; simp only [Finset.mem_filter,quick]),
    fun _ => dynamics,
    root_criterion,
    cycle_escape⟩

theorem squarefree_inverse : (∀ n : ℕ,Squarefree ((fun n : ℕ => ∏ p ∈ n.bitIndices.toFinset.image (Nat.nth Nat.Prime),p) n) ∧ f ((fun n : ℕ => ∏ p ∈ n.bitIndices.toFinset.image (Nat.nth Nat.Prime),p) n)=n) ∧
    (∀ n : ℕ,Squarefree n → (fun n : ℕ => ∏ p ∈ n.bitIndices.toFinset.image (Nat.nth Nat.Prime),p) (f n)=n) :=
  karttunen_facts.1

theorem terminal_components : ∀ n k : ℕ,(¬Squarefree (f^[k] n) ∧ ∀ j < k,Squarefree (f^[j] n)) ↔
    ∃! z : ℕ,¬Squarefree z ∧ (fun n : ℕ => ∏ p ∈ n.bitIndices.toFinset.image (Nat.nth Nat.Prime),p)^[k] z=n :=
  karttunen_facts.2.1

theorem unbounded_inverse_paths : ∀ z : ℕ,¬Squarefree z → Filter.Tendsto (fun j : ℕ => (fun n : ℕ => ∏ p ∈ n.bitIndices.toFinset.image (Nat.nth Nat.Prime),p)^[j] z) Filter.atTop Filter.atTop :=
  karttunen_facts.2.2.1

theorem every_stopping_time : ∀ k : ℕ,Set.Infinite {n : ℕ | ¬Squarefree (f^[k] n) ∧ ∀ j < k,Squarefree (f^[j] n)} :=
  karttunen_facts.2.2.2.1

theorem first_step_sieve : ∀ A : ℕ,623109060 ≤ ((Finset.Ico A (A+901800900)).filter (fun n : ℕ => ∃ k ≤ 1,f^[k] n=0 ∨ ¬Squarefree (f^[k] n))).card :=
  karttunen_facts.2.2.2.2.1

theorem all_interval_bounds : ∀ A N : ℕ,623109060*(N/901800900) ≤ ((Finset.Ico A (A+N)).filter (fun n : ℕ => ∃ k ≤ 1,f^[k] n=0 ∨ ¬Squarefree (f^[k] n))).card :=
  karttunen_facts.2.2.2.2.2.1

theorem nonterminating_dichotomy : ∀ n : ℕ,(∀ j : ℕ,Squarefree (f^[j] n)) →
    (∃ k : ℕ,0 < k ∧ f^[k] n=n) ∨ Filter.Tendsto (fun j : ℕ => f^[j] n) Filter.atTop Filter.atTop :=
  karttunen_facts.2.2.2.2.2.2.1

theorem root_classification : (type_of% @OMA.S_oeis_a285320.main) ↔ ∀ n : ℕ,∃ k z : ℕ,¬Squarefree z ∧ (fun n : ℕ => ∏ p ∈ n.bitIndices.toFinset.image (Nat.nth Nat.Prime),p)^[k] z=n :=
  karttunen_facts.2.2.2.2.2.2.2.1

theorem orbit_criterion : (type_of% @OMA.S_oeis_a285320.main) ↔ (∀ n : ℕ,(∃ k : ℕ,0 < k ∧ f^[k] n=n) → ∃ j : ℕ,¬Squarefree (f^[j] n)) ∧ (∀ n : ℕ,Filter.Tendsto (fun j : ℕ => f^[j] n) Filter.atTop Filter.atTop → ∃ j : ℕ,¬Squarefree (f^[j] n)) :=
  karttunen_facts.2.2.2.2.2.2.2.2

end ParallelA285320

namespace OMA.R_oeis_a285320_R2

open OMA.S_oeis_a285320 ParallelA285320

/-- Every periodic forward orbit contains a non-squarefree value. -/
def H1 : Prop :=
  ∀ n : ℕ,(∃ k : ℕ,0 < k ∧ f^[k] n=n) → ∃ j : ℕ,¬Squarefree (f^[j] n)

/-- Every forward orbit tending to infinity contains a non-squarefree value. -/
def H2 : Prop :=
  ∀ n : ℕ,Filter.Tendsto (fun j : ℕ => f^[j] n) Filter.atTop Filter.atTop → ∃ j : ℕ,¬Squarefree (f^[j] n)

theorem necessary (h : type_of% @OMA.S_oeis_a285320.main) : H1 ∧ H2 :=
  orbit_criterion.mp h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285320.main :=
  fun h₁ h₂ => orbit_criterion.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a285320_R2
