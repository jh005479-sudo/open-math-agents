import OMAReductions.R_oeis_a213536_R1

/-!
# Isolated jumps and the record list in Benstock’s cousin-prime recurrence

A long run of unit differences forces the next nonunit difference to be prime, even away from a fundamental collision. For the companion d+4, odd positions exclude every small prime factor that also divides the affine offset. The last section reduces the remaining cases to crowded records and misaligned factors. The embedded event trace certifies every record through index 1721558007301366154. Short intervals use direct gcds. Long intervals use parity-specific quotient bounds on complete prime factorizations. Lucas witnesses certify the large factors. The checker recomputes the differences and record comparisons from the registered recurrence.

The recurrence is due to Joseph Benstock (OEIS A213536 and A213537). The affine-offset observation also appears in the public desk note by perturbedmuffin and the merged reduction by @Mapika (PR #92267). @jarrettbranch registered the statement.
-/

namespace BenstockSieve
open OMA.S_oeis_a213536

private def argument (k : ℕ) := if k % 2 = 0 then k+5 else k+1

private theorem term {k : ℕ} (hk : 2 ≤ k) :
    a k = a (k-1) + Nat.gcd (argument k) (a (k-1)) := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+2 := ⟨k-2,by omega⟩
  change a (i+2)=a (i+1) + Nat.gcd (argument (i+2)) (a (i+1))
  rw [a]
  simp [argument,Nat.add_assoc]

private theorem jump {k : ℕ} (hk : 2 ≤ k) : d k = Nat.gcd (argument k) (a (k-1)) := by
  unfold d
  rw [term hk]; omega

private theorem straight {t n : ℕ} (ht : 2 ≤ t) (htn : t ≤ n)
    (ones : ∀ i, t ≤ i → i < n → d i=1) : a (n-1)=a (t-1)+(n-t) := by
  induction n,htn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have line := ih (fun i lo hi => ones i lo (by omega))
    have step := term (ht.trans hn)
    rw [←jump (ht.trans hn),ones n hn (by omega)] at step
    rw [show n+1-1=n by omega]
    omega

/-- A divisor of a jump reappears two periods back unless the intervening
differences contain another nonunit jump. -/
theorem earlier_of_divisor {n q : ℕ} (hq : 1 < q) (width : 2+2*q ≤ n)
    (hd : q ∣ d n) : ∃ t, n ≤ t+2*q ∧ t < n ∧ d t ≠ 1 := by
  by_contra! quiet
  let t := n-2*q
  have start : 2 ≤ t := by dsimp [t]; omega
  have reach : t+2*q=n := by dsimp [t];omega
  have last : t < n := by omega
  have same := straight start last.le (fun i lo hi => quiet i (by omega) hi)
  rw [jump (by omega)] at hd
  have left := hd.trans (Nat.gcd_dvd_left _ _)
  have right := hd.trans (Nat.gcd_dvd_right _ _)
  have qa : q ∣ argument t := by
    have par : t%2=n%2 := by omega
    have e : argument t = argument n-2*q := by
      unfold argument
      rw [par]; split <;> omega
    rw [e]; exact Nat.dvd_sub left (dvd_mul_left _ _)
  have qr : q ∣ a (t-1) := by
    have e : a (t-1)=a (n-1)-2*q := by omega
    rw [e]; exact Nat.dvd_sub right (dvd_mul_left _ _)
  have bad := Nat.dvd_gcd qa qr
  rw [←jump start,quiet t (by omega) last] at bad
  exact (by have := Nat.le_of_dvd (by decide : 0<1) bad; omega : False)

/-- A long run of ones makes the next nonunit jump prime, at either parity. -/
theorem isolated_prime {n : ℕ} (big : 1 < d n) (width : 2+2*(d n).sqrt ≤ n)
    (ones : ∀ t, n ≤ t+2*(d n).sqrt → t < n → d t=1) : (d n).Prime := by
  by_contra composite
  let q := (d n).minFac
  have prime : q.Prime := Nat.minFac_prime (by omega)
  have small : q ≤ (d n).sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) composite)
  obtain ⟨t,lo,hi,bad⟩ := earlier_of_divisor prime.one_lt (by omega) (Nat.minFac_dvd (d n))
  exact bad (ones t (by omega) hi)

/-- Odd positions test every common divisor of a proposed companion and the
affine offset, including when the record is not a fundamental collision. -/
theorem earlier_of_companion_factor {n q : ℕ} (hq : 1 < q) (width : 2+2*q ≤ n)
    (cong : a (n-1) ≡ n+1 [MOD q]) :
    ∃ t, n ≤ t+2*q ∧ t < n ∧ d t ≠ 1 := by
  by_contra! quiet
  let b := n / (2*q) * (2*q)
  have eqn : b+n%(2*q)=n := by dsimp [b]; exact Nat.div_add_mod' n (2*q)
  have rem := Nat.mod_lt n (by omega : 0<2*q)
  have even : b%2=0 := by dsimp [b]; simp [Nat.mul_mod]
  have bd : 2*q ≤ b := by
    have h : 1 ≤ n/(2*q) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    dsimp [b]; nlinarith
  let t := b-1
  have start : 2 ≤ t := by dsimp [t];omega
  have reach : n ≤ t+2*q := by dsimp [t];omega
  have last : t < n := by dsimp [t];omega
  have par : t%2 ≠ 0 := by dsimp [t];omega
  have qb : q ∣ t+1 := by
    rw [show t+1=b by dsimp [t];omega]
    exact dvd_trans (dvd_mul_left q 2) (dvd_mul_left _ _)
  have line := straight start last.le (fun i lo hi => quiet i (by omega) hi)
  have qr : a (t-1) ≡ t+1 [MOD q] := by
    apply Nat.ModEq.add_right_cancel' (n-t)
    rwa [←line,show t+1+(n-t)=n+1 by omega]
  have qa : q ∣ argument t := by simpa only [argument,if_neg par] using qb
  have bad := Nat.dvd_gcd qa ((qr.dvd_iff (dvd_refl q)).mpr qb)
  rw [←jump start,quiet t reach last] at bad
  have := Nat.le_of_dvd (by decide : 0<1) bad
  omega

theorem isolated_companion {n : ℕ} (width : 2+2*(d n+4).sqrt ≤ n)
    (ones : ∀ t, n ≤ t+2*(d n+4).sqrt → t < n → d t=1)
    (cong : a (n-1) ≡ n+1 [MOD (d n+4).minFac]) : (d n+4).Prime := by
  by_contra composite
  let q := (d n+4).minFac
  have prime : q.Prime := Nat.minFac_prime (by omega)
  have small : q ≤ (d n+4).sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) composite)
  obtain ⟨t,lo,hi,bad⟩ := earlier_of_companion_factor prime.one_lt (by omega) cong
  exact bad (ones t (by omega) hi)
end BenstockSieve

namespace A213536Events
open OMA.S_oeis_a213536

private def arg (j : ℕ) : ℕ := if j%2=0 then j+5 else j+1
private def gap (j c : ℕ) : ℕ := if j%2=0 then c-6 else c-2
private def increment (j c : ℕ) : ℕ := (arg j).gcd (gap j c)

theorem step {i c : ℕ} (hi : 1 ≤ i) (hc : 6 ≤ c) (v : a i=i+c) :
    a (i+1)=a i+increment (i+1) c ∧ d (i+1)=increment (i+1) c := by
  obtain ⟨t,rfl⟩ : ∃ t, i=t+1 := ⟨i-1,by omega⟩
  have recurrence : a (t+1+1)=a (t+1)+Nat.gcd (arg (t+1+1)) (a (t+1)) := by
    change a (t+2)=_
    rw [a]
    simp [arg,Nat.add_assoc]
  have e : a (t+1)=arg (t+1+1)+gap (t+1+1) c := by
    rw [v]; unfold arg gap; split <;> omega
  have eqn : a (t+1+1)=a (t+1)+increment (t+1+1) c := by
    unfold increment
    simpa only [e,Nat.gcd_self_add_right] using recurrence
  exact ⟨eqn,by simp only [d,Nat.add_sub_cancel,eqn];omega⟩

/-- Delta is constant between successive nonunit increments. -/
theorem linear_until {lo c hi : ℕ} (hl : 1 ≤ lo) (hc : 6 ≤ c) (v : a lo=lo+c)
    (quiet : ∀ i, lo < i → i < hi → increment i c=1) :
    ∀ i, lo ≤ i → i < hi → a i=i+c := by
  intro i hlim
  induction i,hlim using Nat.le_induction with
  | base => exact fun _ => v
  | succ i h ih =>
    intro hhi
    have pre := ih (by omega)
    have nextValue := (step (by omega : 1 ≤ i) hc pre).1
    rw [quiet (i+1) (by omega) hhi,pre] at nextValue
    omega

/-- A single division comparison excludes multiples of p with the required
quotient parity on the entire open interval. -/
private def skips (lo hi off parity p : ℕ) : Bool :=
  let a := (lo+off)/p+1
  let b := (hi-1+off)/p
  decide (b < a ∨ (a=b ∧ a%2 ≠ parity))

theorem skips_sound {lo hi off parity p k : ℕ} (pos : 0 < p)
    (safe : skips lo hi off parity p=true) (loK : lo < k) (hiK : k < hi)
    (shape : (k+off)%2=parity) (odd : p%2=1) : ¬p ∣ k+off := by
  rintro ⟨q,hq⟩
  have lower : (lo+off)/p < q := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm,←hq];omega)
  have upper : q ≤ (hi-1+off)/p := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm,←hq];omega)
  have parityq : q%2=parity := by
    rw [hq,Nat.mul_mod,odd] at shape
    simpa using shape
  simp only [skips,decide_eq_true_eq] at safe
  omega

theorem factors_cover {c q : ℕ} {ps : List ℕ} (prod : ps.prod=c)
    (primes : ∀ p ∈ ps, Nat.Prime p) (hq : Nat.Prime q) (dvd : q ∣ c) : q ∈ ps := by
  subst c
  induction ps with
  | nil =>
    exact (hq.not_dvd_one dvd).elim
  | cons p ps ih =>
    rw [List.prod_cons] at dvd
    rcases hq.dvd_mul.mp dvd with left | right
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (primes p (by simp))).mp left
      simp [eq]
    · exact List.mem_cons_of_mem p (ih (fun r h => primes r (by simp [h])) right)

theorem quiet_side {lo hi off parity c k : ℕ} {ps : List ℕ}
    (prod : ps.prod=c) (primes : ∀ p ∈ ps, Nat.Prime p)
    (ok : ps.all (fun p => decide (p%2=1) && skips lo hi off parity p)=true)
    (loK : lo < k) (hiK : k < hi) (shape : (k+off)%2=parity) : Nat.gcd (k+off) c=1 := by
  by_contra bad
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd bad
  have mem := factors_cover prod primes hp (hd.trans (Nat.gcd_dvd_right _ _))
  have passed := List.all_eq_true.mp ok p mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at passed
  exact skips_sound hp.pos passed.2 loK hiK shape passed.1 (hd.trans (Nat.gcd_dvd_left _ _))

theorem long_quiet {lo hi c : ℕ} (pe po : List ℕ)
    (fe : pe.prod=c-6) (fo : po.prod=c-2)
    (pre : ∀ p ∈ pe, Nat.Prime p) (pro : ∀ p ∈ po, Nat.Prime p)
    (se : pe.all (fun p => decide (p%2=1) && skips lo hi 5 1 p) = true)
    (so : po.all (fun p => decide (p%2=1) && skips lo hi 1 0 p) = true) :
    ∀ k, lo < k → k < hi → increment k c=1 := by
  intro k loK hiK
  unfold increment arg gap
  by_cases even : k%2=0
  · simp only [even,if_pos]
    exact quiet_side fe pre se loK hiK (by omega)
  · simp only [even]
    exact quiet_side fo pro so loK hiK (by omega)

end A213536Events

namespace A213536Events
open OMA.S_oeis_a213536

private structure State where
  pos : ℕ
  offset : ℕ
  top : ℕ
  records : List (ℕ × ℕ)
deriving DecidableEq

private structure Valid (s : State) : Prop where
  start : 2 ≤ s.pos
  big : 6 ≤ s.offset
  positive : 2 ≤ s.top
  value : a s.pos = s.pos+s.offset
  upper : ∀ k, 2 ≤ k → k ≤ s.pos → d k ≤ s.top
  attained : ∃ k, 2 ≤ k ∧ k ≤ s.pos ∧ d k=s.top
  exact_records : ∀ k v, (k,v) ∈ s.records ↔ k ≤ s.pos ∧ IsRecord k ∧ d k=v

private def initial : State := ⟨2,19,7,[(2,7)]⟩

theorem initial_valid : Valid initial := by
  have aa : a 2=21 := by decide +kernel
  have dd : d 2=7 := by decide +kernel
  have recordFact : IsRecord 2 := ⟨by decide,fun _ hl hh => by omega⟩
  refine ⟨by decide,by decide,by decide,aa,?_,⟨2,by decide,by decide,dd⟩,?_⟩
  · intro k lo hi
    change k ≤ 2 at hi
    have : k=2 := by omega
    simp [this,dd,initial]
  · intro k v
    change (k,v) ∈ [(2,7)] ↔ k ≤ 2 ∧ IsRecord k ∧ d k=v
    simp only [List.mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨le_rfl,recordFact,dd⟩
    · rintro ⟨hi,h,e⟩
      have := h.1
      have eq : k=2 := by omega
      exact ⟨eq,by simpa [eq,dd] using e.symm⟩

private def advance (s : State) (j v : ℕ) : State :=
  ⟨j,s.offset+v-1,max s.top v,if s.top < v then (j,v)::s.records else s.records⟩

theorem advance_valid {s : State} {j : ℕ} (hs : Valid s) (later : s.pos < j)
    (quiet : ∀ k, s.pos < k → k < j → increment k s.offset=1) :
    Valid (advance s j (increment j s.offset)) := by
  let v := increment j s.offset
  have start := hs.start
  have big := hs.big
  have pos := hs.positive
  obtain ⟨w,wlo,whi,we⟩ := hs.attained
  have lin := linear_until (by omega : 1 ≤ s.pos) big hs.value quiet
  have next {k : ℕ} (lo : s.pos < k) (hi : k ≤ j) :
      a k=(k-1+s.offset)+increment k s.offset ∧ d k=increment k s.offset := by
    have old := lin (k-1) (by omega) (by omega)
    have st := step (by omega : 1 ≤ k-1) big old
    rw [show k-1+1=k by omega,old] at st
    exact st
  obtain ⟨aj,dj⟩ := next later (le_refl j)
  change d j=v at dj
  have hv : 0 < v := by
    apply Nat.gcd_pos_of_pos_left
    unfold arg
    split <;> omega
  have flats {k : ℕ} (lo : s.pos < k) (hi : k < j) : d k=1 :=
    (next lo hi.le).2.trans (quiet k lo hi)
  have bounded {k : ℕ} (lo : 2 ≤ k) (hi : k < j) : d k ≤ s.top := by
    by_cases old : k ≤ s.pos
    · exact hs.upper k lo old
    · rw [flats (by omega) hi];omega
  have fresh : IsRecord j ↔ s.top < v := by
    constructor
    · intro recordFact
      have he := recordFact.2 w wlo (by omega)
      omega
    · intro lt
      exact ⟨by omega,fun k lo hi => (bounded lo hi).trans_lt (dj.symm ▸ lt)⟩
  have no_mid {k : ℕ} (lo : s.pos < k) (hi : k < j) : ¬IsRecord k := by
    intro recordFact
    have dlow := flats lo hi
    have hbig := recordFact.2 w wlo (by omega)
    omega
  refine ⟨by change 2 ≤ j;omega,by change 6 ≤ s.offset+v-1;omega,le_trans pos (le_max_left _ _),?_,?_,?_,?_⟩
  · change a j=j+(s.offset+v-1)
    change a j=j-1+s.offset+v at aj
    omega
  · intro k lo hi
    change k ≤ j at hi
    change d k ≤ max s.top v
    rcases hi.eq_or_lt with rfl|lt
    · rw [dj];exact le_max_right _ _
    · exact (bounded lo lt).trans (le_max_left _ _)
  · by_cases lt : s.top < v
    · exact ⟨j,by omega,le_refl _,dj.trans (max_eq_right lt.le).symm⟩
    · exact ⟨w,wlo,by change w ≤ j;omega,we.trans (max_eq_left (by omega)).symm⟩
  · intro k value
    change (k,value) ∈ (if s.top < v then (j,v)::s.records else s.records) ↔
        k ≤ j ∧ IsRecord k ∧ d k=value
    by_cases lt : s.top < v
    · simp only [lt,if_true,List.mem_cons,Prod.mk.injEq,hs.exact_records]
      constructor
      · rintro (⟨rfl,rfl⟩|⟨old,recordFact,e⟩)
        · exact ⟨le_rfl,fresh.mpr lt,dj⟩
        · exact ⟨by omega,recordFact,e⟩
      · rintro ⟨hi,recordFact,e⟩
        by_cases old : k ≤ s.pos
        · exact Or.inr ⟨old,recordFact,e⟩
        · have kj : k=j := by by_contra h; exact no_mid (by omega) (by omega) recordFact
          exact Or.inl ⟨kj,by simpa [kj,dj] using e.symm⟩
    · simp only [lt,if_false,hs.exact_records]
      constructor
      · rintro ⟨old,recordFact,e⟩
        exact ⟨by omega,recordFact,e⟩
      · rintro ⟨hi,recordFact,e⟩
        by_cases old : k ≤ s.pos
        · exact ⟨old,recordFact,e⟩
        · by_cases kj : k=j
          · exact False.elim (lt (fresh.mp (kj ▸ recordFact)))
          · exact False.elim (no_mid (by omega) (by omega) recordFact)
end A213536Events

namespace A213536Events

private abbrev Factors := List {p : ℕ // Nat.Prime p}

private def factorValues (fs : Factors) : List ℕ := fs.map Subtype.val

theorem all_prime (fs : Factors) : ∀ p ∈ factorValues fs, Nat.Prime p := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact q.property

private def sideCheck (lo hi c off parity : ℕ) (fs : Factors) : Bool :=
  let ps := factorValues fs
  decide (ps.prod = c) && ps.all (fun p => decide (p % 2 = 1) && skips lo hi off parity p)

private inductive Jump where
  | direct (atIndex : ℕ)
  | factored (atIndex : ℕ) (evenFactors oddFactors : Factors)

private def Jump.index : Jump → ℕ
  | .direct j | .factored j _ _ => j

private def Jump.clear (s : State) : Jump → Bool
  | .direct j =>
    (List.range (j-s.pos-1)).all (fun i => decide (increment (s.pos+1+i) s.offset = 1))
  | .factored j e o =>
    sideCheck s.pos j (s.offset-6) 5 1 e && sideCheck s.pos j (s.offset-2) 1 0 o

theorem Jump.quiet (s : State) (t : Jump) (pass : t.clear s = true) :
    ∀ k, s.pos < k → k < t.index → increment k s.offset = 1 := by
  cases t with
  | direct j =>
    intro k lo hi
    change k < j at hi
    change (List.range (j-s.pos-1)).all _ = true at pass
    have mem : k-s.pos-1 ∈ List.range (j-s.pos-1) := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp pass _ mem
    simpa only [decide_eq_true_eq,show s.pos+1+(k-s.pos-1)=k by omega] using h
  | factored j e o =>
    simp only [Jump.clear,sideCheck,Bool.and_eq_true,decide_eq_true_eq] at pass
    exact long_quiet _ _ pass.1.1 pass.2.1 (all_prime e) (all_prime o) pass.1.2 pass.2.2

private def run (s : State) : List Jump → Option State
  | [] => some s
  | t :: ts =>
    if s.pos < t.index ∧ t.clear s = true then
      run (advance s t.index (increment t.index s.offset)) ts
    else none

theorem run_valid {s finalState : State} (ts : List Jump) (hs : Valid s)
    (done : run s ts = some finalState) : Valid finalState := by
  induction ts generalizing s with
  | nil =>
    have e : s = finalState := Option.some.inj done
    exact e ▸ hs
  | cons t ts ih =>
    simp only [run] at done
    split at done
    · rename_i pass
      exact ih (advance_valid hs pass.1 (t.quiet s pass.2)) done
    · contradiction

end A213536Events

namespace A213536Events



/-- Binary modular exponentiation with an explicit bound on the bit length.
All products in the checker are ordinary natural-number operations. -/
private def powResidue (p g : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | k+1, e =>
    if e = 0 then 1 % p else
    let z := powResidue p g k (e/2)
    let sq := (z*z)%p
    if e%2=0 then sq else (g*sq)%p

theorem powResidue_eq (p g k e : ℕ) (bound : e < 2^k) :
    powResidue p g k e = g^e % p := by
  induction k generalizing e with
  | zero =>
    have he : e=0 := by simpa using bound
    simp [he,powResidue]
  | succ k ih =>
    rw [powResidue]
    split
    · rename_i he
      simp [he]
    · have half : e/2 < 2^k := by rw [pow_succ] at bound; omega
      rw [ih _ half]
      have square : ((g^(e/2)%p)*(g^(e/2)%p))%p = (g^(2*(e/2)))%p := by
        rw [←Nat.mul_mod,two_mul,pow_add]
      dsimp only
      rw [square]
      split
      · congr 2 <;> omega
      · rw [Nat.mul_mod_mod]
        have ex : e = 2*(e/2)+1 := by omega
        conv_rhs => rw [ex,pow_succ]
        rw [Nat.mul_comm]

theorem residue_one_iff {p g e : ℕ} (hp : 1 < p) (bound : e < 2^64) :
    (g : ZMod p)^e = 1 ↔ powResidue p g 64 e = 1 := by
  rw [powResidue_eq _ _ _ _ bound,←Nat.cast_pow,←(Nat.cast_one (R := ZMod p)),
    ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hp]

theorem lucas_residues (p g : ℕ) (f : List ℕ) (hp : 1 < p) (size : p ≤ 2^64)
    (hf : f.prod=p-1) (primes : ∀ q ∈ f, q.Prime) (one : powResidue p g 64 (p-1)=1)
    (others : ∀ q ∈ f, powResidue p g 64 ((p-1)/q)≠1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) ((residue_one_iff hp (by omega)).mpr one)
  intro q hq hd
  have hin := (Nat.mem_primeFactorsList_iff_dvd (by omega : p-1≠0) hq).mpr hd
  have hmem := (Nat.primeFactorsList_unique hf primes).mem_iff.mpr hin
  have small := Nat.div_le_self (p-1) q
  exact fun eqn => others q hmem ((residue_one_iff hp (by omega)).mp eqn)

end A213536Events

namespace A213536Events
end A213536Events


namespace A213536Events

/-- Table lookups are total. An out-of-range lookup returns zero and cannot
pass a successful primality check. -/
private def numberAt (table : Array (Array ℕ)) (i : ℕ) : ℕ := ((table[i/64]?).bind (fun block => block[i%64]?)).getD 0

private def Known (table : Array (Array ℕ)) (k : ℕ) : Prop := ∀ i, i < k → (numberAt table i).Prime

private def checkRow (table : Array (Array ℕ)) (i : ℕ) (item : ℕ × List ℕ) : Bool :=
  let p := numberAt table i
  let fs := item.2.map (numberAt table)
  decide (p = 2) ||
    (item.2.all (fun k => decide (k < i)) &&
    decide (1 < p ∧ p ≤ 2^64) && decide (fs.prod = p-1) &&
    decide (powResidue p item.1 64 (p-1) = 1) &&
    fs.all (fun q => decide (powResidue p item.1 64 ((p-1)/q) ≠ 1)))

theorem checkRow_prime {table : Array (Array ℕ)} {i : ℕ} {item : ℕ × List ℕ}
    (previous : Known table i) (h : checkRow table i item = true) :
    (numberAt table i).Prime := by
  simp only [checkRow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with two | h
  · rw [two];exact Nat.prime_two
  · refine lucas_residues _ _ _ h.1.1.1.2.1 h.1.1.1.2.2 h.1.1.2 ?_ h.1.2 ?_
    · intro q hq
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
      exact previous k (of_decide_eq_true (List.all_eq_true.mp h.1.1.1.1 k hk))
    · intro q hq
      exact of_decide_eq_true (List.all_eq_true.mp h.2 q hq)

private def rowsPass (table : Array (Array ℕ)) (k : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => true
  | row :: rest => checkRow table k row && rowsPass table (k+1) rest

theorem certifyRows {table : Array (Array ℕ)} (rows : List (ℕ × List ℕ)) {k : ℕ}
    (old : Known table k) (pass : rowsPass table k rows = true) :
    Known table (k+rows.length) := by
  induction rows generalizing k with
  | nil => simpa using old
  | cons row rest ih =>
    simp only [rowsPass,Bool.and_eq_true] at pass
    have one : Known table (k+1) := by
      intro i bound
      by_cases h : i=k
      · exact h ▸ checkRow_prime old pass.1
      · exact old i (by omega)
    have e : k + (row::rest).length = (k+1)+rest.length := by simp; omega
    rw [e]
    exact ih one pass.2

private def certifiedAt {table : Array (Array ℕ)} {k : ℕ} (h : Known table k) (i : ℕ) :
    {q : ℕ // Nat.Prime q} :=
  if bound : i < k then ⟨numberAt table i,h i bound⟩ else ⟨2,Nat.prime_two⟩

private def runDirect (s : State) : List ℕ → Option State
  | [] => some s
  | h::hs => (run s [.direct (s.pos+h)]).bind (fun next => runDirect next hs)

theorem direct_valid {s f : State} (distances : List ℕ) (hs : Valid s)
    (done : runDirect s distances = some f) : Valid f := by
  induction distances generalizing s with
  | nil => exact (Option.some.inj done) ▸ hs
  | cons h tail ih =>
    cases eqn : run s [.direct (s.pos+h)] with
    | none => simp [runDirect,eqn] at done
    | some next =>
      apply ih (run_valid _ hs eqn)
      simpa [runDirect,eqn] using done

private inductive Segment where
  | small (distances : List ℕ)
  | large (distance : ℕ) (evenIndices oddIndices : List ℕ)

private def runSegment (f : ℕ → {q : ℕ // Nat.Prime q}) (s : State) : Segment → Option State
  | .small distances => runDirect s distances
  | .large h e o => run s [.factored (s.pos+h) (e.map f) (o.map f)]

theorem segment_valid (f : ℕ → {q : ℕ // Nat.Prime q}) {s t : State} (g : Segment)
    (hs : Valid s) (eqn : runSegment f s g = some t) : Valid t := by
  cases g with
  | small ds => exact direct_valid ds hs eqn
  | large h e o => exact run_valid _ hs eqn

private def runSegments (f : ℕ → {q : ℕ // Nat.Prime q}) (s : State) : List Segment → Option State
  | [] => some s
  | g::gs => (runSegment f s g).bind (fun next => runSegments f next gs)

theorem segments_valid (f : ℕ → {q : ℕ // Nat.Prime q}) {s t : State}
    (groups : List Segment) (hs : Valid s) (eqn : runSegments f s groups = some t) : Valid t := by
  induction groups generalizing s with
  | nil => exact (Option.some.inj eqn) ▸ hs
  | cons g rest ih =>
    cases e : runSegment f s g with
    | none => simp [runSegments,e] at eqn
    | some next =>
      apply ih (segment_valid f g hs e)
      simpa [runSegments,e] using eqn

end A213536Events

namespace A213536Events


/-- Read up to 64 base-8192 fields. A nonzero field is a one-based index
into the prime table, and zero high fields terminate the row. -/
private def factorFields (word : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => if word=0 then [] else ((word % 8192)-1) :: factorFields (word/8192) k

/-- The last 13 bits encode the Lucas witness; earlier fields encode its
certified factors. Every decoded product and every witness is checked. -/
private def decodeWitness (word : ℕ) : ℕ × List ℕ :=
  (word % 8192, factorFields (word/8192) 64)

/-- Short positive step lengths occupy consecutive nine-bit fields. -/
private def stepFields (word : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => if word=0 then [] else (word % 512) :: stepFields (word/512) k

private def shortSteps (words : List ℕ) : List ℕ := words.flatMap (fun w => stepFields w 24)

private def numbers00 : Array ℕ := #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311]
private def numbers01 : Array ℕ := #[313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719]
private def numbers02 : Array ℕ := #[727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163]
private def numbers03 : Array ℕ := #[1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1409,1423,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627]
private def numbers04 : Array ℕ := #[1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1811,1823,1831,1847,1861,1867,1871,1877,1879,1889,1901,1907,1913,1931,1933,1949,1973,1979,1987,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2129,2131,2137,2141,2143,2153,2179,2203,2207]
private def numbers05 : Array ℕ := #[2237,2239,2251,2267,2273,2281,2287,2293,2297,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2423,2441,2447,2459,2467,2473,2477,2521,2531,2539,2543,2549,2551,2557,2591,2609,2617,2621,2647,2657,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791]
private def numbers06 : Array ℕ := #[2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3209,3221,3229,3251,3253,3257,3271,3299,3301,3307,3323,3329,3343,3347,3359,3361,3389,3407,3413,3433,3449]
private def numbers07 : Array ℕ := #[3457,3463,3467,3469,3491,3499,3511,3517,3527,3533,3539,3541,3547,3557,3559,3581,3583,3593,3613,3617,3623,3631,3637,3643,3659,3671,3677,3691,3697,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3851,3853,3863,3881,3907,3911,3919,3923,3943,3947,3967,3989,4001,4003,4007,4019,4021,4049,4051,4057,4091,4093,4099,4133]
private def numbers08 : Array ℕ := #[4139,4157,4159,4177,4211,4219,4229,4241,4259,4271,4273,4283,4297,4349,4357,4363,4373,4391,4397,4409,4421,4423,4447,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4583,4597,4603,4637,4643,4651,4663,4673,4691,4703,4721,4723,4729,4759,4783,4789,4793,4801,4817,4831,4861,4871,4877,4889,4909,4919,4931,4933,4937,4943]
private def numbers09 : Array ℕ := #[4951,4967,4969,4993,5003,5009,5011,5039,5051,5077,5087,5101,5113,5147,5179,5227,5231,5237,5261,5273,5279,5281,5303,5309,5323,5333,5347,5351,5393,5419,5431,5437,5443,5449,5479,5503,5507,5519,5527,5557,5569,5581,5591,5639,5657,5683,5689,5693,5741,5783,5813,5839,5849,5857,5867,5881,5897,5903,5927,5939,5953,6007,6011,6029]
private def numbers10 : Array ℕ := #[6047,6053,6079,6091,6101,6113,6131,6133,6143,6173,6203,6211,6217,6229,6247,6257,6269,6271,6277,6287,6317,6329,6337,6343,6353,6367,6373,6379,6397,6449,6469,6481,6491,6521,6529,6551,6571,6577,6581,6607,6653,6659,6661,6701,6703,6709,6733,6761,6779,6791,6803,6827,6833,6841,6857,6883,6911,6947,6949,6961,6971,6977,6991,6997]
private def numbers11 : Array ℕ := #[7001,7027,7069,7079,7121,7127,7187,7193,7213,7229,7247,7309,7321,7333,7349,7369,7417,7451,7457,7459,7477,7481,7487,7499,7507,7529,7541,7559,7589,7591,7603,7607,7621,7649,7669,7681,7691,7717,7727,7741,7753,7793,7829,7853,7867,7877,7879,7901,7907,7919,7927,7933,7937,8009,8011,8017,8053,8059,8069,8081,8087,8089,8093,8117]
private def numbers12 : Array ℕ := #[8123,8161,8171,8179,8231,8233,8237,8273,8287,8293,8297,8317,8353,8363,8369,8387,8423,8429,8447,8513,8521,8527,8573,8599,8623,8629,8663,8669,8689,8693,8699,8719,8731,8741,8761,8819,8821,8893,8929,8941,8951,8963,8969,9007,9011,9013,9029,9059,9067,9091,9103,9127,9133,9157,9181,9199,9203,9209,9221,9239,9281,9293,9323,9337]
private def numbers13 : Array ℕ := #[9349,9397,9413,9421,9433,9437,9473,9479,9511,9533,9539,9643,9649,9661,9679,9689,9697,9769,9787,9791,9901,9923,9929,9967,9973,10007,10009,10061,10067,10069,10079,10091,10099,10141,10253,10259,10267,10273,10303,10333,10429,10433,10453,10457,10463,10529,10531,10589,10597,10613,10627,10631,10639,10651,10709,10711,10729,10753,10781,10789,10837,10859,10909,10937]
private def numbers14 : Array ℕ := #[10939,10973,10979,10987,10993,11057,11059,11069,11087,11113,11117,11171,11251,11261,11273,11279,11287,11299,11311,11317,11329,11369,11411,11443,11447,11471,11483,11503,11527,11549,11579,11587,11621,11689,11699,11731,11743,11777,11789,11813,11827,11831,11839,11867,11897,11903,11909,11923,11941,11981,12041,12049,12101,12119,12149,12163,12251,12269,12289,12323,12347,12433,12451,12457]
private def numbers15 : Array ℕ := #[12491,12503,12511,12601,12611,12689,12721,12791,12799,12893,12919,12979,13001,13007,13121,13151,13159,13183,13249,13291,13331,13337,13411,13417,13421,13457,13537,13553,13597,13669,13679,13681,13693,13757,13789,13829,13831,13877,13883,13901,13907,13913,13921,13933,14011,14057,14159,14281,14347,14387,14431,14461,14489,14519,14591,14621,14629,14669,14683,14723,14731,14737,14747,14753]
private def numbers16 : Array ℕ := #[14759,14767,14771,14831,14851,14869,14897,14923,14929,14939,14947,14969,14983,15137,15173,15233,15299,15307,15331,15427,15461,15581,15607,15667,15679,15733,15791,15803,15877,15907,15913,15923,16007,16069,16097,16103,16127,16139,16231,16349,16411,16421,16477,16493,16547,16573,16603,16649,16691,16693,16703,16747,16883,16901,16903,16921,17159,17183,17317,17321,17327,17333,17359,17383]
private def numbers17 : Array ℕ := #[17417,17483,17491,17497,17509,17569,17573,17579,17623,17761,17783,17789,17863,17921,18059,18089,18119,18191,18329,18353,18397,18401,18413,18443,18481,18493,18701,18719,18749,18793,18899,18959,19031,19069,19157,19211,19231,19273,19301,19417,19423,19441,19471,19483,19501,19571,19583,19597,19609,19681,19763,19801,19963,20107,20149,20177,20249,20323,20393,20399,20747,20773,20897,20921]
private def numbers18 : Array ℕ := #[20939,20983,21019,21031,21059,21067,21089,21149,21179,21187,21211,21221,21247,21277,21283,21419,21487,21517,21563,21577,21589,21601,21647,21649,21701,21737,21787,21841,21961,21977,22027,22111,22123,22133,22153,22157,22159,22307,22343,22391,22433,22541,22567,22697,22717,22721,22727,22751,22811,22853,22871,22907,22943,23057,23059,23071,23167,23293,23327,23333,23357,23417,23531,23537]
private def numbers19 : Array ℕ := #[23677,23687,23789,23869,23977,23981,24097,24103,24109,24203,24281,24317,24337,24359,24379,24551,24683,24709,24749,24821,24841,24943,24967,25147,25153,25247,25373,25423,25457,25523,25541,25561,25577,25621,25673,25679,25703,25763,25771,25841,25939,25951,25981,26003,26227,26249,26297,26347,26417,26423,26539,26713,26777,26863,26879,26881,26891,26951,26959,26981,27017,27043,27059,27191]
private def numbers20 : Array ℕ := #[27253,27271,27283,27337,27409,27457,27539,27551,27673,27739,27749,27791,27817,27851,27901,27947,27967,28069,28283,28297,28319,28351,28387,28513,28591,28631,28697,28753,28813,28859,29009,29023,29063,29077,29131,29137,29147,29179,29191,29339,29347,29531,29819,30161,30347,30389,30467,30529,30671,30727,30829,30931,30971,31123,31231,31249,31267,31319,31327,31741,31847,32029,32057,32191]
private def numbers21 : Array ℕ := #[32467,32561,32771,32843,32957,32987,33211,33247,33287,33343,33349,33521,33589,33629,33713,33857,34019,34319,34351,34369,34471,34667,34841,34919,35051,35111,35267,35423,35573,35591,35597,35753,35951,35983,36013,36073,36187,36191,36229,36269,36343,36373,36469,36479,36677,36767,36779,36787,36887,36919,37013,37019,37057,37253,37379,37483,37561,37643,37783,37799,38351,38543,38737,38821]
private def numbers22 : Array ℕ := #[38953,39133,39161,39181,39191,39877,40177,40277,40429,40493,40699,40867,40879,41149,41177,41243,41609,41617,41761,41879,41893,41897,41983,42187,42193,42197,42223,42307,42359,42467,42487,42509,42557,42649,42841,43151,43207,43313,43403,43457,43573,43781,43973,44129,44281,44417,44501,44657,44701,44729,44771,45077,45191,45247,45343,45503,45569,45599,45673,45707,46099,46183,46237,46279]
private def numbers23 : Array ℕ := #[46349,46477,46727,46751,47041,47059,47087,47293,47387,47501,47581,47629,47701,47843,48017,48109,48193,48197,48271,48337,48571,48731,49037,49103,49253,49277,49279,49477,49499,49891,49921,50119,50723,50893,51043,51061,51307,51343,51347,51407,51439,51683,51803,51991,52103,52183,52883,53087,53639,54013,54037,54049,54559,54577,54631,54721,54773,54941,55079,55207,55339,55469,56009,56087]
private def numbers24 : Array ℕ := #[56299,56359,56383,56437,56467,56509,56659,56711,56891,57349,57839,57847,57859,57973,58057,58189,58453,58741,59069,59093,59341,59369,59539,59669,60427,60607,60623,60779,60961,61409,61417,61441,61559,61949,62131,62137,62383,63467,63527,63629,63649,63863,63907,64037,64217,64231,64667,64693,64781,64951,65027,65123,65543,65687,65701,66109,66173,66221,66413,66523,67043,67141,67271,67339]
private def numbers25 : Array ℕ := #[67427,67601,67939,67967,68041,68219,68329,68639,68713,68899,69341,69439,69761,70663,70687,71353,71419,72221,73327,73589,73613,73693,73771,73907,74027,74101,74203,74353,74383,74759,75161,75167,75209,75941,75967,76003,76163,76283,76289,77171,77773,77893,78437,78439,78553,78593,78889,78919,79397,79423,79433,79589,79843,80153,80429,80473,80557,80669,80677,80833,80989,81223,81293,81307]
private def numbers26 : Array ℕ := #[81343,81439,81637,81839,82073,82939,83093,83221,83423,83477,83497,83609,84319,84421,84463,84631,84719,84761,85009,85021,85523,85793,86083,86269,86627,86753,86857,87149,88241,88463,88493,88993,89041,89069,89371,89459,89657,89963,90127,91139,91373,91591,91811,92083,92177,92203,92467,92699,93139,93497,93923,93971,94121,94421,94811,95461,95539,95603,95633,95789,96043,96329,96457,96461]
private def numbers27 : Array ℕ := #[96581,96763,97001,97117,97157,97301,97387,97463,97607,97789,97829,98129,98507,98641,98849,99581,100411,100613,100799,100907,101207,101399,101749,101839,101879,101917,102253,102967,103099,104999,105071,105503,105983,106661,107101,107119,107563,107837,108131,109279,109547,109721,109751,109829,110237,110251,110821,110939,110969,111997,112207,112501,112927,113189,113513,113537,113783,113899,114199,114229,114329,114773,114781,115319]
private def numbers28 : Array ℕ := #[115589,117427,117809,118619,119101,119191,119851,120847,120941,121189,121291,121531,121661,122279,122363,122861,122891,123031,123449,124493,124529,124567,124909,125743,128377,128659,129901,130003,130121,130477,130811,131231,131441,131489,131591,131617,131909,132347,132667,133993,134053,134293,135431,135781,136541,136751,137363,137537,138427,138637,138683,138893,139429,139921,140111,140177,140837,141223,141601,142123,142591,142607,142811,142867]
private def numbers29 : Array ℕ := #[144031,144311,144583,144709,145771,146291,147227,147977,149411,149629,149759,150323,151381,151883,152249,153409,153689,154153,154409,154849,155047,155209,155833,155851,156353,157999,158663,159179,160201,162017,162293,163627,164147,164173,164701,164771,164837,165079,166063,166471,166597,167177,167381,167437,168491,168913,169151,169667,170881,171023,171047,171329,172049,172519,172859,173039,173827,174077,174347,174413,174583,174617,176129,176857]
private def numbers30 : Array ℕ := #[176927,177127,177893,178261,179407,179689,179833,180749,180847,182431,184031,187507,188249,190369,190823,191561,192979,193163,193649,194353,194507,194809,194813,195493,195659,197117,197311,197507,198221,199601,200329,200699,201581,201599,202309,202841,204161,204667,205817,206177,206179,207041,207367,208003,210283,211007,211217,212677,212909,213019,213307,213881,214211,214663,214817,215459,216263,216289,217057,217121,217351,217619,219503,219941]
private def numbers31 : Array ℕ := #[219983,220063,220361,221831,221987,222007,225299,225493,226087,227303,227989,229309,229939,230773,232417,235699,236261,237331,239263,239807,241249,244703,245723,247651,247781,248141,248579,248737,252709,252731,254773,255887,256211,257281,260317,261739,262187,263849,264403,265157,265427,266089,266093,269317,269879,270163,270551,271811,272227,273929,274243,274583,280223,280597,281803,281993,283571,286001,286129,288383,288817,289273,289417,290023]
private def numbers32 : Array ℕ := #[291101,292081,292309,294223,294439,294773,295663,296473,299447,302567,303029,304013,304417,304477,304501,305521,306511,307733,308521,309731,312553,313399,314747,315677,317077,319351,320821,320923,321247,321367,321947,322709,322921,323003,324587,324893,325079,327667,327979,330199,330509,330697,330793,333719,333989,334021,334693,335021,335729,336983,336997,337261,338293,338993,339679,339907,340037,340519,342659,343253,345817,350351,350747,352081]
private def numbers33 : Array ℕ := #[353711,354619,358373,359263,364717,367823,368647,370091,370241,370793,372497,373019,373951,376577,376841,379097,379513,380329,380591,380629,382241,383221,383321,383489,383821,384581,389773,390289,390343,390739,390743,392131,392213,392473,393143,393739,396353,398129,400657,401077,402847,403001,403163,404191,404197,404699,405607,405683,408643,408691,409261,410119,412253,412397,415603,417317,418799,419423,419929,420779,421241,424861,425273,426661]
private def numbers34 : Array ℕ := #[428489,429007,430921,431107,431983,432527,434243,434689,439883,440723,441193,442291,443629,443777,444271,444443,446767,448373,449693,457001,457139,458791,458947,460409,461009,463219,463649,465901,466357,468289,473999,474959,474983,475789,477857,478627,480049,480299,480919,481447,483389,483551,484397,484691,493481,495821,496871,497197,498013,499021,499309,502973,503927,504929,510127,511201,517733,518597,519997,520921,521831,524957,525163,525373]
private def numbers35 : Array ℕ := #[527699,528763,529577,529961,530969,533959,534511,536213,536461,536609,538051,538739,542489,548459,549509,549979,555349,558413,560039,560393,566677,567143,567389,567949,569057,570013,571201,574099,574219,576769,579539,581429,582181,582203,583753,584347,589123,591847,594397,596081,597269,597899,601819,603679,604829,609113,610331,613451,617269,618671,619921,622109,623017,627083,627251,631307,633937,634597,637423,638459,644363,644557,650599,651439]
private def numbers36 : Array ℕ := #[651913,653797,655289,657289,660949,663599,663959,664253,671383,675131,677627,679793,688393,694879,697441,699289,706051,706603,712417,712429,718271,726623,727747,728971,732731,738791,743803,747497,749729,752291,754781,759739,761183,761477,762373,764521,770771,781969,781973,785033,787807,790051,791933,795329,802649,806639,811493,811697,815627,817013,821489,821803,826907,831617,833269,833477,834259,847339,847367,850679,855431,856847,857671,863123]
private def numbers37 : Array ℕ := #[866083,866653,868267,872203,876569,886537,891421,892597,894073,894119,899387,901973,914279,920651,921013,924041,924997,927569,935621,946873,948091,952813,965189,969721,972079,980293,986963,989239,989743,991387,991643,992461,1002887,1004287,1004449,1005701,1007723,1012489,1013053,1013843,1014263,1019093,1035467,1040447,1041269,1041673,1045391,1051333,1063919,1066693,1070417,1074889,1080803,1087259,1090927,1092127,1092821,1096919,1099421,1122389,1124443,1131869,1137733,1142311]
private def numbers38 : Array ℕ := #[1143487,1145999,1154129,1154651,1157669,1163989,1170397,1172939,1173173,1177621,1183121,1186001,1187047,1187353,1191979,1198297,1207039,1208069,1213367,1228181,1234703,1236527,1237063,1240741,1243013,1257953,1266487,1267303,1268849,1275569,1276679,1285267,1285993,1287541,1298047,1299223,1301879,1306439,1318459,1341619,1376377,1381409,1402873,1420633,1440499,1445413,1445831,1449521,1453597,1460161,1465393,1482199,1489261,1493273,1495601,1508293,1516693,1531631,1541209,1559431,1563967,1563971,1569307,1578389]
private def numbers39 : Array ℕ := #[1593379,1600153,1609969,1614229,1614463,1620391,1622987,1626893,1635943,1639829,1654351,1659629,1664501,1672331,1673849,1674649,1678021,1680557,1690901,1696511,1699393,1701841,1730299,1739251,1751851,1753139,1764817,1772557,1780873,1782611,1792319,1796947,1802393,1803947,1804507,1815361,1838869,1840961,1859971,1865443,1867949,1868561,1886509,1901551,1901563,1902367,1907291,1943827,1949359,1955711,1980877,1984571,1990969,1992481,2006353,2009593,2009857,2010031,2014099,2020171,2024371,2028527,2035361,2037857]
private def numbers40 : Array ℕ := #[2038849,2061041,2064589,2073937,2080963,2081843,2082539,2103769,2109179,2110981,2125451,2127077,2139521,2142823,2147657,2152159,2171243,2173907,2180501,2183899,2188993,2193419,2196401,2207321,2221447,2221829,2241523,2254513,2265797,2300513,2327251,2367389,2375339,2378653,2395721,2398789,2416157,2422873,2429269,2434001,2438957,2444639,2458633,2472931,2487619,2508641,2515907,2530009,2574043,2584411,2586643,2615357,2671297,2686547,2704771,2706593,2728067,2745761,2753851,2767229,2776129,2794639,2800703,2842031]
private def numbers41 : Array ℕ := #[2857403,2865509,2928283,2942561,2948677,2956631,2969167,2972369,3007423,3038467,3055211,3056083,3060763,3073771,3075209,3076649,3128887,3128891,3130451,3152239,3167453,3200929,3231451,3236509,3246613,3255247,3317009,3340349,3343853,3357451,3366497,3393023,3434609,3452203,3474547,3477697,3489571,3559979,3578737,3592639,3641563,3648797,3699613,3733159,3740419,3760789,3803623,3831221,3832177,3846127,3925631,3939673,3944767,3952981,3956957,3961981,3966541,3967357,3975529,3976019,3985519,3995437,4004753,4022581]
private def numbers42 : Array ℕ := #[4068529,4086377,4097167,4148003,4250149,4250903,4264339,4275547,4281619,4303613,4314943,4325281,4328879,4389223,4392523,4423603,4433959,4448419,4479803,4485629,4485823,4526461,4540201,4574239,4577957,4640369,4654217,4719097,4719901,4728121,4770313,4818743,4820341,4838633,4873993,4889279,4924721,4935653,4954487,4968133,4971181,4974023,4983131,5025589,5066881,5067781,5096111,5128463,5143217,5158921,5162459,5216269,5242313,5244319,5273837,5384219,5395669,5400443,5448979,5452723,5460449,5479631,5491523,5492219]
private def numbers43 : Array ℕ := #[5554537,5566751,5584097,5615651,5633297,5634151,5644927,5670451,5672827,5719291,5730397,5740991,5779841,5781637,5784091,5837387,5841587,5922253,5934133,5938459,5948323,6012511,6064771,6071551,6154273,6187277,6258649,6258653,6281237,6334907,6362633,6406151,6598741,6706009,6774847,6781559,6805433,6826399,6906637,7000157,7124171,7187743,7188703,7189339,7207129,7248049,7429343,7444231,7464529,7527589,7530349,7531541,7573921,7668667,7670317,7702073,7747153,7748479,7756429,7788593,7895747,7909133,7980311,7985323]
private def numbers44 : Array ℕ := #[8006513,8024563,8157463,8303131,8351851,8366461,8492713,8611439,8615287,8625073,8697127,8712827,8746813,8750191,8755973,8774317,8840963,8855747,8918209,8955043,9016499,9073709,9170129,9190529,9236137,9253259,9383513,9498583,9511591,9607357,9617297,9686363,9703297,9753637,9786991,9818177,9871307,9925709,9966263,10003583,10150793,10175521,10177507,10405049,10419881,10444963,10508291,10527281,10535669,10697053,10743409,10762231,10790621,10814359,10921831,10983047,11016277,11050519,11074927,11167571,11181787,11185529,11315779,11355283]
private def numbers45 : Array ℕ := #[11378053,11453513,11492737,11522479,11584057,11649251,11729569,11772391,11787493,11887091,11973361,12006941,12099803,12258293,12285521,12390883,12485779,12517667,12521473,12522439,12522443,12593681,12680267,12838649,12846061,12984487,13027459,13159033,13423981,13757563,13917181,14067227,14283173,14380241,14455537,14481617,14508743,14564311,14664857,14693719,14695523,14724109,14788909,14849771,15126049,15149969,15205451,15276763,15291307,15405241,15484061,15567197,15594311,15622549,15700661,15779069,15818267,16427249,16713953,16718987,17014883,17306213,17445497,17547353]
private def numbers46 : Array ℕ := #[17807077,18361249,18381059,18405671,18880843,19047773,19095809,19360441,19862197,19932527,20004323,20032021,20114021,20130223,20130757,20231011,20382023,20423147,20427089,20474221,20537969,20678431,21087529,21197117,21319759,21522491,21648647,21726703,21751027,22089113,22157269,22214471,22266911,22309271,22840091,22972003,23354333,23398657,23491907,23516747,23610709,23713451,23893589,23987891,24199607,24338533,24777719,24877891,25045103,25046027,25047859,25047863,25187363,25224317,25245229,25371407,25532569,25541809,25708643,25889659,26192711,26330641,26338399,26448143]
private def numbers47 : Array ℕ := #[26634469,26708863,26819521,26931977,26974951,27099389,27250943,27272747,27462007,27476873,27514471,28114213,28163699,28218341,28321903,28416613,28466069,28482143,28532899,28566347,28794901,28872113,28976947,29184719,29293001,29461309,29778319,29943491,30143761,30410903,30434699,30552989,30950921,31039717,31216583,31631059,31941293,32066017,32071313,32287943,32832971,32854499,32957581,33214063,33367247,33774701,34039639,34071803,34147187,34256471,34857247,34996211,35467063,35915773,36011237,36443521,36444587,36811343,37524989,38043749,38205641,38466949,38758229,38812261]
private def numbers48 : Array ℕ := #[38884081,39755291,39846269,40228043,40289993,40353571,40616857,40803881,40843921,42144577,42291437,42416321,43126459,43241389,43282403,43801319,44061617,44194177,44618543,44625131,45122123,45421133,45443527,45510893,46244921,46811971,46822987,47426903,47603393,47821349,48075373,48356023,49142089,49324511,50095777,50095781,50647481,51019979,51085943,51203483,52080389,52096393,52408409,52567789,52570871,52630583,52747393,54581557,55805609,56421221,56595271,56922449,57840911,57907999,58292761,58369439,58968521,60130379,60142289,61123921,61658551,62433167,62749439,62965657]
private def numbers49 : Array ℕ := #[63832897,64182319,64575887,64648681,65525389,65876651,66092443,67876139,68464673,69504343,69532291,70562617,70699669,70846109,70952443,71200177,71350673,71950631,72546449,73015099,73052509,73771361,74118251,74487877,74693251,75306559,75512209,75715163,76125251,76346233,76651583,76930013,77232499,78948941,79304213,79820131,80162569,80245631,80600977,80828927,81719879,81782219,82077911,82077943,82955773,83011547,83054353,85337191,85669897,85823477,85918223,86235581,86595181,86598329,86667767,86722969,89451811,89484233,90152389,90740567,91086319,91113067,91559141,91742197]
private def numbers50 : Array ℕ := #[93332663,93538813,93769007,94178663,94529131,95415433,95664463,95914237,96315029,100192247,100195871,100197649,100197653,101065219,102901049,104111957,105071677,105072967,105284119,105743917,105957997,106439513,106822927,108311557,110070361,110540459,112099573,112652773,113557349,114111563,117600563,119090093,121242943,123604447,127459097,128264069,130863107,134606183,135529439,135893083,137795981,138403361,138590377,141655819,141692219,141728107,142268149,142701347,142784947,143280689,143444867,145345789,147887983,148239901,149220691,149430487,150477611,154572101,155701547,156563137,159035741,159101209,159505051,159817481]
private def numbers51 : Array ℕ := #[160130261,163896449,167119409,170670881,171342989,172367389,173119351,174444761,175395833,175797581,177538307,179118487,179268931,180862567,182025121,185696843,187138687,190110313,191601763,194322407,194339617,194341313,198195931,200395961,200396897,200397623,200399233,200401181,200401699,200401703,200402201,203485739,204254777,205225613,207898069,208430239,209295971,210110081,211166317,212091767,213913321,213967639,221071363,221080919,221231617,222541673,225715823,226016117,228734819,229429621,232847201,236911369,236951459,240384253,242153399,243234721,243477593,245190791,252059107,252867463,252925879,254381947,254665903,256375897]
private def numbers52 : Array ℕ := #[258645539,259867897,263926543,267203177,268141193,278660867,281344541,282078361,283435637,285566591,286461737,288922589,289864639,290022637,290130601,297694807,297923233,299653267,301528769,302942749,304185643,313542937,314312533,318573877,321341131,323475041,328886699,329234459,330457691,336500207,336521761,336642407,339292981,339674441,341765051,342326071,344974873,347045467,347435201,348577331,348709069,349956071,350791667,351219331,353608261,357078607,360130843,360975221,362149867,364452269,366281891,367621181,367687603,372409007,374420609,375488339,376785583,381444979,383573821,387295147,387455323,388683041,388879597,400700381]
private def numbers53 : Array ℕ := #[400804399,400804403,402829121,409084679,410451227,412920643,419023799,421545767,429116581,432348349,432394619,441776347,445410367,445803989,454290979,457721897,458635451,460435427,462222589,464255699,465694403,475825279,476528803,483138169,484944169,485887651,489591299,492548207,494155777,497667217,499357993,502015127,502867513,514091953,514114973,515156849,517110413,520963931,522517031,531697949,536836921,546606989,548814619,550698857,562655101,564632539,565071979,567174787,577664491,586373189,597078017,616524281,620146987,620351077,631533589,636516787,637740461,645657137,663048151,670167451,675078097,675494021,681697309,683515969]
private def numbers54 : Array ℕ := #[683530103,685129421,692401769,695088923,696564767,696580949,702052291,702714503,703414553,705846907,708524519,710210533,715039093,716061319,736138993,744377297,771458749,778500953,786304669,792887009,794391677,801609157,801609161,801625691,808155767,810152353,811594793,828028781,830445401,838047599,851429317,858681937,874228039,878366779,884017243,896582923,898336919,902159543,920385311,929353487,943630463,974804569,989299681,994268117,994536607,1010401079,1026112553,1028023049,1034596103,1049015609,1050252629,1052841191,1053020921,1064178781,1069152041,1082561203,1116114317,1118853949,1127672653,1129160971,1133537753,1160090549,1170927143,1174056083]
private def numbers55 : Array ℕ := #[1187784287,1189175587,1189824697,1193615347,1194990053,1203665623,1228448471,1231406861,1257120911,1269522017,1272285929,1275900991,1297894363,1304158469,1307857471,1320498577,1323658529,1330045007,1338546841,1339546997,1340781787,1348410407,1349223517,1355402621,1368860903,1398041587,1435786447,1440614687,1440646301,1442305519,1450470947,1473631837,1486815503,1529884981,1549821293,1597561883,1602771493,1603218313,1603219063,1603228573,1603251379,1603251383,1623348913,1667261303,1671771397,1690016191,1693979867,1737877643,1750702549,1801199473,1802195671,1824398501,1831593781,1847977739,1913576141,1931876123,1936085119,1965683561,1967192443,1982534717,1988786659,2014499651,2087166437,2097221869]
private def numbers56 : Array ℕ := #[2100505259,2119911341,2139133211,2175230711,2181393817,2199890089,2213048647,2268699149,2280454313,2294550287,2299221157,2341854287,2350045199,2384018323,2401836649,2411400137,2481239549,2491630591,2524254133,2567860193,2639326853,2649628199,2649974599,2666365633,2698257769,2707220357,2713237781,2716146149,2717395529,2717493199,2734063877,2799869251,2802214253,2818251607,2827109249,2882622409,2887499359,2887801769,2980203953,2983346801,3014249809,3044076103,3114202321,3133888489,3160407821,3206503427,3206538407,3206541787,3206541791,3224039081,3254064409,3275830991,3281965871,3368496367,3375106643,3383592427,3447635729,3477962809,3506872969,3582468103,3664149661,3706100569,3713202301,3719194667]
private def numbers57 : Array ℕ := #[3777713441,4015668871,4078386709,4083917179,4114425047,4139583947,4141193611,4154220703,4169222413,4189138381,4248888361,4252845523,4273668193,4296372263,4664191513,4670353183,4704876487,4748233951,4869443239,5084039731,5228972711,5243668201,5300524883,5424806951,5448525419,5490661079,5523288607,5542544261,5566278089,5572647593,5615112749,5659563631,5755968217,5835423611,5942687563,5945142331,6044730751,6157558469,6158559403,6304350317,6320815643,6323721091,6413084807,6413142973,6413144737,6413144741,6414912247,6458261561,6685086349,6853047427,6999179189,7077764227,7204797893,7265445883,7399166113,7421143811,7554772639,7781699669,7787340629,7791935611,7922991463,8019810629,8164475201,8209024541]
private def numbers58 : Array ℕ := #[8280779183,8290066669,8299621373,8403374143,8607551191,8725671901,9148580767,9177305453,9739137517,10087004833,10169680387,10248274129,10267418179,10287696779,10340881093,10537418767,10793125307,10820521213,10825696099,10985898701,10993917791,10995934519,11137572637,11198596973,11401388177,11603748887,11603767577,11690729807,11741018879,12001530889,12106846877,12158356949,12410649913,12421915859,12457090159,12753466391,12789590813,12816091961,12826289807,12826290293,12826393273,12826393277,12916609781,13460870441,13506748769,13604910577,13964660467,14124546199,14409595787,14902220897,15039337207,15201853453,15610983229,15847384067,15985751393,16039621259,16084939817,16432819919,16468555339,16860957559,17153792423,17546530369,17570061889,17603689249]
private def numbers59 : Array ℕ := #[17682940493,17749248271,17974236563,18269243653,18735392801,18765170857,18902019637,19285780247,19328576843,19855647179,20663051963,22035880093,22130486471,22321527559,22983093299,23462794853,23730424097,23743222387,24327423907,24478159697,24521716567,24991214239,25581803969,25652813779,25652813783,25833219563,25871688347,26253711959,26629437377,27599135327,27948444379,28766128733,29466518941,30824339869,31011748853,31139276359,31541020477,31671922237,32167203911,32406973187,32857430839,32886212209,32931485221,33007891249,34204164493,34892501023,35365880987,35971283279,36308069827,36538488661,38388860989,38468079907,38515456079,39936966031,40147914511,40678721549,40707011269,40735310197,41704923703,42447427909,43502653277,43763088869,44354975389,44754212311]
private def numbers60 : Array ℕ := #[45248949377,45605693953,45968896637,46106310409,46197211681,46374490727,46442236279,46524489233,47239068983,48170063489,48377327389,51305627651,51305640053,51305658889,51305741987,51305744797,51305898257,51305899453,51305920217,51306038869,51306038873,51666439127,51729805151,51974988463,52142951687,53262230053,53541873641,54106874513,54314653009,55048125343,55281104587,56498184797,56985671789,57812464253,58433318869,59898795791,60187230751,61008476773,62443932917,62569184141,62760804611,63047808899,63123747767,63820616449,65091829207,65382305029,65857446247,66757020521,67425960967,69884580121,71942566559,72945604829,74178509819,74592761909,75236605627,77889585551,80611292543,80749411829,80765222647,81216610711,81676140157,82252939861,82785549551,82963508057]
private def numbers61 : Array ℕ := #[87490053821,90935141053,91343408729,93048978467,95903693309,98690506897,100454637001,100458891773,101090008417,102343762127,102612077857,102612081289,102612082207,102612213283,102612213287,102970233913,103001246969,108504143711,113634423911,114711299357,116097573673,116465651623,119797591583,122833215493,123362765881,125127190297,125521609223,127509212323,128316970073,129326255041,129483128483,133059396791,134091834853,139467332887,139627233659,139937484769,147422740163,148044043471,148357019639,149795301281,152190357829,155956302599,158291957357,159191866997,166532916229,171576454901,175465303691,178095350273,179391053969,179617542917,179649257849,183466256419,184667055647,191340006181,193153592651,196703084363,197487249301,199825960823,202116968087,203185376417,204883768421,205224427043,205224601301,205224628909]
private def numbers62 : Array ℕ := #[205224631243,205224645649,205224648257,205224986959,205224986963,205551895427,214500732827,217008287423,218502800651,221124418349,225960406781,234339333661,237828399037,238787856107,243903261377,245217165671,250079892611,256986998167,271468550681,272125001383,273634024813,273634027061,280818710801,281553538237,291977933659,292120624303,295016065853,309438611099,312613072439,328361071853,335381332549,337817996311,354985000921,363372060047,364845641357,368161384931,368640074081,373270179349,378746634703,383658033433,399519430589,404986422787,407269594079,410449974373,410449974377,424844010781,449349698767,464422362791,493509345689,504342203923,518874143369,536546416013,538275862363,547160013089,562460406931,568552236821,577260812263,578356130329,617035261993,617098075999,618044275301,627115008071,628687637861,652706576539]
private def numbers63 : Array ℕ := #[666131664917,680378105377,681000351181,688737792997,701526795059,707281848967,734392907929,752366056271,753129655339,781744973813,807885129743,814539188159,820899952837,820899954887,820899955643,820900026643,820900086463,820900090453,820900090457,823403874523,832602482869,844377392161,845200259149,862600796713,869291077009,871996305953,874377305671,884032582859,900306032701,935140940791,942381658003,948328184563,966693302459,997455893947,1010949467399,1013012489651,1126724227583,1133654049221,1144210152443,1161055857337,1161489112799,1199578283473,1235274763193,1275448280767,1276075077601,1323786586051,1349639260181,1371768100123,1425049396669,1436670543731,1473210123503,1538160077329,1620125193679,1641800257243,1641801543559,1641801561683,1641802376567,1641802401409,1641802553869,1641803905813,1641804148879,1641804156523,1641804162367,1641804881447]
private def numbers64 : Array ℕ := #[1641804908201,1641804982309,1641805023823,1641805023827,1705080073751,1728333058873,1728777371767,1751915177689,1753003376741,1797322332607,1831881192563,1916140113883,2009177835461,2026812109709,2094854851469,2097128549227,2144845380217,2178613721467,2259689436299,2261687399201,2262730758139,2274401238611,2315067118961,2334050087293,2429876797457,2436927949567,2493334903823,2622790877873,2770700286239,2953963305539,2966009623201,3015917326243,3242294752007,3283610048057,3283610440727,3283610716273,3283610718529,3283610718533,3344025787211,3355287944249,3362628135941,3371320360763,3463564873579,3607744507613,3685977680629,3833316985753,3851670385523,4222858347277,4324121075291,4369680544349,4657088544193,4683033300821,4844873561461,4858985376697,5046307780133,5056624037417,5158071641399,5636911867399,5822526311531,5845777163711,6152640309317,6304179692731,6502530638533,6567221437057]
private def numbers65 : Array ℕ := #[6567221437061,7590108190909,7703340771047,8276601787001,8714454885869,9021753156281,9288447252943,9366066653809,9552323170021,9889635044173,10452626283133,10783933995643,11014164652261,11358320962237,11372351877613,11654828176601,11691554327423,12197865840623,12344811147187,13092791085173,13134442875473,13134443088853,13134443088857,14116685184443,14404896523217,14425174214783,15010793595263,15728310842753,16237436830729,16801588687643,17283330588731,18007363812233,18837075243473,20141777319277,20623141729999,21994557227899,22062205140319,22165602289913,22951658218141,23134245213161,24001198855273,24395731681247,24401264220467,25992843332317,26268886226273,26268886820863,26268887441081,26268887464483,26268887553019,26268887553023,26286538807579,26738079737227,26901025087529,29109874853743,29338070885923,29406224234983,29610560741341,31133499337673,31558109672429,33750744816757,36203692610639,37344801396689,38209294157623,40268478215089]
private def numbers66 : Array ℕ := #[40455844329157,48277005069581,50080230197891,51518972746069,52537775152127,52537775153653,52537777050023,52537777170799,52537777201069,52537777201073,53802050175059,55663411519981,56451927827689,63116219344859,63877333031843,65990417136607,66262191659263,67469744374607,70648308921863,71103502333909,74310786988777,76663608775073,80057569739089,80229192012077,81858114333169,82002381613057,84060448274041,90722912680921,92298841875029,99173800420493,101969910536411,103409297923793,105075554403307,105075554642291,105075554672269,105075554681177,105075554866717,105075554867317,105075554867321,110130373048231,114900754160461,115509795857657,118499310523861,125835684495709,125854082870533,130738000568779,133257837405653,135002979267029,136718391954559,143081614307837,149350047841571,151960279062721,170993047530911,173544152367863,175525896370729,194922778912039,196502454281599,210151109735591,210151109740463,210151109752117,210151110178183,210151110333683,210151110341353,210151110545023]
private def numbers67 : Array ℕ := #[210151110546823,210151110982331,210151115941423,210151115941427,210151117568563,219895005935597,223288975458007,230802788521853,241757899479727,246253468857281,253319305269997,255575711328643,291098748537431,291937934973869,306654435266213,325067596645637,329547855828937,375639973725949,380202736661743,394581252005351,408824032197703,420302231882861,420302235055819,420302235084289,420302235084293,420302238179149,492014289678343,498135992943697,512216007017237,539335212902887,616824794891153,632925732210809,736023086612213,799608918969349,820571019471103,840604470272989,840604470274253,840604470299963,840604470303229,840604471008611,840604471467707,840604471470607,840604471470611,840604476646901,840604482740411,888316822240231,1073290522851023,1126674079373243,1130372949114599,1153859247629021,1196357193538267,1318191423877871,1342868954434087,1367401113737209,1414591619968393,1494407978999311,1576518316353751,1583770011278569,1681208942941757,1681208942943293,1681208942943797,1681208952716597,1681208952718487,1681208952795913]
private def numbers68 : Array ℕ := #[1681208953293803,1681208953297273,1681208953303421,1681208954995187,1681208954997581,1681208964234343,1681208964255529,1681208964262103,1681208964266449,1681208964284771,1681208964285997,1681208964286001,1760284253155381,1808359243261031,1873294888134001,1921381674846353,2018239155434959,2122759564732813,2157340851611549,2190277355599913,2455860202822259,2604475040287543,2677384139393563,2781192244888859,2808414359209051,2898245790549167,3063270460587853,3090768401409209,3362417928618709,3362417928717427,3362417928723713,3362417928898099,3362417928898103,3535026693195113,3767085344729129,4293162093726983,4876934850411187,5500185310527559,5607680780406941,5607680788824091,6521053035994703,6570832059482941,6698669263740211,6698669266543069,6724835857796393,6724835857814693,6724835857905857,6724835857915309,6724835857923371,6724835858083477,6724835858084921,6724835859148991,6724835860825963,6724835860825967,7583955958331279,13449671721652301,13449671723836727,13449671723839723,13449671723839727,15371053511450579,16553442303711239,19563159075169201,20018116301873057,26899343447693153]
private def numbers69 : Array ℕ := #[26899343447848943,26899343449064201,26899343449070089,26899343489025043,26899343489722279,26899343489724617,26899343489861383,26899343489865107,26899343489873357,26899343489876467,26899343489878037,26899343492102357,26899343492103101,26899343609857067,26899343609892823,26899343609892827,53798687219791567,53798687219791571,107597374439584067,107597374468075061,107597374468076893,107597374468125317,107597374468187633,107597374468188863,107597374468193413,107597374468265287,107597374469335759,107597374469340667,107597374469358707,107597374473103457,107597374475241709,107597374475252323,107597374475271487,107597374475275121,107597374475803777,107597374475822117,107597374475824547,107597374475837531,107597374475838553,107597374486418507,107597374487803423,107597374487869879,107597374487950393,107597374487997071,107597374488206963,107597374489706173,107597374489706177,107597374805704601,107597374974031837,143463166733164393,143463166855199441,215194748979412663,215194748979417203,215194749160308107,215194749160330217,215194749160338767,215194749160354039,215194749160358267,215194749164999533,215194749165998027,215194749611409199,215194749611409203,286926333264155147,430389499222822999]
private def numbers70 : Array ℕ := #[430389499222825127,430389499365610069,430389499365618049,430389499365624829,430389499365625253,430389499365629983,430389499365635477,430389499620301699,430389499627151173,430389499630750399,430389499653722423,430389499653726757,430389499653728803,430389499663261417,430389499712590193,430389499712591719,430389499712591723,430389500375650399,860778999425187043,860778999425191313,860778999791496917,860778999792250753,860778999792250757,1721557999584509393,1721557999584525793,1721557999584530543,1721557999584930883,1721557999584931553,1721557999584936913,1721557999585962619,1721557999585968857,1721557999586016103,1721557999586024263,1721557999586031553,1721557999586187167,1721557999586205199,1721557999586243957,1721558000781258461,1721558000797972717,1721558001443633593,1721558001456472247,1721558001458296093,1721558001469817993,1721558001499355473,1721558001499540147,1721558001501530323,1721558001501531619,1721558001501537883,1721558001501555821,1721558001501558863,1721558001501567679,1721558001501778603,1721558001502601597,1721558001630066703,1721558001961082903,1721558001961097623,1721558002168995941,1721558002169019943,1721558002178403563,1721558002178406127,1721558002195125971,1721558002195146923,1721558002195148267,1721558002259798509]
private def numbers71 : Array ℕ := #[1721558002259808883,1721558002262393293,1721558002499344969,1721558002499348357,1721558002540877243,1721558002540911503,1721558002541009267,1721558002541210983,1721558002541211949,1721558002542425653,1721558002701932207,1721558007003542693,1721558007058125671,1721558007301366159,1721558007301366163]
private def table : Array (Array ℕ) := #[numbers00,numbers01,numbers02,numbers03,numbers04,numbers05,numbers06,numbers07,numbers08,numbers09,numbers10,numbers11,numbers12,numbers13,numbers14,numbers15,numbers16,numbers17,numbers18,numbers19,numbers20,numbers21,numbers22,numbers23,numbers24,numbers25,numbers26,numbers27,numbers28,numbers29,numbers30,numbers31,numbers32,numbers33,numbers34,numbers35,numbers36,numbers37,numbers38,numbers39,numbers40,numbers41,numbers42,numbers43,numbers44,numbers45,numbers46,numbers47,numbers48,numbers49,numbers50,numbers51,numbers52,numbers53,numbers54,numbers55,numbers56,numbers57,numbers58,numbers59,numbers60,numbers61,numbers62,numbers63,numbers64,numbers65,numbers66,numbers67,numbers68,numbers69,numbers70,numbers71]

private def rows0000 : List (ℕ × List ℕ) :=
  [0x0,
   0x2002,
   0x4002002,
   0x8002003,
   0xc002002,
   0x10004002002,
   0x10008004002003,
   0x10008002002,
   0x14002005,
   0x20004002002,
   0x18008002003,
   0x20010004002002,
   0x30008004002006,
   0x20008002003,
   0x24002005,
   0x30004002002,
   0x28002002,
   0x30010004002002,
   0x28008002002,
   0x2000c002007,
   0x40020008004002005,
   0x30008002003,
   0x34002002,
   0x50008004002003,
   0x80020010008004002005,
   0x30018004002002,
   0x38008002005,
   0x40002002,
   0x40020010004002006,
   0x80010008004002003,
   0x40010008002003,
   0x3000c002002,
   0x70008004002003,
   0x48008002002,
   0x60004002002,
   0x30018008002006,
   0x60010004002005,
   0x40020010008002002,
   0x5c002005,
   0x70004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0040 : Known table 40 :=
  certifyRows rows0000 (fun _ h => by omega : Known table 0) (by decide +kernel)

private def rows0040 : List (ℕ × List ℕ) :=
  [0x60002002,
   0x60020010004002002,
   0x4000c002013,
   0x100040020010008004002005,
   0x40020004002002,
   0x50010008002003,
   0x40018008002002,
   0x60008002003,
   0x78002002,
   0x80010004002006,
   0xa0008004002003,
   0x38010002007,
   0xc0040010008004002007,
   0x3001800c002006,
   0x100080040020010008004002003,
   0x80002005,
   0x98004002002,
   0x60020010008002006,
   0x90010004002005,
   0x80030008004002003,
   0x78008002003,
   0xa8004002002,
   0x70010008002005,
   0x5800c002011,
   0xc002000800400200a,
   0xb0004002002,
   0x50018008002003,
   0x10004001000800400200a,
   0xa0002002,
   0xa0010004002002,
   0x140020010008004002003,
   0xa4002007,
   0x90008002006,
   0xb0010004002002,
   0x80020010008002002,
   0xac002005,
   0xc8004002002,
   0xa0020010004002005,
   0xc0060010008004002003,
   0xe0020008004002015].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0080 : Known table 80 :=
  certifyRows rows0040 known0040 (by decide +kernel)

private def rows0080 : List (ℕ × List ℕ) :=
  [0x40014002002,
   0x80030010004002002,
   0x7000c002007,
   0x100080040010008004002005,
   0xa800800200f,
   0x38018002002,
   0x200040020010008004002003,
   0x10002000800400200d,
   0x90018004002002,
   0x50020008002003,
   0xcc002002,
   0xd000200d,
   0x80040020010008002003,
   0x4002000c002002,
   0xb8008002007,
   0xd8002005,
   0xf8004002002,
   0xc0030008004002003,
   0xa0010008002002,
   0xc0040020010004002002,
   0x60020008002002,
   0x110004002002,
   0xf0002002,
   0x140008004002003,
   0x80018008002003,
   0x200100040020010008004002005,
   0xf8002002,
   0x180010008004002003,
   0x48018002007,
   0xc0060020008004002007,
   0xd0008002003,
   0xe0020010004002002,
   0xa0040008004002003,
   0xd8008002002,
   0x80030010008002003,
   0x300080040020010008004002003,
   0xe000800200b,
   0x4001c002005,
   0x130004002002,
   0x78010002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0120 : Known table 120 :=
  certifyRows rows0080 known0080 (by decide +kernel)

private def rows0120 : List (ℕ × List ℕ) :=
  [0xa0030010004002002,
   0x200080020010008004002005,
   0x60030004002002,
   0x58014002005,
   0x90018008002003,
   0x80030018004002002,
   0x110010004002002,
   0x12000200b,
   0x50028008002005,
   0x120010004002006,
   0xd0010008002003,
   0x80010002005,
   0x60030018008002003,
   0x100040020010004002002,
   0x100030008004002006,
   0x40010008004002001000800400200b,
   0x160004002002,
   0x100008002002,
   0x170004002002,
   0x1a0008004002003,
   0xc0040020010008002003,
   0xd0018004002002,
   0x108008002003,
   0x88010002002,
   0x120020010004002002,
   0x14400200b,
   0x140010004002002,
   0x1c0008004002003,
   0x60028008002002,
   0x14c002005,
   0x150010004002002,
   0x140060010008004002003,
   0x80040010008002002,
   0x158002005,
   0x120008002002,
   0x6002000c002011,
   0xe0020010008002007,
   0x280020010008004002003,
   0x180040020008004002005,
   0xf0018004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0160 : Known table 160 :=
  certifyRows rows0120 known0120 (by decide +kernel)

private def rows0160 : List (ℕ × List ℕ) :=
  [0x70014002002,
   0xe0040008004002003,
   0x90020008002005,
   0xc800c002006,
   0x240010008004002003,
   0x178002005,
   0xa0030010008002006,
   0x170010004002007,
   0x20008004001000800400200b,
   0x90028004002003,
   0x184002002,
   0xe003001000400200a,
   0xd800c00200e,
   0x1c0020008004002005,
   0x140008002003,
   0x200008004002003,
   0x80030018008002007,
   0x100018004002002,
   0x110010008002003,
   0x180010004002006,
   0x150008002003,
   0xe800c002002,
   0xc0040010004002005,
   0x210008004002003,
   0x50020002005,
   0x1d8004002002,
   0x160020010004002002,
   0x70028008002002,
   0x1e002000800400200b,
   0x9001800c002011,
   0x400200080040020010008004002005,
   0xb8010002005,
   0xc0030010008002002,
   0x110018004002007,
   0x1b0002002,
   0x230008004002003,
   0x1800c004001000800400200b,
   0x1a0010004002002,
   0x400040020010008004002003,
   0x78018002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0200 : Known table 200 :=
  certifyRows rows0160 known0160 (by decide +kernel)

private def rows0200 : List (ℕ × List ℕ) :=
  [0x1f8004002002,
   0xd0018008002003,
   0x1b0010004002002,
   0x300080020010008004002007,
   0x6001c002002,
   0xa0028004002002,
   0x140010008002003,
   0x1d0002002,
   0x120040008004002006,
   0xe0018008002002,
   0x20010008004001000800400200a,
   0xc0030018004002002,
   0xb0020008002006,
   0x1dc002002,
   0x1e000200d,
   0x14006002000800400200d,
   0x70030008002003,
   0x1c0060010008004002003,
   0x1f0002005,
   0x80040020004002002,
   0x120030010004002002,
   0x500080040020010008004002003,
   0x160010008002003,
   0xe0040010004002006,
   0x290008004002003,
   0x200002007,
   0x1a8008002003,
   0xa001800c002002,
   0xa0050010004002002,
   0x100080040020010008002003,
   0x80040018008002006,
   0x180030008004002003,
   0x80030008002002,
   0x210002005,
   0x2c004001000800400200e,
   0x250004002002,
   0xe0010002002,
   0x12000c00200b,
   0x21c002002,
   0xe0030010008002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0240 : Known table 240 :=
  certifyRows rows0200 known0200 (by decide +kernel)

private def rows0240 : List (ℕ × List ℕ) :=
  [0x1b8008002005,
   0x1c0020010004002002,
   0x320010008004002003,
   0x68020002013,
   0x140020010008002003,
   0x12800c002002,
   0x1c0008002003,
   0xf0010002005,
   0x10004001000400200b,
   0x300180040020010008004002003,
   0xa8014002005,
   0x260020008004002007,
   0xb0030004002003,
   0x230002002,
   0x180080040020010004002002,
   0x1d0008002003,
   0x280004002002,
   0x24004002000800400200b,
   0x1d8008002003,
   0x70020010002002,
   0x220010004002002,
   0x1e0020010004002002,
   0x400020010008004002003,
   0x1e8008002003,
   0x120020004002003,
   0x1c0030008004002003,
   0xd0020008002003,
   0x2a0004002002,
   0x140030010004002002,
   0x190010008002002,
   0x2a0020008004002007,
   0x1f0008002006,
   0x300040010008004002005,
   0x14004002001000800200a,
   0x78020002002,
   0x15000c002006,
   0x270002005,
   0x120018008002003,
   0xa0018002005,
   0x160030010004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0280 : Known table 280 :=
  certifyRows rows0240 known0240 (by decide +kernel)

private def rows0280 : List (ℕ × List ℕ) :=
  [0x200008002002,
   0x7002800c00200e,
   0x130020004002002,
   0x208008002006,
   0x440020010008004002003,
   0x100030018004002002,
   0x288002002,
   0x340008004002003,
   0x16000c002002,
   0x120040010004002005,
   0x2e8004002002,
   0xa0038004002002,
   0x70024002002,
   0x218008002002,
   0x2f8004002002,
   0x180020010008002003,
   0x60028010002005,
   0x130018008002003,
   0x400100080020010008004002005,
   0x2a8002002,
   0xc0060010004002002,
   0x2ac002007,
   0x200040020010004002002,
   0x2b4002005,
   0xf0028004002002,
   0x3000c0020010008004002003,
   0x228008002002,
   0x118010002005,
   0x280040020008004002007,
   0x2c0002002,
   0x17800c002007,
   0x200080010008004002003,
   0x140018008002002,
   0x30002000800400200a,
   0x1c0018004002002,
   0xe0040010008002003,
   0x390008004002003,
   0xa0050010008002007,
   0x248008002005,
   0x2e4002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0320 : Known table 320 :=
  certifyRows rows0280 known0280 (by decide +kernel)

private def rows0320 : List (ℕ × List ℕ) :=
  [0xe0030004002002,
   0x250008002003,
   0xc0060030010008002007,
   0xd8014002002,
   0x500020010008004002003,
   0x200060020008004002007,
   0x1f0010008002013,
   0x2b0010004002002,
   0x1a0040008004002005,
   0xa0040018008002003,
   0x100028004002002,
   0x138010002002,
   0x180060020010004002007,
   0x90038008002003,
   0xf001800c00200d,
   0xb0040004002002,
   0x160018008002002,
   0x280080040020008004002005,
   0xe0040018004002003,
   0x270008002005,
   0x2e0010004002002,
   0x120060008004002003,
   0xe801400200b,
   0x1a800c002006,
   0x140010002005,
   0x240030008004002006,
   0x320002005,
   0x324002002,
   0x210010008002002,
   0x360020008004002005,
   0x390004002002,
   0x2000c0040020008004002011,
   0x9002800c002002,
   0x1e0020010008002002,
   0x6802c002005,
   0xc0040020004002002,
   0xe0030018008002006,
   0x280020010004002002,
   0xc002000c002007,
   0x4c0010008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0360 : Known table 360 :=
  certifyRows rows0320 known0320 (by decide +kernel)

private def rows0360 : List (ℕ × List ℕ) :=
  [0x3a0020008004002005,
   0x200018004002002,
   0x100080020010008002003,
   0x5c0020010008004002003,
   0x50028014002005,
   0x180018008002007,
   0x300010004002002,
   0x230010008002002,
   0xb001c002005,
   0x800200080040020010008004002013,
   0x3d0004002002,
   0xa0020002002,
   0xd0028008002002,
   0x1d000c002007,
   0x240010008002003,
   0x160050008004002003,
   0xc0040018008002003,
   0x210018004002002,
   0x320010004002006,
   0x700040020010008004002003,
   0x2c8008002003,
   0x450008004002003,
   0xd0038004002002,
   0x160030010008002006,
   0x330010004002002,
   0x2000c0060010008004002003,
   0x2d8008002002,
   0x378002002,
   0x440040010008004002005,
   0x3f8004002002,
   0xa0020010002002,
   0x100030018008002002,
   0x1c008002000800400200b,
   0xc0050018004002002,
   0x388002007,
   0xc0030008002005,
   0x540010008004002003,
   0x390002005,
   0x200100080040020010004002005,
   0x80028010002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0400 : Known table 400 :=
  certifyRows rows0360 known0360 (by decide +kernel)

private def rows0400 : List (ℕ × List ℕ) :=
  [0xf0018002002,
   0x34004002000800400200d,
   0x418004002002,
   0x3a0002002,
   0x200040008004002003,
   0x14006002001000800200a,
   0x3b4002011,
   0x1800c006002000800400200e,
   0xe002000c002002,
   0x300008002002,
   0x3b8002005,
   0x120050010004002002,
   0x4000c0020010008004002003,
   0x3e002000800400200b,
   0x1c0060020010004002006,
   0x150020008002002,
   0x580010008004002003,
   0x180040010004002006,
   0x3d0002007,
   0x3000c0040010008004002007,
   0x400200040020010008004002003,
   0xb0038008002003,
   0x3e0002005,
   0x500100080020010008004002007,
   0x200030010004002007,
   0x220020010008002002,
   0xa002800c00200b,
   0x4f0008004002003,
   0x12004001800400200a,
   0x390010004002006,
   0xc003001800c002006,
   0x3a0010004002002,
   0x180050008004002003,
   0x1d0018008002003,
   0xc801c002002,
   0x140060030010004002006,
   0xa0040008002002,
   0x120014002002,
   0xc00100080040020010008004002003,
   0x330008002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0440 : Known table 440 :=
  certifyRows rows0400 known0400 (by decide +kernel)

private def rows0440 : List (ℕ × List ℕ) :=
  [0x1a0010002002,
   0xa802400200b,
   0x400180080020010008004002016,
   0xa0050020004002003,
   0x100018002005,
   0x498004002002,
   0x1800a0020008004002005,
   0x530008004002003,
   0x800400200080040020010008004002007,
   0x350008002003,
   0x430002002,
   0xe0070010004002002,
   0x23000c002002,
   0x100028008002002,
   0x180060020010008002007,
   0x3e0010004002002,
   0x70034002005,
   0x4c8004002002,
   0x90028002002,
   0x220030010004002007,
   0x2d0010008002002,
   0x1f0020004002002,
   0x360008002003,
   0x290018004002002,
   0x2e0010008002003,
   0x570008004002003,
   0x1c0040010004002002,
   0x780020010008004002003,
   0x450002005,
   0xa005001800800200f,
   0x340020010004002002,
   0x378008002002,
   0x8802c002002,
   0x24800c00200d,
   0x4e8004002002,
   0x1a0030010008002002,
   0x280100040010008004002005,
   0x180020008002007,
   0x3c0060010008004002003,
   0x1c8010002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0480 : Known table 480 :=
  certifyRows rows0440 known0440 (by decide +kernel)

private def rows0480 : List (ℕ × List ℕ) :=
  [0x4a0020008004002007,
   0x474002002,
   0x580040010008004002005,
   0x150030004002002,
   0x478002002,
   0x2b0018004002003,
   0xc0040020008002003,
   0x5c0008004002003,
   0xa004001800c002002,
   0x380020010004002002,
   0x484002005,
   0x32003000800400200d,
   0x160040010008002002,
   0x9003800c00200d,
   0x3b8008002003,
   0x80030002002,
   0x2a0020010008002003,
   0x490002002,
   0x3c8008002006,
   0x540004002002,
   0x3001800c0020010008004002003,
   0xa0048008002002,
   0x4a4002005,
   0xd0020010002002,
   0x260030010004002002,
   0x2400a0010008004002003,
   0x1800c004002001000800200a,
   0x1800c0020008004002005,
   0x28000c002002,
   0x160050010004002002,
   0x3e0008002002,
   0x570004002002,
   0x4c4002002,
   0x578004002002,
   0x140080020010008002003,
   0x500080040010008004002005,
   0x29000c002006,
   0xc0040008002002,
   0x240020004002002,
   0x400060010008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0520 : Known table 520 :=
  certifyRows rows0480 known0480 (by decide +kernel)

private def rows0520 : List (ℕ × List ℕ) :=
  [0x4e0002002,
   0x12002000c002007,
   0x600040010008004002005,
   0x4ec002002,
   0x520020008004002005,
   0x5a8004002002,
   0x1400a0020010004002002,
   0x408008002002,
   0x5b8004002002,
   0x2a800c00200e,
   0x250020004002002,
   0x140080008004002003,
   0xe0060018004002003,
   0x130028008002003,
   0x100060010008002003,
   0x800300080040020010008004002003,
   0x2e0020010008002002,
   0x5e0004002002,
   0x428008002002,
   0x780080020010008004002007,
   0x5e8004002002,
   0x360010008002003,
   0x80038010002005,
   0x514002002,
   0x4b0010004002006,
   0x4000c004001000800400200b,
   0xb0028002005,
   0x4c0010004002005,
   0x110030008002002,
   0x120040004002002,
   0x178014002005,
   0x160030018008002003,
   0x180040010008002003,
   0xa80040020010008004002003,
   0x13002000c002002,
   0x53c002005,
   0x440060010008004002006,
   0x450008002002,
   0x5a0020008004002011,
   0x120030008002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0560 : Known table 560 :=
  certifyRows rows0520 known0520 (by decide +kernel)

private def rows0560 : List (ℕ × List ℕ) :=
  [0x458008002006,
   0x200080020010004002002,
   0x6d0008004002003,
   0x600300100040020010008004002007,
   0x380080010008004002003,
   0x120040018008002003,
   0x30010008004002001000400200b,
   0x2e800c00200b,
   0x100048004002002,
   0x1e0060008004002003,
   0x500010004002006,
   0x57000200d,
   0xa003800c002006,
   0x420020010004002002,
   0x710008004002003,
   0x238010002007,
   0x140060030010008002006,
   0x158018002005,
   0x48008004002000800400200b,
   0xc00200080040020010008004002005,
   0x90034002002,
   0x820010008004002003,
   0x270018008002002,
   0x19001400200b,
   0x1a001800c002002,
   0x3c0040020010004002002,
   0x58c002005,
   0x1c0060030010004002006,
   0x500040020008004002013,
   0xb802c002002,
   0x4b0008002002,
   0x130030008002002,
   0x31800c002007,
   0xe0050020004002003,
   0x380018004002002,
   0x780008004002003,
   0xa0030010002007,
   0x500180080020010008004002007,
   0x1a8014002005,
   0x6c8004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0600 : Known table 600 :=
  certifyRows rows0560 known0560 (by decide +kernel)

private def rows0600 : List (ℕ × List ℕ) :=
  [0x4d0008002005,
   0xe0058004002002,
   0x280080040020010008002003,
   0x1c001800c00200b,
   0x880010008004002003,
   0x1c0040010008002003,
   0x2a0018008002003,
   0x480020010004002005,
   0x4d8008002002,
   0x620020008004002007,
   0x170028008002003,
   0x200020008002003,
   0x5f0002002,
   0xc002c00200d,
   0x3f0010008002005,
   0x5a0010004002002,
   0xa0010004002001000800400200d,
   0x2c0060020010004002006,
   0xe003000c00200b,
   0x610002007,
   0x340040008004002003,
   0x508008002002,
   0x58004002000800400200b,
   0x6f8004002002,
   0x1a0040018004002002,
   0x110020010002007,
   0x728004002002,
   0x220020008002006,
   0x1c0070008004002003,
   0x900080020010008004002007,
   0x288010002005,
   0x20010006002000800400201f,
   0x260050008004002003,
   0x188018002005,
   0x650002005,
   0x654002002,
   0xb00100040020010008004002007,
   0xc0050020008002003,
   0x37000c002002,
   0x210028004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0640 : Known table 640 :=
  certifyRows rows0600 known0600 (by decide +kernel)

private def rows0640 : List (ℕ × List ℕ) :=
  [0x66c002005,
   0x180038004002002,
   0x550008002011,
   0x140040018008002007,
   0x240030018004002002,
   0xac0020010008004002003,
   0x38000c002002,
   0x2a0040010004002005,
   0xb8030002005,
   0x788004002002,
   0x2b0010002002,
   0x240060020010008002002,
   0x300080020008004002005,
   0x500020010004002002,
   0x450010008002005,
   0x2400e0010008004002003,
   0x7a8004002002,
   0x10005001800800200b,
   0x630010004002002,
   0x2b8010002007,
   0x7b8004002002,
   0x3c0040008004002003,
   0xa0020010004002001000800400200a,
   0x240020008002003,
   0x9c0010008004002003,
   0x590008002003,
   0x440040020010004002002,
   0x598008002002,
   0x1a0060010004002002,
   0x2c00c0010008004002003,
   0x140080040010004002002,
   0x600200100080040010008004002007,
   0x11002800c002002,
   0x4c0030008004002006,
   0xe00200080040020010008004002007,
   0x20001800c002011,
   0x2a0030010008002003,
   0x840040010008004002005,
   0x1e004001800400200e,
   0x490010008002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0680 : Known table 680 :=
  certifyRows rows0640 known0640 (by decide +kernel)

private def rows0680 : List (ℕ × List ℕ) :=
  [0x818004002002,
   0x6dc002002,
   0x300060020010004002006,
   0x260030018004002002,
   0x5d8008002005,
   0x1c0060010004002002,
   0x1c00a0020010004002002,
   0x1800c0030008004002003,
   0x6f0002002,
   0x19002000c002007,
   0x148020002002,
   0x6f8002002,
   0x480080010008004002003,
   0x4000c0040020008004002016,
   0x940008004002003,
   0xc0058008002002,
   0x3e800c002007,
   0x120024002002,
   0x580020010004002002,
   0x5000c004001000800400200d,
   0xd003800c002002,
   0xe80040020010008004002003,
   0x330018008002006,
   0x200050010004002005,
   0x2000c0060030008004002003,
   0x608008002002,
   0x160080010004002002,
   0x72c002007,
   0x600060010008004002003,
   0x308010002005,
   0x748002002,
   0x1600a0008004002003,
   0x6e0010004002005,
   0x220030004002002,
   0x754002005,
   0x280080020010004002006,
   0x480060020008004002007,
   0x1e0060010004002006,
   0x270028004002002,
   0x7e0020008004002007].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0720 : Known table 720 :=
  certifyRows rows0680 known0680 (by decide +kernel)

private def rows0720 : List (ℕ × List ℕ) :=
  [0x6c0040020008004002005,
   0x23001800c002002,
   0xcc0020010008004002003,
   0x1e0028008002002,
   0x300040010004002002,
   0x1c00a0030008004002006,
   0x168020002005,
   0x130024002002,
   0x440020010008002002,
   0xa00008004002003,
   0x140060018004002002,
   0x78800200d,
   0x3a0020004002002,
   0x120050018008002006,
   0x2a0020008002002,
   0x794002005,
   0x3e0030010004002002,
   0xd00020010008004002003,
   0x500040020010004002002,
   0x1800800200100080040020010008004002011,
   0x44000c002002,
   0x750010004002002,
   0x7ac002005,
   0x380060020010004002007,
   0x2000e002000800400200a,
   0xba0010008004002003,
   0x1b0040004002002,
   0x240030004002002,
   0x120080010008002003,
   0x290028004002002,
   0x1a0030008002003,
   0x2c0030018004002002,
   0x98044002002,
   0xe0030002007,
   0x6c0008002003,
   0x790010004002002,
   0x1600100080040020010008004002003,
   0x1800a0040008004002003,
   0x30003001000800200e,
   0x9c0040010008004002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0760 : Known table 760 :=
  certifyRows rows0720 known0720 (by decide +kernel)

private def rows0760 : List (ℕ × List ℕ) :=
  [0x240050010004002002,
   0x160038008002003,
   0x958004002002,
   0x680060010008004002003,
   0x200018002005,
   0x880020008004002011,
   0xe0070020004002002,
   0x968004002002,
   0x10002c002002,
   0x700180080020010008004002007,
   0xe004000c002002,
   0xf0050008002002,
   0x47800c00200b,
   0x20010008002000800400200a,
   0x140050004002002,
   0x3c00a0010008004002003,
   0x6e8008002003,
   0x7d0010004002002,
   0x240070008004002003,
   0x280100040020010004002006,
   0xa00100080020010008004002005,
   0xf0030002002,
   0xc60010008004002003,
   0x368010002002,
   0x814002005,
   0x1c0040020004002002,
   0xd8034002005,
   0x800200040020010008004002005,
   0x50006002000800400200d,
   0x140040020008002005,
   0x9e0004002002,
   0x708008002003,
   0x5c0010008002003,
   0x800010004002006,
   0xa0048002005,
   0x2d0028004002002,
   0xa8004001000800400200d,
   0x100068004002002,
   0x838002002,
   0x728008002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0800 : Known table 800 :=
  certifyRows rows0760 known0760 (by decide +kernel)

private def rows0800 : List (ℕ × List ℕ) :=
  [0x320030010008002002,
   0x120080018004002002,
   0x540060020008004002017,
   0x850002002,
   0x200100060020010004002002,
   0x2000c0020010004002005,
   0xb0010008002001000800400200b,
   0x460030010004002006,
   0x29001800c00200d,
   0x860002002,
   0x220080008004002003,
   0x160040008002003,
   0x10003800c002002,
   0x850010004002005,
   0x120060004002002,
   0x3b0010002002,
   0x770008002003,
   0x340030010008002003,
   0xd0060008002006,
   0x1800c0020010008002003,
   0x870010004002006,
   0x3a0040010004002006,
   0x3800c0040020010004002002,
   0x2a0040010008002003,
   0xe0038002002,
   0xbe0008004002003,
   0x590018004002002,
   0x11802c002013,
   0xa00180040020010008004002003,
   0x1a0048004002002,
   0xb0044002002,
   0x9a0020008004002005,
   0x1a0080010004002002,
   0x500080040020010004002002,
   0x2a0030004002003,
   0x4a0030010004002002,
   0x800040020008004002005,
   0x440020004002002,
   0x1800100080040020010008004002003,
   0x3d8010002007].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0840 : Known table 840 :=
  certifyRows rows0800 known0800 (by decide +kernel)

private def rows0840 : List (ℕ × List ℕ) :=
  [0x420018008002003,
   0xaa0004002002,
   0x1b0020002002,
   0x7d8008002002,
   0x980080040010008004002007,
   0x240080030010004002002,
   0x7e8008002003,
   0x500040008004002003,
   0xd0008002001000800400200a,
   0x3000a002000800400200d,
   0x330020008002003,
   0x18002800c00200b,
   0x2800c0060020010004002002,
   0xd0028014002002,
   0x2a0070008004002003,
   0x240028008002003,
   0x76002001000400200b,
   0x914002005,
   0x88004002000800400200b,
   0x600018004002003,
   0x400010002002,
   0x920010004002002,
   0x92000200b,
   0x54800c002002,
   0x1c00a0020010008002002,
   0x1800c0030010004002002,
   0x330028004002002,
   0x180024002002,
   0x110050008002002,
   0xe0008002001000800400200a,
   0x1a0038008002003,
   0x340080020010004002005,
   0x2c0050010004002007,
   0x1300040020010008004002003,
   0x260060010004002005,
   0xd60008004002003,
   0x944002005,
   0x780100020010008004002003,
   0x3000c0040020010008002003,
   0xb58004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0880 : Known table 880 :=
  certifyRows rows0840 known0840 (by decide +kernel)

private def rows0880 : List (ℕ × List ℕ) :=
  [0x990010004002005,
   0x4b0020004002002,
   0x120050020008002005,
   0x59800c00200b,
   0x5a0020010008002006,
   0x280030018008002007,
   0xb78004002002,
   0x1c0080030010008002003,
   0x8c0040020008004002007,
   0x200080020010008004002001000800400200b,
   0x14008004001800400200a,
   0x1600a0010004002002,
   0x380080020010004002002,
   0xc0048002002,
   0x680040020010004002002,
   0xdb0008004002003,
   0x8a8008002003,
   0x2f0030004002002,
   0x2f8014002002,
   0x8b0008002002,
   0xc80040010008004002007,
   0xfa0010008004002003,
   0x19004000800200a,
   0xbe8004002002,
   0x1a8024002005,
   0xb4002000800400200d,
   0x4e0020004002003,
   0x5d800c002002,
   0x1800c006003001000800200d,
   0x670018004002002,
   0xde0008004002003,
   0x9b0002007,
   0x2000a0020010008002003,
   0x390020008002003,
   0x140060018008002003,
   0x1a0090010004002002,
   0x1100100040020010008004002007,
   0x280080040008004002003,
   0x26002000c002007,
   0x8f8008002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0920 : Known table 920 :=
  certifyRows rows0880 known0880 (by decide +kernel)

private def rows0920 : List (ℕ × List ℕ) :=
  [0xc8044002005,
   0xc005800c00200b,
   0x9c4002002,
   0x500040020010008002003,
   0x1e0038008002005,
   0xc60004002002,
   0x480010002002,
   0x908008002002,
   0x2e0040018004002002,
   0xba0020008004002007,
   0x9d4002002,
   0x120070018008002003,
   0x1b0040008002003,
   0x2400200100080040020010008004002003,
   0x520020004002002,
   0xc90004002002,
   0x540040020010008002002,
   0xc006002000c002007,
   0x920008002003,
   0x23001c002002,
   0xea0008004002003,
   0x320014002005,
   0x320030004002002,
   0x930008002005,
   0x5c003001000400200a,
   0x6d0018004002002,
   0x380080030008004002003,
   0xd8004001000800400200d,
   0x1400a0030018004002003,
   0xb8054002007,
   0xce0004002002,
   0x960008002005,
   0x10008003001800c002002,
   0xd00004002002,
   0x400100080040020010008004002001000800400200b,
   0xd0048002002,
   0xa28002002,
   0x60010004001000800400200d,
   0x2e0030018008002003,
   0xa0004002000800400200a].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0960 : Known table 960 :=
  certifyRows rows0920 known0920 (by decide +kernel)

private def rows0960 : List (ℕ × List ℕ) :=
  [0x66000c002002,
   0xf0040010002005,
   0x440030010008002003,
   0x4001800c004002000800400200b,
   0x19003000c002002,
   0x4800c0010008004002003,
   0x8000c004001000800400200d,
   0x67800c002007,
   0x58004002001000800200d,
   0x3e0028004002003,
   0x9e8008002006,
   0x360040010008002002,
   0x3000c0060030008004002003,
   0x4f0010002005,
   0xd00180040020010008004002007,
   0x38001800c00200d,
   0x1c0070010008002003,
   0xc0060030008002003,
   0x1200200100040020010008004002007,
   0x560018008002002,
   0xe005800c002002,
   0x1040008004002003,
   0x460030010008002002,
   0x3800c0020008004002005,
   0x24005001800400200a,
   0x280140010008004002003,
   0xf00100080020010008004002007,
   0x280140080010008004002003,
   0x360050010004002005,
   0x260070010004002006,
   0x528010002007,
   0x800180080040010008004002016,
   0x4c0040010004002006,
   0x2a0040004002002,
   0x980020010004002007,
   0xe08004002002,
   0x590018008002006,
   0xe20004002002,
   0x398014002002,
   0x440030018004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1000 : Known table 1000 :=
  certifyRows rows0960 known0960 (by decide +kernel)

private def rows1000 : List (ℕ × List ℕ) :=
  [0x28001c002002,
   0x1e00c0008004002003,
   0xa00180080020010008004002007,
   0x700080040020010004002002,
   0x5b0018008002002,
   0x6c0040008004002003,
   0xb1000200d,
   0x380100060020008004002013,
   0x8b0010008002003,
   0xb20002002,
   0x180060018008002003,
   0x6a0030010004002002,
   0x1140008004002003,
   0x12003801000200d,
   0x73000c00200b,
   0x1c0070018004002002,
   0x200090010004002002,
   0x2c0040004002002,
   0xad8008002003,
   0x2a001c002002,
   0x5e001800800200a,
   0xfc004001000800400200a,
   0xd0054002002,
   0x1640020010008004002003,
   0x12803c002011,
   0x1c0048008002003,
   0x2f002000c002002,
   0x74800c00200b,
   0x2800c0060020010008002002,
   0x440080020010004002002,
   0x400100080010008004002003,
   0x910010008002002,
   0x1000040010008004002007,
   0x190028010002002,
   0x100078008002002,
   0x11a0008004002003,
   0x310028008002003,
   0x700140020010008004002003,
   0xf18004002002,
   0xe00400080040020010008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1040 : Known table 1040 :=
  certifyRows rows1000 known1000 (by decide +kernel)

private def rows1040 : List (ℕ × List ℕ) :=
  [0xb88002002,
   0xb28008002003,
   0x2a0040018008002002,
   0x940010008002002,
   0x890018004002002,
   0x1a0080018004002002,
   0x1c00e0020010008002003,
   0x4a0020008002002,
   0x26006001000800200b,
   0x240100020010004002006,
   0x7b800c00201d,
   0xbc0002002,
   0x400200080040020010004002005,
   0x350028008002002,
   0x380180040020008004002005,
   0x288020002002,
   0x120040002005,
   0x360060010004002002,
   0x1800020010008004002003,
   0xc805c002005,
   0x410014002005,
   0xbec002002,
   0x640018008002003,
   0x130090004002002,
   0x650018008002003,
   0x8e0018004002002,
   0xdc0010004002002,
   0x160080020004002002,
   0xc20002002,
   0xdd0010004002002,
   0xbe8008002002,
   0x1320008004002003,
   0x82800c002006,
   0x380060010004002002,
   0x620010002005,
   0xc00008002002,
   0x248024002002,
   0x1800c0030018004002002,
   0x820020010008002003,
   0x7800c0040020008004002011].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1080 : Known table 1080 :=
  certifyRows rows1040 known1040 (by decide +kernel)

private def rows1080 : List (ℕ × List ℕ) :=
  [0x250024002007,
   0x140028014002005,
   0x3000c0020010004002002,
   0xa80030008004002003,
   0xc6c002005,
   0x720020004002002,
   0x380028008002003,
   0xc68008002005,
   0x800040008004002003,
   0xc88002002,
   0x200050018008002003,
   0x800400200100080040020008004002005,
   0xe60010004002002,
   0x120010008002001000800400200b,
   0x2b0048004002002,
   0xf0038014002002,
   0x300050010008002003,
   0xc00180080020010008004002013,
   0x31801c002005,
   0x10b8004002002,
   0x320030008002006,
   0x2000c00200100080040020010008004002003,
   0xcbc002002,
   0x2000e0040008004002003,
   0xcc0002011,
   0x1c003800c00201d,
   0x2c00a0008004002003,
   0x300160010008004002003,
   0x540080020010004002006,
   0x9001800c0020010008004002003,
   0x1128004002002,
   0xcec002002,
   0x5002000c004001000800400200d,
   0x260090010004002002,
   0x1c00a0030018004002002,
   0x2b0020010002007,
   0x1d0070004002002,
   0xa00100080040020008004002005,
   0x4a8014002002,
   0xd2000200d].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1120 : Known table 1120 :=
  certifyRows rows1080 known1080 (by decide +kernel)

private def rows1120 : List (ℕ × List ℕ) :=
  [0x28002800c00200b,
   0x620040010004002002,
   0x1190004002002,
   0x1e003800c002006,
   0x740018008002006,
   0x5400a0020008004002005,
   0x580030018004002002,
   0x1180020008004002005,
   0x2e0060010008002003,
   0xc0040020010008004001000800400200d,
   0x22005001800800200b,
   0x2b0038008002002,
   0x3000c0060030010004002002,
   0x1b004000c002002,
   0xd50002005,
   0x280090010004002002,
   0x38010002000800400200d,
   0xd0018008002001000800400200b,
   0x1a8034002002,
   0x5001800c004002000800400200d,
   0xba0010008002002,
   0xbb0010008002002,
   0x2a0090010004002002,
   0x6400c0010008004002003,
   0x1610008004002003,
   0xbd0010008002002,
   0x1640008004002003,
   0xf0058010002007,
   0xd0048014002005,
   0xd40020010004002002,
   0x1dc0020010008004002003,
   0xc60030008004002003,
   0xa0040020002002,
   0x390030008002003,
   0x1e0058008002002,
   0x7e001800800200c,
   0xdb8002002,
   0xe38008002002,
   0x1e00020010008004002003,
   0x400038004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1160 : Known table 1160 :=
  certifyRows rows1120 known1120 (by decide +kernel)

private def rows1160 : List (ℕ × List ℕ) :=
  [0xdc0002002,
   0x380050010008002002,
   0x340040018008002002,
   0xb20018004002002,
   0xe60008002003,
   0xb40040020010004002006,
   0xe6800800200b,
   0xddc002002,
   0xe80008002003,
   0x4c0050010004002005,
   0xdec002002,
   0x2c0140020008004002005,
   0x6e0040010004002002,
   0xc00600200100080020010008004002007,
   0x108058002005,
   0x68014004001000800400200e,
   0x2c0080030018004002002,
   0x2000c0050008004002006,
   0xeb0008002017,
   0x6002000c004001000800400200b,
   0x9000c0040020008004002011,
   0x2600d0008004002003,
   0xed0008002003,
   0x260050018008002006,
   0xc90010008002002,
   0x600028004002002,
   0x5000c0020008004002005,
   0x2b0050004002002,
   0xca0010008002006,
   0x358020002002,
   0xe30002005,
   0xa1000c00200d,
   0x1f80020010008004002003,
   0x240080040018004002003,
   0xef8008002003,
   0x1860008004002003,
   0xe60020010004002002,
   0x1400180040020010008004002003,
   0x570014002005,
   0x18008003001800c002015].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1200 : Known table 1200 :=
  certifyRows rows1160 known1160 (by decide +kernel)

private def rows1200 : List (ℕ × List ℕ) :=
  [0xa3000c002006,
   0x2d0050004002002,
   0xa3800c002007,
   0x4c0018002005,
   0xe68002005,
   0x8000a0010008004002005,
   0x480080020010008002003,
   0x880018008002003,
   0x300140040020010008002003,
   0xec0020010004002005,
   0xe8070002005,
   0x3f0040004002002,
   0x13a0004002002,
   0x1900008004002003,
   0x2a003000c002002,
   0x1ce0010008004002003,
   0x1240010004002005,
   0x4e0018002005,
   0x410040004002002,
   0x380180040020010004002002,
   0xc00100080040020008004002005,
   0x3a0050018004002003,
   0x1b00080020010008004002005,
   0x360060010008002005,
   0x340080040010004002002,
   0xed4002002,
   0xde0030008004002003,
   0x1418004002002,
   0x600300080040010008004002005,
   0x3a002000200b,
   0x340038008002002,
   0x5e001800c002007,
   0xe0068010002002,
   0x2800a0010004002002,
   0x390048004002002,
   0x2a0070018004002002,
   0x90018008004002000800400200e,
   0x1010008002005,
   0x2a0080010008002003,
   0x3e0050010008002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1240 : Known table 1240 :=
  certifyRows rows1200 known1200 (by decide +kernel)

private def rows1240 : List (ℕ × List ℕ) :=
  [0x200010004002001000800400200a,
   0x520018002005,
   0x14c0004002002,
   0x300040008002003,
   0x380180010008004002003,
   0x8a8010002002,
   0xce0018004002002,
   0xa000c004002000800400200b,
   0x440090008004002003,
   0x48008003001000400200a,
   0x1ac0008004002003,
   0x22803000200b,
   0x150050002005,
   0x608014002005,
   0x950018008002002,
   0x4001c0060010008004002003,
   0x400050010008002003,
   0x500030018008002003,
   0xa8003001000400200b,
   0xf34002002,
   0x1e00b0010008002003,
   0x580070008004002003,
   0x500080008004002003,
   0x1090008002003,
   0x7c00c0010008004002003,
   0x628014002005,
   0x10b0008002002,
   0x80010004002000800400200a,
   0x1b90008004002003,
   0x180050028008002005,
   0x12006000200d,
   0x2000c0040010008004002001000800400200b,
   0xb9000c002006,
   0x14008004001800c002007,
   0x10d0008002006,
   0x280080018004002003,
   0x7e0050008004002005,
   0x10d8008002002,
   0x13005c002002,
   0xbb800c00201a].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1280 : Known table 1280 :=
  certifyRows rows1240 known1240 (by decide +kernel)

private def rows1280 : List (ℕ × List ℕ) :=
  [0x10c0020010004002002,
   0x680060020010008002006,
   0x1100008002005,
   0x4c00e0020008004002005,
   0x1a4004001000800400200d,
   0xc00500100040020010008004002007,
   0x3c0020010002002,
   0x14008001800c002011,
   0x17e002000800400200b,
   0x260090010008002003,
   0xa70020004002003,
   0x4e002000c002007,
   0x480100020008004002005,
   0x66001800c002002,
   0x5800c0060020010004002002,
   0x128060002002,
   0x160088008002003,
   0x14c0010004002007,
   0x148058002002,
   0x1000080040020008004002005,
   0xfbc002007,
   0x4001800c0040020010008002006,
   0x2e0080010008002002,
   0x1400400200100080020010008004002005,
   0xa20018008002003,
   0x50002000c00200b,
   0x5e0070008004002003,
   0x1b4004001000800400200a,
   0x200100080040010004002002,
   0x1f803c002002,
   0x600100080010008004002003,
   0x7d0020008002003,
   0x6c001400200a,
   0x1590010004002002,
   0xa40018008002002,
   0x1bc0040010008004002005,
   0x110040018002002,
   0xff001000800200d,
   0x440040018008002007,
   0xfe8002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1320 : Known table 1320 :=
  certifyRows rows1280 known1280 (by decide +kernel)

private def rows1320 : List (ℕ × List ℕ) :=
  [0x150098008002003,
   0xc9000c002002,
   0x4b801c002006,
   0x500180060010008004002003,
   0x103c002002,
   0x1c00a0004002002,
   0x1040002002,
   0x200020010004002001000800400200d,
   0xd0000c00200b,
   0xd00020010008002003,
   0x920040010004002002,
   0xad0018008002002,
   0x26004000c002002,
   0x2000c0040010008002003,
   0x8a0030010008002006,
   0xb00200080040010008004002017,
   0xb00040020010008002002,
   0xa08010002007,
   0x310048008002006,
   0x240120030010004002006,
   0x1080002005,
   0x4a0070010004002002,
   0x1f70008004002003,
   0x1800a0018008002006,
   0x890020008002002,
   0x600140060010008004002006,
   0x1e005000c002002,
   0x10a8002002,
   0x38005002000400200c,
   0x10b0002002,
   0x6800c0040020010008002002,
   0x1170010008002005,
   0x180038014002005,
   0x1340008002003,
   0x9c0040010004002002,
   0x1440060010008004002006,
   0x1000040020010004002002,
   0xc50020004002002,
   0x700100080010008004002003,
   0x900480040020010008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1360 : Known table 1360 :=
  certifyRows rows1320 known1320 (by decide +kernel)

private def rows1360 : List (ℕ × List ℕ) :=
  [0x198054002002,
   0x10e4002013,
   0x640030018008002003,
   0x2900100040020010008004002007,
   0x980030010008002006,
   0x10f8002002,
   0x4c00c0030008004002003,
   0x160038018002013,
   0x7e001800c002002,
   0xe3800c00200d,
   0x320028010002002,
   0x170060002005,
   0x1930004002002,
   0xe7800c002011,
   0x8c0028004002002,
   0x3a00d0008004002003,
   0x80001800c00200b,
   0x1280010008002003,
   0x1980010004002002,
   0x1380080040020008004002005,
   0x260060008002003,
   0x1e005002000c002007,
   0x19a0010004002002,
   0x1988004002002,
   0xf4002001000800200d,
   0xa80040010004002002,
   0x1540020010004002002,
   0x120048018002007,
   0x280080004002002,
   0x36002c002005,
   0x140060010002002,
   0x1438008002002,
   0x1160002005,
   0x7c0040010008002003,
   0x5d0040004002002,
   0x18005c002002,
   0x2c00100040020010008004002005,
   0x220098004002002,
   0x840014002002,
   0x1478008002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1400 : Known table 1400 :=
  certifyRows rows1360 known1360 (by decide +kernel)

private def rows1400 : List (ℕ × List ℕ) :=
  [0x104006002000800400200b,
   0x110050014002002,
   0x1360010008002003,
   0x117c00200b,
   0x22006001800c00200b,
   0xbe0010002005,
   0x1c80080040010008004002005,
   0xec0030010004002002,
   0x1900040020008004002005,
   0x16a0020010004002005,
   0x6000a0030008004002003,
   0xee0030010004002006,
   0xf7800c00200b,
   0x1b60010004002002,
   0x160020010008004001000800400200a,
   0x1af0004002002,
   0x178002001000400200e,
   0x2b0080004002002,
   0x2000e0040010008002002,
   0x440040020008002002,
   0x10c0020010008002006,
   0xf80080040020010004002002,
   0x24e0008004002003,
   0x63001c002002,
   0x1080040008004002003,
   0x700380080040010008004002005,
   0x1400300100080020010008004002013,
   0x120400200d,
   0x1c50010004002002,
   0x2520008004002003,
   0x1600008002006,
   0x1800b000800200d,
   0x1f0008004001000800400200f,
   0x420050020004002002,
   0x310058008002005,
   0x740028008002003,
   0x1224002007,
   0x66001c002005,
   0x1900a8008002005,
   0x1b98004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1440 : Known table 1440 :=
  certifyRows rows1400 known1400 (by decide +kernel)

private def rows1440 : List (ℕ × List ℕ) :=
  [0x1ba8004002002,
   0x222002000800400200b,
   0x7002000c0040020008004002017,
   0x96001800c00200b,
   0x4b0040008002003,
   0x2ea0010008004002003,
   0x1264002002,
   0x1900200040020010008004002003,
   0x1d60010004002002,
   0x5c0050018004002002,
   0x1c28004002002,
   0x1680100020010008004002003,
   0xd00180080040020008004002007,
   0x4500080040020010008004002003,
   0x600060030018004002002,
   0x3000010008004002003,
   0x8c0060030010004002002,
   0x26b0008004002003,
   0x18005002800c002006,
   0x2b0088004002002,
   0x10f000c00200b,
   0x16d8008002005,
   0x640050010008002006,
   0x12c0002005,
   0x6000200100080040020010008004002003,
   0xd88010002007,
   0xa000a0020008004002005,
   0x12c8002002,
   0x5a0060010008002002,
   0x290070008002003,
   0x1ea0010004002002,
   0x1280020010008002003,
   0x1d00004002002,
   0x1a40020010004002002,
   0x260048002005,
   0x1c00a003001800c00200b,
   0x100080030010004002001000800400201d,
   0x160090028008002002,
   0x8a0018002005,
   0xce0040010004002006].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1480 : Known table 1480 :=
  certifyRows rows1440 known1440 (by decide +kernel)

private def rows1480 : List (ℕ × List ℕ) :=
  [0xe0050020002002,
   0x4000c0060030018004002003,
   0x4800c0030010004002002,
   0x80040010008004002001000400200a,
   0x8000c0060020010004002002,
   0x668020002002,
   0x3300010008004002003,
   0x5e0080010004002002,
   0x3600100040020010008004002007,
   0x1da0004002002,
   0xfc0018008002006,
   0x80020004001000800400200a,
   0xfe0018008002002,
   0x56002800c002006,
   0x1a0090030004002002,
   0x1340002005,
   0x1100020004002002,
   0x1f00c8004002002,
   0x2b0070008002003,
   0x2c010004001000400200b,
   0x134c002002,
   0x1030018008002002,
   0x3000c00400100080040020010008004002017,
   0x1868008002003,
   0xea8010002002,
   0x2080010004002002,
   0x2a0078008002002,
   0x300120030010004002002,
   0x600038008002005,
   0x2e0070008002005,
   0x138c002002,
   0x1394002005,
   0x18b8008002003,
   0x13a0002002,
   0x2a8044002002,
   0x10c0018008002007,
   0x1a0074002005,
   0x600060010008002003,
   0x160084002002,
   0x1f0040014002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1520 : Known table 1520 :=
  certifyRows rows1480 known1480 (by decide +kernel)

private def rows1520 : List (ℕ × List ℕ) :=
  [0x98001800200b,
   0xea0040010004002005,
   0x580100020010004002002,
   0x338008002001000800400200b,
   0xa80040010008002003,
   0x2580080040010008004002005,
   0xde0030010008002006,
   0x200060020010004002001000800400200b,
   0x1f08004002002,
   0x2600d0018004002002,
   0x141c00200d,
   0x1a00010008002005,
   0x4f0048008002002,
   0x7a0040020004002002,
   0x2c10008004002003,
   0x518028002005,
   0x93002800800200a,
   0x3400b0010008002003,
   0x1a10008002003,
   0x22c0010004002002,
   0x1a50010008002002,
   0x760070010004002002,
   0x280080020008002002,
   0x1c008000c002007,
   0x137800c002002,
   0x1100100080040020010004002002,
   0x34002801400200b,
   0x400058008002003,
   0x1a60008002002,
   0x2360010004002005,
   0x4401a0020008004002007,
   0x940060010004002006,
   0x2380010004002002,
   0x6000a0030010004002002,
   0x2010004002002,
   0x2c0070028004002003,
   0x38012003001000400200e,
   0x5400d0008004002003,
   0x1ab0008002002,
   0x1390020004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1560 : Known table 1560 :=
  certifyRows rows1520 known1520 (by decide +kernel)

private def rows1560 : List (ℕ × List ℕ) :=
  [0x1280040020010008002003,
   0x3000c0040010008002003,
   0x89001c002005,
   0x14b8002002,
   0x1f00180080020010008004002007,
   0xd00200020010008004002003,
   0x24c0040020008004002005,
   0xc004001000800400200100080040020010008004002011,
   0x1098010002007,
   0x9c0038004002002,
   0x3a0080018008002002,
   0x2580040020008004002007,
   0x3c0060008002005,
   0xad0018002002,
   0x6e8024002005,
   0x20f0004002002,
   0xe00600100080020010008004002007,
   0x4b0030002005,
   0x1bb0008002002,
   0x1470020004002002,
   0x8c0090008004002003,
   0x13b001800800200c,
   0x230058010002002,
   0x1b40040020010004002002,
   0x2c00d0018004002002,
   0xa80030018008002003,
   0x120068018002002,
   0x1508002002,
   0x150c002005,
   0x1510002005,
   0xa800c0060020010004002006,
   0x1140040010004002002,
   0x3300a0004002002,
   0x3800a0040018004002002,
   0x2178004002002,
   0x1c48008002002,
   0x1530002002,
   0x1280060020010004002002,
   0x1600b002000c00200e,
   0x380140020010008002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1600 : Known table 1600 :=
  certifyRows rows1560 known1560 (by decide +kernel)

private def rows1600 : List (ℕ × List ℕ) :=
  [0x153c002002,
   0x6003000c0060010008004002003,
   0x260060030008002003,
   0x94001c002005,
   0x1000600200100080040020008004002016,
   0x748024002002,
   0xa8018004002000800400200b,
   0x1548002007,
   0x1400080020008004002005,
   0x1cd8008002002,
   0x1c30018004002003,
   0x2600a0008002003,
   0x3a00300080040020010008004002003,
   0x1d30008002003,
   0x380140080020010008002005,
   0x29c0040020008004002005,
   0x1d70008002002,
   0x4a0090018004002002,
   0x340050028008002003,
   0x22a8004002002,
   0x680050020004002002,
   0x600120020010004002002,
   0x15c0018008002002,
   0x12a8010002002,
   0x15cc002002,
   0x400180060030010004002002,
   0x2300b8008002002,
   0x3c80040010008004002005,
   0x2400a0040020008002005,
   0x15dc00200b,
   0x2380030008004002003,
   0x220060020010002005,
   0x5800e0040008004002003,
   0x1e40018004002002,
   0xbe0028008002003,
   0x340080008002005,
   0x220078002002,
   0x4d0038002002,
   0x8c00200100080040020010008004002003,
   0x173000c002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1640 : Known table 1640 :=
  certifyRows rows1600 known1600 (by decide +kernel)

private def rows1640 : List (ℕ × List ℕ) :=
  [0x2a00010004002002,
   0x2a10010004002002,
   0x2388004002002,
   0x880038008002006,
   0x2d80040020008004002005,
   0x7e00100080040020010008004002003,
   0xa0010002000800400200b,
   0x11c0020008002003,
   0x960048004002002,
   0x2400b0020008002003,
   0x3570008004002003,
   0x2d00d0004002002,
   0x11e0020008002002,
   0x6600e0008004002003,
   0x23b0004002002,
   0x1700080020008004002005,
   0x840080040010004002002,
   0x2600e0020004002002,
   0x1700100080040020010004002002,
   0x5200100040020010008004002005,
   0x9c0070010004002002,
   0x1ed8008002005,
   0x23d0004002002,
   0x21d0010008002002,
   0x21e0010008002006,
   0x760040020008002003,
   0x2b30010004002002,
   0x17005001c002007,
   0x3640008004002003,
   0x6e0048008002002,
   0x23f0004002002,
   0x540100030010004002007,
   0x450040002005,
   0x610068004002002,
   0xa0010008002000800400200a,
   0x1d80040008004002003,
   0x1e0090030008002006,
   0x980100060020010004002002,
   0x12a0020008002005,
   0x2c00c0040018008002006].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1680 : Known table 1680 :=
  certifyRows rows1640 known1640 (by decide +kernel)

private def rows1680 : List (ℕ × List ℕ) :=
  [0x167400200d,
   0x9800c0030008004002007,
   0x90028010004001000800400200d,
   0x7400c0030010004002007,
   0x3f0048002002,
   0x2600100020010008004002003,
   0x1f88008002002,
   0x5800c0040010004002006,
   0x1698002002,
   0x5d80020010008004002003,
   0x78014008002000800400200a,
   0x24d8004002002,
   0x2e40060010008004002003,
   0xfc8014002005,
   0x2508004002002,
   0x3600200100080020010008004002005,
   0x10002000c004001000800400201d,
   0x1a90020004002002,
   0x10c0060020010008002002,
   0x16c8002002,
   0x1f40040008004002003,
   0x72002c002002,
   0x20a0020010008002003,
   0x16e4002002,
   0x530080004002003,
   0x2800e0018008002003,
   0x19b800c002002,
   0x2300d8008002002,
   0x23c0080010008004002006,
   0x3e0050028008002002,
   0xb60050010008002002,
   0x1704002002,
   0x1c0080040008002002,
   0x2c0140060008004002003,
   0x200090002002,
   0x1a1000c002002,
   0xa800c0030008004002003,
   0x22d0018004002002,
   0x5f004000c002002,
   0x380180030010004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1720 : Known table 1720 :=
  certifyRows rows1680 known1680 (by decide +kernel)

private def rows1720 : List (ℕ × List ℕ) :=
  [0x2100008002003,
   0xed8018002005,
   0x8801c0010008004002003,
   0x800050020004002002,
   0x2108008002002,
   0x3b30008004002003,
   0x3f00020008004002005,
   0x4000c0040018004002002,
   0xaa0050018004002002,
   0x2128008002005,
   0xc800c0060030008004002003,
   0x2ff0010004002002,
   0x3100e0004002002,
   0x880080030018004002002,
   0x2138008002002,
   0x1758002005,
   0x6b8030002005,
   0x7800a0010004002002,
   0x790060004002002,
   0x5100010008004002003,
   0x1764002002,
   0x2100180080040010008004002011,
   0x6840020010008004002003,
   0x980060018004002002,
   0x1b90018008002002,
   0x26c8004002002,
   0x2f8068002011,
   0xf60018002002,
   0x1650010002005,
   0x510028014002007,
   0x440120010004002002,
   0xf1002800800200f,
   0x4c0040010002007,
   0x8c0100020010004002005,
   0x3150010004002002,
   0x200100008002003,
   0x21d000800200a,
   0x5d803c00200b,
   0x2c008002000c002007,
   0x1c005001c00200a].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1760 : Known table 1760 :=
  certifyRows rows1720 known1720 (by decide +kernel)

private def rows1760 : List (ℕ × List ℕ) :=
  [0xbf8020002005,
   0x25a0018004002002,
   0x7002000c0060020010004002006,
   0xc80050010008002003,
   0x5a006002000800200b,
   0x27d8004002002,
   0xa6002800c002006,
   0xb6006001000800200b,
   0x17e4002002,
   0xbc00c0030008004002003,
   0xaa003001800c00200b,
   0x2830004002002,
   0x3e00b0020004002002,
   0x4002000c0060030010008002007,
   0x22e0030010004002002,
   0x17f8002002,
   0x6400c0050008004002006,
   0x9001c0040020010004002002,
   0x22d8008002005,
   0x6003001800c006002001000400200a,
   0x2200a0028008002005,
   0x28a0004002002,
   0x2580040008004002003,
   0x9a00080040020010008004002003,
   0x1824002005,
   0x5a0068008002002,
   0x1770020008002006,
   0x9c0100020010004002002,
   0xb200b0008004002003,
   0x1ff0020004002002,
   0x2400030010004002006,
   0x1838010002007,
   0x2800c0028004002002,
   0x2370008002002,
   0xb80180010008004002003,
   0x2d807c002002,
   0x138006003001000400200a,
   0x4200a0018008002007,
   0x3c00e0030018008002003,
   0x1160028008002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1800 : Known table 1800 :=
  certifyRows rows1760 known1760 (by decide +kernel)

private def rows1800 : List (ℕ × List ℕ) :=
  [0x2810018004002002,
   0x3610010004002002,
   0x80006001800800200b,
   0x1fb0018008002002,
   0x5800a0040018004002002,
   0x116001800200b,
   0x2100b0002002,
   0x2890018004002002,
   0x1dd800c00200a,
   0x1b60030010008002006,
   0x1860060008004002003,
   0x29b0004002002,
   0xa801c0010008004002003,
   0xf90030008002003,
   0x1d40040010004002012,
   0xb90040008002003,
   0x4480040020008004002005,
   0x63006800800200b,
   0x1500060030010004002006,
   0x590078008002003,
   0x3600030008004002003,
   0x400170010004002006,
   0x1f00d800c002006,
   0xc4002800c002007,
   0x8002c0060010008004002003,
   0x3580100020010008004002003,
   0x1e8800c00200b,
   0x5800100080020010008004002007,
   0xf40040020004002002,
   0x18e4002002,
   0x2500008002005,
   0x4600040020008004002005,
   0x38c0010004002002,
   0x2c0100080010004002007,
   0x5b005000c002007,
   0x540160030010004002006,
   0x2b40018004002002,
   0xca003001800c00201f,
   0x2700a0002002,
   0x3f00200040020010008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1840 : Known table 1840 :=
  certifyRows rows1800 known1800 (by decide +kernel)

private def rows1840 : List (ℕ × List ℕ) :=
  [0x25c0008002002,
   0x3d2002001000400200d,
   0x192c002002,
   0x16e0030004002002,
   0x3480040020010004002002,
   0x10002800c0040010008004002007,
   0x1f6800c00200b,
   0x6460010008004002003,
   0x370108004002002,
   0x2600008002003,
   0x2200300180080020010008004002007,
   0x2610008002002,
   0x640080040018008002003,
   0x398078002005,
   0x1f8000c002006,
   0x2f50010008002002,
   0x2340018008002006,
   0x1f9800c00200d,
   0x2638008002003,
   0x9a00b0010004002007,
   0x3c00e0018008002002,
   0x1fc800c002002,
   0x1954002002,
   0x8c0100008004002003,
   0x30009800c002002,
   0x8800c0010004002002,
   0x67004001000200b,
   0x197c002002,
   0x500280060020010004002006,
   0x1988002002,
   0x4610008004002003,
   0x1e00700100040020010008004002013,
   0x4640008004002003,
   0x4ec0040020008004002005,
   0x4670008004002003,
   0x7e8008002001000800400200b,
   0x2740008002005,
   0xc00140020008004002007,
   0x9001c0020008004002007,
   0x15e003001800800200a].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1880 : Known table 1880 :=
  certifyRows rows1840 known1840 (by decide +kernel)

private def rows1880 : List (ℕ × List ℕ) :=
  [0x4600200040020010008004002005,
   0xf20038008002003,
   0xfe0020010002007,
   0x19d0002002,
   0x18001800c0040020008004002007,
   0xb80480020010008004002003,
   0x1a40030004002003,
   0x2810008002002,
   0x1a14002002,
   0x3e00010004002002,
   0x12001800c004002001000400200a,
   0x215800c002002,
   0x280140040020004002002,
   0x2ac004002001000800200f,
   0x1380030008002003,
   0x5200b0018008002003,
   0x3e70010004002002,
   0x47f0008004002003,
   0x30f0018004002003,
   0x4500020010004002002,
   0x2e00a002000c002002,
   0x120070010008004001000800400200b,
   0x5c007001800c00200d,
   0x1db0010002002,
   0x600060020008004002001000800400200b,
   0x2480cc002005,
   0x1a54002005,
   0xb780040020010008004002003,
   0x6f40010008004002003,
   0x28e0008002003,
   0x1de8010002002,
   0x2400d400200b,
   0x600280040020010008002003,
   0x28d0020004002002,
   0x2e80a4002002,
   0x28e0020004002003,
   0x480200020010008002003,
   0x540120060008004002003,
   0x1c001000800400200100080040020010008004002003,
   0x5a00020008004002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1920 : Known table 1920 :=
  certifyRows rows1880 known1880 (by decide +kernel)

private def rows1920 : List (ℕ × List ℕ) :=
  [0x1a78002005,
   0x660080008002005,
   0x800060028004002003,
   0x32c0030010004002006,
   0x3580010008002003,
   0x5ae0020008004002007,
   0x7c0220020008004002005,
   0x7200a8004002002,
   0xb400e0020010008002006,
   0x2580030010008002003,
   0x68005002000c00200e,
   0x1420050010008002003,
   0x4bf0008004002003,
   0x7900100080020010008004002011,
   0x6b0054002005,
   0x4640030008004002003,
   0x480140010008002002,
   0x1b04002002,
   0x800300100080010008004002003,
   0x7e80040010008004002005,
   0x16b0018002002,
   0x6000020008004002007,
   0x5300f0004002002,
   0x1d00050010004002005,
   0x1b2c002002,
   0x2ed8004002002,
   0x2a60018008002007,
   0x25006001c002002,
   0x4000e005001800400200a,
   0x2f800c0060010008004002003,
   0x17800e0020008004002007,
   0x1080024002002,
   0x35f0018004002002,
   0x1b4c00200d,
   0x1040090010004002002,
   0x16400a0030008004002006,
   0x2800a00300080040020010008004002003,
   0xac005002000800200b,
   0x24a0060008004002003,
   0x25801c0020010008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known1960 : Known table 1960 :=
  certifyRows rows1920 known1920 (by decide +kernel)

private def rows1960 : List (ℕ × List ℕ) :=
  [0x23b0020008002002,
   0x7600180040020010008004002003,
   0x380080038008002005,
   0x2ab0008002002,
   0x4500d0008002002,
   0x1b80002005,
   0xfc01c0010008004002003,
   0xb800c0010004002002,
   0x3400b0038004002002,
   0x1790030008002002,
   0x5d00a8008002003,
   0x4b60030008004002003,
   0x7d005800c002002,
   0x720080020008002005,
   0x2100200100020010008004002003,
   0x14b801c002006,
   0x1b9c002005,
   0x850010008002001000800400200b,
   0x100070020008002001000800400200a,
   0x11004800c0020010008004002003,
   0x9002000c0060020010008002007,
   0x978040002002,
   0x1bac002005,
   0x1ec0040018004002003,
   0x90004001000200a,
   0x2b68008002003,
   0x2280080030008004002003,
   0x1a8002000c002007,
   0x151801c002002,
   0x310130008002003,
   0x4d007c002002,
   0x380120080010004002002,
   0x1100040020008002006,
   0xf78028002005,
   0x4dc0040020010004002002,
   0x5a0190010004002007,
   0x12b0040008002002,
   0x4650010004002005,
   0x7200200100080020010008004002005,
   0x350130008002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2000 : Known table 2000 :=
  certifyRows rows1960 known1960 (by decide +kernel)

private def rows2000 : List (ℕ × List ℕ) :=
  [0x3a80018004002002,
   0x1f000c0040020010008002002,
   0x2c30008002003,
   0x15b0020010002005,
   0x480020008002001000800400200b,
   0x1030028002005,
   0x1c40002002,
   0x7c00c0030018008002003,
   0x1440060018004002002,
   0xee0080018004002003,
   0x1c90014002002,
   0xb380080020010008004002005,
   0x4850010004002006,
   0x2e00f800c00200a,
   0x2200100040020010004002002,
   0x6b8064002005,
   0x271000c002002,
   0x9800c00400100080040020010008004002007,
   0x2b80080020010004002012,
   0x800180020010008002002,
   0x268110002002,
   0x4401c0060008004002003,
   0x9c00c0010008002003,
   0x550120004002002,
   0x2300010002002,
   0x7120020008004002007,
   0x31e0004002002,
   0x5ac0020010004002002,
   0x62006001000200b,
   0x48a0020010008002002,
   0x112004001800c002007,
   0x8e005002000c002002,
   0x880088008002002,
   0x8e0190008004002003,
   0x2de0008002002,
   0x1120028010002005,
   0x1cdc002005,
   0x8c0130010004002006,
   0x7e0098008002002,
   0x8c01a0008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2040 : Known table 2040 :=
  certifyRows rows2000 known2000 (by decide +kernel)

private def rows2040 : List (ℕ × List ℕ) :=
  [0x1fb002000c002002,
   0xc005001800c0060010008004002003,
   0x930008004001000800400200b,
   0x16e8020002005,
   0x3280140040010008004002005,
   0x1fc00e0020008004002005,
   0x134016002000800400200a,
   0x2ea0008002003,
   0x5001a0030018004002002,
   0x63800c0040010008004002013,
   0x4ce0010004002002,
   0x2eb8008002003,
   0xf80058008002003,
   0x32b0004002002,
   0x2ed0008002003,
   0x2f000a002000800400200a,
   0x3e00a8010002005,
   0x8c0038014002005,
   0x320140028004002002,
   0x3320004002002,
   0x480040010008002001000800400200f,
   0x4db0010004002006,
   0xa002000c0060030010004002006,
   0x13004000c004001000800400200b,
   0xdc0070018008002017,
   0x8000e0004002002,
   0x4a000c0040020008004002007,
   0x78007800c002002,
   0x7180080040020008004002007,
   0x10c0090010008002003,
   0x3b80d4002002,
   0x3380004002002,
   0x4f20010004002005,
   0x2700030018008002006,
   0x4b60030010004002002,
   0x1e80100040020010008002002,
   0x3c80080040020010008002006,
   0x1840040008002003,
   0x66003801c002002,
   0x33d8004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2080 : Known table 2080 :=
  certifyRows rows2040 known2040 (by decide +kernel)

private def rows2080 : List (ℕ × List ℕ) :=
  [0x1200600180080040020008004002011,
   0x1348028002002,
   0x1d7c002002,
   0x33f0004002002,
   0x1e10018002011,
   0x6700c8008002002,
   0x840100040010008002002,
   0x2450028008002003,
   0xf40080004002002,
   0x7800080040020008004002005,
   0x1480140080020008004002005,
   0x5a005002801000200b,
   0x3458004002002,
   0xf80100030010004002002,
   0x5700080040020010004002002,
   0x2ac0040018004002002,
   0x9040010008004002003,
   0x1db4002005,
   0x6002400a0020010004002002,
   0xa80140080030010004002002,
   0x6840020010004002002,
   0x9140010008004002003,
   0x4e01e0010008002006,
   0x2ff002000800200c,
   0x3498004002002,
   0x3600a0040008002003,
   0x1dd0002002,
   0x340120060020004002002,
   0x7d00080040020008004002007,
   0x30014008004001800c002007,
   0x2300e0014002002,
   0x4c0030010008004001000800400200d,
   0x4c00b002000c00200d,
   0x1700140040020010008002002,
   0x3c90020004002002,
   0x5520020010008002003,
   0x1f80140040020010004002005,
   0x1e00e0030010002005,
   0x310000800200b,
   0x80007002000c002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2120 : Known table 2120 :=
  certifyRows rows2080 known2080 (by decide +kernel)

private def rows2120 : List (ℕ × List ℕ) :=
  [0x3000600180040020010008004002003,
   0x5c10008004002003,
   0x2140160010008004002003,
   0x1108034002002,
   0x1d800c0060020010008002003,
   0x1ce00100080040020010008004002003,
   0x6880030008004002006,
   0x5c90008004002003,
   0x3600200080040020008004002005,
   0x8002400c0020008004002007,
   0x260002000c002007,
   0x740320020010004002002,
   0xaa800c0020010008004002003,
   0x4e00060020010004002002,
   0x600300080030008004002003,
   0xe001000200100080040020010008004002003,
   0x53a003001000400200e,
   0x4c01a0040018004002002,
   0x4f00100080040020010004002002,
   0x14003c0040010008004002011,
   0xa40098008002003,
   0x31a0008002002,
   0x225001400200a,
   0x41e0030010008002002,
   0x1a60058004002002,
   0x1600480080040020008004002005,
   0x4a005801c002005,
   0x5c0108008002003,
   0x6700280040020010008004002003,
   0x9c0460010008004002003,
   0x2f001c004001000800400200a,
   0x25000c0020010004002005,
   0x31f0008002003,
   0xb003000c0060030008004002003,
   0x1e84002002,
   0x2f800c0040020010008002003,
   0x2ce0060010004002007,
   0x2f0108010002002,
   0x3210008002003,
   0x1e90002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2160 : Known table 2160 :=
  certifyRows rows2120 known2120 (by decide +kernel)

private def rows2160 : List (ℕ × List ℕ) :=
  [0x2c00c0060030008002002,
   0xd00100030010008002002,
   0x1200100030010004002002,
   0x1500050008002003,
   0x2180048004002002,
   0x36e8004002002,
   0x26c0050010008002002,
   0x200100070038004002002,
   0x1c00d8020002013,
   0x11c8038002005,
   0x8880020008004002007,
   0xe00048002002,
   0x6de0030008004002003,
   0x6402a0030010004002002,
   0x440200070008004002003,
   0x19400c0030010004002002,
   0x3080080008004002003,
   0x6700f8008002003,
   0x200080030010008004002000800400200b,
   0x2670030008002005,
   0x6601b0010008002005,
   0x1ee4002005,
   0x1ef0002002,
   0x1e80080020010008004002001000800400200b,
   0x1f00002002,
   0x1f0c002002,
   0x1b00160020008004002005,
   0xe80090018008002002,
   0x7780020010004002002,
   0x1c300080040020010008004002003,
   0x6c0110018008002003,
   0x390120002002,
   0x1ef0040008002003,
   0x680168004002002,
   0x320120040004002002,
   0x2c000c0060030008004002003,
   0x11d0028014002002,
   0x9400d0018008002007,
   0x6140040020010008002002,
   0xcc0100060008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2200 : Known table 2200 :=
  certifyRows rows2160 known2160 (by decide +kernel)

private def rows2200 : List (ℕ × List ℕ) :=
  [0xa3a0010008004002003,
   0x7200d0020008002002,
   0xfd40020010008004002003,
   0x3cc006003001000400200a,
   0x3940050010004002006,
   0xe80040020010004002001000800400200b,
   0x2a8001000200b,
   0x24a8014002007,
   0x26007802c002005,
   0x19e00b0010004002002,
   0x1080740020010008004002003,
   0x4301a8008002003,
   0x1080540040010008004002007,
   0x2800c0060020010002006,
   0x33b0008002003,
   0x3cc0040010008002003,
   0x3840004002002,
   0xc2008001800c002013,
   0x3a01a0028004002002,
   0x165004000c002002,
   0xa801800c0030008004002006,
   0x23e0060018004002002,
   0x21d002800c002007,
   0x4900080020010004002005,
   0x13200f0010004002002,
   0x6180030010004002007,
   0x5910010004002002,
   0x38c0004002002,
   0x6780b4002005,
   0x30802c0020010008004002003,
   0x34a0008002003,
   0x500060030010008002001000800400200d,
   0x11500a0004002002,
   0x3590030004002002,
   0x2c80070010004002002,
   0x71800c004002000800400200d,
   0x2f7000c002007,
   0x1cd0060004002002,
   0x3a0150028008002002,
   0x5aa0010004002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2240 : Known table 2240 :=
  certifyRows rows2200 known2200 (by decide +kernel)

private def rows2240 : List (ℕ × List ℕ) :=
  [0x1f98002002,
   0x2b10030008002002,
   0x1980100008004002003,
   0x7a60030008004002003,
   0x27600b0008004002003,
   0x3500008002006,
   0x4f8003001000800201d,
   0x3948004002002,
   0x6500030010004002002,
   0x2800340020010008004002003,
   0xbc00e0030018008002003,
   0xbf0064002002,
   0x5c01c0080008004002003,
   0x1d80024002002,
   0x2fc0038004002002,
   0xe80060028008002003,
   0x5c00010004002002,
   0xab0108004002002,
   0xb48070002007,
   0x6b40040008004002003,
   0x2000500100080040020010004002002,
   0x1fe4002005,
   0x10900b8004002002,
   0x4001e0080010004002002,
   0x112c0020010008004002003,
   0x5ca0010004002002,
   0x380100060030010004002001000800400201d,
   0x3de0020008002003,
   0x540120080010008002007,
   0x2140040010008004002001000800400200d,
   0x2400d0020002002,
   0xb20108004002002,
   0x1040160030010004002002,
   0x2004002002,
   0x46800c002000800400200a,
   0x3ea0020008002002,
   0x1be0090010008002002,
   0x3670008002003,
   0xb002000a0020010004002002,
   0xb480060010008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2280 : Known table 2280 :=
  certifyRows rows2240 known2240 (by decide +kernel)

private def rows2280 : List (ℕ × List ℕ) :=
  [0x6e0170020004002002,
   0x2850020010002002,
   0x600120040020008002002,
   0x3690008002003,
   0x4960020004002002,
   0x8c02a0040008004002003,
   0x320002000c002007,
   0x3ba001800c002002,
   0x5e90010004002002,
   0x230003000c002007,
   0x3400800300100080040010008004002025,
   0x5000b0050004002002,
   0x30801c004002000800400200a,
   0x6a00d4002002,
   0xb000c003001800c002006,
   0x2658018002002,
   0x1e003c0040010008004002005,
   0x5ef0010004002005,
   0x4600b0048008002003,
   0x1088054002002,
   0x7f00b8002002,
   0xdc0100050010004002006,
   0xaa0080030008002003,
   0x5660010008002003,
   0x3080120020008004002029,
   0xf801800a0020010004002002,
   0x11a01a0008004002003,
   0x290038008004002000800400200e,
   0x5fb0010004002006,
   0x26f0018002013,
   0x1bb802c002007,
   0x3b38004002002,
   0x77c0020010008002005,
   0x4a015000c002002,
   0x1fe8024002002,
   0xb3e0010008004002003,
   0xd500080040020008004002005,
   0x760148008002006,
   0xe500180080020010008004002007,
   0xa48002000800400200b].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2320 : Known table 2320 :=
  certifyRows rows2280 known2280 (by decide +kernel)

private def rows2320 : List (ℕ × List ℕ) :=
  [0x31800c006002001000800200b,
   0x3300030008002002,
   0x2a00680080020010008004002005,
   0x6160010004002002,
   0x8600b002000c002007,
   0x2880018002005,
   0x3858008002002,
   0x3c01e0050018008002002,
   0xf4007800c002002,
   0x26e003000c002007,
   0x14c0080008002003,
   0xa20300008004002003,
   0xdc80100020010008004002003,
   0x14a005002000c002002,
   0x31c0060018004002002,
   0x4500020008002002,
   0x214c002005,
   0x3c70004002002,
   0x2a00300080040020010004002002,
   0x1d8024006002000800400200b,
   0x3001400a004002000c002006,
   0x7400140040010008004002007,
   0x3cc0004002002,
   0x6cc0008004002003,
   0x7f80080040020010008002005,
   0xc80120030018008002003,
   0x2b40050004002003,
   0x1c00700380040020010008004002003,
   0x35400a0040008004002003,
   0x3050020010002007,
   0x4580028004002002,
   0x18c0320010008004002003,
   0x460090038010002002,
   0x5260020004002002,
   0xbcc0010008004002003,
   0x22e0050008002002,
   0x390080028002002,
   0x3001500080040020010008004002003,
   0x64c0010004002002,
   0x6c00e0070020004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2360 : Known table 2360 :=
  certifyRows rows2320 known2320 (by decide +kernel)

private def rows2360 : List (ℕ × List ℕ) :=
  [0x3040038008002002,
   0x39d000800200a,
   0x3a009003001800200a,
   0x22d0024002007,
   0x77010000c00200b,
   0x1cf8030002005,
   0x780120050018008002003,
   0x4a00c0018002002,
   0x18c0070020008002007,
   0x652001000400200d,
   0x5240080020010008002002,
   0xc00070038008002002,
   0x37c00a0040008004002003,
   0x8800100040020008004002005,
   0xa402e0030010004002002,
   0x65d0010004002002,
   0xaec0020008004002005,
   0xb7809c002007,
   0x224c002002,
   0x3e40004002002,
   0x2254002007,
   0x457001800c002002,
   0x5001e0090010004002002,
   0x44400c003000800400200b,
   0x3f80080010004002002,
   0xc1c0010008004002003,
   0x9801a0040018004002002,
   0xf400040020008004002005,
   0x3801800c0050018008002002,
   0x1700200080020010004002005,
   0x5550020004002002,
   0xbf00060020008004002013,
   0x3160040008002003,
   0xc80240010004002002,
   0x22b4002002,
   0x13400b0008002003,
   0x3c60030008002005,
   0x41400a0020010008002003,
   0x22b8002002,
   0x11001c0080030010004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2400 : Known table 2400 :=
  certifyRows rows2360 known2360 (by decide +kernel)

private def rows2400 : List (ℕ × List ℕ) :=
  [0x31007803c002005,
   0x3b58008002005,
   0x1b680080020010008004002007,
   0x780300030018004002002,
   0xbf0048020002002,
   0xb300020008004002011,
   0x68e0010004002005,
   0x5e815c002002,
   0x15d0054002005,
   0x3ef8004002002,
   0x22e4002002,
   0x2e40014002005,
   0x3f18004002002,
   0xb4e002000800400200a,
   0xa500e000c002007,
   0x1740160010004002002,
   0xc880a8002017,
   0x5f80050010004002002,
   0x15c0460010008004002003,
   0x1024004002000800400200b,
   0xcd00a4002002,
   0xf70088002002,
   0x61a001000800200d,
   0x4ec002000800200a,
   0xc801a0018004002002,
   0x233800200d,
   0x5d80040018004002002,
   0x3fb0004002002,
   0x3980140040020010008002002,
   0x780100040004002002,
   0x6b70010004002002,
   0x680140060018008002003,
   0x6270010008002005,
   0x1cf0048010002007,
   0x3680200010008004002003,
   0x366004001800c002002,
   0x3ff8004002002,
   0x11802c0080020010004002002,
   0xdf40040020010004002002,
   0x320168018002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2440 : Known table 2440 :=
  certifyRows rows2400 known2400 (by decide +kernel)

private def rows2440 : List (ℕ × List ℕ) :=
  [0xf800c0050020004002002,
   0x2b80100030010004002006,
   0x3a80240060010008004002003,
   0x6c001800c0060010008004002003,
   0x6880040010008002003,
   0x3400480080040020008004002005,
   0x63a0010008002002,
   0x1800380140040020008004002005,
   0x14e00a0020008002006,
   0x1e700b0004002002,
   0x2ef0028010002005,
   0x61e0018004002002,
   0x7c00e0020010002005,
   0x27c0024002005,
   0x3d40008002007,
   0xf00480060020010004002002,
   0x640110048004002002,
   0x9880200020010008004002003,
   0x1980060030008002003,
   0x3d78008002003,
   0xe540080010008004002003,
   0x8000100080010008004002003,
   0x2ec0018002017,
   0x3da8008002003,
   0x2200400040020008004002005,
   0x2000240060020010004002006,
   0x2250078008002006,
   0x11a0180010008002003,
   0x121808000200d,
   0x3d50020010002007,
   0x27c0060008002003,
   0x2c90058008002002,
   0xc140020008004002005,
   0x9800200100020010008004002003,
   0xc220020008004002007,
   0x15300080040020008004002005,
   0x6b0280008002002,
   0x4a4009001000400200b,
   0x3a1800c002007,
   0x11440060010008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2480 : Known table 2480 :=
  certifyRows rows2440 known2440 (by decide +kernel)

private def rows2480 : List (ℕ × List ℕ) :=
  [0x40800a0010004002002,
   0x6003000c0040020010004002001000800400200e,
   0x14c00040010008004002005,
   0x2c0110080008002006,
   0x9a80030010004002002,
   0xd00280050008004002003,
   0xef000c0060010008004002003,
   0xb2c0020010004002002,
   0x1aa0190010004002005,
   0xf700c800c00201f,
   0xc5a002000800400200b,
   0x87a0030010008002006,
   0xe40100070010008002005,
   0x25d005000c002002,
   0x8000a0050008002002,
   0x5f20040020004002002,
   0x3cc0100020010008002002,
   0x2dc024002000800400200a,
   0x92001c0040010008004002017,
   0x43800a004001000400200a,
   0x3a30048008002003,
   0x5f20018008002003,
   0x24bc002002,
   0x14f0140004002002,
   0x3980050020008002003,
   0x1320168004002002,
   0xe401a0030018008002003,
   0x34d0070004002002,
   0x6dc0060030018004002002,
   0xf2009002800c002002,
   0x2400120050008004002003,
   0x1748008004002000800400200d,
   0xa220030010004002006,
   0x2c50088004002002,
   0x1600180030018004002003,
   0x327004000c00200b,
   0x4e01000100040020010008004002005,
   0xaa002000c004001000800400200d,
   0x3fe0008002002,
   0x44800c0060030010008002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2520 : Known table 2520 :=
  certifyRows rows2480 known2480 (by decide +kernel)

private def rows2520 : List (ℕ × List ℕ) :=
  [0x19001c0060030010008002002,
   0x2514002002,
   0x15b80040010008004002005,
   0x63a0070010004002006,
   0xcb60020008004002005,
   0x3c2000c002002,
   0x4201b8014002007,
   0x34e0058008002002,
   0x7c70008004002003,
   0x2530002002,
   0x1c40080028008002002,
   0x480160030010004002001000800400201a,
   0xc603e0010004002002,
   0xc600500180040020010008004002003,
   0x18800e004001800800200a,
   0x20900a8008002002,
   0x4240050004002002,
   0x12f40060010008004002006,
   0x11002800c0020010004002002,
   0x4500080030018008002006,
   0x4cf0030008002005,
   0xe940040020010008002003,
   0x2be005002000c002002,
   0x3c0120078008002002,
   0x4120008002003,
   0x97018000c002007,
   0xa604c0010004002002,
   0x516002000c002002,
   0x830010008002000800400200b,
   0xd80040018008002001000800400200b,
   0x1f60008004001000800400200a,
   0x1e0040018004002000800400200a,
   0x5a400400100080040020010008004002005,
   0x5080050018008002003,
   0x2640090008002002,
   0x6400018008002002,
   0xe802e0030010008002002,
   0x25a4002005,
   0x1e3800c0020010008004002003,
   0x7400380020010008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2560 : Known table 2560 :=
  certifyRows rows2520 known2520 (by decide +kernel)

private def rows2560 : List (ℕ × List ℕ) :=
  [0x340180040010004002001000800400200d,
   0x13980060010008004002003,
   0x7750010004002002,
   0x16940040010008004002005,
   0x64c0060010008002002,
   0x1f80060010002002,
   0x25b4002002,
   0x2e0048004002000800400200d,
   0x2a8802c002002,
   0xcc0480030010004002002,
   0x5a0001800c002002,
   0x6630020004002002,
   0x37000300080040020010008004002003,
   0x5410028008002003,
   0xafa0040008004002005,
   0x97028000800200f,
   0x26d0038002002,
   0x2460058010002002,
   0x1800200100060030018004002002,
   0x4630040008002002,
   0x12e00600100040020010008004002005,
   0xc00068024002002,
   0x10007003800c0060010008004002003,
   0x1380440030008004002003,
   0x4248008002003,
   0x16a0150020004002003,
   0x7150010008002003,
   0xe98018004001000800400200a,
   0x5a90030004002002,
   0x1300600280020010008004002005,
   0xe00280060030018008002003,
   0x4730004002002,
   0x3b80010002002,
   0x79d0010004002002,
   0x1b00340030008004002003,
   0x2700400100040020010004002002,
   0x1d40138004002002,
   0x1de00100080040020008004002005,
   0x2680190010004002002,
   0xc7001800c0060010008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2600 : Known table 2600 :=
  certifyRows rows2560 known2560 (by decide +kernel)

private def rows2600 : List (ℕ × List ℕ) :=
  [0x600160070030004002002,
   0x3bf0010002007,
   0x11004c00a0020008004002005,
   0x14007000c004002001000800200c,
   0xa9c0080020010008002002,
   0x20c800c0020010008004002006,
   0x2668002002,
   0x200070030008004002000800400201f,
   0x4410008002002,
   0x8003b0018008002003,
   0x4420008002002,
   0x33a00a0004002002,
   0x3ea00100040020010008004002005,
   0x22b0054002002,
   0x20801a003001000800200a,
   0x3c00700100020010008004002003,
   0x38f0028014002002,
   0x20010000c0020010008004002003,
   0x41400a0030018008002002,
   0x2270118004002002,
   0x10e00800100040020010008004002007,
   0xe00120050020008002006,
   0xf9811c002005,
   0x235008800c00200b,
   0x7082a0002002,
   0xe702e8004002002,
   0xe201e0020008002003,
   0x45008000c0020010008004002003,
   0x7d70010004002002,
   0x403800c00200d,
   0x3400080008002006,
   0x13cc0080010008004002003,
   0xb804800a0020010008002005,
   0x3a60070008002003,
   0x408000c00200a,
   0x320180088008002002,
   0x45b8008002005,
   0xd00380100080030010008002002,
   0x1c00390008004002003,
   0x85a0008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2640 : Known table 2640 :=
  certifyRows rows2600 known2600 (by decide +kernel)

private def rows2640 : List (ℕ × List ℕ) :=
  [0x779001000800200b,
   0x143011000c002002,
   0xb0021001800c002006,
   0x4600008002003,
   0xd60140040004002002,
   0x2a500080020010008004002013,
   0x1380380060030010008002002,
   0x42001400a0020010004002006,
   0x7ef0010004002002,
   0x7890010008002003,
   0x1940960010008004002003,
   0x1260180028004002002,
   0x46a0070004002002,
   0x91001800c0040020010008002002,
   0x3c00800200100020010008004002003,
   0x2750002005,
   0xf6c0010008004002003,
   0x8000060010008002002,
   0x2be00b8008002002,
   0x7e01100100040020010008004002005,
   0x1580280080030010008002002,
   0x94009802c002002,
   0x1bb0010004001000800400200a,
   0xa300040010008002003,
   0x7a30010008002011,
   0x4150088004002002,
   0x1d80400080020010004002002,
   0xc8010006002800800200b,
   0x9b00140040020010008002002,
   0x816001000400200b,
   0x47c8008002003,
   0x7900018004002002,
   0xbe00280040010008004002005,
   0xe302b0008002003,
   0x9502c000c00200d,
   0x102000a002000800400200a,
   0x6b30020008002003,
   0x12740060020010004002002,
   0x4ae0004002002,
   0x14009002800c0040020010004002011].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2680 : Known table 2680 :=
  certifyRows rows2640 known2640 (by decide +kernel)

private def rows2680 : List (ℕ × List ℕ) :=
  [0xc700030010004002006,
   0x22e0290010004002005,
   0x2e00480020008004002007,
   0x3500f0054002002,
   0x4840008002003,
   0x4440150010004002002,
   0x2dc0640010008004002003,
   0xc7a0030010004002011,
   0x1a480040010008004002007,
   0x41c01c0040008004002005,
   0x2b000d0008002003,
   0x7e0344002002,
   0x5b40100040010004002002,
   0x282c002005,
   0x2a40090030008002002,
   0x6310028008002002,
   0x28200a0028008002002,
   0x560200070004002002,
   0x43e0100010008002006,
   0x32d00180080020010008004002011,
   0x1c200b4002007,
   0x1c30178008002006,
   0xd020020010008002002,
   0x4dc0050008002002,
   0x1140410010008002003,
   0x7001a0060030008002002,
   0x3638024002002,
   0x75d0020004002002,
   0x6440028008002003,
   0x13600060020010004002002,
   0x1e009002000c006002000800400200b,
   0x4918008002003,
   0x5720058004002002,
   0x10000010008004002003,
   0x26002c0080040008004002003,
   0x18d4004002000800400200a,
   0x10680060030010004002006,
   0xd005802c0060020008004002007,
   0x81c01e0020008004002005,
   0x820140020002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2720 : Known table 2720 :=
  certifyRows rows2680 known2680 (by decide +kernel)

private def rows2720 : List (ℕ × List ℕ) :=
  [0x2f80240080030010004002006,
   0x8ed0008004002003,
   0x1dc0800020008004002007,
   0x28a800200d,
   0x18840060010008004002003,
   0x54b0060004002002,
   0x2578074002005,
   0xa7a006001000400200e,
   0x6240140030010004002002,
   0x570158028002005,
   0x4ed004000c002002,
   0x8790010004002002,
   0xa00300100060020008004002001000800400200b,
   0xd1e0030010004002002,
   0x4a4004800c00200b,
   0x1bc80d0002005,
   0x20805800c0010008004002005,
   0xda8018006002000800400200e,
   0x5c01d0038010002002,
   0x888001000400200a,
   0x9030008004002003,
   0xd880020010008002003,
   0x4d38004002002,
   0x5fa0020010002006,
   0x5c20110010004002002,
   0x1b280e0002002,
   0xda80020010008002002,
   0xa0e0050010008002002,
   0xd000400100020010008004002003,
   0xfa012003000c002016,
   0x28e8002002,
   0x3150038002002,
   0x4f802000c0020008004002005,
   0x6a4008003001800c002007,
   0x3700c80100020010008004002003,
   0x3aa00b001800c002002,
   0x10800010008004002003,
   0xaf2003001800800200c,
   0x1cc0280040010008002006,
   0xf10006003001000800200a].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2760 : Known table 2760 :=
  certifyRows rows2720 known2720 (by decide +kernel)

private def rows2760 : List (ℕ × List ℕ) :=
  [0x2fe01e0010008002002,
   0xe0040001800800200f,
   0xc8c0040010004002002,
   0x46e000c002007,
   0x23800a0030008004002001000800400200c,
   0x12d4008002001000400200f,
   0x8080060018008002002,
   0x27a8074002002,
   0x4800a0050024002002,
   0x2180500080020010004002005,
   0xeca0020010004002002,
   0x4ae8008002002,
   0x4af0008002002,
   0xa340040018008002007,
   0x57a00a0018008002002,
   0x54c00e0030018008002003,
   0x14400e00200100080020010008004002007,
   0xe201d0048004002002,
   0x12809000a0020008004002007,
   0x32a00b0038004002002,
   0xde02e0030004002003,
   0x2954002002,
   0x92c0008004002003,
   0x40000b001800c00200b,
   0x3c80280030010004002002,
   0x1ac4004002000800400200b,
   0x69b0030008002003,
   0x4558010002007,
   0x93c0008004002003,
   0x4bf8008002003,
   0x13007000a0020010004002002,
   0x1ba0310004002002,
   0x489800c002002,
   0x25802d0010008002011,
   0x1bf0230008002003,
   0x1dc0120030008002002,
   0xd7002c004002000800400200b,
   0x11c002c004001000800400200b,
   0xaa0160020002005,
   0x7da0018008002006].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2800 : Known table 2800 :=
  certifyRows rows2760 known2760 (by decide +kernel)

private def rows2800 : List (ℕ × List ℕ) :=
  [0xb600c00100080040010008004002016,
   0xc003200a0010004002002,
   0x1a404a0040010004002002,
   0x84e0018004002002,
   0xc200b00180080020010008004002007,
   0x35c0100070010008002003,
   0xa180090010004002005,
   0xe600040008004002003,
   0x25b0010004001000800400200a,
   0x4c40160010008002006,
   0xa404a0090010004002002,
   0x2380b40080010008004002003,
   0x3558038002002,
   0x9c80050020004002002,
   0x94012007003000c00200b,
   0x88d0010008002002,
   0xa0002e0010008004002003,
   0x1400480180080020010008002002,
   0xcf0598008002003,
   0xc4000a0030010008002007,
   0x83000c0030018008002003,
   0x1480340100030010004002002,
   0xb6801e0020008004002005,
   0x3330070014002007,
   0x8a40010008002005,
   0x1e180040010008004002005,
   0x4d80008002005,
   0x1ae0150002002,
   0x19f40040020010004002002,
   0x2700210018008002003,
   0x50a8004002002,
   0xdc40120020010004002005,
   0x41c8018002002,
   0x1a80160002002,
   0x27001800400200100040020010008004002007,
   0x66d0040008002005,
   0x1110088038002002,
   0x1320490020004002002,
   0x17b400a0010008004002003,
   0x3c400800080040020010008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2840 : Known table 2840 :=
  certifyRows rows2800 known2800 (by decide +kernel)

private def rows2840 : List (ℕ × List ℕ) :=
  [0x1038018008002000800400200a,
   0x6b60020010002002,
   0x9880008004002003,
   0x8c10010008002003,
   0x680300100050018008002003,
   0x17e80140040020010004002002,
   0x16fc00c0010008004002003,
   0x58b0038010002002,
   0xc4400400200080040020010008004002005,
   0x20a05d0010004002002,
   0x29c0220018008002006,
   0x3a800040020010008004002003,
   0x2a98002002,
   0x7f60060030004002002,
   0x2aac002005,
   0x402001c002005,
   0x99d0008004002003,
   0x3801400700180080020010008004002015,
   0x5320180010008002003,
   0xa1200f0008004002003,
   0x228086003000800400200b,
   0x7e40050028008002002,
   0x67c003000c002002,
   0x1c8c0060010008004002003,
   0x9803c0060028004002002,
   0x9470010004002002,
   0x24000600100080040010008004002007,
   0x4f00120018008002006,
   0x1920550018004002003,
   0x4f08008002003,
   0x2b00240018008002003,
   0x2afc002005,
   0x58c0100080010004002002,
   0x3410168008002003,
   0x6290050008002003,
   0x38600d000c002006,
   0x9940050020008002002,
   0xca80080008004002003,
   0x6f00038008002002,
   0xf5a0020010008002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2880 : Known table 2880 :=
  certifyRows rows2840 known2840 (by decide +kernel)

private def rows2880 : List (ℕ × List ℕ) :=
  [0x1d80980080020010004002005,
   0x18804000e0040008004002003,
   0xa005000200080040020010008004002005,
   0x77d0028008002006,
   0xfa001400a0020008004002005,
   0x5e800e003001800c002002,
   0x12900900080020010008004002007,
   0x2740240040018008002006,
   0x8600110010004002002,
   0x5ea004800c002002,
   0x2c6002000c004001000800400201d,
   0xbec0050018004002002,
   0x59c0030014002005,
   0x2c40140038004002002,
   0x1d400180060010008004002003,
   0x7c0340090020008002002,
   0x5028008002002,
   0x4a50010002002,
   0x2ac00400100080040020010008004002001000800400200a,
   0x110001c0040020010008002003,
   0x3f88024002002,
   0xd400280140060010008004002006,
   0x8c02c801c002002,
   0xbfa00a0008004002003,
   0x261800c0040020010004002006,
   0x6fa0040008002003,
   0x5088008002002,
   0x20003801a0020008004002005,
   0x2940640030010004002002,
   0x18803000c0040010008002011,
   0xa440180030010004002002,
   0x2d20098002002,
   0x26603b0004002002,
   0x27200100060010008004002003,
   0x11f80480040010008004002005,
   0x6b40780010008004002003,
   0x1280158020002005,
   0x79e00c0018008002006,
   0x32c0710008004002003,
   0x1040370030008002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2920 : Known table 2920 :=
  certifyRows rows2880 known2880 (by decide +kernel)

private def rows2920 : List (ℕ × List ℕ) :=
  [0x3990040002002,
   0x5e00380100080020010004002006,
   0x220040012002001000400200a,
   0x6fc003000c002002,
   0x900340080020010008002001000800400201d,
   0x12a80010008004002003,
   0x94046006001800c002002,
   0x3100a80040020010008002002,
   0x1d80680010008002002,
   0x1c640060020008004002007,
   0x23801a0090018004002002,
   0x4330198004002002,
   0x4de000c00200d,
   0x9a50010004002006,
   0x9280018004002002,
   0x53a8004002002,
   0x2bf8002002,
   0x17cc0100010008004002006,
   0x1c5003c0020010008004002003,
   0x1c68210002002,
   0x15c8328002002,
   0x23002400a0040020004002002,
   0xdfc0080008004002003,
   0xa160008004002003,
   0x19380080020010004002002,
   0xa701600080020010008004002013,
   0x2c60002002,
   0x583007800c002007,
   0xee0160090008002002,
   0x7aa0048004002002,
   0x22003200100080040020010008004002003,
   0x23a002800c004002000800400201d,
   0x17c03800b0010004002002,
   0x2c9c002005,
   0xf502f0018002002,
   0x5600740060020010004002002,
   0x9640018004002002,
   0x82a00b0020008002005,
   0xc1800a0010004002002,
   0xea80100030010008002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known2960 : Known table 2960 :=
  certifyRows rows2920 known2920 (by decide +kernel)

private def rows2960 : List (ℕ × List ℕ) :=
  [0x3320088020002005,
   0x389005c002002,
   0x2880ec00a0010008004002003,
   0x13b800c0030010004002006,
   0x90004800a0010008004002003,
   0x1c405c0018008002003,
   0x1cb8014008002000800400200d,
   0x2e303e8004002002,
   0x5080120090010008002003,
   0x799002800c002002,
   0x1ce0280002005,
   0x9910010008002005,
   0x6e800b0028008002005,
   0xd4400b0008004002003,
   0xf9c0100040010004002002,
   0x50c800c00200b,
   0x5a01f00c000c002007,
   0x720003800c00202f,
   0x360010006002000c002002,
   0x4002000f0050008002002,
   0x72c0070004002003,
   0x14bc00400100080040020010008004002005,
   0x5d01d0060002002,
   0x760310038014002005,
   0x32807400a0020010004002006,
   0x82200b001800c002006,
   0x3c802d8004002002,
   0x512000c002002,
   0x2d34002005,
   0x2fa0820010004002002,
   0xc40160070010002007,
   0x71802c0030010008002003,
   0xfe867c002005,
   0x1640434002002,
   0x8510028008002003,
   0x2580220010002005,
   0x2d58002002,
   0x13401c00a0030004002002,
   0xa080010004002002,
   0x2148224002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3000 : Known table 3000 :=
  certifyRows rows2960 known2960 (by decide +kernel)

private def rows3000 : List (ℕ × List ℕ) :=
  [0x21080040020008004002007,
   0x4000880280040010008004002007,
   0x1e502a0002002,
   0x545800800200b,
   0x448011800c002011,
   0x284004002000c004001000800400202f,
   0x43101c0008002003,
   0x7ed0020010002005,
   0x10320040010004002002,
   0x55900f8008002003,
   0x1f801800800300100040020010008004002013,
   0xa5f0008004002003,
   0xf0e0030018008002003,
   0x5718004002002,
   0x1b60354002005,
   0x444802c002002,
   0x18803c00c0050010008002003,
   0xa610008004002003,
   0xba60080018008002003,
   0x105e0040010004002002,
   0x10f01d8028002002,
   0xac0300170018004002002,
   0x1680980080040010008002003,
   0x106a0040010004002005,
   0x4ff01c0004002002,
   0x5cc0048018002005,
   0x1dfc0040020010008002002,
   0x2d84002002,
   0x8a00400060030010004002002,
   0x13c60010008004002003,
   0x7403600a0008002005,
   0x10a0110048002007,
   0x16d002800c0060030008004002007,
   0xc80480140010004002002,
   0x9cb0010008002006,
   0x11807e000c002002,
   0x28012005000c004001000800400200d,
   0x2dbc002005,
   0x5090010002002,
   0x43a0180040004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3040 : Known table 3040 :=
  certifyRows rows3000 known3000 (by decide +kernel)

private def rows3040 : List (ℕ × List ℕ) :=
  [0x8900300140080030008004002003,
   0xa330010004002002,
   0x4998020002005,
   0xb1800e0010008002003,
   0x5800004002002,
   0x41700080020010008004002005,
   0x24f80180080010008004002005,
   0x3a00078002005,
   0x622008000c002002,
   0x2de8002002,
   0x8dc03c0030010004002002,
   0x10980080040020008002003,
   0x4dc8014002005,
   0xa00500260030018004002002,
   0x6aa02b0010008002003,
   0x35a80a8002002,
   0x29d012801c002002,
   0x16a06b000c002007,
   0x79f0050008002003,
   0x1c0016005800c002002,
   0x8003200b8008002003,
   0xa9c0180010004002002,
   0x8c30038004002002,
   0x3001000300100080040020008004002001000800400202e,
   0x3b50074002002,
   0x2e10002005,
   0x79e0078004002002,
   0x5620120048004002002,
   0xc1002c00a0030008004002006,
   0x1200500120060010004002006,
   0x5ff0140004002002,
   0x11080180030010004002016,
   0x3af000c0040010008004002007,
   0x53d800c002006,
   0x39002000a0050020004002002,
   0x2e34002002,
   0x4680b00008004002003,
   0x11240030010008002002,
   0x4f600200080040020008004002005,
   0x36808000c0030008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3080 : Known table 3080 :=
  certifyRows rows3040 known3040 (by decide +kernel)

private def rows3080 : List (ℕ × List ℕ) :=
  [0x40010006003000c0040010008004002007,
   0x7bf00100040020010008004002007,
   0x3a00220050028004002002,
   0x1f201700180040020010008004002003,
   0x575000800200a,
   0x17805200d0010004002002,
   0x411004c002002,
   0x4fa8014002007,
   0x14760010008004002003,
   0x31003001800400200080040020010008004002007,
   0x2e88002005,
   0x870002800c00200a,
   0x3a48090002002,
   0x5a00004002002,
   0x57a8008002003,
   0x8de0170020004002002,
   0xa08056003000800400200b,
   0x6ac04c0030010008002002,
   0x1200700120040010008002002,
   0x2ea8002005,
   0x48d80040020010008004002003,
   0x8750050004002002,
   0x3741460020010004002002,
   0xc04006002800800200b,
   0x270098048004002000800400200e,
   0x236056000c00200d,
   0x45e80080020010008004002005,
   0x308030010004001800400200b,
   0x3380a000c0030008004002003,
   0x3070130020002002,
   0x39300b0002005,
   0x3630188014002002,
   0x28b09b0004002002,
   0x2c01400700080040020008004002005,
   0x116a0060008004002003,
   0x1200900300180080040010004002002,
   0x474012005002800c00200b,
   0x2490320002005,
   0xe5e00200080040020010008004002007,
   0xb4001c0010004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3120 : Known table 3120 :=
  certifyRows rows3080 known3080 (by decide +kernel)

private def rows3120 : List (ℕ × List ℕ) :=
  [0xe480100008004002003,
   0x5140580018004002002,
   0x9eb0018008002006,
   0x1b5002c00a0010008004002003,
   0x567800c002007,
   0x33e0b10010008002003,
   0x7d00600200060020008004002017,
   0x2f60002007,
   0x42809000c0030008004002006,
   0xfc0660028010002002,
   0x3480c40140010008004002003,
   0x8400c006002800c0040010008004002007,
   0x2dd800c0060020010008002003,
   0x2f8c002005,
   0xeb05d0020002007,
   0x31f80180040020008004002005,
   0xdde0020010004002001000800400200b,
   0x5990008002003,
   0x2fa0002005,
   0x23300060020008004002013,
   0xabd0010004002002,
   0x92c018004001800c002002,
   0x93a0030008002003,
   0x2340190038014002002,
   0x28340020010008004002003,
   0x5a28008002003,
   0x1e00800380060020010008002002,
   0x157002e0020008004002007,
   0x30004000e0060010004002002,
   0x84f0078004002002,
   0x3d803b0028008002003,
   0x26600480040010008004002011,
   0x2881240140010008004002003,
   0x52a013003800c00200e,
   0x1c6802c00c0010008004002003,
   0x15802800c0060030008002003,
   0xcd00140090010004002007,
   0x19000a003000c0020010008004002003,
   0x1010003001800c002002,
   0xb600220010004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3160 : Known table 3160 :=
  certifyRows rows3120 known3120 (by decide +kernel)

private def rows3160 : List (ℕ × List ℕ) :=
  [0x4a00c000c0060030010008002002,
   0x38b05e8008002003,
   0x1cd80840040010008004002007,
   0x45d0054002002,
   0x101e003001800c002002,
   0x370058026002000800400200a,
   0x7a80140040020010002005,
   0x5ce0200040004002003,
   0x9e50020008002002,
   0x1148016004001800400200a,
   0x32001c00a0030004002002,
   0xf4c0060018008002002,
   0x1850100008004002000800400201a,
   0x581000c002007,
   0x46700500080040010008004002005,
   0x5060020002005,
   0x3c980bc00200d,
   0x5688010002002,
   0x15a051004000c00200b,
   0x2430be0008002003,
   0x22680380040020010004002002,
   0x44e8060002002,
   0x275c0040010008004002005,
   0xc7c03a0030010008002003,
   0x1fd000c0020008004002005,
   0x50f0440004002002,
   0x2520398018002005,
   0x1f00380110018004002002,
   0x1ea4008003001000400200a,
   0xc0002c0008004002003,
   0x4158080002005,
   0x7d0048018002000800400200d,
   0x2000f00400100060020010008002003,
   0xb3e0008004002003,
   0x3d00480240020010004002006,
   0x7f70048010002005,
   0xb9001c0010008002006,
   0x52809400a0020010008002003,
   0xa990018004002003,
   0xc6802800c0040010004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3200 : Known table 3200 :=
  certifyRows rows3160 known3160 (by decide +kernel)

private def rows3200 : List (ℕ × List ℕ) :=
  [0x4188088002005,
   0x2e405600c0010004002002,
   0x42100d0028002005,
   0x15a0158068002005,
   0x6ba0410018008002002,
   0x23600080020008004002005,
   0x8830060008002005,
   0x122c0050010004002002,
   0x99c0040004002007,
   0x8ff0028010002005,
   0x35c01c005000c002025,
   0x139c00400200100080040010008004002007,
   0x5f102d8004002002,
   0x946004000800200a,
   0xd1801e00a0008004002003,
   0x2bc01e00d0030004002002,
   0xb0f0010004002005,
   0xad00010008002005,
   0x5c00008002003,
   0xfac05e0020010004002002,
   0x101c00a0010004002005,
   0x112c00a0008004002003,
   0x4200be0040010008002007,
   0x8e003a0070010004002002,
   0x6da0018008004002000800400201a,
   0x57e8010002002,
   0x33a80180040020010004002002,
   0xf040100010004002005,
   0x8280120070038004002002,
   0x2398630002002,
   0x4708068002002,
   0xa380028004002002,
   0x6560850010008002003,
   0x22003000e0020008002005,
   0x96c07d0008004002003,
   0x5f30004002002,
   0x56a8014002002,
   0x37101cc002005,
   0x8d3002801400200b,
   0xb8e00c0030008002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3240 : Known table 3240 :=
  certifyRows rows3200 known3200 (by decide +kernel)

private def rows3240 : List (ℕ × List ℕ) :=
  [0x17ac0100040018004002003,
   0xf3033000c0020010008004002003,
   0x1ca801c002000800400200a,
   0x7590120008002007,
   0x3138002002,
   0xd760080030008002003,
   0x211000a0020010004002002,
   0x3144002002,
   0xfc000b0010008002002,
   0x16280010008004002003,
   0x4508090002002,
   0x2378008002001000400200a,
   0x9880200100050010008002003,
   0x31c004000c0060020010004002006,
   0xaaa0018008002003,
   0x46201f0068008002005,
   0x1f50ef800c002002,
   0x23006c01c0030018004002002,
   0xcd20060028010002002,
   0xfe000200100040020010008004002005,
   0xde40140018004002002,
   0x40c0010004002000800400200d,
   0x4c005000e0030018008002003,
   0x14fc0030008004002003,
   0xb010018004002003,
   0x82801700080040020010008004002003,
   0x165c0010008004002003,
   0x4b9000c0020010008004002003,
   0xa1c0040004002002,
   0xf580900020010004002006,
   0x13060030018008002003,
   0x23d40080030008004002006,
   0x60c16d0008004002003,
   0x123c0220040018004002002,
   0x60f0110014002002,
   0x14b60020010008002003,
   0x241c0060020010008002003,
   0x5ee8008002003,
   0x94c00700180080020010008004002007,
   0x6ae0080020002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3280 : Known table 3280 :=
  certifyRows rows3240 known3240 (by decide +kernel)

private def rows3280 : List (ℕ × List ℕ) :=
  [0x21408c0070020008002003,
   0x3ce00500100040020008004002005,
   0x58401800b0028008002003,
   0x4740098002005,
   0x4fe80080020010008004002007,
   0x55e00d00280040020010008004002003,
   0x12b0088006002001000800200a,
   0x2000a80300030008004002006,
   0x51e00580100020010008004002003,
   0x3de8164002005,
   0x31004001400a00200080040020010008004002005,
   0x3001000100080040018004002002,
   0x7a80480020008002003,
   0x6f30078020002005,
   0x6d82080060030008004002003,
   0x5480024002002,
   0x1eb800a0050008004002003,
   0xe780080040004002005,
   0x14ac02e0040010004002002,
   0x28203e0080008002003,
   0x9c3003000c002006,
   0x37806600300080040020010008004002003,
   0x4d013400e0020010004002002,
   0x2d78550002005,
   0x27780060020008004002007,
   0xb4a0010008002003,
   0x2bc0420078008002005,
   0x326800200b,
   0x3a080080020010008004002001000800400200a,
   0xea202a0008004002003,
   0x3ae01fc002005,
   0x3181528004002002,
   0x13e0320068018002002,
   0x3780038010006002001000400200a,
   0xc801a00b001800c0020010008004002003,
   0x164a002000800400200d,
   0x39a024c002002,
   0xb8c0010004002002,
   0x41a012000200b,
   0xedc0030010008002001000800400201a].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3320 : Known table 3320 :=
  certifyRows rows3280 known3280 (by decide +kernel)

private def rows3320 : List (ℕ × List ℕ) :=
  [0xbdf0008004002003,
   0x86201e003000c002011,
   0xfb60060030008002002,
   0x6050008002005,
   0x9b10050008002003,
   0x11380060020008002002,
   0x8e000a8008002003,
   0xf80134008002000800400200a,
   0x46500d4002002,
   0x1c340300020008004002005,
   0x48008c0028008002003,
   0x105401a0008004002003,
   0x1b7c0140050008004002003,
   0x5c701c8014002002,
   0xb600018004002002,
   0xf000d005000c004002000800400200d,
   0x7d405a0028004002002,
   0x6c801f000c002007,
   0x14b40050008004002003,
   0xa160210040004002002,
   0x143c0040010008002007,
   0xf6801e0010004002002,
   0x455000c006002000800400200b,
   0x4720b00008002003,
   0x5ea0090038008002001000800400200a,
   0xa970028008002003,
   0x5d500c80040020010008004002003,
   0xbb7001000400200a,
   0x9960068008002003,
   0x47a00100040020008004002005,
   0xbbd0010004002002,
   0x50804e0140010004002002,
   0x208c00a003001000800200b,
   0x7fd002000c0020010008004002006,
   0x5d38010002002,
   0x5d40010002002,
   0x9d8004000c002006,
   0x35c0aa8010002005,
   0x2c203b00180080020010008004002011,
   0x2038e48002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3360 : Known table 3360 :=
  certifyRows rows3320 known3320 (by decide +kernel)

private def rows3360 : List (ℕ × List ℕ) :=
  [0x15200900180060020010004002006,
   0x2c1002c0080030008004002003,
   0x13f4012005001800c002006,
   0x14de003001000800200c,
   0x67017801400a0020008004002005,
   0x61a8008002003,
   0x2d004c00800300180040020010008004002006,
   0x97d005800c002006,
   0x16400020010004002002,
   0x6a6026800c002013,
   0x3324002002,
   0x9500880140080030010008002003,
   0xde003c0180030010004002002,
   0x4980bd8008002003,
   0x2840d200c0010008002002,
   0xb580500018004002002,
   0x5c02400180040020010008002007,
   0x63f0004002002,
   0xd8a00a003000c002006,
   0xb830018004002002,
   0xb930010008002002,
   0x6aa00e0020002005,
   0x2fc02200e00080040020010008004002003,
   0x4760100002002,
   0x37e1390008002005,
   0x5320988008002003,
   0x26880300080030010004002006,
   0x149c0040010008002005,
   0x6218008002002,
   0x513800c0020010008004002003,
   0x25700c80100040020010004002005,
   0x1e003c01a00c0018004002002,
   0xba10010008002003,
   0x337c002002,
   0x73c01d00180040020010008004002003,
   0x2140f0c00200b,
   0x3388002002,
   0x3ab1398008002002,
   0x4be0268024002017,
   0x4e6007c002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3400 : Known table 3400 :=
  certifyRows rows3360 known3360 (by decide +kernel)

private def rows3400 : List (ℕ × List ℕ) :=
  [0x2f0803c0060020010004002002,
   0x12180100010004002002,
   0x8a03800d8024002002,
   0xc3c01d0028008002002,
   0x9f70060008002003,
   0x29804001a0070020004002002,
   0x62e0008002002,
   0x145a0090008004002003,
   0x1b4c00c004001800c002002,
   0x80600a0014002002,
   0x143a0070010004002002,
   0x382848c002002,
   0x33cc002002,
   0x6318008002003,
   0x56007d0038008002005,
   0x171e0020008004002007,
   0x16280be002000800400200b,
   0x1ce40120030018008002007,
   0x71c01c8010002006,
   0x3928464002005,
   0xcee002000800400200100080040020010008004002007,
   0x2bf00e40040010008004002005,
   0x29200080020008004002005,
   0x4590180002005,
   0x20f01900100040020008004002005,
   0x840360090028008004001000800400200a,
   0xb820020004002002,
   0x7c008803c00e0010008004002003,
   0x13580060020004002002,
   0x615000c002002,
   0xaf1002000c002015,
   0xb5e01b0050004002002,
   0x3a1002c006002000800400200e,
   0x69107e8004002002,
   0x18e802800a0050010008002003,
   0xfc80380008004002003,
   0x33c0050010006003001000400200d,
   0xbc80190040008002002,
   0x6420008002002,
   0x6428008002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3440 : Known table 3440 :=
  certifyRows rows3400 known3400 (by decide +kernel)

private def rows3440 : List (ℕ × List ℕ) :=
  [0x14400200060018008002002,
   0xa780060004002003,
   0xe8a001000800400200100080040020010008004002003,
   0x22c00160030008004002003,
   0x49e1160008002002,
   0x6e42380010004002002,
   0xcc81200040010004002002,
   0x98f00c0008002002,
   0x44805c0280040018004002003,
   0x180c0010008004002003,
   0x1cf40160030018008002003,
   0x26d40060030010008002003,
   0xe403200500200100040010008004002011,
   0xbee0018004002002,
   0x67c2860010004002002,
   0xa6600100040020010008004002007,
   0x348c002005,
   0xbf20018004002002,
   0x141400d0008004002003,
   0x15e0760078014002002,
   0x466059801c002005,
   0xbb00020004002002,
   0x10e00b20030010008002002,
   0x3f80df8010002005,
   0x8900e200b0008004002003,
   0x188805e0020010008002002,
   0x5e3801800201f,
   0x135200e0010004002005,
   0x17120020010004002005,
   0x12c20070020008002003,
   0x1a983d40040010008004002005,
   0x299c00c0010008004002003,
   0x18280220080010004002006,
   0xfd00490008004002003,
   0xc450010004002007,
   0x2ebc0020010008004002003,
   0xb700030004002002,
   0x41000240040020010004002002,
   0x1c1005801c00a0030008004002003,
   0x632800c002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3480 : Known table 3480 :=
  certifyRows rows3440 known3440 (by decide +kernel)

private def rows3480 : List (ℕ × List ℕ) :=
  [0xad8010004001400200a,
   0xd8600a00100080020010008004002005,
   0x12c601a0008004002003,
   0x11ac0150018004002002,
   0x19601640060030008004002003,
   0x351c002007,
   0xc4f0010004002002,
   0x4980270020008004001000800400200a,
   0xaf6004000800200b,
   0xb080038008002002,
   0x3240ae0180010008002003,
   0x65c0008002002,
   0x2f802080a4002007,
   0x4e680e8002005,
   0x4220fe003000c002022,
   0x69f00c0044002005,
   0x1eb0da0030002005,
   0x180e002000800400200b,
   0xa0200180080020010008004002007,
   0x95001c8004002002,
   0x151c0160090020008002005,
   0x8e02b00f8044002007,
   0xca40008004002003,
   0x59819400e0060008004002003,
   0x504011807c002005,
   0xce80bc00a0008004002003,
   0x8700380088004002002,
   0x649800c002013,
   0x29b80080030008004002003,
   0x13900680280080030010004002012,
   0x3e010004002000a0030008004002007,
   0xc3b0010008002002,
   0xa980090004002002,
   0x6ac0b80120010004002006,
   0x126c01e0010004002002,
   0x277c008003001000800200f,
   0xcad0008004002003,
   0x6870004002002,
   0xfca00a0028010002005,
   0x52901a805c002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3520 : Known table 3520 :=
  certifyRows rows3480 known3480 (by decide +kernel)

private def rows3520 : List (ℕ × List ℕ) :=
  [0x9950060018002005,
   0x66b8008002002,
   0x4ac801c0040020008004002007,
   0x5d81440050020008002013,
   0x6730ef8004002002,
   0x1dc0d100d8008002003,
   0xdc600c005800c00201d,
   0x86c1d80018004002007,
   0x45c072007000c002007,
   0x4d701880100020010008004002003,
   0xcbd0008004002003,
   0x2b0801800c004001800800200c,
   0xf4400c0050008002002,
   0x11e400b0038004002002,
   0x12d000e001800800200c,
   0x58b80080040010008004002005,
   0x2fd82140020010008004002003,
   0x593004c002005,
   0x3e9003c006002000800400200d,
   0x5d015e0004002002,
   0xc580010008002002,
   0x6448010002005,
   0x7101100240100020010004002007,
   0x26b002000c0050018004002002,
   0x38702000b8002005,
   0x17780020010008002002,
   0x6360ec0008002003,
   0x6478010002005,
   0x14f808000e0030018004002002,
   0x67b0008002007,
   0x3528bf8002002,
   0xda20c80010004002005,
   0x2df108c002005,
   0x48100180060020010004002002,
   0x69e8004002002,
   0x64f0010002002,
   0x25f000e0040010004002005,
   0x82000480080040020008004002005,
   0x6820008002006,
   0x1e702380140040020010004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3560 : Known table 3560 :=
  certifyRows rows3520 known3520 (by decide +kernel)

private def rows3560 : List (ℕ × List ℕ) :=
  [0x13a40100010008002002,
   0x3660002005,
   0x1818804004001000800400200a,
   0x6500010002005,
   0x5d01020140010004002005,
   0x2e80ea0160018008002003,
   0x3720bc4002002,
   0x4180768030002002,
   0x15d00ce0040010004002006,
   0x2fec0040010008004002007,
   0x207400e005001800800200c,
   0x29a80060030018004002003,
   0x2ca80060020010004002002,
   0x43d04fc002002,
   0x128c0e20040018004002002,
   0x21c05000a0048014002002,
   0x11600110028008002003,
   0x18420030008004002006,
   0x11500310010008002002,
   0xa2f0168004002002,
   0xb7f0040008002002,
   0xc05001800c002002,
   0x97e02c8004002002,
   0x69401900200080040020010004002006,
   0x36cc002002,
   0x12140250018004002002,
   0x674800c002002,
   0xa59009800c00200b,
   0x2d680080020008004002005,
   0x19e04e0014004002000800400201a,
   0x47805802400b0010008002003,
   0x6b80004002002,
   0x7f41840110008004002003,
   0x6610010002005,
   0xcd30010004002002,
   0x36fc002005,
   0x2d1142000200d,
   0xae00f10020008002002,
   0x28dc018002000800400201d,
   0x10260a50008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3600 : Known table 3600 :=
  certifyRows rows3560 known3560 (by decide +kernel)

private def rows3600 : List (ℕ × List ℕ) :=
  [0x7ca0bc0004002002,
   0xc6f0018008002003,
   0xee20ca0010004002005,
   0x31980020010008004002003,
   0x7fe0a30004002002,
   0xf4000d0048010002007,
   0x10340590010008002003,
   0x3e00900300080020010004002001000800400200a,
   0x27440260020008004002035,
   0x7c805700e8004002003,
   0x23200120050018004002002,
   0xf6e01d0050004002002,
   0xd220008004002003,
   0x54414000a0020008002006,
   0x6c00004002002,
   0x29b00060030018008002003,
   0x9f40238004002002,
   0x30217c0090008002005,
   0x134800700080040020010008004002006,
   0x43b801c00e002000800400200b,
   0xac82170010008002006,
   0xd300008004002003,
   0x3ef004c00a0010008004002003,
   0x89e011002000c0060010008004002003,
   0x4dd00340040010008004002011,
   0xc2418b0010008002005,
   0xa8c00180080040010008004002011,
   0x5b280080040020008004002011,
   0x157600a0018004002002,
   0x4f718a8010002002,
   0x3539130002005,
   0xc5e0020008002005,
   0xa8f00a800c00200d,
   0x18ce0030008004002003,
   0xa100020008004002000800400200b,
   0x948024800c00201f,
   0x922029800c00200e,
   0xcd10010008002003,
   0x5da804c002002,
   0x39c008c0040020010008002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3640 : Known table 3640 :=
  certifyRows rows3600 known3600 (by decide +kernel)

private def rows3640 : List (ℕ × List ℕ) :=
  [0x40880300100010008004002003,
   0x57f0070028004002000800400200e,
   0x13c400200100080040020008004002007,
   0x6b98008002003,
   0x16e05cc006002001000400200a,
   0xaca00100080040020008004002007,
   0x48000200060030010004002006,
   0x46009400a0050028014002002,
   0x5d4800c0020010008004002003,
   0x18260030010008002003,
   0x6c03280100050010004002002,
   0xa5a12e0028008002002,
   0x5658120002005,
   0xe5600b005001c002002,
   0x4e407e02f0018008002002,
   0x18c00020010008002003,
   0xd270010004002005,
   0x8a00020010006002001000400200b,
   0xb903e003c0060020008004002043,
   0x6431b50008002003,
   0x59405980080020010008004002005,
   0x131001c0090030010002005,
   0x19ac0020008004002005,
   0x14a00090028008002003,
   0xda408e0140010008002005,
   0x46880200060030010008002003,
   0x35805801c00c0028008002003,
   0x3f00e004c00a0040018008002003,
   0x1c54010007003000c00200e,
   0xa2601b001800c0040020008004002011,
   0x5c80080002002,
   0x103e044001800c002007,
   0x6ea0e68010002002,
   0xa6207a0040010002007,
   0x1cec05a0050010008002005,
   0x16100ea0050018004002002,
   0x4ff00100080040008004002003,
   0xd860008004002003,
   0x1c0001e00c0020004002002,
   0x12a00e40100040018008002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3680 : Known table 3680 :=
  certifyRows rows3640 known3640 (by decide +kernel)

private def rows3680 : List (ℕ × List ℕ) :=
  [0x256c00400200100080040020008004002007,
   0xbb8004800c002002,
   0x37d80440080040010008002005,
   0x15580bc01e003001000800200a,
   0x51b000c006003001000800200f,
   0xb9700a8004002002,
   0x12c407a0100010008002002,
   0xcb20028004002002,
   0x38b4002002,
   0xfa60980018008002002,
   0x7f8010805c002005,
   0x24008c0360190010004002005,
   0xd1800f00380080020010008004002005,
   0xa542800090018004002002,
   0x6db8008002005,
   0x16004060030008004002003,
   0x19a00020010004002002,
   0x110005401800b0010008002002,
   0x17180360080040004002002,
   0xc7c0030008002005,
   0x6f90004002002,
   0x95810a0058008002002,
   0x3200f000c0060010008002001000800400200f,
   0xa4601b000c002002,
   0x9c02800c80100040020010008002007,
   0xb460138004002002,
   0xf9201d00b0004002002,
   0x15bc00d0018008002003,
   0x6e80008002005,
   0x9890848004002002,
   0x246000800300180040020010008004002003,
   0xd450018004002002,
   0x8150558018002005,
   0x4100d003401a006001000400200a,
   0x1d2807a0040020004002002,
   0x17920070010008002003,
   0x37300500200080040018008002003,
   0x1e4068002800c0060020010004002002,
   0x292400c0060010008002005,
   0x18360040020004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3720 : Known table 3720 :=
  certifyRows rows3680 known3680 (by decide +kernel)

private def rows3720 : List (ℕ × List ℕ) :=
  [0xd9b0010004002002,
   0x64900080020010008004002005,
   0x157402000b0050008002003,
   0x8090058024004001000800400200d,
   0x2d010002c016009001000800200a,
   0xab0008801c002002,
   0x8402200800340040020010004002006,
   0x1e9c0200090020008002003,
   0x27e06c81ec002002,
   0x21500360090010004002002,
   0x18e60040010008002002,
   0x3f100480080030018004002003,
   0x9f9032800c00201d,
   0x31200040020010008002003,
   0xd063960010004002005,
   0x9380dd0004002002,
   0x212c2400010008004002003,
   0x56a0294002005,
   0xddf0008004002003,
   0xbd50050010002005,
   0xc8a0340040020002007,
   0x1b5402400200100080040020008004002007,
   0xaec0290004002002,
   0xb880128004002002,
   0x1aca0020008004002005,
   0x6b70014002002,
   0x1d00e80260058008002003,
   0x30414e025002000c00200e,
   0xf0002900d0004002002,
   0xba01d808c0080030008004002003,
   0x5a00d30090014002005,
   0xcb404e00e8004002002,
   0x105200500200100040020008004002005,
   0x7602380004002002,
   0xb0819a0150018004002002,
   0x1a3e0030008004002003,
   0x21a0b100300020010008004002003,
   0x34240040010008004002007,
   0xbda00b0008002002,
   0x19360040010008002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3760 : Known table 3760 :=
  certifyRows rows3720 known3720 (by decide +kernel)

private def rows3760 : List (ℕ × List ℕ) :=
  [0x39d4002002,
   0x35540020010008004002003,
   0x10f601f0078008002005,
   0xd104800280020010004002002,
   0x66003a00080040020010004002002,
   0x41b92ec002002,
   0x3b70d300180020010008004002003,
   0x39f8002002,
   0x135c59a0050008004002003,
   0x96c0118040002011,
   0x30984280040020010008002003,
   0x8561670008002003,
   0x7ee05500d8018002005,
   0x38c0b202100100040020010008004002029,
   0x104c03e00f0010004002001000800400200b,
   0xc3c00100080020010008004002007,
   0xd770020004002002,
   0x18300060018008002006,
   0x54484d8002002,
   0x19540050010004002002,
   0x11b600d001800c0020010008004002003,
   0xf2802300100080040020008004002007,
   0x48a803800e0020010004002005,
   0x3c9177c002005,
   0x6a81350020002005,
   0x6b38020002002,
   0x16541000040020010002002,
   0xcfc0b00530010004002002,
   0x703800c002007,
   0x126a0500028008002003,
   0xc160048014002006,
   0x204809a0040020004002002,
   0x4f481380020010008004002003,
   0x134c0330030008002002,
   0xbe10100008002003,
   0x1bc40010008004002003,
   0x149e0560010008002003,
   0x15f60290010008002011,
   0x160600400200040020010008004002006,
   0xa681e407e0020010008002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3800 : Known table 3800 :=
  certifyRows rows3760 known3760 (by decide +kernel)

private def rows3800 : List (ℕ × List ℕ) :=
  [0xbae005801c002005,
   0x3aac002002,
   0x6fb0010002002,
   0x93802100e003400200d,
   0x2ae07d01b00040020010008004002003,
   0xaae0268010002005,
   0xa4407c0008002002,
   0x11200e70028004002003,
   0x56380280060020010004002007,
   0x2fb85080080020010004002002,
   0x186e0080020004002002,
   0x12020510040008002003,
   0x1a70004001000400200b,
   0xe150010004002002,
   0xd3206300a000c00200d,
   0xc640050010002005,
   0x8871e28008002003,
   0x3608004001000800400200d,
   0x276c0800030010004002007,
   0x5051870008004001000800400200d,
   0x2b380140070010004002002,
   0x12b01280010008002005,
   0x3b04002002,
   0x20b404a0040020010002007,
   0xd441dc011002000800200c,
   0x24a41120030010004002002,
   0x15d00580010004002002,
   0xcec0050008002002,
   0x6f88014002007,
   0x5a08018006002001000800200c,
   0x3e3014001c00a003001000800200b,
   0x7458004002002,
   0x122000500200100040020010004002002,
   0x1ab20040010004002002,
   0x1f6003e0070030008002003,
   0x39f803c0160070010004002007,
   0x11320870058004002002,
   0xd0e04a0238004002002,
   0x18f600d0010004002002,
   0xf842b10018008002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3840 : Known table 3840 :=
  certifyRows rows3800 known3800 (by decide +kernel)

private def rows3840 : List (ℕ × List ℕ) :=
  [0x5cc13002300080040020010008004002003,
   0x24f0030010008002001000800200100080040020010008004002005,
   0xda30030004002002,
   0x2d9c040002000800400200e,
   0x3f9007001c00600200100080020010008004002007,
   0x4da05b010004c002005,
   0xb920258008002003,
   0x5a4002000c0010008004002003,
   0x110a01c00a8010002005,
   0x14d40a200a00080040020010008004002003,
   0x2ca00160060010004002002,
   0xdaf001800c002002,
   0xaf00858004002002,
   0x335400a0020008004002011,
   0x59f8510002002,
   0x12b87100070010004002002,
   0x47d00980160010008004002003,
   0x145210f0010004002002,
   0x18340210008004002003,
   0x24dc1040040010004002002,
   0x2d181540160050008004002005,
   0x3b68002005,
   0xdb1001800c00200d,
   0xe250010008002003,
   0x95009d0150010002005,
   0x15605aa0070010004002005,
   0x1ba60030008004002003,
   0x314801e0010008004002003,
   0xb690028010004001000800400200d,
   0xb785b20090020008002005,
   0x1f743f60020010008002003,
   0x7580004002002,
   0x8412c40004002002,
   0x4fa1080700004002002,
   0xe530010004002002,
   0x7a5294000c002007,
   0x51e00280060030018008002003,
   0xe540010004002002,
   0x75a8004002002,
   0x1b980a80130018004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3880 : Known table 3880 :=
  certifyRows rows3840 known3840 (by decide +kernel)

private def rows3880 : List (ℕ × List ℕ) :=
  [0xda4002000c002006,
   0x60306d8140002002,
   0xb0b0158020002005,
   0x521002800400100080040020010008004002013,
   0xd2a0058008002005,
   0xe590010004002006,
   0x95a22b00d8008002003,
   0x22c096400e0030008004002006,
   0x17b026c00e0060020008002003,
   0x5a8003c0060020008004002007,
   0x3bc000200d,
   0xd940048004002002,
   0xc662330038010002002,
   0x21a409a0070020004002002,
   0x19520060020008002002,
   0x19dc004001800c002007,
   0x71e8014002005,
   0x86838700e8004002002,
   0x7560008002003,
   0xe1a0018008002006,
   0x94300980180040020010004002002,
   0x139e006002000c0040020010004002012,
   0x2410064005001800c00200b,
   0x57500d802000c0050008004002003,
   0x1a3c0060018004002003,
   0x1b700040010004002002,
   0x1ac0bdc00c0050008004002003,
   0x3c20002002,
   0x10ec3980090038004002002,
   0x3fc09000540040010008004002005,
   0x130800a001800c0060020008004002007,
   0xd9a0058004002002,
   0x6da80080020010008004002005,
   0x4cc1640002005,
   0x4a7003800400200100080020010008004002005,
   0x437807c02e0020008004002011,
   0xd0d0088008002003,
   0xe8e2b50038008002002,
   0x7278014002005,
   0x5c30548018008002000800400200b].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3920 : Known table 3920 :=
  certifyRows rows3880 known3880 (by decide +kernel)

private def rows3920 : List (ℕ × List ℕ) :=
  [0x138e2f40008004002003,
   0x8180b003e800c002013,
   0xdeb002000c00200d,
   0x1bb40300160060004002002,
   0x7560e100080040020008004002005,
   0x1fa41a00080010008002003,
   0x3c90002005,
   0x19347220060010004002002,
   0x36c00060020008004002007,
   0x37c0004002000800400200a,
   0x3ca4002005,
   0x16be0610010008002003,
   0xeb80008004002003,
   0x23f005e00300100040020010008004002017,
   0x4c597e0002002,
   0x98a1c9000c002011,
   0x1a0400e0010004002006,
   0x2c1c012007002000800200a,
   0x122201a00c0014002006,
   0xa7202580080020010008004002007,
   0xb9e00a003c002002,
   0x16e80420018008002003,
   0x3cd400200b,
   0x69e05e016800c0020010008004002003,
   0x1da407a0390010004002002,
   0x78310f006400200b,
   0xe2a0030004002002,
   0x1d00c805802000b0050004002002,
   0x1bf80040010004002002,
   0x2a4c0980030018004002002,
   0x75f000c002002,
   0xa34004001000200100080040020010008004002003,
   0x5e601f00700300080010008004002003,
   0xe6f0020004002002,
   0x17da07a0008004002003,
   0x43400b401c002001000800200a,
   0x7bc09d00b8002005,
   0x2e1c04e0030010004002002,
   0x1834094029001800c002002,
   0xc360d40070028002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known3960 : Known table 3960 :=
  certifyRows rows3920 known3920 (by decide +kernel)

private def rows3960 : List (ℕ × List ℕ) :=
  [0xf3801a002800c0060020010004002002,
   0x7d907680e4002005,
   0xb1c1ce0160028014002005,
   0xb5d00700140020010008004002003,
   0x1a3a00b0018004002003,
   0xa000608038002002,
   0x235c3a80030018004002002,
   0x25cc1920060010004002002,
   0x16d401a0048008002002,
   0x69f00140040010008004002011,
   0xc2c00900040020010008004002003,
   0x7768008002006,
   0x5850eb4002002,
   0xb1a0260028002002,
   0x12d402b0050020002002,
   0x3d48002005,
   0x9d00dc03a015001800c002002,
   0x78f8004002002,
   0x1a6400b0018004002002,
   0xba3004000c0040020010004002002,
   0x14bc27a0010004002002,
   0x83f1148054002002,
   0xec803200d00040020010008004002003,
   0x76a800c002007,
   0x55c260026005800c002006,
   0x10ba0700148008002003,
   0x259855a0030008004002003,
   0x10140f60450030008002003,
   0x1b2600a0010004002002,
   0x1a403e200d001800400200a,
   0x7b00da000c0060010008004002003,
   0xed00010004002005,
   0x8be3580008002002,
   0x182a0170030008002003,
   0x15c004e0050004002002,
   0xa680680118044002002,
   0x550290017002000200d,
   0x6002a60bc0028004002002,
   0xedf0010004002006,
   0x1ab6009001800800200c].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4000 : Known table 4000 :=
  certifyRows rows3960 known3960 (by decide +kernel)

private def rows4000 : List (ℕ × List ℕ) :=
  [0x13de00f002800c0040020008004002007,
   0x7cb11d0098002005,
   0x23181640090020004002002,
   0xdca005000c002006,
   0xca7003800c0020010008004002007,
   0x66c016804800a002001000400200a,
   0xe3f0038008002006,
   0x1d6e0020008004002007,
   0x161a06e0040004002002,
   0x196000e0028008002002,
   0x5469714002011,
   0x1d320020010004002005,
   0x2d4016405a0060008004002003,
   0x3a98a90008003001000400200a,
   0xc2b0700008002003,
   0x783800c00200e,
   0x1bd800c0008004002003,
   0xa2e00a801c0040020010008002002,
   0x37440080040008004002003,
   0xcd665c0048004002002,
   0xea60020008002003,
   0x5340cb01380180020010008004002003,
   0x34d000e0030010008002002,
   0x22b00f00180018004002002,
   0xac121e0008002006,
   0x28f86320020008004002007,
   0x27cc7980020008004002007,
   0xcd20320008002003,
   0x10104000600220030018004002003,
   0xb661b8028800c00200d,
   0x2d5c02600c0018004002002,
   0x179e027004800800200e,
   0x7b68004002002,
   0x33503f003400400200100080020010008004002007,
   0x27c04e80030010004002006,
   0x220401a00500280080040020010004002005,
   0x7320044002002,
   0x406807001e0050020008002003,
   0x6b48020004002000800400200b,
   0x79b800c002007].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4040 : Known table 4040 :=
  certifyRows rows4000 known4000 (by decide +kernel)

private def rows4040 : List (ℕ × List ℕ) :=
  [0x7ad8008002003,
   0xd2c2d807e0028004002002,
   0x6b5020c002005,
   0x3eac002007,
   0x26d810a0120010004002005,
   0xdc60058014002005,
   0x13d403b0090018002002,
   0xdb25370070008002002,
   0x1d680020010008002003,
   0x4d1004c0240060010004002002,
   0x1bf20100008004002003,
   0x111e19700d8008002003,
   0x327401e0060010004002002,
   0x1ae40030010008002001000800400200b,
   0x2b482100040010004002006,
   0xf401e001600700100080040020008004002007,
   0x67000600040010008004002011,
   0x7dc07880500020010008004002003,
   0x1c2c0050018008002003,
   0x4a8a28c002002,
   0x42b8bac0060030010004002002,
   0x28d42080040018008002003,
   0xd900178008002002,
   0xc4c4060500028008002003,
   0xe503290058018002002,
   0xc6e53e00b0008002002,
   0xdd50050018002007,
   0x30580fc04c004001800c00200a,
   0xb66047803c002005,
   0x363c00a0040018004002002,
   0xe220050010002002,
   0x1e16002000800400200a,
   0x7a00010002007,
   0x3b580040010008004002005,
   0x144a62b0008004002003,
   0x20d80c601d0028008002003,
   0x1ad000300180080020010008004002025,
   0x5ac80c80060030010008002002,
   0x1bb600f0018004002002,
   0x17c00b40020008002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4080 : Known table 4080 :=
  certifyRows rows4040 known4040 (by decide +kernel)

private def rows4080 : List (ℕ × List ℕ) :=
  [0xab504900080040020010004002007,
   0xd9d014000c002002,
   0xd210138018002005,
   0x7b82468010004001000800400200b,
   0xdaa01d8008002006,
   0xda10208008002002,
   0x21604f20050028008002003,
   0x61c8fac002002,
   0x18dc00b0050014002005,
   0x346c00c00200080040020010008004002011,
   0x183c18a0010004002006,
   0xa5049817c01e0040010004002005,
   0x7ca8008002003,
   0x261837a0090010008002002,
   0x7cb0008002003,
   0x8f63250020002005,
   0x3a000060030008004002003,
   0x1e040020010004002006,
   0x8da4528008002003,
   0x16a20220070014002002,
   0x6f80340048024006003001800c00200d,
   0x3a38008002000800400200d,
   0xd5f0350008002005,
   0x397c00c002000800400200b,
   0x40e073400a0040018004002002,
   0xb132a68008002003,
   0x6a20508002002,
   0x4e0092004802000e0020010008002002,
   0xf480018004002002,
   0x19020180090004002002,
   0x24980880380140048004002002,
   0xb1f2b48008002005,
   0x3f80650318014008002000800400200a,
   0x374800c0040010008002002,
   0xa942b10010002002,
   0xe23001800c0020010008004002003,
   0x3630022002001000800200a,
   0xc4b0d9000c002002,
   0x8a70d380200060010008004002006,
   0x36207102880140080020010004002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4120 : Known table 4120 :=
  certifyRows rows4080 known4080 (by decide +kernel)

private def rows4120 : List (ℕ × List ℕ) :=
  [0x21a909e0010008004002003,
   0x29943920050010008002003,
   0x7b80010002007,
   0x3ac800a0010008004002005,
   0xa7910a8058002007,
   0xe0400c8010002002,
   0x32a08e00300180060030010008002001000800400201f,
   0x13f86860010008002002,
   0x67a2460284002005,
   0x5f5002c0160060008004002003,
   0x552006000a0040020010002005,
   0x59d0b401c80040010008004002005,
   0x484831800800200100040020010008004002011,
   0x17760960060004002002,
   0x18f401a006000c002002,
   0x152a6b20008004002003,
   0x1c505fa0270018004002002,
   0xb8811c039002c002002,
   0x7dc8008002002,
   0x1ada0320020004002002,
   0x16665190010004002002,
   0x168e01800380080040020008004002005,
   0x6cc8550002002,
   0x1c5601e0010004002002,
   0x2b5c01e00d006000c002002,
   0x20b02b202c0020004002002,
   0x16c0a602400100040020010004002001000800400200a,
   0x29a0e700bc0080040018004002003,
   0x614005c0100030010004002006,
   0x4b4238003400a0020008004002005,
   0xefd0050004002002,
   0x34640780040008004002003,
   0xbe51460018002013,
   0x2a412a01580100080040010008002003,
   0xe94008000c002002,
   0x129c540049002800c002007,
   0x7fa0004002002,
   0x167a45e0018008002003,
   0x10b88381310010004002005,
   0x909063001000400200080040020010008004002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4160 : Known table 4160 :=
  certifyRows rows4120 known4120 (by decide +kernel)

private def rows4160 : List (ℕ × List ℕ) :=
  [0xf9e0018004002002,
   0x2c442ba00a0010004002006,
   0x40bc002005,
   0xf9e034011800c0060030008004002003,
   0x8090004002002,
   0x387402e0030008004002003,
   0x1d260060028008002005,
   0xbfc0180024004001000800400200b,
   0x253ceee0030010004002002,
   0x44c0b2c0100060010004002005,
   0xc69004001c00a0020010004002006,
   0x8050008002003,
   0x70700140080030010004002002,
   0x1dae00c0010004002005,
   0x58110f809800a0020010004002002,
   0xc7200c80100060030008004002003,
   0x40f0002005,
   0x1bf000d0028010002005,
   0x16643da1120020008002003,
   0x1b380130088004002002,
   0x571021404c0010008004002003,
   0x1f460020010004002002,
   0x172c6710008004002003,
   0x7990068002002,
   0x1fba0010008004002003,
   0x722843c002005,
   0xe2600f0024002005,
   0x295029000700080040020010008004002003,
   0x5560bc800e002000800400201d,
   0xeb10080014002002,
   0x803000c002002,
   0x17146f50008004002003,
   0x6a8809000e0010008004002005,
   0x2bb80e60490010004002002,
   0x5e100a802c0020010008002006,
   0x17c42ba0038008002002,
   0x4a088f401a0040010008002003,
   0x101d0008004002003,
   0x3d70006002001000400200a,
   0x1f740030008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4200 : Known table 4200 :=
  certifyRows rows4160 known4160 (by decide +kernel)

private def rows4200 : List (ℕ × List ℕ) :=
  [0xd7f0130008004002000800400200b,
   0x4148002005,
   0x2b0c06400f0050010002005,
   0x1f380040010004002006,
   0x7cd2da80580020010008004002003,
   0x1bb015e00a00200100040020010008002006,
   0x3b080180030008004002003,
   0x57b805c0120090030008002002,
   0x143e7720028008002003,
   0xc8703280d8002005,
   0x2388892012002000800200c,
   0x35ec01e0060028008002002,
   0x10290008004002003,
   0xb644180008002003,
   0xc493288008002007,
   0x1c2403c0020008002003,
   0x1f620030010004002002,
   0x1b28c9e0670008004002003,
   0xae74c00004002002,
   0x3d708980c401e0050010004002015,
   0x9f23ff1510010002007,
   0x20300010008004002003,
   0x1bc606b0020008002005,
   0xea000480080040010008004002007,
   0x102a0010004002002,
   0x6c4057023002c0080040018004002003,
   0xf56007000c002002,
   0x1f160080010004002007,
   0xdcb08d8014002005,
   0x30a14d81880200020010004002006,
   0x2cac0320110068014002005,
   0x140c16c07c0008002003,
   0x255062829a00a0010004002007,
   0x3ddc00e0010008004002003,
   0x41d4002002,
   0x131a13d00280140060020010004002002,
   0x46587dc16c002000800400203b,
   0x41ec002002,
   0x474804c02000c0060014002002,
   0x5a4856001c0020010008002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4240 : Known table 4240 :=
  certifyRows rows4200 known4200 (by decide +kernel)

private def rows4240 : List (ℕ × List ℕ) :=
  [0x2fd409803a0010008002005,
   0x17822ed0048010002005,
   0x81b8010002005,
   0x167211400280080040020010004002002,
   0xbd10bf8018004002000800400200a,
   0xc5d0c500140020010008004002003,
   0xea83b20058028004001000800400200d,
   0x2ae00e001b0088004002002,
   0xde1006002c004001000800400200d,
   0x63412100c0008004002000800400200100080040020010008004002005,
   0xc5c4df0090010006002000800400200b,
   0x9e729c8018006002000800400200e,
   0x1c741f804801f8004002002,
   0x1bfe1070020004002002,
   0x3270058013002000c002002,
   0x9d928500200080010008004002003,
   0x19e41300060008002005,
   0xd7c20c800c002002,
   0xe4e71a00400080040020010004002006,
   0x42506f407800c0008004002003,
   0x5a7871c0140040010004002002,
   0x38d000a00200100080040020010004002007,
   0x6e1003c01e0030008004002003,
   0x54f1a600060020010008002007,
   0x69700a00160030010004002006,
   0x34d409201c0008004002003,
   0xdee12e0080024008003001000400200e,
   0x5490e400100050010004002002,
   0x1f1e00e0010004002005,
   0x164833500100080040020010008002002,
   0xe9c6de09a8004002002,
   0x83e0004002002,
   0x18320d80250008002003,
   0x18407680410130004002002,
   0x177e201010800c002002,
   0x1ed600300100040020010008004002007,
   0x219c716046002800c00200d,
   0xab23d88058002005,
   0x59693280140020008004002017,
   0x1d300a30010008002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4280 : Known table 4280 :=
  certifyRows rows4240 known4240 (by decide +kernel)

private def rows4280 : List (ℕ × List ℕ) :=
  [0x14f448c0268008002003,
   0x2ae4212010007000c00200d,
   0x8248014002005,
   0x45c08e00c80060010004002002,
   0x134085900a0008002005,
   0x82d8010002002,
   0x72180780100020008004002007,
   0xfcc0070008002006,
   0x185a5850038008002003,
   0x1d46035002000c002002,
   0xc2a55821b800800200d,
   0xe770690014002002,
   0xe046db0c78008002002,
   0xee70848004002002,
   0xfa800c8008002006,
   0xf8701c8004002002,
   0x34ac0720120020008002005,
   0x1b4c09300180040020010008004002003,
   0xdfb00a80100080020010004002006,
   0x60001c805a0020010008002002,
   0x83b000c002007,
   0x2a8836e02d0048004002002,
   0x1c6c1310028004002002,
   0x18d66650030004002002,
   0x4ee1984036002000800400200a,
   0x1ece02f0010004002002,
   0x18108581d10040008002003,
   0x1f2800a001800c00200d,
   0x2278ed80160028008002003,
   0x32d010c02b0018004002002,
   0xf5f0320008002002,
   0x10e851f00480080020010008004002001000800400200b,
   0x381404800a0028004002003,
   0x70d810c00c0020010004002002,
   0x84d0008002005,
   0x8523f700680040010008004002005,
   0x29dc82c0130058004002002,
   0x36b40280130040008002003,
   0x23bc02601100500280100010008004002003,
   0x198e8940008004002003].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4320 : Known table 4320 :=
  certifyRows rows4280 known4280 (by decide +kernel)

private def rows4320 : List (ℕ × List ℕ) :=
  [0x10730020004002002,
   0x4e00a5404c00d0010004002002,
   0x1aa80d80180008002003,
   0x3a200ae0070010004002002,
   0x8628004002002,
   0x14d21e101d0078002002,
   0x202600b0010004002006,
   0x3da800a004002000c002006,
   0x83f8014002002,
   0x17ee76f0048008002003,
   0x2fcca74005002000c002007,
   0x11881af006801c0080030018004002002,
   0x84d800c002002,
   0x10790018008002006,
   0x84b0010002007,
   0xe0c3830450194002002,
   0x18805030078010002007,
   0x33501200480018004002003,
   0xf210e30008002005,
   0xf2709b800c002007,
   0x10300080008002003,
   0x173e0c000980140040020008004002007,
   0x30d12d60020008004002005,
   0x1638ab60018008002006,
   0x2bf00fc005002000c0060030018008002007,
   0x21200020008004002017,
   0xf4410e8004002002,
   0x1aa671b0020004002002,
   0x369c1040180020004002003,
   0x86d0004002002,
   0x1005005001c002005,
   0x4b11da00a20020008004002005,
   0x43b0002002,
   0x1acc0440040010004002000800400200a,
   0x1f6002a0018004002002,
   0x77413a4002002,
   0x49d87c40540220018004002002,
   0x20f40020010008002005,
   0x77a01bc004002000800400200d,
   0x10986e10910014002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4360 : Known table 4360 :=
  certifyRows rows4320 known4320 (by decide +kernel)

private def rows4360 : List (ℕ × List ℕ) :=
  [0xa8729000f4004001000800400200d,
   0xfee00f800c002002,
   0x582085003000e0010004002002,
   0xab03700fc070007001800c0060010008004002003,
   0x20ee0030010004002002,
   0x22f080c073006000c00200d,
   0x2fd863c003001800c0040010008004002007,
   0x31313ac0010008004002003,
   0x11f07e81270348008002007,
   0x39f40720170010004002002,
   0x86f0004002002,
   0x3b095e810a0110008004002003,
   0xa914828144002002,
   0xc715568008002006,
   0xfb50488008002005,
   0xe0219e0050002002,
   0x2fc119e0030018008002002,
   0xcef1e90174002005,
   0x291c9741dc0010004002005,
   0x6d701540260060008004002003,
   0x1da83990010004002002,
   0x1eaa0fc0010008002003,
   0x3e8401800100080040020010008004002003,
   0x286d04c01d0020008002007,
   0xb79385025c002005,
   0x20d80070008004002003,
   0x20ba00a0008004002003,
   0x8678010002005,
   0x1d9603d0110008002002,
   0x20860070020008002007,
   0x36c87420090018004002002,
   0x198a9770018008002002,
   0xfb600d0044002005,
   0xe6c5f407e000c0040020010004002002,
   0x10c70018008002003,
   0xd6302b0038010002001000400200a,
   0x6cf0c4800e0040008004002003,
   0x20660080040004002002,
   0xca14a100040020010008004002003,
   0x1b0605600500100040020010004002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4400 : Known table 4400 :=
  certifyRows rows4360 known4360 (by decide +kernel)

private def rows4400 : List (ℕ × List ℕ) :=
  [0x64401fc01600a002800c002002,
   0x212e004001000400200b,
   0x380ccdc0030008004002003,
   0x1716a4c002800c00200b,
   0x195e024005801c00a0020010008002002,
   0xba559d8018002005,
   0xc0e30283cc002007,
   0x31353dc0030018004002003,
   0x12e86b41a48010002005,
   0x20c20070020008002003,
   0x840009c002005,
   0x16da5460178054002002,
   0xbca23d900c00200b,
   0x1d8609b001800c004001000800400200b,
   0x6eba26c0020010008004002003,
   0x43b40020010008004002003,
   0x8880010002005,
   0xaef4ab00200060030008004002003,
   0x3625382002000800400200b,
   0x3e294e04be0070020008002002,
   0x34042da03d0048008002003,
   0x1ce28b40008004002003,
   0x10b80048008002006,
   0x1a264410168018002002,
   0x10b20078004002002,
   0x3e9c0300080020008002003,
   0x37340b804a0050004002002,
   0x4d7949404c0180028004002002,
   0x6529a8c0120030018004002002,
   0xef703a8188002002,
   0x5219e6812c0020010008002003,
   0xe52354802c002002,
   0x8f146900280120060010008002003,
   0x2072023002000c002002,
   0x6fbaf30002002,
   0x216c00b0018004002002,
   0x77981940240040010004002005,
   0x268cb0e2a300b0004002002,
   0xf1a059001c0080010008004002003,
   0xfac5680ff03a0002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4440 : Known table 4440 :=
  certifyRows rows4400 known4400 (by decide +kernel)

private def rows4440 : List (ℕ × List ℕ) :=
  [0x1bf4028007801c00a0020010004002002,
   0x6c70c580300050010008002003,
   0x5fc81f80f40230020008002003,
   0x3ec801800b0058008002002,
   0xfbf056805c002002,
   0x10e472106100400020010008004002003,
   0x5c728a00240020010004002002,
   0x3c280900120038008002002,
   0x1dd25970030008002003,
   0xf04050002c0060010008004002003,
   0xee6053000800400200080040020010008004002007,
   0x1a22a730048004002002,
   0x105800d8030002002,
   0x10e0003800c002002,
   0x86e00080040020008004002005,
   0xcc12690f74002002,
   0x30455fe0070010008002005,
   0x1b22afa0010008002003,
   0x43e00040020008004002005,
   0xe4c518000c00200d,
   0xb0e4460fa0002002,
   0x34949ba0ac0010004002002,
   0x2ed87da01400980040020010008004002003,
   0x147e0f202c80e40060030008004002003,
   0x70880fc0460160010004002002,
   0x7601bd80040020008004002005,
   0xef6032005c0060010008004002003,
   0xd4a6368008002003,
   0x7cda114002002,
   0x89e0010002002,
   0x7f9802c0160080008004002003,
   0x3b482d40080030010002007,
   0x87d1d2052c0240070010008002003,
   0x2de05720b400a0018002002,
   0xc6a045810407c0020010004002002,
   0x17bc7fa0110060002002,
   0xeca02b808c0040020010008002003,
   0x45c0002002,
   0x7712a6c002002,
   0xea1566800800200f].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4480 : Known table 4480 :=
  certifyRows rows4440 known4440 (by decide +kernel)

private def rows4480 : List (ℕ × List ℕ) :=
  [0xf202af8070002005,
   0x3568d420910010004002006,
   0x19221c8022000800400200080040020010008004002007,
   0x1a06ca80010004002002,
   0x200e06900e8004002002,
   0x85500240040020010008002005,
   0x1b508270238004002002,
   0x1864bac0080008002003,
   0xd142ad81280040020010004002002,
   0x3f0808001e0010008002003,
   0x89f001400200a,
   0xc7d28b806400c0050010004002002,
   0x36d14060050010008002002,
   0x3eeca420020008004002005,
   0x187e0eb01b00300160010008004002003,
   0xe3c032005400c0060010008002003,
   0x86881dc002002,
   0x11290028008002003,
   0x108e0a28008002002,
   0xaa548b826400e0010008004002003,
   0x20761870030004002002,
   0x3d7887c00200080040020010008004002005,
   0x221c0070020004002003,
   0x22e20010008004002003,
   0x1a7697600700080020010008004002005,
   0x8950080002005,
   0x8bf8008002002,
   0x364807a03c00b00140020010008004002003,
   0x1a5284300680100040010008004002005,
   0x110d0130008002003,
   0x227a0060008004002003,
   0x22260080020008002003,
   0x37515800060010008002005,
   0xd3108d013c00a00200100040020010008004002005,
   0xf6e3878034002005,
   0x446800a0020010008002003,
   0x3c8c0e402600a8004002002,
   0x21041120018004002002,
   0x11720010004002002,
   0x75b0b4c0de0020008004002005].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4520 : Known table 4520 :=
  certifyRows rows4480 known4480 (by decide +kernel)

private def rows4520 : List (ℕ × List ℕ) :=
  [0xcf45ac00f4002005,
   0x43e400c0040010004002002,
   0x77a87c403a0060008004002003,
   0x6a7b1880040010008004002005,
   0x414185ca46027001000800200b,
   0x20642490030008002002,
   0x11140100008002002,
   0x108b12d0008002002,
   0x3918c0e049001800400200a,
   0x181eb760098020002005,
   0x21dc0080038008002003,
   0xeeb5860008002002,
   0x8c90004002002,
   0x39c02e00690050008002003,
   0x89f8038002005,
   0x83a00540080040010008002003,
   0x8a63a200ec0700070018004002002,
   0x20125f50010008002003,
   0xe0952e0078002002,
   0x78e817802000a0020008002006,
   0x1a6ebad004000c002002,
   0x15467c105a0214002002,
   0x84c0de4002002,
   0x56fa9040de0060010004002011,
   0x40683340060010008002003,
   0x11730010004002005,
   0x135a99900c8044008002000800400200d,
   0x3f9407602d0020004002002,
   0x53b156091c04400a0050010002002,
   0x1d38864003801400200a,
   0x1b8061403b8020002002,
   0x5fa06d01f00630010008002005,
   0x216a0920010004002006,
   0x83627009c023802e0050010004002002,
   0x1c808d40088010002005,
   0x1d1a8dd00a8004002002,
   0x1e3c891002000c002007,
   0x21ccf9c5b70098008002003,
   0xd3c3179550002002].map decodeWitness
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known4559 : Known table 4559 :=
  certifyRows rows4520 known4520 (by decide +kernel)

private def lookup := certifiedAt known4559


private def state000 : State := ⟨556,1127,499,(494,499) :: (158,163) :: (74,79) :: (32,37) :: (8,13) :: initial.records⟩
private def groups000 : List Segment := [
  .small (shortSteps [0x28040a03050040c0102014020407004044b048841213010040406,0x280402100080802020284c12c9018200e010200408190380c0e02])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid000 : Valid state000 :=
  segments_valid lookup groups000 initial_valid (by decide +kernel)

private def state001 : State := ⟨11960,23715,11443,(11438,11443) :: (5498,5503) :: (2678,2683) :: (1274,1279) :: state000.records⟩
private def groups001 : List Segment := [
  .small (shortSteps [0x40401010040222008140a10048101c01]),
  .large 621 [206] [207],
  .small (shortSteps [0x60040415008140419]),
  .large 1335 [367] [368],
  .small (shortSteps [0x808020800818240b0301004030407c0202]),
  .large 2715 [611] [612],
  .small (shortSteps [0x50040c01020100207010400a01030040401008245c051100c0202,0x880010300408010100802060181c0202008100a03]),
  .large 5655 [919] [920],
  .small (shortSteps [0xa004040101828060300814e20800808020801088080e008140202,0x20145c0300804027500818020400810020c008180204010101804,0x201008142601010040402])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid001 : Valid state001 :=
  segments_valid lookup groups001 valid000 (by decide +kernel)

private def state002 : State := ⟨195549,390221,194809,(194804,194809) :: (96452,96457) :: (48188,48193) :: (23972,23977) :: state001.records⟩
private def groups002 : List Segment := [
  .small (shortSteps [0x4010103c0202]),
  .large 11989 [1220] [1221],
  .small (shortSteps [0x2040081806030107cba09]),
  .large 24063 [1488] [1489],
  .small (shortSteps [0x40204020200202008200202]),
  .large 48231 [1726] [1727],
  .small (shortSteps [0x8380601468500401048142202008ec02070504802040080c580a,0x80c0a03020040401040082001010041001008080401020041022,0x809840101004080b058040401040040202020280202008200201,0x1004040407004d606008100203018040201048082001010041001,0x1601]),
  .large 97390 [1941] [1942],
  .small (shortSteps [0x408010300c10d0]),
  .large 466 [2138] [79,161],
  .small (shortSteps [0x280814008100208])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid002 : Valid state002 :=
  segments_valid lookup groups002 valid001 (by decide +kernel)

private def state003 : State := ⟨6258660,12517321,6258649,(6258644,6258649) :: (3128882,3128887) :: (1563962,1563967) :: (781964,781969) :: (390734,390739) :: state002.records⟩
private def groups003 : List Segment := [
  .small (shortSteps [0x9040040c01]),
  .large 541 [2139] [58,221],
  .small (shortSteps [0x814008141203120040c01048940202008200205]),
  .large 194469 [2141] [2142],
  .small (shortSteps [0x2c02020082002c8018101612]),
  .large 390970 [2341] [2342],
  .small (shortSteps [0x431]),
  .large 781947 [2492] [2493],
  .small (shortSteps [0x400d6202110180206008100201018040452008100206009c402b0,0xe040100404010185c0202008200203]),
  .large 1564226 [2640] [2641],
  .small (shortSteps [0x400404030080c0e0d0081402040080c12010201c02040080d3812,0x100410010080c0205008140e010300408050102c0448050040401,0x603010081001020040c0304818cc01]),
  .large 3129201 [2778] [2779],
  .small (shortSteps [0x1406])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid003 : Valid state003 :=
  segments_valid lookup groups003 valid002 (by decide +kernel)

private def state004 : State := ⟨12523010,25046025,12522439,(12522434,12522439) :: state003.records⟩
private def groups004 : List Segment := [
  .small (shortSteps [0xf8040c01020140201058040c0102014121c00804020102100020a,0x1020040205020580805]),
  .large 1245 [362,558] [2897],
  .small (shortSteps [0x1024025f0080802020082c06053083c02040080c0601010040819,0x1401010041001]),
  .large 681 [89,1277] [306,638],
  .small (shortSteps [0x8080208008040834040140205]),
  .large 370 [2898] [105,1176],
  .small (shortSteps [0x20200808081a0081802040301802020080808010c80c865e]),
  .large 6260571 [2899] [2900],
  .small (shortSteps [0x80a01010041001008100a010304802040081806040b8083e06]),
  .large 350 [132,1354] [2992],
  .small (shortSteps [0x41001028042803008040804070040c01020140209])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid004 : Valid state004 :=
  segments_valid lookup groups004 valid003 (by decide +kernel)

private def state005 : State := ⟨50099758,100196605,50095777,(50095772,50095777) :: (25047854,25047859) :: state004.records⟩
private def groups005 : List Segment := [
  .small (shortSteps [0x202]),
  .large 2539 [262,1024] [2993],
  .small (shortSteps [0x1020040c030480c1e01010040405]),
  .large 12522249 [2994] [2995],
  .small (shortSteps [0x81402040080c040a]),
  .large 25047891 [3106] [3107],
  .small (shortSteps [0x81002050c8040a0101004100100808280103004080500814180a,0x8042c010300408020500404010400414190081002060180c040a,0x4080100818100902068061f0687c0206008100808008080208]),
  .large 2845 [290,1511] [3209],
  .small (shortSteps [0x309c02040081806030180c02010202014010300408050080c2a05,0x300c2c2f0287406230180410010100404120100c3e03]),
  .large 341 [60,92,128] [3210],
  .small (shortSteps [0xc])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid005 : Valid state005 :=
  segments_valid lookup groups005 valid004 (by decide +kernel)

private def state006 : State := ⟨100199678,200397365,100197649,(100197644,100197649) :: state005.records⟩
private def groups006 : List Segment := [
  .small (shortSteps [0x30041005288040801038c80604040040c01020042201030040c05,0x1]),
  .large 50097657 [3211] [3212],
  .small (shortSteps [0x4004080d0080802080080c040102004060300808026e020080a22,0x100408050081402010100404030e828020b008080210050040401,0x407008040802]),
  .large 955 [117,2067] [3287],
  .small (shortSteps [0x8140201020140c04008080c010280c280701100120f008100205,0x2020200603]),
  .large 393 [63,2300] [3288],
  .small (shortSteps [0x100802060180404040482c02020082002050080406010300c1201,0x210081002060181c1001])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid006 : Valid state006 :=
  segments_valid lookup groups006 valid005 (by decide +kernel)

private def state007 : State := ⟨400804630,801609143,400804399,(400804394,400804399) :: (200401694,200401699) :: state006.records⟩
private def groups007 : List Segment := [
  .small (shortSteps [0x50040401040040a05038040201008200201020180c01010041003]),
  .large 717 [186,1924] [3289],
  .small (shortSteps [0x80404040180c0a14058040a08050042c010281c020505038020a,0x18e4060900c1e04]),
  .large 1306 [3290] [257,1800],
  .small (shortSteps [0x81804010511c0a01010041004010140201030143001010041207,0x80601]),
  .large 383 [74,2241] [3291],
  .small (shortSteps [0x5008100a02]),
  .large 100199009 [3292] [3293],
  .small (shortSteps [0x1030040805008101c011000c0a0101854048b]),
  .large 264 [283,1970] [100,2328],
  .large 200402193 [3392] [3393],
  .small (shortSteps [0x7008020a1280404010401420030081802040107002040080c0609,0x1603138040c01020140202])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid007 : Valid state007 :=
  segments_valid lookup groups007 valid006 (by decide +kernel)

private def state008 : State := ⟨1603251395,3206502793,1603251379,(1603251374,1603251379) :: (801609152,801609157) :: state007.records⟩
private def groups008 : List Segment := [
  .small (shortSteps [0x82001]),
  .large 400804503 [3477] [3478],
  .large 697 [3557] [88,2659],
  .small (shortSteps [0x20140202020080402021681001020040c010880408010300c1202,0x408010300c0208008100202080040c01]),
  .large 4094 [3558] [829,1909],
  .small (shortSteps [0x408010084df401028040401]),
  .large 24538 [3559] [1066,1733],
  .small (shortSteps [0x18041001010540206008100a07210080806060040401040040405,0x201028140803]),
  .large 3279 [1073,1724] [525,2118],
  .small (shortSteps [0x300408060a80c020400818060a0280c04070080802020188c2002,0x500cc60606004040f028082a080081002030a80408010300c0601,0x40c01]),
  .large 801608517 [3560] [3561],
  .small (shortSteps [0x28040c09])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid008 : Valid state008 :=
  segments_valid lookup groups008 valid007 (by decide +kernel)

private def state009 : State := ⟨3206561495,6413122933,3206541787,(3206541782,3206541787) :: state008.records⟩
private def groups009 : List Segment := [
  .small (shortSteps [0x8241c060080408050080c2a01058093c1a008180204028040a13,0x8080208]),
  .large 16637 [1352,1725] [3629],
  .small (shortSteps [0x1]),
  .large 294 [505,2346] [104,2755],
  .small (shortSteps [0x2480404010400402020a004065901814040b00808020800814021d,0x818020813815240b008080202021e804050902c0a01048180804,0x204]),
  .large 1497 [433,2393] [3630],
  .small (shortSteps [0x300100810081d]),
  .large 1603270887 [3631] [3632],
  .small (shortSteps [0x50040401040040406]),
  .large 666 [915,2260] [86,138,1101],
  .small (shortSteps [0x20140203020140206008100a010100c02030481432021a0084402,0x94c0603014e809040040c01]),
  .large 13395 [1296,1995] [3690],
  .small (shortSteps [0x4140a]),
  .large 5030 [1421,1879] [859,2298],
  .small (shortSteps [0x431018040a04])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid009 : Valid state009 :=
  segments_valid lookup groups009 valid008 (by decide +kernel)

private def state010 : State := ⟨6413145570,12826290257,6413144737,(6413144732,6413144737) :: state009.records⟩
private def groups010 : List Segment := [
  .small (shortSteps [0x1020041022008140205008440a4f008080208008241a49]),
  .large 28513 [1120,2097] [1646,1662],
  .small (shortSteps [0xb0080801030040805008086801020040c03008380204008140205,0x81002060081002010b8040401040040a050a8280a09]),
  .large 862 [3691] [171,2780],
  .small (shortSteps [0x8200205030300206008201c01028040204028040c0c018480e10,0x183c0206008100a05280085c05038080608028040c010083c0202,0x21d]),
  .large 3206552937 [3692] [3693],
  .small (shortSteps [0x3010da01030040805038040a010300408040700c360103004121c,0x1]),
  .large 583 [86,3027] [3750]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid010 : Valid state010 :=
  segments_valid lookup groups010 valid009 (by decide +kernel)

private def state011 : State := ⟨12826406810,25652813625,12826393273,(12826393268,12826393273) :: state010.records⟩
private def groups011 : List Segment := [
  .small (shortSteps [0x18d00a05]),
  .large 153955 [1755,1813] [3751],
  .small (shortSteps [0x2804020a]),
  .large 6413093661 [3752] [3753],
  .small (shortSteps [0x20040c03018082814008100207008100206008280a01011180202,0x280408050880c0208020040c0412804103f008180204030401001,0x808008080202008180204]),
  .large 265 [41,3245] [1188,2436],
  .small (shortSteps [0x8203860008180204020380c1a0203008010080c0208008140403,0x1401010056c06030740a01]),
  .large 1203 [140,3043] [198,522,573],
  .small (shortSteps [0x18142c03018180801020140e06008180204020380615010041404,0x9f204]),
  .large 10727 [1211,2426] [1573,2155],
  .small (shortSteps [0x8200204060340203010040a01])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid011 : Valid state011 :=
  segments_valid lookup groups011 valid010 (by decide +kernel)

private def state012 : State := ⟨25652872751,51305743177,25652813779,(25652813774,25652813779) :: state011.records⟩
private def groups012 : List Segment := [
  .small (shortSteps [0x10100609010400c0c0081002050a8280202]),
  .large 12826406865 [3799] [3800],
  .small (shortSteps [0x18b00201038280a22]),
  .large 17473 [929,2701] [3851],
  .small (shortSteps [0x808020801004241b00804020301bb40206008100a01028040608,0x180c0206008280a01008080208008240c1b088041e010200c0615,0x1028040204028040205]),
  .large 34355 [1112,2620] [3852],
  .small (shortSteps [0xb]),
  .large 348 [48,3311] [62,3266],
  .small (shortSteps [0x1a01]),
  .large 3444 [3853] [522,2891],
  .small (shortSteps [0x10880202008280408008203601010040403088280203010100804,0x205]),
  .large 536 [971,2677] [177,3103],
  .small (shortSteps [0x517402020307c0401028040401040049a01010041001008080404]),
  .large 1686 [188,3094] [3854],
  .small (shortSteps [0x147408])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid012 : Valid state012 :=
  segments_valid lookup groups012 valid011 (by decide +kernel)

private def state013 : State := ⟨25653138079,51306038861,25652813779,state012.records⟩
private def groups013 : List Segment := [
  .small (shortSteps [0x188100a01010100202008200201010281401030040805048100a01,0x206008100405]),
  .large 355 [42,261,1882] [287,3010],
  .small (shortSteps [0x100404030101c08010502c1406068140e05008041401008241a05,0xc0c080200802060104c1201]),
  .large 1612 [3855] [272,3029],
  .small (shortSteps [0x500406c300810020601804126e00808023d]),
  .large 11781 [1052,2646] [1275,2539],
  .small (shortSteps [0x18040e31008080202030480202008200206058040401040140e04,0x8100206]),
  .large 61682 [1822,2144] [1810,2166],
  .small (shortSteps [0xe1b068040202]),
  .large 480 [169,3108] [3856],
  .small (shortSteps [0x81002080e0040401010b40601]),
  .large 10376 [3857] [1148,2603],
  .small (shortSteps [0x1030040804]),
  .large 177913 [1795,2181] [3858],
  .small (shortSteps [0x8028581205])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid013 : Valid state013 :=
  segments_valid lookup groups013 valid012 (by decide +kernel)

private def state014 : State := ⟨102612213491,205224426997,102612213283,(102612213278,102612213283) :: (51306038864,51306038869) :: state013.records⟩
private def groups014 : List Segment := [
  .small (shortSteps [0x40401]),
  .large 25652900781 [3859] [3860],
  .small (shortSteps [0x802050302c3806]),
  .large 1652 [3914] [183,3201],
  .small (shortSteps [0xc0602]),
  .large 662 [107,351,1607] [95,313,1719],
  .small (shortSteps [0x828084f038240202030040a03078040c01020140e01178040a04,0x1030041403008680c01010041001]),
  .large 1076 [3915] [137,249,1665],
  .small (shortSteps [0x603008040a0102018c607]),
  .large 146122 [3916] [1740,2413],
  .small (shortSteps [0x8143002008240206008100a03050040c01020140205028080201,0x3018040a06]),
  .large 13688 [1499,2563] [1342,2645],
  .small (shortSteps [0x20180c020b0082c0202008200201020880404]),
  .large 51306010513 [3917] [3918],
  .small (shortSteps [0x3010021b020082c01020040c030785c02020800c0602100080202,0x42201010040406])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid014 : Valid state014 :=
  segments_valid lookup groups014 valid013 (by decide +kernel)

private def state015 : State := ⟨102612324098,205224648211,102612213283,state014.records⟩
private def groups015 : List Segment := [
  .small (shortSteps [0x20a008101802]),
  .large 86513 [1911,2443] [3965],
  .small (shortSteps [0x2020020200820020201804080104860060101004080a028401201,0x2028440206008100a01030040401040040403]),
  .large 417 [129,152,2072] [85,268,2025],
  .small (shortSteps [0x202]),
  .large 13629 [1280,2802] [3966],
  .small (shortSteps [0x100402040280402010393c04020a0380202008080a38058140209,0x8140201048040a0b]),
  .large 970 [3967] [125,310,1842],
  .small (shortSteps [0x804040e008080202010041205008183c01010041001008041202,0x8080208]),
  .large 6710 [3968] [984,2928],
  .small (shortSteps [0x10040c01020140e010e8083e060180414c5010054e01010040404,0x50040401]),
  .large 1262 [3969] [353,3175],
  .small (shortSteps [0x3])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid015 : Valid state015 :=
  segments_valid lookup groups015 valid014 (by decide +kernel)

private def state016 : State := ⟨205224987130,410449974255,205224986959,(205224986954,205224986959) :: state015.records⟩
private def groups016 : List Segment := [
  .small (shortSteps [0x40c01020101603008140202]),
  .large 487603 [2084,2295] [3970],
  .small (shortSteps [0x100410010080406011202c0a1d0400408010300c06020181c0204,0x100c1201088040401040040e1c020040202050040c010d01cce01,0x40c010501002390200c021a00808020103808061f0100c0204]),
  .large 270 [1121,2867] [51,3487],
  .small (shortSteps [0x10040805008180601018140a1405814020c008180204028080a06,0x204]),
  .large 5013 [445,3129] [639,3054],
  .small (shortSteps [0xe01020040c03]),
  .large 102612169232 [3971] [3972],
  .small (shortSteps [0x202002020085416050082050010100410050102c0202008081019,0x204])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid016 : Valid state016 :=
  segments_valid lookup groups016 valid015 (by decide +kernel)

private def state017 : State := ⟨410450012782,820900025567,410449974373,(410449974368,410449974373) :: state016.records⟩
private def groups017 : List Segment := [
  .small (shortSteps [0x48040401040040204028241401]),
  .large 205224987186 [4011] [4012],
  .small (shortSteps [0x340202]),
  .large 2002 [503,3296] [2000,2658],
  .small (shortSteps [0x18040a01028041601]),
  .large 587 [4044] [191,3465],
  .small (shortSteps [0x483802060080808640080802050100802040280c1401030040804,0x120091808030045e01010041001]),
  .large 973 [118,3528] [4045],
  .small (shortSteps [0x2180580408010300c060c008100206018140a04]),
  .large 30495 [1572,2907] [4046],
  .small (shortSteps [0x81002060180c0808008100203]),
  .large 1753 [193,3459] [1057,3110],
  .small (shortSteps [0x40040801030041e080208002020081804020b0040c01020140e05,0x9]),
  .large 1643 [1402,2971] [287,3400],
  .small (shortSteps [0x802020281c02040081004012f8040c01020140201028104002])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid017 : Valid state017 :=
  segments_valid lookup groups017 valid016 (by decide +kernel)

private def state018 : State := ⟨820900771619,1641801543241,820900090453,(820900090448,820900090453) :: state017.records⟩
private def groups018 : List Segment := [
  .small (shortSteps [0x18140202020600c020882c0202008080a07008100206008106e01,0x1408020080c3403]),
  .large 1052 [128,3515] [546,3275],
  .large 29113 [4047] [1559,2909],
  .small (shortSteps [0x204008180603020500202008080420010040202]),
  .large 5848 [4048] [492,3301],
  .small (shortSteps [0x6110080c0e]),
  .large 410450041293 [4049] [4050],
  .small (shortSteps [0x28080e008140202]),
  .large 103062 [1637,2969] [1608,2986],
  .small (shortSteps [0x2c0a07008040203020680c01008100a03]),
  .large 5282 [610,3345] [1564,3011],
  .small (shortSteps [0x8180204028141001030040802028140202008080c12008080201,0x30040804018140607018201407020040a040400c060103004120d,0x1c0801]),
  .large 525 [1167,3166] [155,3570],
  .small (shortSteps [0x1010043401010080204]),
  .large 571926 [4085] [2462,2464]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid018 : Valid state018 :=
  segments_valid lookup groups018 valid017 (by decide +kernel)

private def state019 : State := ⟨820901276033,1641802552069,820900090453,state018.records⟩
private def groups019 : List Segment := [
  .small (shortSteps [0x1050280601030040805009980206008100a01]),
  .large 8754 [4086] [1092,3202],
  .small (shortSteps [0x40040202070081430008040203020200a07008240401008082c0a,0x100408010980c040700808020402004220101004080c050040401,0x9008180204028042409]),
  .large 403298 [2349,2558] [4087],
  .small (shortSteps [0x40401040040a01]),
  .large 3870 [483,3402] [743,3303],
  .small (shortSteps [0x10400204068040401010101001020040c030180c8a0102004101c,0x80802080080c040102004060900818020a]),
  .large 37255 [1236,3142] [4088],
  .small (shortSteps [0xb]),
  .large 50318 [4089] [1867,2870],
  .small (shortSteps [0x1010041001008100876050040401040040202])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid019 : Valid state019 :=
  segments_valid lookup groups019 valid018 (by decide +kernel)

private def state020 : State := ⟨820902317104,1641804152573,820900090453,state019.records⟩
private def groups020 : List Segment := [
  .large 664 [1434,3072] [85,3645],
  .small (shortSteps [0x180c2a010100410010080cbe08008080208008101605008241602,0x50040401040040204028040c03]),
  .large 300902 [4090] [2282,2616],
  .small (shortSteps [0x3014020500808201e]),
  .large 3529 [335,3460] [550,3372],
  .small (shortSteps [0x1a02010500205030140205]),
  .large 371392 [2331,2582] [2189,2666],
  .small (shortSteps [0x40c01020140e01]),
  .large 361864 [4091] [2004,2788],
  .small (shortSteps [0x300c06042b0040c0102014040b008180204010441605008282e05,0x11380206008100a0504004040400810021100818020400bbc0a01,0xb0080802020180c0203]),
  .large 1493 [4092] [434,3421],
  .small (shortSteps [0x20040c0301830020400828c401008041006040042002])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid020 : Valid state020 :=
  segments_valid lookup groups020 valid019 (by decide +kernel)

private def state021 : State := ⟨820903113608,1641804877685,820900090453,state020.records⟩
private def groups021 : List Segment := [
  .small (shortSteps [0x40c010102ca20102004060b020040a01]),
  .large 786 [4093] [187,467,2156],
  .small (shortSteps [0x28040a13028180201010041001008100a01030180206008100a07,0x8380e0100818020601804062100808020800814080e008180204,0x580c040f0201004010100410010080c5601010041001]),
  .large 2297 [364,3443] [230,3512],
  .small (shortSteps [0x12b00202008200201020140a020080802240280c0213020040212,0xc0202]),
  .large 776662 [4094] [2314,2597],
  .small (shortSteps [0x8c02060081806010300c0602]),
  .large 15781 [1542,3030] [1399,3087],
  .small (shortSteps [0xc9001010040e01008440202008081801020040404])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid021 : Valid state021 :=
  segments_valid lookup groups021 valid020 (by decide +kernel)

private def state022 : State := ⟨820903156211,1641804982111,820900090453,state021.records⟩
private def groups022 : List Segment := [
  .small (shortSteps [0xc0407020380801008181803]),
  .large 5640 [2059,2745] [425,3427],
  .small (shortSteps [0x8100a01020080202008080a55008180203518040201008200205,0x8100206018240c020500c3407008180202020400206]),
  .large 24291 [1206,3151] [4095],
  .small (shortSteps [0x180402040280404040180c020301810800f008180204028040202,0x600802290280414056c8040c010200426e2008540804020980202,0x80802080081004050881c02040081008af0704c0202008080a01]),
  .large 845 [133,1339,1606] [1878,2864],
  .small (shortSteps [0x20200202108780202008080212]),
  .large 10199 [1623,2975] [4096],
  .small (shortSteps [0x1])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid022 : Valid state022 :=
  segments_valid lookup groups022 valid021 (by decide +kernel)

private def state023 : State := ⟨1641805360295,3283610718391,1641805023823,(1641805023818,1641805023823) :: state022.records⟩
private def groups023 : List Segment := [
  .small (shortSteps [0x1002060190c06040080802031a8040401030200204008180609]),
  .large 7636 [4097] [869,3263],
  .small (shortSteps [0x8180202]),
  .large 2821 [1262,3133] [749,3299],
  .small (shortSteps [0x80c0210018040402]),
  .large 3401 [568,3359] [2070,2739],
  .small (shortSteps [0xe01]),
  .large 820901853512 [4098] [4099],
  .small (shortSteps [0xb028280a07100340202008080a033a0080202]),
  .large 196222 [2145,2821] [4129],
  .small (shortSteps [0x122002040080c06010100410010103c0202008200202]),
  .large 137025 [2034,2890] [4130],
  .small (shortSteps [0xb0100c100b120107c014780c0a0401820121c010d00202]),
  .large 710 [93,1131,2107] [1655,3079],
  .small (shortSteps [0x202008200205018041001010041005]),
  .large 1306 [4131] [196,3614],
  .small (shortSteps [0x18040c030200c62310080c02010300c08040686002040080c082b,0x1c80c02])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid023 : Valid state023 :=
  segments_valid lookup groups023 valid022 (by decide +kernel)

private def state024 : State := ⟨13134443410420,26268886820805,13134443088853,(13134443088848,13134443088853) :: (6567221437052,6567221437057) :: (3283610718524,3283610718529) :: state023.records⟩
private def groups024 : List Segment := [
  .small (shortSteps [0x10004040104008080c008080202020500202008200205]),
  .large 1641805358119 [4132] [4133],
  .large 3283610718528 [4159] [4160],
  .small (shortSteps [0x240040a01008140609010100c0c00818020a0120c16020181c0a10,0xe802020082002080d80c96010300408050080c0605]),
  .large 477 [81,1629,2167] [1915,3161],
  .small (shortSteps [0x1201020040c03028280204008180440008180204028040228]),
  .large 319024 [1969,3132] [4180],
  .small (shortSteps [0x38db00804100100814220c008100206018284202028040c05]),
  .large 6567221331220 [4181] [4182],
  .small (shortSteps [0x206008100a01020380202]),
  .large 71542 [1531,3413] [1484,3435],
  .small (shortSteps [0x6c16010100404060181c9a9b]),
  .large 249607 [2278,3089] [4204],
  .small (shortSteps [0x10483c14040a0780202])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid024 : Valid state024 :=
  segments_valid lookup groups024 valid023 (by decide +kernel)

private def state025 : State := ⟨26268887574262,52537775147993,26268887553019,(26268887553014,26268887553019) :: state024.records⟩
private def groups025 : List Segment := [
  .small (shortSteps [0x206]),
  .large 304562 [4205] [2285,3084],
  .small (shortSteps [0x58080608058180a010300c06030a8040401]),
  .large 16385 [2224,3118] [895,3598],
  .small (shortSteps [0x2]),
  .large 347 [194,3788] [4206],
  .small (shortSteps [0x201c0202008080a050100408010200806040d00c0206008047201,0xa008f801010041001008100a010180c0202008080206008280616,0x8044801010040a03008103e01020040c020481c0204008180601,0x195c0203]),
  .large 43958 [4207] [1692,3343],
  .small (shortSteps [0x604]),
  .large 349 [944,3589] [49,3923],
  .small (shortSteps [0x41e22]),
  .large 13134443776245 [4208] [4209],
  .small (shortSteps [0x287e01030440206008100a01030040401040046406]),
  .large 20587 [2655,2930] [1422,3531],
  .small (shortSteps [0x1030040804]),
  .large 340 [811,1071,2109] [50,1543,2683],
  .small (shortSteps [0x10041001010041c01058148602])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid025 : Valid state025 :=
  segments_valid lookup groups025 valid024 (by decide +kernel)

private def state026 : State := ⟨26268888509897,52537777019779,26268887553019,state025.records⟩
private def groups026 : List Segment := [
  .small (shortSteps [0x818020a011000603028041401038040401040040203098102801,0x8080208008082a01030040804010300205028840801010040207,0x206008100458008100206]),
  .large 315 [166,1889,2080] [231,1486,2329],
  .small (shortSteps [0x202008080a0a]),
  .large 539 [181,272,3013] [137,3887],
  .small (shortSteps [0x20105010109d058140e01]),
  .large 261 [98,3910] [2787,2808],
  .small (shortSteps [0x109004310300c0202]),
  .large 423 [163,3867] [4228],
  .small (shortSteps [0x1070080100808080101004040518804040104014040b090140e01,0xb02804125d008180204]),
  .large 932713 [4229] [2535,3020],
  .small (shortSteps [0x8180204020502401010040424690180403018280206008100a01])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid026 : Valid state026 :=
  segments_valid lookup groups026 valid025 (by decide +kernel)

private def state027 : State := ⟨26268888695499,52537777170551,26268887553019,state026.records⟩
private def groups027 : List Segment := [
  .small (shortSteps [0x80408050380c060c0100c100b0601034040100c0602080080408,0x4140a048040204020380205]),
  .large 9729 [1130,3608] [1386,3547],
  .large 2155 [226,3824] [224,823,2684],
  .small (shortSteps [0x4200020200808080e008040202018140a010080c02060c0101c02,0x20a068040c010201402060281c0201]),
  .large 2715 [608,1649,1803] [2497,3048],
  .small (shortSteps [0x6008100203]),
  .large 4733 [839,3675] [4230],
  .small (shortSteps [0x401028040401040040a01]),
  .large 165377 [1773,3414] [1790,3407],
  .small (shortSteps [0x30180202008200201010080204008180a0d0081002060180c0439,0x2100c0c0c010b40e010200408020183c0204008180202008200205,0x100a04])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid027 : Valid state027 :=
  segments_valid lookup groups027 valid026 (by decide +kernel)

private def state028 : State := ⟨52537777557040,105075554662325,52537777201069,(52537777201064,52537777201069) :: state027.records⟩
private def groups028 : List Segment := [
  .small (shortSteps [0x80b018041a04008100206018180604010040801038240601]),
  .large 8686 [4231] [1264,3580],
  .small (shortSteps [0x2a02]),
  .large 1578 [455,1222,2290] [2424,3102],
  .small (shortSteps [0x8243201020040814008100206018240c0c008080202020080202,0x40603]),
  .large 26268888495057 [4232] [4233],
  .small (shortSteps [0x810063a0580404010400402025b82c0202008200201010080a10,0x8080208020080a07020180605008140a0102a440202008040e01,0xa0103004040104004040f]),
  .large 353548 [4256] [1999,3405],
  .small (shortSteps [0x207]),
  .large 425 [64,169,432,1750] [196,3904],
  .small (shortSteps [0x401]),
  .large 755 [324,1814,2119] [4257],
  .small (shortSteps [0x8100206018143801030041405]),
  .large 517 [1087,3684] [866,3723],
  .small (shortSteps [0x20340c04018040805008180608])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid028 : Valid state028 :=
  segments_valid lookup groups028 valid027 (by decide +kernel)

private def state029 : State := ⟨52537777566390,105075554679785,52537777201069,state028.records⟩
private def groups029 : List Segment := [
  .small (shortSteps [0x1c8380206008085e01160040801010341201020040406200100401,0x40c010201016140301c0206008100a07010400413048140201]),
  .large 277 [103,3956] [89,2052,2340],
  .small (shortSteps [0x8100205]),
  .large 1142 [2450,3189] [211,3898],
  .small (shortSteps [0x28040206010240211008080202008180204028106a080100c1204,0x8100a050100c026a0080c08140203802060081002010181c0c0c,0x8180204018202601020040c05068040801038a00201]),
  .large 1350 [891,3720] [209,1425,2545],
  .small (shortSteps [0xa01020040c06]),
  .large 3565 [4258] [634,1450,2154],
  .small (shortSteps [0x202008080a01008040402]),
  .large 2027 [175,914,2833] [549,563,2716],
  .small (shortSteps [0x8082001])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid029 : Valid state029 :=
  segments_valid lookup groups029 valid028 (by decide +kernel)

private def state030 : State := ⟨52537777600179,105075554861111,52537777201069,state029.records⟩
private def groups030 : List Segment := [
  .small (shortSteps [0x8180204020080201020f00202008080603008042c01030040805,0x30041401118043a0304004020f0100c0a1600808020800820060c,0x1]),
  .large 21493 [1893,3447] [4259],
  .small (shortSteps [0x140204008180607040040801090100a02]),
  .large 11268 [951,1689,1743] [2775,2941],
  .small (shortSteps [0xd00404010100c8403028240801030040e09030083e09008100201,0x303002040081806090183c02020082002060280c1206008050808,0x80c0601020040a01058040c01020140417018044c03018145e02,0x805008180603])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid030 : Valid state030 :=
  segments_valid lookup groups030 valid029 (by decide +kernel)

private def state031 : State := ⟨105075554875980,210151109751975,105075554867317,(105075554867312,105075554867317) :: state030.records⟩
private def groups031 : List Segment := [
  .small (shortSteps [0x48040a010081804070400404010400402040281c0603008080801,0x28a8040f040040801038140228068040401040040a02]),
  .large 720 [4260] [83,256,3253],
  .small (shortSteps [0x3030201204018041001028042201030040812]),
  .large 52537777266069 [4261] [4262],
  .small (shortSteps [0x8180822]),
  .large 307 [47,4062] [52,4057],
  .small (shortSteps [0x10041001008080a27008080207038040801028040202008102403,0x1028040c01]),
  .large 884 [273,412,3070] [4281],
  .small (shortSteps [0x202008200204188040c010501402081e80c0201020140209]),
  .large 1218 [471,1000,2691] [357,1503,2505],
  .small (shortSteps [0x2038048c01004020402804180103004080410014040b]),
  .large 5643 [923,3779] [4282],
  .small (shortSteps [0x203])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid031 : Valid state031 :=
  segments_valid lookup groups031 valid030 (by decide +kernel)

private def state032 : State := ⟨105075555642021,210151110341021,105075554867317,state031.records⟩
private def groups032 : List Segment := [
  .small (shortSteps [0x10040210008080208008040805008101c010100c0204]),
  .large 637916 [4283] [2174,3420],
  .small (shortSteps [0x2010100206008140a03018185e070180c0c02]),
  .large 359 [41,4071] [70,1313,2963],
  .small (shortSteps [0x8]),
  .large 117315 [4284] [1876,3543],
  .small (shortSteps [0x18040204008140a070600c1e010e81802050080dfc01010040e19,0x3d018540401]),
  .large 1102 [136,520,3136] [4285],
  .small (shortSteps [0x38040201010441001018380c660293c4004008100206018180601,0x10340201]),
  .large 7962 [1667,3603] [605,1093,2583],
  .small (shortSteps [0x81002060181410083f004a605038040c01010080204008180603,0x82406030082c0202008200206048080c0c008040619])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid032 : Valid state032 :=
  segments_valid lookup groups032 valid031 (by decide +kernel)

private def state033 : State := ⟨105075555877006,210151110501707,105075554867317,state032.records⟩
private def groups033 : List Segment := [
  .small (shortSteps [0x180c7e01010041001008100c060080802080080c5802]),
  .large 229825 [4286] [1879,3541],
  .small (shortSteps [0x85c04ff038040401040102801030040805048040208008140804,0x8200205090040c01020140e02078f408200c0040807008080208,0x180c06030089812010100408030c8041606030082005030040202,0x40040a04028301401440040c01020140a20030040c01020140206,0x40401040040201018040801008140202008080c03168080201]),
  .large 3884 [1292,3704] [359,1154,2672],
  .small (shortSteps [0x180202])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid033 : Valid state033 :=
  segments_valid lookup groups033 valid032 (by decide +kernel)

private def state034 : State := ⟨105075556344215,210151110979607,105075554867317,state033.records⟩
private def groups034 : List Segment := [
  .small (shortSteps [0x18540206008100a01009f40608130300a04010141a01010680e01,0x1c0b402040081806010280c080e0080802040100c02030301c0c06,0xa09030101c02020088cd50480c0601010040401]),
  .large 39874 [2367,3320] [1378,3681],
  .small (shortSteps [0x202006020200c0a07]),
  .large 9550 [1691,3599] [583,3834],
  .small (shortSteps [0x181801030040650058040c01]),
  .large 494 [4287] [159,360,3183],
  .small (shortSteps [0x480201020140e04]),
  .large 764 [1920,3520] [131,997,2960],
  .small (shortSteps [0x4]),
  .large 411338 [4288] [2175,3419],
  .large 1030 [329,3905] [102,4005],
  .small (shortSteps [0x1804160f008080208008040402]),
  .large 2728 [952,3772] [426,3886],
  .small (shortSteps [0x808020800820060e020100401020040c03018040c01020140e02,0x2700402010a8480681])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid034 : Valid state034 :=
  segments_valid lookup groups034 valid033 (by decide +kernel)

private def state035 : State := ⟨210151116423731,420302232204713,210151115941423,(210151115941418,210151115941423) :: state034.records⟩
private def groups035 : List Segment := [
  .small (shortSteps [0x20040c030180408020080c02010080c0206018204818008040204,0x82808008100206020101401]),
  .large 481 [147,3983] [2776,3056],
  .small (shortSteps [0x400406040a8040208010040c012680408070c88c0201008041005,0x8200201020140205008040402068040402008180608180040601,0x441a11008100808008080208008040801020040c03]),
  .large 1623085 [2726,3083] [4289],
  .small (shortSteps [0x280202008200201020140e01]),
  .large 2261 [544,3844] [776,1416,2294],
  .small (shortSteps [0xa]),
  .large 105075557970704 [4290] [4291],
  .small (shortSteps [0x80202]),
  .large 482051 [2077,3534] [4309],
  .small (shortSteps [0xc034d00408010100404060900404010400402040280c041f])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid035 : Valid state035 :=
  segments_valid lookup groups035 valid034 (by decide +kernel)

private def state036 : State := ⟨210151117533509,420302235067031,210151115941423,state035.records⟩
private def groups036 : List Segment := [
  .small (shortSteps [0x6]),
  .large 5058 [987,3810] [391,3940],
  .small (shortSteps [0x18020502834040a]),
  .large 2476 [1798,3642] [441,3929],
  .small (shortSteps [0x2824080220004200d0080c1c0101004100205004020a0180c8402,0x30040802050040401010142601010041003010240408008180204,0x180404022b8340a0101058020400818060300818020a00819ae01,0xa01]),
  .large 1095692 [2803,3120] [2623,3252],
  .small (shortSteps [0x8100e030a8101001008040208008040407188700401008080404,0x6010300c0208]),
  .large 5432 [4310] [529,894,2831],
  .small (shortSteps [0x5008200105004080e09004040100804080202808160101004020d,0x183c0201])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid036 : Valid state036 :=
  segments_valid lookup groups036 valid035 (by decide +kernel)

private def state037 : State := ⟨210151117541920,420302235083855,210151115941423,state036.records⟩
private def groups037 : List Segment := [
  .small (shortSteps [0x40401220180204008180609011a80202008200203010040801]),
  .large 1036 [923,3825] [124,1708,2784],
  .small (shortSteps [0x40181c4c031b024100c]),
  .large 962 [1248,3769] [94,95,303,2351],
  .small (shortSteps [0x20281c02010080410021400404021a8381c04]),
  .large 329 [41,87,1455,1784] [2487,3333],
  .small (shortSteps [0x8180205018680404028946001018080401030280e040180c0c05,0x1030040812]),
  .large 1164 [2591,3274] [585,3902],
  .small (shortSteps [0x701402010e0b806010280c12010100410010507c0615028040e0b,0x81802040600404010100c0a2e008080208008040423048040401,0x40a0102038020102014022a]),
  .large 3718 [721,1465,2454] [2420,3390],
  .small (shortSteps [0xa01])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid037 : Valid state037 :=
  segments_valid lookup groups037 valid036 (by decide +kernel)

private def state038 : State := ⟨420302235237063,840604470271331,420302235084289,(420302235084284,420302235084289) :: state037.records⟩
private def groups038 : List Segment := [
  .small (shortSteps [0x20340202008080406080081e01028040c030180c2a01010041001,0x101005008040c01020140e02010200440008100204130140201]),
  .large 210151117542069 [4311] [4312],
  .large 265 [1506,3770] [39,4149],
  .small (shortSteps [0x20e0060900a6c0206008100a01050080206008100a07020040e02,0x7804020500829440103004080500818020200808040a008101a0c,0x8040203028080a01010041001018080204008180607018040803,0x4a02008100206018041001028041601010041001041148e01]),
  .large 151639 [2770,3243] [1749,3713]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid038 : Valid state038 :=
  segments_valid lookup groups038 valid037 (by decide +kernel)

private def state039 : State := ⟨420302236119413,840604470954997,420302235084289,state038.records⟩
private def groups039 : List Segment := [
  .small (shortSteps [0x48600603058080a060900402010a810020a0380c0204028102a02,0x3]),
  .large 308 [4323] [40,1323,3258],
  .small (shortSteps [0x80402080080c6a09008100202020181801010080206018081a04,0x10010100410010089c0e01]),
  .large 397 [50,4139] [514,3962],
  .small (shortSteps [0x240e01028082001030040805008180601040040201]),
  .large 13917 [1247,3817] [4324],
  .small (shortSteps [0x8080202030101c01088040801030080618]),
  .large 1893 [179,417,3324] [4325],
  .small (shortSteps [0x1001020040603008080208008240204]),
  .large 864278 [4326] [2301,3533],
  .small (shortSteps [0x8100206038180a01020040c050c8040401040040204028040605]),
  .large 825 [675,3932] [2756,3254],
  .small (shortSteps [0x202018600202])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid039 : Valid state039 :=
  segments_valid lookup groups039 valid038 (by decide +kernel)

private def state040 : State := ⟨420302236126359,840604471008311,420302235084289,state039.records⟩
private def groups040 : List Segment := [
  .small (shortSteps [0x10041440008100208020040c010201402060180c040a008100206,0x8080208008241c010300c3406008100206018041001028041601,0x340844]),
  .large 3825 [2719,3271] [1485,3774],
  .small (shortSteps [0x8042e01020040c020801816060c8040c0102008085c010082402,0x8041601020040c030181004010200402040081c7606030180204,0xa808010500c02060204c0c8f]),
  .large 1226 [433,3985] [394,3992],
  .small (shortSteps [0x41c0080802011914c0801008085001030040805038080804]),
  .large 620 [637,3939] [147,1946,2728],
  .small (shortSteps [0x4028040c0c018540203])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid040 : Valid state040 :=
  segments_valid lookup groups040 valid039 (by decide +kernel)

private def state041 : State := ⟨840604471471625,1681208942943217,840604471470607,(840604471470602,840604471470607) :: state040.records⟩
private def groups041 : List Segment := [
  .small (shortSteps [0xc03018040c047b8040c01008281805008080202008100401]),
  .large 524987 [2198,3572] [4327],
  .small (shortSteps [0x20600818024d0086c0206008140410]),
  .large 1163 [162,4056] [4328],
  .small (shortSteps [0x8080202028040201010080407018041a04008100206018181219,0x505002050080802020302c1a05148380206008280408048081803,0x1006211e0040401040040a01018040205098040801]),
  .large 420302234817179 [4329] [4330],
  .small (shortSteps [0x8180601020101c04010040c0b02b646c01030040805008101a0a,0x281c0202]),
  .large 581 [221,909,3220] [4346],
  .small (shortSteps [0x2050040401040082c01])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid041 : Valid state041 :=
  segments_valid lookup groups041 valid040 (by decide +kernel)

private def state042 : State := ⟨840604476366519,1681208952717521,840604471470607,state041.records⟩
private def groups042 : List Segment := [
  .small (shortSteps [0x205008040203]),
  .large 343 [48,874,3466] [4347],
  .small (shortSteps [0x35008080208008040805008149e0400a981205]),
  .large 4876384 [2849,3269] [4348],
  .large 4095 [2248,3627] [771,3973],
  .small (shortSteps [0x5808240a]),
  .large 666 [217,4074] [345,4035],
  .small (shortSteps [0x80408010200408080081808a30080802020281c0204008100401,0x4041c008080208]),
  .large 11343 [2451,3544] [734,3977],
  .small (shortSteps [0x8100a02178141a010100c2e170400c0e02008082005030180c02,0x814026b008180204028040609008180204028040c030505c0206,0xb0080a008088201]),
  .large 646 [115,4123] [4349],
  .small (shortSteps [0x28282c41008080205020040805008105c08040040401040040a01,0x4])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid042 : Valid state042 :=
  segments_valid lookup groups042 valid041 (by decide +kernel)

private def state043 : State := ⟨840604476456540,1681208952786645,840604471470607,state042.records⟩
private def groups043 : List Segment := [
  .small (shortSteps [0x300414020200c14050080c0237028040c030180c06021a0040c01,0x20080206008080e07030040c01020140405008080208008082a01,0x9600e04010040801030082004008040c090d8040c01020140604,0xd018041012008080202]),
  .large 88236 [1579,3803] [4350],
  .small (shortSteps [0x40401010080607008100206018040405]),
  .large 349 [41,4166] [2399,3566],
  .small (shortSteps [0x480402c4018041001020040204008180a01031f80203008041208,0x40401010180c050080c2a01020040c03]),
  .large 329 [317,2255,2474] [136,2165,2742],
  .small (shortSteps [0x206008d40206])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid043 : Valid state043 :=
  segments_valid lookup groups043 valid042 (by decide +kernel)

private def state044 : State := ⟨840604476462433,1681208952793631,840604471470607,state043.records⟩
private def groups044 : List Segment := [
  .small (shortSteps [0x8040432008180204020200202008200211008080201068040601,0x102cf047018041001018500206008181401010040816008080208]),
  .large 3908 [2049,3680] [291,1977,2675],
  .small (shortSteps [0x81402010201402020200c06037380c6606008140206028100404,0x1830010300414161c0082e05028dc5207008440204008180603]),
  .large 340 [706,3980] [83,1794,3050],
  .small (shortSteps [0x880820030300c0a0100810040503004020a0180c2401020040201,0x6406db0380c38070508c26030185402020f0040c01020140e01])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid044 : Valid state044 :=
  segments_valid lookup groups044 valid043 (by decide +kernel)

private def state045 : State := ⟨840604476648035,1681208953296067,840604471470607,state044.records⟩
private def groups045 : List Segment := [
  .small (shortSteps [0x402]),
  .large 3570 [2516,3498] [290,4055],
  .small (shortSteps [0x40144a010300408050080802070302008070080c0202]),
  .large 180276 [4351] [2222,3639],
  .small (shortSteps [0x280406090104002020080802060081006155e8240202008040204,0x8180204028101201030040805008040a022c03002010080c0a01,0x202260040e0a]),
  .large 546 [77,449,659,1940] [4352],
  .small (shortSteps [0x80408011a8140603058080a040180408010300c023201040020a,0x81806021e8040c01020140a08008080801020040601008180609,0x5008d824010300408030a9500c01028040601])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid045 : Valid state045 :=
  segments_valid lookup groups045 valid044 (by decide +kernel)

private def state046 : State := ⟨840604477497403,1681208954994563,840604471470607,state045.records⟩
private def groups046 : List Segment := [
  .small (shortSteps [0x1a0040c010201402083b0040401010104001008301c14028781801,0x1820040104a140206008100a09008040201018540202008080605,0x10041203018140206008140833028040c0102014140f008100206]),
  .large 266 [4353] [131,4116],
  .small (shortSteps [0x8180609031e002040081806090280402040081802041b8040401,0x482830010300414032a83804060704406050380c1e035700c0204,0x1401010041001008080405]),
  .large 1981 [334,499,3276] [787,3960],
  .small (shortSteps [0x18040a01]),
  .large 845450 [2514,3499] [4354],
  .small (shortSteps [0x11a01b018040a01])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid046 : Valid state046 :=
  segments_valid lookup groups046 valid045 (by decide +kernel)

private def state047 : State := ⟨840604482130403,1681208964260677,840604471470607,state046.records⟩
private def groups047 : List Segment := [
  .small (shortSteps [0x4]),
  .large 266 [337,4037] [36,470,1403,1641],
  .small (shortSteps [0x204008180607]),
  .large 567 [71,4147] [232,4069],
  .small (shortSteps [0x40401010180c0e050040c02]),
  .large 2395 [305,4042] [4355],
  .small (shortSteps [0x1020040c030180c06010b8040c01020140e05]),
  .large 4616067 [2840,3278] [4356],
  .small (shortSteps [0x180c020a040100206008100a0702008020602ab804040207006d0,0x10100412050600404010400c1803008180823040101001]),
  .large 10274 [4357] [1159,1779,2321],
  .small (shortSteps [0x50040401040040202]),
  .large 2294 [4358] [548,576,3157],
  .small (shortSteps [0x18180206008100a010081002052502c0202008081c0a008080202,0x702c1030008101802008140201080040401040040602008100203,0xa15])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid047 : Valid state047 :=
  segments_valid lookup groups047 valid046 (by decide +kernel)

private def state048 : State := ⟨840604482151217,1681208964278605,840604471470607,state047.records⟩
private def groups048 : List Segment := [
  .small (shortSteps [0x6804041a038040801018190e05128040401040040204028040802,0x680404010302004031880c10cd008100e020801402060180c0614,0x680404010101416011280c1205]),
  .large 1492 [422,1710,2763] [4359],
  .small (shortSteps [0x200343409008180204028041e15008080202008180204010800401,0x18041001040184e01030040c19058f04ed70400408010300c1202,0x70040401040040402098040c01020140206]),
  .large 17702 [4360] [942,1106,2807],
  .small (shortSteps [0x812020d00c010100404020500408010300c1202])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid048 : Valid state048 :=
  segments_valid lookup groups048 valid047 (by decide +kernel)

private def state049 : State := ⟨1681208964287313,3362417928574615,1681208964285997,(1681208964285992,1681208964285997) :: state048.records⟩
private def groups049 : List Segment := [
  .small (shortSteps [0x10100410010080406050080d3e01030040805008040409]),
  .large 1717 [402,4023] [2216,3641],
  .small (shortSteps [0x20380206008100a010300c02080082018010087c18040a0040a05,0x8180609018540206008100a0701824020503010040101004080a,0x201028040805]),
  .large 499 [154,1373,3112] [2157,3655],
  .small (shortSteps [0x2040081806060d8040462]),
  .large 409 [50,669,3513] [258,4066],
  .small (shortSteps [0x5]),
  .large 1501 [168,305,715,1768] [4361],
  .small (shortSteps [0x60300408010300c0a040098408031500c020a]),
  .large 840604482129795 [4362] [4363],
  .large 351 [1459,3893] [124,151,3674],
  .large 664 [1224,3937] [85,4161],
  .small (shortSteps [0x100404010280402040280ce609008040201010181e03030201402,0x1401010041001008089401])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid049 : Valid state049 :=
  segments_valid lookup groups049 valid048 (by decide +kernel)

private def state050 : State := ⟨1681208964623370,3362417928898061,1681208964285997,state049.records⟩
private def groups050 : List Segment := [
  .small (shortSteps [0x105034020600810081e010041011]),
  .large 1395 [386,4073] [820,4003],
  .small (shortSteps [0x101824030401c1402018240c0c008080202008043e09008100203,0xc0204008180601]),
  .large 20376 [1420,3901] [1783,1792,2016],
  .small (shortSteps [0x6]),
  .large 26365 [4380] [1094,3957],
  .small (shortSteps [0x28a802060081c1e0103004080500808080b0100408050380c0602,0x14c8030181c0406098140c01]),
  .large 22698 [1583,3863] [1348,1656,2458],
  .small (shortSteps [0x40a01]),
  .large 537 [4381] [71,4167],
  .small (shortSteps [0x2]),
  .large 6823 [562,4036] [2482,3593],
  .small (shortSteps [0x40040802008100211030042e01030040812008040a01020101005,0x28040203018342c01030040c0d0101c0205018546002008281604,0x6008180204]),
  .large 256957 [1914,3783] [4382]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid050 : Valid state050 :=
  segments_valid lookup groups050 valid049 (by decide +kernel)

private def state051 : State := ⟨3362417929049532,6724835857915631,3362417928898099,(3362417928898094,3362417928898099) :: state050.records⟩
private def groups051 : List Segment := [
  .small (shortSteps [0x40081405]),
  .large 1681208964274699 [4383] [4384],
  .small (shortSteps [0x200c10091782c0a010483c0214]),
  .large 5191 [875,1699,2794] [4396],
  .small (shortSteps [0x6804060200810022a008141801]),
  .large 595 [2270,3738] [195,4153],
  .small (shortSteps [0x4004141810828020200808080200810180d008040804040040401,0x40401]),
  .large 3090 [735,4059] [657,1536,2949],
  .small (shortSteps [0xb]),
  .large 125120 [1672,3896] [4397],
  .small (shortSteps [0xa80408010300c02020081c02030081002054e8040c01020140205,0x206008100a04]),
  .large 604 [473,4106] [105,4175],
  .small (shortSteps [0xc0a07012ac0e03038080603530800206008280424]),
  .large 15262 [821,4038] [4398],
  .small (shortSteps [0x300414010281806030280402040081806060603c020600810083d,0x1010040401]),
  .large 268 [4399] [61,4198],
  .small (shortSteps [0x2602])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid051 : Valid state051 :=
  segments_valid lookup groups051 valid050 (by decide +kernel)

private def state052 : State := ⟨3362417930639027,6724835859150559,3362417928898099,state051.records⟩
private def groups052 : List Segment := [
  .small (shortSteps [0x141a05]),
  .large 4412 [2687,3564] [740,4058],
  .small (shortSteps [0x2004]),
  .large 273419 [1861,3842] [4400],
  .small (shortSteps [0x1020040c030480c1203]),
  .large 717 [89,234,1185,2185] [1306,3979],
  .small (shortSteps [0x20260101004100100810040a010400401]),
  .large 6814 [694,2376,2425] [2423,3685],
  .small (shortSteps [0x82c020200808240c0081802040281c0401018113c31148040a05,0x500c0206008100403038480204008040a0301808080103804182d,0x801]),
  .large 3748 [870,4031] [297,4134],
  .small (shortSteps [0x20503018082e]),
  .large 1314 [4401] [182,4156],
  .small (shortSteps [0x3038680c42]),
  .large 1297549 [2416,3688] [4402],
  .small (shortSteps [0x201030040804038040609010500405]),
  .large 498 [77,197,3758] [4403],
  .small (shortSteps [0x300c06020b00404030081802040281802010100404060900c1006,0x8180201018040801])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid052 : Valid state052 :=
  segments_valid lookup groups052 valid051 (by decide +kernel)

private def state053 : State := ⟨6724835864102719,13449671723836961,6724835860825963,(6724835860825958,6724835860825963) :: state052.records⟩
private def groups053 : List Segment := [
  .small (shortSteps [0x780408010300c0a030181002040081010010300408050481002ef,0x281c0410008100206018140204010040c080f8140206008100a0a,0x8180204]),
  .large 1448101 [2511,3649] [2549,3638],
  .small (shortSteps [0x8180204028040e04]),
  .large 3362417928738321 [4404] [4405],
  .small (shortSteps [0x40040a05038044601030041405078100204008180603010880202,0x1008080404040040401]),
  .large 3275851 [2579,3686] [4407],
  .small (shortSteps [0x80802020287c04100100410050101406c4020380c05060140a08,0x20200810160b]),
  .large 275 [37,934,3698] [4408],
  .small (shortSteps [0x8008201e01030040805018280206008100a02])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid053 : Valid state053 :=
  segments_valid lookup groups053 valid052 (by decide +kernel)

private def state054 : State := ⟨13449671723984873,26899343447785495,13449671723839723,(13449671723839718,13449671723839723) :: state053.records⟩
private def groups054 : List Segment := [
  .small (shortSteps [0x818020a0307802020080808010380408010300c06021a0040401,0x6008080201029280802010100206008141606]),
  .large 1142 [1054,4054] [225,373,3640],
  .small (shortSteps [0x8180204028040a010180c0c060081002060180410030b8900804]),
  .large 6724835859735441 [4409] [4410],
  .small (shortSteps [0x4070040a01008081c09048040a040580c0202]),
  .large 6708 [2845,3615] [983,2386,2573],
  .small (shortSteps [0x40205020040204008180609030480206008100808]),
  .large 138097 [1707,3993] [4415],
  .small (shortSteps [0x18040401040040202028240202010b41401010041001010240403,0x180206008100a01010280206008100a04])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid054 : Valid state054 :=
  segments_valid lookup groups054 valid053 (by decide +kernel)

private def state055 : State := ⟨13449671723990113,26899343447863975,13449671723839723,state054.records⟩
private def groups055 : List Segment := [
  .small (shortSteps [0x1004100102808060102008060900808060101808020b008080214,0x8180204030180c01030040613008180204028040c07058144a01,0x500c0c15008080208008042c010300408050080c120103010263c,0x18040c01020140205128040c010201402020200404010400c4202,0x1d0140c01008080208008103e01020040c030202c0605020040201]),
  .large 4197 [1013,1987,2820] [4416],
  .small (shortSteps [0x500202008200205011405803110501e01030041213010044205])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid055 : Valid state055 :=
  segments_valid lookup groups055 valid054 (by decide +kernel)

private def state056 : State := ⟨13449671723991383,26899343447867515,13449671723839723,state055.records⟩
private def groups056 : List Segment := [
  .small (shortSteps [0x48080c040189c042e0081002040b028020201824140501810061e,0x18100204008180601040084401020040c01010041001008100a04,0x1004040a0081802040284c02010500c12010180c020a0201c0205,0x1280408010300c0401030200803023bc0603008100401020040201,0x400d6e0102004100d018080601011000202008200201020201405,0x8080207008140201020040c03018040a01008180456060040401])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid056 : Valid state056 :=
  segments_valid lookup groups056 valid055 (by decide +kernel)

private def state057 : State := ⟨13449671724556890,26899343449068645,13449671723839723,state056.records⟩
private def groups057 : List Segment := [
  .small (shortSteps [0x6804060e]),
  .large 2828 [257,1932,3187] [1426,2252,2445],
  .small (shortSteps [0x20140e0502808022e1304402050f0040401048bc0202008200606,0x40040c01]),
  .large 525544 [2836,3623] [2438,3790],
  .small (shortSteps [0x30040805028200206008100a0905128060d030480206008100a01,0x81802040282408420600c3603018180206010201a01]),
  .large 1544 [3160,3374] [440,485,1177,1729],
  .small (shortSteps [0x40c0104810680b008140404011a804160083c0401008080404]),
  .large 11914 [3035,3492] [759,4135],
  .small (shortSteps [0x408010480c0203018041408]),
  .large 21530 [1351,2226,2501] [936,4117],
  .small (shortSteps [0x50b8200202008080a11]),
  .large 1035 [168,768,3636] [4417],
  .small (shortSteps [0x40808008180204028040404050280202008180606])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid057 : Valid state057 :=
  segments_valid lookup groups057 valid056 (by decide +kernel)

private def state058 : State := ⟨13449671784312000,26899343489098835,13449671723839723,state057.records⟩
private def groups058 : List Segment := [
  .small (shortSteps [0x506c3002030100603028340878089bc0206008040c020901c0204,0xe01058040c01020140403010040401040040203]),
  .large 59747103 [4418] [3074,3452],
  .small (shortSteps [0x1020040c03008080206008100a010300c1202]),
  .large 276 [249,4189] [48,4266],
  .small (shortSteps [0x182406090080802080081424010e8040c01008200e01010040406,0xd008080202]),
  .large 5661 [1723,3990] [1764,3984],
  .small (shortSteps [0x280c1c02028800a010100410031f80408010300c060c008100202,0x2004020c0b0081a01008100601118040a030a0040a040a8040801,0x2]),
  .large 1040 [4419] [1622,1685,2692],
  .small (shortSteps [0x40c10])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid058 : Valid state058 :=
  segments_valid lookup groups058 valid057 (by decide +kernel)

private def state059 : State := ⟨13449671784415155,26899343489721911,13449671723839723,state058.records⟩
private def groups059 : List Segment := [
  .small (shortSteps [0x40047401080200206008100c580101820020400c0e01030040805,0x38040c01050080203010100206008100a033e0040401]),
  .large 681 [1624,4001] [107,187,467,2875],
  .small (shortSteps [0x400408010300c0602]),
  .large 318 [2568,3747] [37,897,3762],
  .small (shortSteps [0x20280401008100a010282414030106c1401010041001050640203,0x7c1602]),
  .large 978 [2509,3768] [140,497,3715],
  .small (shortSteps [0x8040601050095c010100410010381004072e80c1a20]),
  .large 17038 [2709,3682] [2234,3862],
  .small (shortSteps [0x408010300c12090480c0a0c]),
  .large 81177 [1720,3991] [3100,3438],
  .small (shortSteps [0x1020040c01088040601008180205008180207]),
  .large 1770 [317,4178] [199,4195],
  .small (shortSteps [0x280204008180603008040a05])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid059 : Valid state059 :=
  segments_valid lookup groups059 valid058 (by decide +kernel)

private def state060 : State := ⟨13449671784455081,26899343489865067,13449671723839723,state059.records⟩
private def groups060 : List Segment := [
  .small (shortSteps [0x5a0404008080e0080802090a00404060081406090083c2802]),
  .large 343 [4420] [67,630,3757],
  .small (shortSteps [0x118040e0930804040104004064a008080208010580206008100a07,0x11300202018141a030d8046403028280606098140206008100a08,0x8080201008182c720100c06030480408010300c0238018040207,0x102004021706008047400835040311ab00c09018040a2a]),
  .large 34651 [1837,3959] [4421],
  .small (shortSteps [0x408010300c1205]),
  .large 3194 [4422] [445,2477,2747],
  .small (shortSteps [0x408060511c0801020040c03008200203070040401])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid060 : Valid state060 :=
  segments_valid lookup groups060 valid059 (by decide +kernel)

private def state061 : State := ⟨13449671784469144,26899343489875097,13449671723839723,state060.records⟩
private def groups061 : List Segment := [
  .small (shortSteps [0x5008080208]),
  .large 936 [91,560,3740] [4423],
  .small (shortSteps [0x3030020200820040c5f0040c01020140c13008100206018041c01,0x23b00262081242003018040401040040215038041208008080208,0x601010041001010081801]),
  .large 10089 [3219,3325] [594,1096,3342],
  .small (shortSteps [0x81802040081002020200404010b8400409030180c06]),
  .large 422 [110,2281,3158] [75,395,3794],
  .small (shortSteps [0x400404010400438050700c0202018cc02020080802030a0040401,0x8100206018481c01010040406058cc4201010400206008100402,0x206]),
  .large 1147 [243,2540,2837] [4424],
  .small (shortSteps [0x10022a0112c0205])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid061 : Valid state061 :=
  segments_valid lookup groups061 valid060 (by decide +kernel)

private def state062 : State := ⟨13449671922452672,26899343609704511,13449671723839723,state061.records⟩
private def groups062 : List Segment := [
  .small (shortSteps [0x104002040081806090300408010300c060201015dc080a8140201,0x186c05038142602008281407]),
  .large 958 [4425] [243,1500,3367],
  .small (shortSteps [0x1202]),
  .large 1572260 [2585,3742] [4426],
  .small (shortSteps [0x818045e0101412030280404010101c2201010040402050140201,0x2020080802060080c2603122640204]),
  .large 1006 [2657,3707] [148,1390,3486],
  .small (shortSteps [0x28083010009c40a2c0280c08ad00808020a]),
  .large 492 [82,2229,3233] [4427],
  .small (shortSteps [0xa0701028020a0680c120b0080c1201]),
  .large 136407133 [3230,3312] [4428],
  .small (shortSteps [0x101c020108004040104010280103004140100828cc01020040c05,0x425008080202010400c03])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid062 : Valid state062 :=
  segments_valid lookup groups062 valid061 (by decide +kernel)

private def state063 : State := ⟨26899343609895273,53798687219788743,26899343609892823,(26899343609892818,26899343609892823) :: state062.records⟩
private def groups063 : List Segment := [
  .small (shortSteps [0x102014e806060100403]),
  .large 1227 [131,4220] [2026,3912],
  .small (shortSteps [0x100404240081002060080402090184c0401568040401040040a03,0x3018240c020e0020600840020200820042c018580e01010040401,0x40801]),
  .large 313 [43,425,1228,2527] [1139,1638,2944],
  .small (shortSteps [0x408010300c044107014461a008080201]),
  .large 183905 [1866,3953] [2856,3606],
  .small (shortSteps [0x38100a01020040c010100404d2008180204010201c01]),
  .large 41801 [1375,4039] [4429],
  .small (shortSteps [0x603]),
  .large 13449671687211780 [4430] [4431],
  .small (shortSteps [0x23f80202]),
  .large 886 [2981,3594] [107,4251],
  .small (shortSteps [0x8100a0101010060a0d0240a11040040801030040602200580802,0x1010041001]),
  .large 1054 [3191,3445] [161,4236],
  .small (shortSteps [0x80208058180c02])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid063 : Valid state063 :=
  segments_valid lookup groups063 valid062 (by decide +kernel)

private def state064 : State := ⟨53798687234037480,107597374468074965,53798687219791567,(53798687219791562,53798687219791567) :: state063.records⟩
private def groups064 : List Segment := [
  .small (shortSteps [0x40440202008080803008100201]),
  .large 446 [365,4193] [1171,4122],
  .small (shortSteps [0x20e]),
  .large 26899343609895783 [4432] [4433],
  .small (shortSteps [0x810080800808020800804040405004040104004020216024040a,0x18041c06012400803018101001020040e12058040401012d00206]),
  .large 14240981 [3025,3648] [4434],
  .small (shortSteps [0x100c02062d0040201008040e020b0145601]),
  .large 3642 [2148,3986] [723,4185],
  .small (shortSteps [0x281c0a0d008100203030380205008480202108140206008080202,0x58040a010300408050102c0455018040c01020140e01058040204,0x242028640202010040408040089825])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid064 : Valid state064 :=
  segments_valid lookup groups064 valid063 (by decide +kernel)

private def state065 : State := ⟨53798687234061331,107597374468122665,53798687219791567,state064.records⟩
private def groups065 : List Segment := [
  .small (shortSteps [0x8040804008401205]),
  .large 2683 [274,1168,3616] [4435],
  .small (shortSteps [0x20040e02020040c01020140205]),
  .large 11376 [4436] [1263,1575,3137],
  .small (shortSteps [0x70040801030042202050040401040040202068340203010041c09,0x30040805018280206008100a01022880401008100a01030040401,0x80c1201008280a01030040401010101c0102804ee01010040401,0x11407801010380e07030040a0404814061b008180204021580204,0x40801028040c01010041001]),
  .large 882 [142,4269] [269,2352,3162],
  .large 7368 [3155,3551] [1021,1257,3334],
  .small (shortSteps [0x8180204018542401010040406]),
  .large 464 [1519,4109] [164,4263]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid065 : Valid state065 :=
  segments_valid lookup groups065 valid064 (by decide +kernel)

private def state066 : State := ⟨53798687234096675,107597374468193365,53798687219791567,state065.records⟩
private def groups066 : List Segment := [
  .small (shortSteps [0xc02d70900c3a0a008080208008140203]),
  .large 966 [289,4235] [492,2390,3026],
  .small (shortSteps [0x10100410052e8280202008200202]),
  .large 30627 [1566,4103] [4437],
  .small (shortSteps [0x100404044300412020085c020200820020101038320406804140a,0x201402020380c080a0200416010300408050480402010080c2a01,0x20080202008200422018080202050040c01]),
  .large 451 [62,685,1618,2323] [4438],
  .small (shortSteps [0x100406a10600404010400408ac02004080502024020101008020a,0x180c0208010040c030180808010281414c0048183c01]),
  .large 1689 [536,4200] [4439],
  .small (shortSteps [0x8100203])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid066 : Valid state066 :=
  segments_valid lookup groups066 valid065 (by decide +kernel)

private def state067 : State := ⟨53798687234673532,107597374469347027,53798687219791567,state066.records⟩
private def groups067 : List Segment := [
  .small (shortSteps [0x5c0101004040c]),
  .large 66390 [4440] [1452,4120],
  .small (shortSteps [0x2402bd01004040200818040c]),
  .large 858 [137,4272] [1090,2275,2863],
  .large 1645 [1676,4076] [871,1343,3353],
  .small (shortSteps [0x808020a]),
  .large 7883 [522,2132,3141] [2934,3697],
  .small (shortSteps [0x40c01020140e020800408010300c0a010200408060e81c0604]),
  .large 14142 [3205,3514] [906,1046,3444],
  .small (shortSteps [0x80408050380c904b010100206008100a0504010063c028040801,0x2008080208]),
  .large 469996 [4441] [2415,3913],
  .small (shortSteps [0xa8040c01020140c0100808020801030080101004060b029fc1203,0x1008040603]),
  .large 9260 [1855,4040] [1115,2544,2628],
  .small (shortSteps [0x240101004080c050040401040040202]),
  .large 2438 [4442] [568,4196],
  .small (shortSteps [0x2110040401]),
  .large 3114 [4443] [374,658,3687],
  .small (shortSteps [0x260a008080208008080601020040603])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid067 : Valid state067 :=
  segments_valid lookup groups067 valid066 (by decide +kernel)

private def state068 : State := ⟨53798687240291420,107597374473102165,53798687219791567,state067.records⟩
private def groups068 : List Segment := [
  .small (shortSteps [0x8180204028281e03010040416008100207]),
  .large 352 [2753,3784] [59,834,3831],
  .small (shortSteps [0x2050020501028061b2400c1202]),
  .large 5211 [896,2504,2773] [1642,4079],
  .small (shortSteps [0x202008200202]),
  .large 625 [81,4299] [4444],
  .large 5610213 [3339,3381] [2668,3807],
  .small (shortSteps [0x8180606070440401028040402008180601040040a01018040208,0x8200c4e0280402010183002030100402060081008080581c0204,0x8180204028040603008080419008080202018080e01020040c03,0xd160801004060301810060b012500c06]),
  .large 426 [1297,4141] [60,660,3876],
  .small (shortSteps [0x208018080201020040c0304810021900808041f])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid068 : Valid state068 :=
  segments_valid lookup groups068 valid067 (by decide +kernel)

private def state069 : State := ⟨53798687243933264,107597374475242855,53798687219791567,state068.records⟩
private def groups069 : List Segment := [
  .small (shortSteps [0x8080a21021680204008180601010100601020140203018040201,0x80806150080802040500408010388c0206008100201018040c03,0x202]),
  .large 3548885 [2566,3861] [4445],
  .small (shortSteps [0x4c2402050040c01020140201]),
  .large 90578 [1508,4111] [1751,2108,2634],
  .small (shortSteps [0x206008240e03050140204008180606]),
  .large 802 [1318,4140] [104,1463,3654],
  .large 456 [4446] [73,175,1192,2893],
  .small (shortSteps [0x104802040081806010400408310600408010300c1411008080204,0x808020a008040801020080601040040407160040c01020140204,0x4010081a0101004069403804120c053100202])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid069 : Valid state069 :=
  segments_valid lookup groups069 valid068 (by decide +kernel)

private def state070 : State := ⟨53798687243937655,107597374475255627,53798687219791567,state069.records⟩
private def groups070 : List Segment := [
  .small (shortSteps [0x810020606048180103010040b0284c042200818020400810020f,0x30040601028143448008180204028040c03050140204008042803,0x3018044001]),
  .large 425 [4447] [60,67,250,3462],
  .small (shortSteps [0x28040820008080202020500202008200201020140e030101c0209,0x4028100204]),
  .large 273 [40,180,2103,2503] [62,2186,3476],
  .small (shortSteps [0x10041001008080405008040c04008080801008202805008140203,0x2014080900818020402804085a0100c101900818020a01030a401,0x3078040c01]),
  .large 2707 [242,309,3819] [1989,2287,2345],
  .small (shortSteps [0x1606048041605])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid070 : Valid state070 :=
  segments_valid lookup groups070 valid069 (by decide +kernel)

private def state071 : State := ⟨53798687243944777,107597374475274769,53798687219791567,state070.records⟩
private def groups071 : List Segment := [
  .small (shortSteps [0x4804d40d0080c1001020041802020180c06028100801020140204,0x3a0f120200202008080612]),
  .large 997 [114,1663,3583] [2602,3837],
  .small (shortSteps [0x818020b]),
  .large 1191 [111,4278] [2850,3732],
  .small (shortSteps [0x8180204028040a10]),
  .large 633 [157,2433,3213] [3337,3384],
  .small (shortSteps [0x60104010c403048040c010201410410081802040280c0803]),
  .large 323 [47,940,1143,2553] [838,4173],
  .small (shortSteps [0x102640]),
  .large 1374 [4448] [172,1116,3676],
  .small (shortSteps [0x400404210081002060180c0405008244a01010041415098190804,0x37800c0a37008040201]),
  .large 483 [60,4306] [693,4187],
  .small (shortSteps [0x2060080430090081002060180c0205030184e03008180207]),
  .large 602 [824,4176] [124,2749,3023],
  .small (shortSteps [0x180201008380601018200408])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid071 : Valid state071 :=
  segments_valid lookup groups071 valid070 (by decide +kernel)

private def state072 : State := ⟨53798687244746537,107597374475822935,53798687219791567,state071.records⟩
private def groups072 : List Segment := [
  .small (shortSteps [0x82c0407018181e01008040206008100a0701010020602014122d,0x80806010081802040281c060f]),
  .large 734 [340,878,1034,2042] [4449],
  .small (shortSteps [0x801020040c0300808180102004040a008140202]),
  .large 782742 [2720,3789] [2238,3964],
  .small (shortSteps [0x8100208]),
  .large 293 [165,836,3737] [472,4215],
  .small (shortSteps [0x1]),
  .large 806 [4450] [114,579,1461,2334],
  .small (shortSteps [0x8042e01020040c030180918020181c1001020040c03038080c0a,0x18780601010081a01028040c047e8040401010040403008040805,0x31f8040401010040c0102014020500808220b008080202]),
  .large 14610 [3099,3591] [1068,4158],
  .small (shortSteps [0x1030040806]),
  .large 1545 [138,4271] [4451],
  .small (shortSteps [0x1030040803])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid072 : Valid state072 :=
  segments_valid lookup groups072 valid071 (by decide +kernel)

private def state073 : State := ⟨53798687244759970,107597374475838095,53798687219791567,state072.records⟩
private def groups073 : List Segment := [
  .small (shortSteps [0x6804040a00818020402804024c0d194040300810280102004040a,0x9004060301018120203010060101004020a028040603008080206,0x3808020103024aa0102804040104004100f0081802040280c0806,0x1020040c03]),
  .large 11553 [956,4164] [4452],
  .small (shortSteps [0xa010180c0202008142a01010041003]),
  .large 299 [50,2738,3192] [44,73,993,3221],
  .small (shortSteps [0xb8040c050088c02020082002010500c8401010501401030040801,0x85c060a]),
  .large 401 [69,334,939,2873] [4453],
  .small (shortSteps [0xc95028040a130081002060181c1002010b00206008100a08])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid073 : Valid state073 :=
  segments_valid lookup groups073 valid072 (by decide +kernel)

private def state074 : State := ⟨53798687253631357,107597374486417513,53798687219791567,state073.records⟩
private def groups074 : List Segment := [
  .small (shortSteps [0x240201]),
  .large 267 [39,1392,3771] [2551,3866],
  .small (shortSteps [0x1030040805048100a232301c0201]),
  .large 8766454 [4454] [2859,3726],
  .small (shortSteps [0x486ccc050304c0807012240201018781801008080208008280e02,0x680408850080802010c8040401040040a0a0100c0202060040801,0x101001010041001019345a01020040240]),
  .large 684 [588,1671,3323] [126,1853,3509],
  .small (shortSteps [0x8040c03008080c420183c0826008100e01010040405008044e02,0x203]),
  .large 101733 [1881,4034] [3256,3468],
  .small (shortSteps [0x8020c00804fc04]),
  .large 636 [3305,3424] [551,4199],
  .small (shortSteps [0x30143c01020040c030080802050080408050080c0a040180c0458,0x981801])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid074 : Valid state074 :=
  segments_valid lookup groups074 valid073 (by decide +kernel)

private def state075 : State := ⟨53798687253632846,107597374486421021,53798687219791567,state074.records⟩
private def groups075 : List Segment := [
  .small (shortSteps [0x814060f0082c180101004020d030600204008180601040040220,0x7202020040208130040401040041009018040406]),
  .large 334 [79,272,3941] [4455],
  .small (shortSteps [0x82002050081816010300408010180402060180c0814008080201,0x10040403008080201050180c040400406010085c0205008100403,0x2020020200821c801008040205048140803018242402020182401,0x8088a052780814010100410010311c0801008600202008200205,0x3008080208])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid075 : Valid state075 :=
  segments_valid lookup groups075 valid074 (by decide +kernel)

private def state076 : State := ⟨53798687256500849,107597374487997073,53798687219791567,state075.records⟩
private def groups076 : List Segment := [
  .small (shortSteps [0x202008200201020043a02050040401040040204028040202]),
  .large 2701127 [2473,3895] [3300,3425],
  .small (shortSteps [0x8040805008040a04010040c010200416060081802040281c1801,0x1601020040241008080208]),
  .large 86317 [4456] [1594,4084],
  .small (shortSteps [0x1030040805008103406]),
  .large 22032 [4457] [1600,1776,2913],
  .small (shortSteps [0x60240207050101c0102004020b00818020402804040f038040801,0x3]),
  .large 15741 [849,4172] [2027,4008],
  .small (shortSteps [0x141201008100a010084404040081002060181c1208]),
  .large 4694 [3350,3363] [345,2777,2792],
  .small (shortSteps [0x10100410052600c0404008140a030200c1202]),
  .large 37316 [4458] [1473,4118],
  .small (shortSteps [0x8080214020380c1201828100d])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid076 : Valid state076 :=
  segments_valid lookup groups076 valid075 (by decide +kernel)

private def state077 : State := ⟨107597374489709479,215194748979416591,107597374489706173,(107597374489706168,107597374489706173) :: state076.records⟩
private def groups077 : List Segment := [
  .large 353 [59,809,1162,2554] [4459],
  .small (shortSteps [0x1]),
  .large 535 [238,4242] [2940,3689],
  .small (shortSteps [0x10800402020082001018080c01020040c03008200205008380201,0x100204008180603]),
  .large 250902 [3335,3385] [1962,4018],
  .small (shortSteps [0xa01010041001028180a03]),
  .large 1558866 [2486,3890] [4460],
  .small (shortSteps [0xc010080a1f009180e01030040801]),
  .large 286 [2074,3998] [414,775,3658],
  .small (shortSteps [0x40c020a8040c01020141208]),
  .large 364 [2371,3928] [66,4303],
  .large 53798687231393627 [4461] [4462],
  .small (shortSteps [0x60040c01020140201030080602030703c010302c0202008200202,0x1010041001008100a01]),
  .large 460 [4467] [62,715,3908],
  .small (shortSteps [0x180a04018040401040040203008140202110100401030040205]),
  .large 761 [305,4255] [1453,4148],
  .small (shortSteps [0x1201010040404070040a01]),
  .large 1780 [194,521,3835] [2578,3909],
  .small (shortSteps [0x405])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid077 : Valid state077 :=
  segments_valid lookup groups077 valid076 (by decide +kernel)

private def state078 : State := ⟨107597374580165674,215194749160315919,107597374489706173,state077.records⟩
private def groups078 : List Segment := [
  .small (shortSteps [0x43001020040c030286c020c150040401]),
  .large 337 [1615,4127] [60,2906,3127],
  .small (shortSteps [0x8040c01020141204008180202]),
  .large 90429890 [3277,3522] [4468],
  .small (shortSteps [0x202008200202]),
  .large 4410 [1174,2521,2759] [804,4201],
  .small (shortSteps [0x8180204020380206008100a01111b80ad9]),
  .large 271 [42,4335] [3351,3453],
  .small (shortSteps [0x801028140e05]),
  .large 4165 [797,2432,2970] [958,4190],
  .small (shortSteps [0x18045e01]),
  .large 13228 [803,4202] [3222,3581],
  .small (shortSteps [0x21700a020305c02a0008040c0102014040b008180204028082e05,0x300408010180402020800c320e030300205020080c01010040406,0x8100206018203201]),
  .large 2563 [739,1767,3327] [4469],
  .small (shortSteps [0x22010300408050300402020080c0216008080208008040612])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid078 : Valid state078 :=
  segments_valid lookup groups078 valid077 (by decide +kernel)

private def state079 : State := ⟨107597374580168430,215194749160321755,107597374489706173,state078.records⟩
private def groups079 : List Segment := [
  .small (shortSteps [0x100410010082808020080802080301818060780c0601040040a01,0x1]),
  .large 563 [64,1385,3782] [205,2003,3463],
  .small (shortSteps [0x50103a0300808020a020142002021bc0206008100a010180c0604,0x280202008180601]),
  .large 841 [159,2642,3156] [1931,2364,2471],
  .small (shortSteps [0x3b400801048240a010300408010d824ce0400829be01030040801,0x28140202008200a010201008010100410010402c2802020040203,0x501816010980404010202802050281c0206018d00801008183802,0x201028040401018480a01010041001])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid079 : Valid state079 :=
  segments_valid lookup groups079 valid078 (by decide +kernel)

private def state080 : State := ⟨107597374580176343,215194749160336687,107597374489706173,state079.records⟩
private def groups080 : List Segment := [
  .small (shortSteps [0x180c0601008100a01020200206018080204008180609028040204,0xc044000c1201020040203008040401]),
  .large 2821 [479,695,3714] [1293,2246,2914],
  .small (shortSteps [0x70040c010500d1a01020040c03048100201028040c03020140204,0x1030040804]),
  .large 3797 [515,4227] [4470],
  .small (shortSteps [0x82c06030180410042e00408010400c0e18008180204028040cc7,0x81014030101c060701004020402804067b008080208008140416,0x808040103004b007008180204028040210038040801028040202,0xc0e08])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid080 : Valid state080 :=
  segments_valid lookup groups080 valid079 (by decide +kernel)

private def state081 : State := ⟨107597374580208383,215194749160356007,107597374489706173,state080.records⟩
private def groups081 : List Segment := [
  .small (shortSteps [0x8080208010100204008180601010040608008100206]),
  .large 1108 [1570,4138] [121,1216,1362,2146],
  .small (shortSteps [0x404030f0040c01020140208]),
  .large 621 [132,420,3906] [524,4226],
  .small (shortSteps [0x58040401040040204020301c03018140203008081e02008180262,0x808020201820081c]),
  .large 28281 [1033,4184] [4471],
  .small (shortSteps [0x3]),
  .large 305 [50,115,2098,2695] [2490,3938],
  .small (shortSteps [0x4008240801020040c01]),
  .large 366 [4472] [167,1181,1505,1936],
  .small (shortSteps [0x82c0202008200207020087a03008080208020500206008100a01,0x101603008140204008180601110100205]),
  .large 562 [1440,4151] [98,2332,3434],
  .small (shortSteps [0x58380e01030040801030101e0400810020602834021d008100208,0x601])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid081 : Valid state081 :=
  segments_valid lookup groups081 valid080 (by decide +kernel)

private def state082 : State := ⟨107597374587957190,215194749165997845,107597374489706173,state081.records⟩
private def groups082 : List Segment := [
  .small (shortSteps [0x180c18054301402170081802020100408010300c060c008100206,0x200c120606004040104004120b1f8040c01020140e041f0105a05,0x59060025f008180a1c0400c0601010040402088140808008280401,0x204008180603008040a010201402040100c0602]),
  .large 6930325 [2713,3845] [4473],
  .small (shortSteps [0x8080a02028040801030f002020082008140081402020c8980204,0x4c603028300202]),
  .large 2086 [4474] [661,1013,3595],
  .small (shortSteps [0xc080703804010180c0602]),
  .large 814881 [2398,3975] [2274,4004],
  .small (shortSteps [0x87e068040c01020140203])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid082 : Valid state082 :=
  segments_valid lookup groups082 valid081 (by decide +kernel)

private def state083 : State := ⟨215194749611416119,430389499222823771,215194749611409199,(215194749611409194,215194749611409199) :: state082.records⟩
private def groups083 : List Segment := [
  .small (shortSteps [0x408010300c06010081404c30080802080284c0206]),
  .large 217746735 [3404,3415] [4475],
  .small (shortSteps [0x8180204028280606030140e010100410010a83c087d039b4085f,0x1402010100c0621]),
  .large 107597374805704509 [4476] [4477],
  .small (shortSteps [0xa010281c02041580408010180c0208]),
  .large 5236 [2318,4027] [452,1639,3555],
  .small (shortSteps [0x30040803048040401040040a12008180204028040c04030280802,0x481804220200414011f0040c01020140206030040c010200c1e01,0xb00a03048180c03]),
  .large 1101 [4479] [108,2022,3613],
  .small (shortSteps [0x4010580201018040a030681002040a0280408040140e02])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid083 : Valid state083 :=
  segments_valid lookup groups083 valid082 (by decide +kernel)

private def state084 : State := ⟨215194749682825667,430389499365625219,215194749611409199,state083.records⟩
private def groups084 : List Segment := [
  .small (shortSteps [0x38080204028040c2a010100c050a08c0a051300c062a030040c01,0x20040c060780c061b008100203018141a01020040c024a0040401,0xff0187c1001010041001]),
  .large 71388090 [3248,3624] [4480],
  .large 4297 [4481] [393,2105,3403],
  .small (shortSteps [0x4004100900808020101834c0010100c1007020105001030041402,0x40401]),
  .large 3955 [539,1369,3611] [2173,4067],
  .small (shortSteps [0x40c0102014020b]),
  .large 11426 [4482] [667,4241],
  .small (shortSteps [0x500c1201030040805008180c01030080a08040040c0102014080d,0x60040401040040a01018e002040081806030080c0601]),
  .large 452 [4483] [73,4337],
  .small (shortSteps [0x8180202])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid084 : Valid state084 :=
  segments_valid lookup groups084 valid083 (by decide +kernel)

private def state085 : State := ⟨215194750079554922,430389499653724715,215194749611409199,state084.records⟩
private def groups085 : List Segment := [
  .small (shortSteps [0xa0100814080e]),
  .large 6601 [528,2036,3371] [4484],
  .small (shortSteps [0x8a40ca2008080201]),
  .large 606 [4485] [79,590,3963],
  .small (shortSteps [0x90281440010100404052780404010384c0c01030040a05]),
  .large 381983272 [3326,3565] [4486],
  .small (shortSteps [0x8040208038182c01]),
  .large 14238 [4487] [1202,1927,3215],
  .small (shortSteps [0x40201020040801018040401010040406]),
  .large 8147809 [2932,3805] [2789,3881],
  .small (shortSteps [0x40c010187c0204008140e01030040406]),
  .large 1142 [4488] [641,4243],
  .small (shortSteps [0xa01720040401]),
  .large 1064928 [2848,3838] [2663,3926],
  .small (shortSteps [0x8180608010040e0a028040c01020040806008040401040040204,0x204]),
  .large 5508050 [4489] [2979,3780],
  .small (shortSteps [0x10080c0204]),
  .large 1145 [131,240,486,571,1140] [4490],
  .small (shortSteps [0x4040104004020a028281201020040404018157001]),
  .large 264 [2406,4013] [39,2339,3634],
  .small (shortSteps [0x2018100802])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid085 : Valid state085 :=
  segments_valid lookup groups085 valid084 (by decide +kernel)

private def state086 : State := ⟨215194750088459899,430389499663262041,215194749611409199,state085.records⟩
private def groups086 : List Segment := [
  .small (shortSteps [0x11a80202008200209048080601030040803]),
  .large 485 [263,4298] [3168,3677],
  .small (shortSteps [0x47008080203]),
  .large 419 [4491] [72,77,4125],
  .small (shortSteps [0x1030040805038180204010040805008040815]),
  .large 8877018 [4492] [2844,3840],
  .small (shortSteps [0x30300214008080c0100828080800818020a0c0040801030100c08,0x253]),
  .large 25344 [1788,2309,2760] [1127,4197],
  .small (shortSteps [0x8100206010541a0301804100f008180204028040c06]),
  .large 343 [78,4334] [552,4252],
  .small (shortSteps [0x8100206010280c0603008020302044103d008140201020140e05,0x8]),
  .large 342 [4493] [72,768,1563,2592],
  .small (shortSteps [0x81802040280c0a1d008080206018107a0c008080208008140806,0x8008140211])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid086 : Valid state086 :=
  segments_valid lookup groups086 valid085 (by decide +kernel)

private def state087 : State := ⟨430389499712596654,860778999425187047,430389499712591719,(430389499712591714,430389499712591719) :: state086.records⟩
private def groups087 : List Segment := [
  .small (shortSteps [0x1910080a020040c01008181201010041001008100a01028040601,0x608038140a08010280a0a008040201]),
  .large 342 [2594,3954] [84,562,996,2922],
  .small (shortSteps [0x80a0080802040280408041c00408010300c02050080c0421]),
  .large 14456908 [3080,3727] [3105,3717],
  .small (shortSteps [0x2060202c0e07030081405010280e06]),
  .large 609 [69,1223,1821,2143] [4494],
  .small (shortSteps [0x2]),
  .large 813 [3179,3669] [104,871,3891],
  .small (shortSteps [0x20040c0305014020400818080604004080102188020600828040e,0x601020040c030180c0606030500801]),
  .large 215194749609672426 [4495] [4496],
  .small (shortSteps [0x14020f]),
  .large 4429 [402,4300] [1836,4157],
  .small (shortSteps [0x41009008080208008280205]),
  .large 366 [415,813,3811] [59,4378],
  .small (shortSteps [0x8010181c5801020040c06])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid087 : Valid state087 :=
  segments_valid lookup groups087 valid086 (by decide +kernel)

private def state088 : State := ⟨430389500262491321,860778999792250417,430389499712591719,state087.records⟩
private def groups088 : List Segment := [
  .small (shortSteps [0x1]),
  .large 1588 [4498] [175,4322],
  .small (shortSteps [0xa01028040404018040e01008096e02]),
  .large 549420025 [3378,3596] [4499],
  .small (shortSteps [0x700c02040281410010101002041203008210280c1201010041005,0x850460f008081c0a]),
  .large 33455 [1165,4224] [2414,4051],
  .small (shortSteps [0x438048e010100404013302c060907128280302828020400818060a,0x60080206020040c03018040205008100a031100c020b030180603,0x47601010041404030740204]),
  .large 437371 [2333,4070] [4500],
  .small (shortSteps [0x181c02010081808bb00808020800820ae03078040c01020140205,0x8080208008100c07]),
  .large 614 [118,4339] [115,4340],
  .small (shortSteps [0x4])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid088 : Valid state088 :=
  segments_valid lookup groups088 valid087 (by decide +kernel)

private def state089 : State := ⟨860778999792254090,1721557999584508185,860778999792250753,(860778999792250748,860778999792250753) :: state088.records⟩
private def groups089 : List Segment := [
  .small (shortSteps [0x30180c020800c04010205002020080808020600c0202008080208,0x202008100a01040040206018041003018040801]),
  .large 430389499529759265 [4501] [4502],
  .small (shortSteps [0x202008200202]),
  .large 685 [88,2316,3671] [723,4295],
  .small (shortSteps [0x20280801008100a070283c0a06118102803040040201020140e05,0x40040801030100402010200204008207401008100201011741003,0x280206008100a070304402050080c0803]),
  .large 1921 [525,2500,3321] [1913,4169],
  .small (shortSteps [0x8180a1f008180204028040a4f008041401010041001028040a01,0x202060047a03])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid089 : Valid state089 :=
  segments_valid lookup groups089 valid088 (by decide +kernel)

private def state090 : State := ⟨860778999792274745,1721557999584527287,860778999792250753,state089.records⟩
private def groups090 : List Segment := [
  .small (shortSteps [0x2038020101804140201850060e06b0402041e80408310382c0202,0x1]),
  .large 813 [2925,3922] [114,191,553,3423],
  .large 15429 [887,2380,3273] [4503],
  .small (shortSteps [0x100a0e]),
  .large 335 [78,4387] [2967,3899],
  .small (shortSteps [0x8180a01008180205148040401010082c01010040207008040801,0x4080103010080a008100206029240204]),
  .large 435 [136,1686,3802] [1330,1366,3556],
  .small (shortSteps [0x5008040c01020040801030103403]),
  .large 1467 [453,4314] [2449,4080],
  .small (shortSteps [0x1030040804010300206008100a07030387401020040606]),
  .large 458 [4504] [78,629,1482,2929],
  .small (shortSteps [0x20080202008084a01020040203038e406020081c0601020140204,0x3008080203040040801]),
  .large 635 [112,2883,3318] [2693,4009],
  .small (shortSteps [0x140201])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid090 : Valid state090 :=
  segments_valid lookup groups090 valid089 (by decide +kernel)

private def state091 : State := ⟨860778999792864527,1721557999584933205,860778999792250753,state090.records⟩
private def groups091 : List Segment := [
  .small (shortSteps [0x2040080c1201028040204]),
  .large 4389 [387,2868,3122] [516,4308],
  .small (shortSteps [0x300408010300c0202008180204028082e01020040c030a80c1203,0x2]),
  .large 583175 [2149,4144] [4505],
  .small (shortSteps [0x201402020200c06050380408010300d2601010040605008241005,0x1020040a06018100201]),
  .large 466 [101,4379] [204,745,3950],
  .small (shortSteps [0x20040c0308828020200820020a080540202008200201008041c02,0x1]),
  .large 460 [4506] [62,4390],
  .small (shortSteps [0x18040801030041602020140803028240e030281c0206008280a09]),
  .large 530 [226,2757,3302] [4507],
  .small (shortSteps [0x40701814020601824060c048040c05090040a01008100a02])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid091 : Valid state091 :=
  segments_valid lookup groups091 valid090 (by decide +kernel)

private def state092 : State := ⟨860778999792983084,1721557999585966183,860778999792250753,state091.records⟩
private def groups092 : List Segment := [
  .small (shortSteps [0x24]),
  .large 277 [36,476,4126] [137,430,718,3198],
  .small (shortSteps [0x31a008050b00c020a]),
  .large 3422 [1868,4174] [442,4316],
  .large 28876 [4508] [2171,2366,2718],
  .small (shortSteps [0x2602c0202008081c0a]),
  .large 6840 [991,4267] [2348,4112],
  .small (shortSteps [0x8080208008040411]),
  .large 287 [106,124,2378,2715] [389,501,1501,2633],
  .small (shortSteps [0x2020020200820020b0085c0204008180204068040801018841801,0x38043c05008021b06004060102035b255030040801030040c0b]),
  .large 60891 [1805,2388,2923] [2869,3947],
  .small (shortSteps [0x602804180102804020210004020a3c0040401500080401]),
  .large 14153 [1158,1300,3619] [3440,3622],
  .small (shortSteps [0x401008081a01018041001048040207098283a0d0080c0401]),
  .large 602 [399,1929,3633] [77,2206,3718],
  .small (shortSteps [0x258342ca1028500a010100c0204008180c02]),
  .large 1405 [4509] [457,498,3927],
  .small (shortSteps [0x18040202])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid092 : Valid state092 :=
  segments_valid lookup groups092 valid091 (by decide +kernel)

private def state093 : State := ⟨860778999793051159,1721557999586016101,860778999792250753,state092.records⟩
private def groups093 : List Segment := [
  .small (shortSteps [0x20e]),
  .large 1169 [331,4320] [1468,4221],
  .small (shortSteps [0xd8040201018101005008600204038040a01030040805018680401,0x4021f]),
  .large 1049 [314,828,1870,2264] [4510],
  .small (shortSteps [0x40801028cc1401010041011068040202038dc0258008140e01]),
  .large 63706 [3397,3656] [1437,2404,3075],
  .small (shortSteps [0x30040c46013100204008180609008140410008180204028040c02,0x202008080201028040805008159a06098085a01]),
  .large 520 [2336,4115] [65,697,4041],
  .small (shortSteps [0x5088020b00808020202808160c008180202080040202018900602,0x100102819b0030b8102401020040c03018200802050040401])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid093 : Valid state093 :=
  segments_valid lookup groups093 valid092 (by decide +kernel)

private def state094 : State := ⟨860778999793247291,1721557999586186197,860778999792250753,state093.records⟩
private def groups094 : List Segment := [
  .small (shortSteps [0x40401]),
  .large 624 [4511] [484,698,1037,2697],
  .small (shortSteps [0xa070081002090d8040403]),
  .large 385 [146,4368] [92,4385],
  .small (shortSteps [0x1018041209]),
  .large 1775 [211,302,2317,2385] [990,4268],
  .small (shortSteps [0x200c0202008200209070040c01020140604008080202018080201,0x1030041405090200a1e008080208008040805]),
  .large 370 [420,713,1515,2481] [198,263,4052],
  .small (shortSteps [0x81002060180c040a008100202]),
  .large 1046 [4512] [546,4305],
  .small (shortSteps [0x180c0e44008180204028040201050040c010201402060181c1004,0x20200820020a0380c0601020080201]),
  .large 2349 [300,727,2057,2124] [2968,3897],
  .small (shortSteps [0x40201008200208]),
  .large 335 [46,668,4075] [3399,3651],
  .small (shortSteps [0x40c01008080e01]),
  .large 188410 [4513] [1873,2050,3068],
  .small (shortSteps [0x101be808030380c0602008040603])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid094 : Valid state094 :=
  segments_valid lookup groups094 valid093 (by decide +kernel)

private def state095 : State := ⟨860778999793260640,1721557999586226525,860778999792250753,state094.records⟩
private def groups095 : List Segment := [
  .small (shortSteps [0x283402020080804010300c0609008080208008040805020240404,0x368040c01040141201030101602018081a01020040c030380c6a06,0x8082e020400404020c8180204]),
  .large 3175 [1036,4264] [4514],
  .small (shortSteps [0x40040204090040c050c8d41801020040c03018300204008180602,0x3010040601040040a01058040401]),
  .large 848 [130,1041,3944] [113,4375],
  .small (shortSteps [0x1c01]),
  .large 338 [95,2353,3657] [266,314,761,3125],
  .small (shortSteps [0xf00404010282402040085c1a01020040c03008380202008181005,0x203018041406]),
  .large 8116 [4515] [858,1157,3710],
  .small (shortSteps [0x40801020040c03008200207])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid095 : Valid state095 :=
  segments_valid lookup groups095 valid094 (by decide +kernel)

private def state096 : State := ⟨860779000390624595,1721558000781249013,860778999792250753,state095.records⟩
private def groups096 : List Segment := [
  .small (shortSteps [0x14020100814220103004140107b6804020d0040801020200206]),
  .large 12863 [1076,4254] [863,2652,3109],
  .small (shortSteps [0x81002060180c020301804080500810040102810b801]),
  .large 597343013 [3524,3548] [4516],
  .small (shortSteps [0x204008180609010100602038158e01]),
  .large 510 [3000,3888] [54,4394],
  .small (shortSteps [0x10082c0102008081300808020800818580a020081601010041006,0x18040401]),
  .large 6182 [985,1279,3664] [3308,3705],
  .small (shortSteps [0x189c020102004086f05004020101810dc01010040401030104a01,0x180c040a008100206018080e03078040401010040a12008080202,0x182008008100206])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid096 : Valid state096 :=
  segments_valid lookup groups096 valid095 (by decide +kernel)

private def state097 : State := ⟨860779000398986333,1721558000797972633,860778999792250753,state096.records⟩
private def groups097 : List Segment := [
  .small (shortSteps [0x1]),
  .large 1422 [168,689,1736,2608] [3349,3673],
  .small (shortSteps [0x81402470182402060180402060180c0a310080802020183c0608,0x18040603010705e010100410031c8181801120141806008080208,0x818020a020040203030100a01020040c01028180426008040c03,0x40040a020500404010401428050080c4001020040c03018043005,0x100c1e0101008020281c0202008200205240040401]),
  .large 9324 [2365,4108] [702,4297],
  .large 8349979 [2938,3920] [4517],
  .small (shortSteps [0x882c0202008200205008100203048040c040401c3801010041001,0x2])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid097 : Valid state097 :=
  segments_valid lookup groups097 valid096 (by decide +kernel)

private def state098 : State := ⟨860779001367473913,1721558001443633585,860778999792250753,state097.records⟩
private def groups098 : List Segment := [
  .small (shortSteps [0x10040805028200202020144806]),
  .large 968485653 [4518] [3449,3607],
  .small (shortSteps [0x80404140081802030080408010300c12040100408010300c0602,0x200d72030d03402020081408010500c1e01088040401038640205,0x201402080d02002020100402010201402030a80408010300c0220,0x4040200814205d00814044e050040c01]),
  .large 769 [131,280,1560,2964] [970,4270],
  .small (shortSteps [0x81416020181c0a05070040c010300c02060083c0405038044225,0x240e010300404020101c06020d00806020f8040603])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid098 : Valid state098 :=
  segments_valid lookup groups098 valid097 (by decide +kernel)

private def state099 : State := ⟨860779001398714652,1721558001499356463,860778999792250753,state098.records⟩
private def groups099 : List Segment := [
  .small (shortSteps [0x1030040802]),
  .large 15533294 [4519] [2903,3936],
  .small (shortSteps [0x4]),
  .large 1481893 [2531,4063] [4520],
  .small (shortSteps [0x80d3e01020040c010100404020503002020080c0a0401010020c,0xe010340201]),
  .large 4244 [1890,4170] [703,1978,3516],
  .large 586 [520,853,3833] [103,246,4107],
  .small (shortSteps [0x301004040a0081802040281c0605290040401040181804]),
  .large 5486040 [4521] [2882,3943],
  .small (shortSteps [0x8180204028040c030180c0c03]),
  .large 1645 [746,4293] [924,4274],
  .small (shortSteps [0x50380c0605]),
  .large 5068 [3237,3748] [1151,2335,3223],
  .small (shortSteps [0x8100206030040c01020042201030040802]),
  .large 1201975 [2461,4078] [4522],
  .small (shortSteps [0x18380205]),
  .large 7488546 [3005,3885] [3021,3877],
  .small (shortSteps [0x10100410010382c0a01030040806]),
  .large 22485 [1258,4240] [1107,2727,2948],
  .large 12975 [1787,2127,3073] [1086,4253],
  .small (shortSteps [0x8080401060040c0105010100c008100206]),
  .large 1200 [4523] [156,2688,3409],
  .small (shortSteps [0x380b008080208008040601])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid099 : Valid state099 :=
  segments_valid lookup groups099 valid098 (by decide +kernel)

private def state100 : State := ⟨860779001402390927,1721558001501381559,860778999792250753,state099.records⟩
private def groups100 : List Segment := [
  .small (shortSteps [0x100410040f00c16020c01006010282010c5008140c040100c0e0b,0x80c06030180454043080c0208028700c0200808a401020040c01,0x81802040281c061b018b404380100408010506802040080c1205]),
  .large 177281 [1906,2058,3051] [3267,3721],
  .small (shortSteps [0x370040401010058604020040401040040204028041804310040a01,0xb80a010081008bc010100206008100801008180c01030080a14]),
  .large 3497147 [4524] [2533,4061],
  .small (shortSteps [0x40c01020140204040040c03340040401040040204028140404])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid100 : Valid state100 :=
  segments_valid lookup groups100 valid099 (by decide +kernel)

private def state101 : State := ⟨860779001402606635,1721558001501535961,860778999792250753,state100.records⟩
private def groups101 : List Segment := [
  .large 212524 [3154,3792] [1863,2499,2796],
  .small (shortSteps [0x340103809098101001010085601020040c03018041601020040c02,0x8180603031101003028040c01020140c0e018080204008140204,0x204]),
  .large 324 [4525] [79,2919,3338],
  .small (shortSteps [0x81806050201854010e8040403288cc0203008040c03018041407,0x810060f0081802040080804070901410cf040080601010880204,0x140206]),
  .large 487 [4526] [259,2690,3322],
  .small (shortSteps [0x1020040c01010041001028082001030040216058040801]),
  .large 289 [149,424,4029] [591,1571,3670],
  .small (shortSteps [0x5]),
  .large 626 [238,4336] [198,4342],
  .small (shortSteps [0x894080402008d4043a0040c01020140204])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid101 : Valid state101 :=
  segments_valid lookup groups101 valid100 (by decide +kernel)

private def state102 : State := ⟨860779001402628638,1721558001501555341,860778999792250753,state101.records⟩
private def groups102 : List Segment := [
  .small (shortSteps [0x4]),
  .large 670 [2117,2160,2881] [266,349,626,3145],
  .small (shortSteps [0x80802080081418010100404010300414022780c020400818080a,0x10100404030a80c1411]),
  .large 19642 [4527] [1005,1844,3489],
  .small (shortSteps [0x8200201020140e01010041001008100a010300c3601010040402,0x10107001030040805038082001020040c030409402040200c0202,0x300408050301c0c050080408010300c06050d0740227340040401,0xa01]),
  .large 725 [3199,3781] [274,531,3976],
  .small (shortSteps [0x81c0c10010280416008100209010040206008100a01030042e02,0x80100c3406008080208])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid102 : Valid state102 :=
  segments_valid lookup groups102 valid101 (by decide +kernel)

private def state103 : State := ⟨860779001402639313,1721558001501567653,860778999792250753,state102.records⟩
private def groups103 : List Segment := [
  .small (shortSteps [0x82002091300c06040083402040203c02040081806030080c0602,0x280498080081002060186c0401018180201020040801020080202,0x8180204]),
  .large 991 [412,2736,3224] [4528],
  .small (shortSteps [0x5]),
  .large 6625 [614,1380,3716] [4529],
  .small (shortSteps [0x20840a01020040c01010040401219e40e2c008180203238080602,0x52481802020082002050186c0a01030040403]),
  .large 257 [43,83,769,3602] [2483,4072],
  .small (shortSteps [0x80408020380c0a09010080206020100601010041001008280a14,0xad300808020203004066801820040f0100c120102810080a]),
  .large 1444 [916,4275] [225,4338]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid103 : Valid state103 :=
  segments_valid lookup groups103 valid102 (by decide +kernel)

private def state104 : State := ⟨860779001579784941,1721558001630060727,860778999792250753,state103.records⟩
private def groups104 : List Segment := [
  .small (shortSteps [0x50040c01]),
  .large 298 [4530] [103,619,4019],
  .small (shortSteps [0x30042c01008140204028040603008080202008180204028180204,0x404008080208008241c01]),
  .large 306 [1128,1433,3584] [54,4395],
  .small (shortSteps [0x40c05]),
  .large 337830 [3012,3883] [1963,4163],
  .small (shortSteps [0x1681402040100c1c3f050040401040040e8e010240405008080202,0x8100a04059d802060081064a80204818012c80c3601010040e16,0x8100206010100206]),
  .large 11158 [4531] [2355,4110],
  .small (shortSteps [0x804120f0081002060180c0452090405801020040803028180207,0x8080208008101612010040401]),
  .large 176794649 [3234,3756] [4532],
  .small (shortSteps [0xc01020040c01])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid104 : Valid state104 :=
  segments_valid lookup groups104 valid103 (by decide +kernel)

private def state105 : State := ⟨860779001579788079,1721558001630065797,860778999792250753,state104.records⟩
private def groups105 : List Segment := [
  .small (shortSteps [0x140040c010200c1e02020480202008080c160700408010300c0208,0x180206008100a03]),
  .large 953 [116,4374] [138,946,3952],
  .small (shortSteps [0x8100206008440204008180603010280204008042e040100c1002,0x88040c01020140206008080208008040407030040202008080808,0x818060447810948a0283c0801010041001008400202008200206,0x205008d40204]),
  .large 566 [2560,4053] [241,516,1808,2574],
  .small (shortSteps [0x280cc60101004100505849640e040040c010201402020e005860c,0x4190104c01010041001])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid105 : Valid state105 :=
  segments_valid lookup groups105 valid104 (by decide +kernel)

private def state106 : State := ⟨860779002331886730,1721558002168996295,860778999792250753,state105.records⟩
private def groups106 : List Segment := [
  .small (shortSteps [0x81802040280c38060600c0208]),
  .large 317 [120,4373] [143,681,3996],
  .small (shortSteps [0x202008080206008100a0a0780408010300c0a0b]),
  .large 1910626 [4533] [2524,4064],
  .small (shortSteps [0xa680e040083402060082804020100c1201008400202008200201,0xc80206008100a0101040160d]),
  .large 386545239 [3355,3668] [3394,3660],
  .small (shortSteps [0x203078040a03018081401]),
  .large 784 [566,2689,3190] [4534],
  .small (shortSteps [0x48049a010100410030180408010103008010080806060280c0c0a,0xe0300804bc01020040c03]),
  .large 9283 [802,4280] [3242,3745],
  .small (shortSteps [0x1020040616]),
  .large 363631056 [4535] [3298,3712],
  .small (shortSteps [0x30040e0c080040801030080818008080208]),
  .large 345 [62,4391] [4536],
  .small (shortSteps [0x40808008180804])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid106 : Valid state106 :=
  segments_valid lookup groups106 valid105 (by decide +kernel)

private def state107 : State := ⟨860779002351490661,1721558002195128367,860778999792250753,state106.records⟩
private def groups107 : List Segment := [
  .small (shortSteps [0x4040104004040a5f8040c01020040601]),
  .large 26943 [1208,4244] [3250,3741],
  .small (shortSteps [0x206008100a04]),
  .large 14678544 [4537] [2842,3955],
  .small (shortSteps [0x205018480601018500404]),
  .large 1005 [125,4372] [4538],
  .small (shortSteps [0x204008180a67020041a01030041403]),
  .large 2166 [2244,4128] [213,1456,3808],
  .small (shortSteps [0x201008040406]),
  .large 4890710 [4539] [2939,3919],
  .small (shortSteps [0x8140a3c008340801030040805020240206008100a010300c0604,0x1010040401]),
  .large 383 [71,1981,3787] [886,2201,3365],
  .small (shortSteps [0x5048040208018480601]),
  .large 597 [64,4389] [4540],
  .small (shortSteps [0xe6008100206010400401]),
  .large 2481 [219,393,1142,2972] [1673,4194],
  .small (shortSteps [0x8040208010102401008140204028080a01010040401020043001,0x202060100602008180204028040c01])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid107 : Valid state107 :=
  segments_valid lookup groups107 valid106 (by decide +kernel)

private def state108 : State := ⟨860779002351497904,1721558002195149481,860778999792250753,state107.records⟩
private def groups108 : List Segment := [
  .small (shortSteps [0x1010040207]),
  .large 2669 [534,577,720,2862] [3527,3545],
  .small (shortSteps [0x8080208008081813010080608]),
  .large 788 [3496,3571] [708,4296],
  .small (shortSteps [0x180c04140281808010300c0208110054004138040401040040a04,0x8080208008241c010300408030a80c02290401c0c3c008100206,0x10804020d00810020202004040104010280521920020200820042e,0x40c01020103002028040205]),
  .large 319 [116,1510,3864] [204,4341],
  .small (shortSteps [0x40a040400408010300c1205]),
  .large 669 [156,4366] [4541],
  .small (shortSteps [0x1030040c0a008040209010f12e06]),
  .large 829 [111,4376] [4542],
  .small (shortSteps [0x180ce402010080202008200204]),
  .large 412 [1585,1742,3332] [70,4388],
  .small (shortSteps [0x12e02])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid108 : Valid state108 :=
  segments_valid lookup groups108 valid107 (by decide +kernel)

private def state109 : State := ⟨860779002671382829,1721558002499347391,860778999792250753,state108.records⟩
private def groups109 : List Segment := [
  .small (shortSteps [0x202008200203040101002018040205010400206008100a06]),
  .large 6726154 [3348,3679] [3139,3804],
  .small (shortSteps [0x2e010a024080a]),
  .large 4829 [4543] [630,778,3822],
  .small (shortSteps [0x148040401010081402]),
  .large 1078 [180,4345] [2671,4014],
  .small (shortSteps [0x2040081806080981818010081006040880806080280c040a]),
  .large 5608 [2033,2494,2686] [409,2360,3456],
  .small (shortSteps [0xc]),
  .large 555948 [4544] [2609,4032],
  .large 312589258 [4545] [3316,3701],
  .small (shortSteps [0x81806090183c0602030040410008080208008040805008102804,0x8140204]),
  .large 364 [4546] [122,2106,3703],
  .small (shortSteps [0x98040201010040206008100a010091c0206008100a01010240202,0x2a010081002040081806090281cc807]),
  .large 832 [129,3091,3117] [527,4307],
  .small (shortSteps [0x182004010041405008100205])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid109 : Valid state109 :=
  segments_valid lookup groups109 valid108 (by decide +kernel)

private def state110 : State := ⟨860779002693743309,1721558002540901191,860778999792250753,state109.records⟩
private def groups110 : List Segment := [
  .small (shortSteps [0x10440202008200cc90284002020080c0632008080210050040401,0x81802020100416030508c0cf0010093c05]),
  .large 3075681 [2636,4022] [4547],
  .small (shortSteps [0x202008200202]),
  .large 19255789 [3069,3839] [3063,3848],
  .small (shortSteps [0x3804040104004020a0293c02010181c0c010300408050080c1404,0x680814050a11c0802008140a050400404040080c2407008040624,0x204008600204008180602]),
  .large 27491 [1155,4248] [4548],
  .small (shortSteps [0x3004141f0300808010280402040104002030084c0202008200a14,0x5098040801030141a040081c0a01])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid110 : Valid state110 :=
  segments_valid lookup groups110 valid109 (by decide +kernel)

private def state111 : State := ⟨860779002694141877,1721558002541203015,860778999792250753,state110.records⟩
private def groups111 : List Segment := [
  .small (shortSteps [0xa01]),
  .large 4737 [408,524,3935] [2824,3961],
  .large 7558 [632,4301] [603,2871,3032],
  .small (shortSteps [0x6030180605020142601030040805]),
  .large 85329 [1721,4191] [4549],
  .small (shortSteps [0x5601c02050081418060300408010300c1212008080208008081e03,0x201402061080c02050080c0401020040c050ab70020600820160a,0x12011520c02020081c0401]),
  .large 310 [47,960,4028] [316,4321],
  .small (shortSteps [0x20400818065b1287c0204]),
  .large 297273 [1934,4165] [4550],
  .small (shortSteps [0x401]),
  .large 260 [3523,3549] [45,1382,3981],
  .small (shortSteps [0x1020040c03018180607]),
  .large 287 [48,4406] [3257,3734],
  .small (shortSteps [0x5030200801]),
  .large 1283 [1273,4238] [277,3001,3065],
  .small (shortSteps [0x370140202008200208028100603009940c050980408010300c0608,0x103004140301804040104004120d])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid111 : Valid state111 :=
  segments_valid lookup groups111 valid110 (by decide +kernel)

private def state112 : State := ⟨860779002694147967,1721558002541212531,860778999792250753,state111.records⟩
private def groups112 : List Segment := [
  .small (shortSteps [0x10300408021d0041606]),
  .large 315 [73,1541,3900] [3082,3832],
  .small (shortSteps [0x2040080c121800808020800814080e008180207]),
  .large 389 [146,189,1144,3188] [3018,3879],
  .small (shortSteps [0x8280a010300c0601020080204028040c03009580202008080664,0xc02c0206]),
  .large 2845 [3015,3882] [278,1267,3821],
  .small (shortSteps [0x8040401040040201018140803008080208008040805008040403]),
  .large 619 [296,1930,3663] [383,4318],
  .small (shortSteps [0x1010040a01]),
  .large 308 [4551] [83,2647,3526],
  .small (shortSteps [0x680404010381c0204008180a2b0081002060180c0204010040e01,0x98100405008081401030040805010140606040040a010300c1205,0x20a]),
  .large 800 [4552] [87,4386],
  .small (shortSteps [0x10280402])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid112 : Valid state112 :=
  segments_valid lookup groups112 valid111 (by decide +kernel)

private def state113 : State := ⟨860779003499152835,1721558006998305295,860778999792250753,state112.records⟩
private def groups113 : List Segment := [
  .small (shortSteps [0x7d0040c010200832090082c0206008181e02028141e0a008281403,0x2]),
  .large 640668 [3259,3733] [2447,4081],
  .small (shortSteps [0x808020a0b0040c0102014020406008020804804040104004120e,0x808020601804080503808080103004080208004120e]),
  .large 251226610 [4553] [3262,3728],
  .large 1337 [143,307,4065] [3034,3873],
  .small (shortSteps [0x10041006090040c01020140e02008b54203008041001028081403,0x160051019010081001]),
  .large 553134507 [3391,3661] [4554],
  .small (shortSteps [0x300422051a020360f038040602020040e051b8040401010094c01,0x1410a10280c06010281c0206008100a01])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid113 : Valid state113 :=
  segments_valid lookup groups113 valid112 (by decide +kernel)

private def state114 : State := ⟨860779003499155343,1721558006998310557,860778999792250753,state113.records⟩
private def groups114 : List Segment := [
  .small (shortSteps [0x4020100818020a008040613]),
  .large 312 [38,165,223,959,2276] [1194,2593,3046],
  .small (shortSteps [0x28040c03018083e0300ae40a02058040c01050080203018154003,0x1010040401008140204]),
  .large 437 [153,800,1321,2801] [3306,3706],
  .small (shortSteps [0x320c02020082002040b82006090303002020a8201401010041001,0x18056a0a0281c024d008100206018041001008100639008400e01,0x81802040280816010300408020800c04130080802080080432cc,0x200802010080440020205412020c050080a010580201018040e41,0xa01])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid114 : Valid state114 :=
  segments_valid lookup groups114 valid113 (by decide +kernel)

private def state115 : State := ⟨860779003499223190,1721558006998446345,860778999792250753,state114.records⟩
private def groups115 : List Segment := [
  .small (shortSteps [0x202008200a376581c0205008040601050102a01]),
  .large 399 [140,4369] [1132,1840,3448],
  .small (shortSteps [0x780416010280406020081002070b8101603008081e0101004040f,0x200814023a008100210]),
  .large 65745 [1825,4179] [3007,3884],
  .small (shortSteps [0x1541801]),
  .large 339 [418,2209,3517] [55,110,4171],
  .small (shortSteps [0x28040c0101004040103004140208004140a030100204022701002,0x228082001030040805008e41201010041001008100a09050040204,0x20380201020140e050102c08011b8081401010041001008081a0a,0x103e01020040603008140206008100a01])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid115 : Valid state115 :=
  segments_valid lookup groups115 valid114 (by decide +kernel)

private def state116 : State := ⟨1721558007301366154,3443116014602732323,1721558007301366159,(1721558007301366154,1721558007301366159) :: state115.records⟩
private def groups116 : List Segment := [
  .small (shortSteps [0x18c04030180206]),
  .large 2547904 [3261,3729] [2734,3999],
  .small (shortSteps [0x38902604]),
  .large 27290737 [3119,3812] [4555],
  .small (shortSteps [0x20140e0101805a002008300c0801b5cf4021182c0202008200202,0x82c0206008100a01060040c01]),
  .large 364852081 [3319,3699] [4556],
  .small (shortSteps [0x182c1603008201c0103004140103008060301848060101004080c,0x8080208008181c01010180201020140201028040401040040201,0x180c0601010040c01050082c01020040c041c0040401040040c0b,0x8020080206008100a01]),
  .large 860779003407450853 [4557] [4558]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid116 : Valid state116 :=
  segments_valid lookup groups116 valid115 (by decide +kernel)

end A213536Events
namespace A213536Events

open OMA.S_oeis_a213536
/-- The complete record table covers the original registered differences. -/
theorem complete_table {n v : ℕ} :
    (n,v) ∈ state116.records ↔ n ≤ 1721558007301366154 ∧ IsRecord n ∧ d n=v :=
  valid116.exact_records n v

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
/-- Every record difference in the finite range and its successor at distance four are prime. -/
theorem finite_range {n : ℕ} (hn : n ≤ 1721558007301366154) (r : IsRecord n) :
    (d n).Prime ∧ (d n+4).Prime := by
  let pairs : List ({p : ℕ // Nat.Prime p} × {p : ℕ // Nat.Prime p}) := [(lookup 4557,lookup 4558),(lookup 4501,lookup 4502),(lookup 4495,lookup 4496),(lookup 4476,lookup 4477),(lookup 4461,lookup 4462),(lookup 4432,lookup 4433),(lookup 4430,lookup 4431),(lookup 4409,lookup 4410),(lookup 4404,lookup 4405),(lookup 4383,lookup 4384),(lookup 4362,lookup 4363),(lookup 4329,lookup 4330),(lookup 4311,lookup 4312),(lookup 4290,lookup 4291),(lookup 4261,lookup 4262),(lookup 4232,lookup 4233),(lookup 4208,lookup 4209),(lookup 4181,lookup 4182),(lookup 4159,lookup 4160),(lookup 4132,lookup 4133),(lookup 4098,lookup 4099),(lookup 4049,lookup 4050),(lookup 4011,lookup 4012),(lookup 3971,lookup 3972),(lookup 3917,lookup 3918),(lookup 3859,lookup 3860),(lookup 3799,lookup 3800),(lookup 3752,lookup 3753),(lookup 3692,lookup 3693),(lookup 3631,lookup 3632),(lookup 3560,lookup 3561),(lookup 3477,lookup 3478),(lookup 3392,lookup 3393),(lookup 3292,lookup 3293),(lookup 3211,lookup 3212),(lookup 3106,lookup 3107),(lookup 2994,lookup 2995),(lookup 2899,lookup 2900),(lookup 2778,lookup 2779),(lookup 2640,lookup 2641),(lookup 2492,lookup 2493),(lookup 2341,lookup 2342),(lookup 2141,lookup 2142),(lookup 1941,lookup 1942),(lookup 1726,lookup 1727),(lookup 1488,lookup 1489),(lookup 1220,lookup 1221),(lookup 919,lookup 920),(lookup 611,lookup 612),(lookup 367,lookup 368),(lookup 206,lookup 207),(lookup 94,lookup 95),(lookup 37,lookup 38),(lookup 21,lookup 22),(lookup 11,lookup 12),(lookup 5,lookup 6),(lookup 3,lookup 4)]
  have table : state116.records.map Prod.snd = pairs.map (fun v => v.1.val) := by decide +kernel
  have align : pairs.all (fun v => decide (v.2.val = v.1.val+4)) = true := by decide +kernel
  have e := complete_table.mpr ⟨hn,r,rfl⟩
  have member := List.mem_map_of_mem (f := Prod.snd) e
  rw [table] at member
  obtain ⟨pair,hp,he⟩ := List.mem_map.mp member
  have same := of_decide_eq_true (List.all_eq_true.mp align pair hp)
  change pair.1.val = d n at he
  exact ⟨he ▸ pair.1.property,by simpa only [same,he] using pair.2.property⟩

end A213536Events


namespace OMA.R_oeis_a213536_R1_H1_R1
open OMA.S_oeis_a213536

/-- Beyond the tabulated range, a record with another nearby nonunit jump has the cousin-prime property. -/
def H1 : Prop := ∀ n : ℕ, 1721558007301366154 < n → IsRecord n →
    (n < 2+2*(d n+4).sqrt ∨ ∃ t, n ≤ t+2*(d n+4).sqrt ∧ t < n ∧ d t ≠ 1) →
    (d n).Prime ∧ (d n+4).Prime

/-- On the remaining isolated records, any small candidate factor of the companion must also test the odd-position offset. -/
def H2 : Prop := ∀ n : ℕ, 1721558007301366154 < n → IsRecord n →
    2+2*(d n+4).sqrt ≤ n → (∀ t, n ≤ t+2*(d n+4).sqrt → t < n → d t=1) →
    ∀ q : ℕ, q.Prime → q ∣ d n+4 → q^2 ≤ d n+4 → a (n-1) ≡ n+1 [MOD q]

theorem main : H1 → H2 → OMA.R_oeis_a213536_R1.H1 := by
  intro crowded alignment n _ recordFact _
  by_cases early : n ≤ 1721558007301366154
  · exact A213536Events.finite_range early recordFact
  have late : 1721558007301366154 < n := by omega
  by_cases enough : 2+2*(d n+4).sqrt ≤ n
  · by_cases quiet : ∀ t, n ≤ t+2*(d n+4).sqrt → t < n → d t=1
    · have first := recordFact.2 2 (by decide) (by omega)
      have d2 : d 2=7 := by decide +kernel
      have small := Nat.sqrt_le_sqrt (show d n ≤ d n+4 by omega)
      refine ⟨BenstockSieve.isolated_prime (by omega) (by omega) (fun t lo hi => quiet t (by omega) hi),?_⟩
      by_contra comp
      have p := Nat.minFac_prime (by omega : d n+4 ≠ 1)
      have sq := Nat.minFac_sq_le_self (by omega : 0 < d n+4) comp
      exact comp (BenstockSieve.isolated_companion enough quiet
        (alignment n late recordFact enough quiet _ p (Nat.minFac_dvd _) sq))
    · push Not at quiet
      exact crowded n late recordFact (Or.inr quiet)
  · exact crowded n late recordFact (Or.inl (by omega))
end OMA.R_oeis_a213536_R1_H1_R1
