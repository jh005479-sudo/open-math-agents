import OMAReductions.R_oeis_a213536_R1

/-!
# Isolated jumps and the record list in Benstock’s cousin-prime recurrence

A long run of unit differences forces the next nonunit difference to be prime, even away from a fundamental collision. For the companion d+4, odd positions exclude every small prime factor that also divides the affine offset. The last section reduces the remaining cases to crowded records and misaligned factors. The embedded event trace certifies every record through index 1641805360295. Short intervals use direct gcds. Long intervals use parity-specific quotient bounds on complete prime factorizations. Lucas witnesses certify the large factors. The checker recomputes the differences and record comparisons from the registered recurrence.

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

private def fastpow {p : ℕ} (a : ZMod p) (e : ℕ) : ZMod p :=
  (Nat.digits 2 e).foldr (fun d v => a^d*(v*v)) 1

theorem fastpow_eq {p : ℕ} (a : ZMod p) (e : ℕ) : fastpow a e=a^e := by
  have h : ∀ l : List ℕ, l.foldr (fun d v => a^d*(v*v)) 1 = a^(Nat.ofDigits 2 l) := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      simp only [List.foldr_cons,ih,Nat.ofDigits_cons,pow_add,two_mul]
  simpa [fastpow,Nat.ofDigits_digits] using h (Nat.digits 2 e)

theorem lucas_cert (p g : ℕ) (f : List ℕ) (hp : 1<p) (hf : f.prod=p-1)
    (hprime : ∀ q ∈ f, q.Prime) (hone : fastpow (g : ZMod p) (p-1)=1)
    (hm : ∀ q ∈ f, fastpow (g : ZMod p) ((p-1)/q) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) (by simpa only [fastpow_eq] using hone)
  intro q hq hd
  have hin := (Nat.mem_primeFactorsList_iff_dvd (by omega : p-1≠0) hq).mpr hd
  have hmem := (Nat.primeFactorsList_unique hf hprime).mem_iff.mpr hin
  simpa only [fastpow_eq] using hm q hmem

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
    decide (1 < p) && decide (fs.prod = p-1) &&
    decide (fastpow (item.1 : ZMod p) (p-1) = 1) &&
    fs.all (fun q => decide (fastpow (item.1 : ZMod p) ((p-1)/q) ≠ 1)))

theorem checkRow_prime {table : Array (Array ℕ)} {i : ℕ} {item : ℕ × List ℕ}
    (previous : Known table i) (h : checkRow table i item = true) :
    (numberAt table i).Prime := by
  simp only [checkRow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with two | h
  · rw [two];exact Nat.prime_two
  · refine lucas_cert _ _ _ h.1.1.1.2 h.1.1.2 ?_ h.1.2 ?_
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

private def numbers00 : Array ℕ := #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313]
private def numbers01 : Array ℕ := #[317,337,347,349,353,359,373,379,383,389,397,401,409,419,431,433,439,443,449,461,463,467,479,487,491,499,503,509,541,547,557,563,569,571,577,593,599,601,607,613,619,641,647,653,659,661,683,701,719,727,733,743,751,757,761,769,787,797,809,811,823,853,857,859]
private def numbers02 : Array ℕ := #[863,883,887,911,953,977,983,991,1013,1019,1021,1031,1039,1049,1061,1063,1087,1097,1103,1117,1123,1129,1151,1163,1171,1181,1187,1201,1217,1229,1231,1279,1283,1289,1297,1301,1319,1327,1367,1373,1409,1433,1439,1459,1471,1481,1487,1493,1511,1531,1559,1579,1597,1601,1619,1657,1669,1693,1697,1709,1723,1733,1741,1753]
private def numbers03 : Array ℕ := #[1759,1777,1811,1879,1907,1913,1949,1973,2003,2029,2063,2083,2087,2099,2111,2131,2137,2207,2237,2251,2267,2273,2341,2357,2383,2411,2441,2521,2539,2591,2609,2647,2663,2677,2683,2687,2753,2767,2833,2861,2953,2969,3023,3061,3109,3163,3187,3191,3229,3271,3299,3389,3407,3413,3457,3467,3533,3617,3623,3739,3797,3823,3853,3907]
private def numbers04 : Array ℕ := #[3943,4007,4019,4049,4091,4273,4349,4447,4481,4507,4519,4547,4561,4583,4603,4643,4723,4729,4877,4933,5101,5179,5279,5309,5393,5479,5503,5507,5519,5557,5741,5839,5881,5897,6011,6029,6047,6079,6247,6317,6571,6733,6779,6827,6833,6977,7121,7127,7193,7369,7487,7741,7853,7877,8117,8231,8521,8599,8893,9293,9901,9967,10061,10267]
private def numbers05 : Array ℕ := #[10273,10589,10709,11069,11087,11273,11299,11317,11443,11447,11471,11483,11689,11813,11897,12041,12049,12503,12721,12791,12979,13291,13421,13921,14387,14731,14759,14897,15877,16007,16069,16477,16693,17159,17509,17761,17789,17921,18413,18481,18493,18701,19031,19069,19273,19483,19597,20323,20747,21179,21419,21701,21961,22159,22721,22853,22943,23059,23333,23357,23537,23687,23977,23981]
private def numbers06 : Array ℕ := #[24281,24317,24551,24841,25703,25771,26297,26423,26879,26981,27043,27253,27271,27967,28753,28859,31231,31741,32057,32561,33287,33343,33349,34319,37483,37783,38543,40867,41149,42223,42359,42841,43207,43403,43457,44501,45707,47501,48193,48197,49103,49253,49477,50723,51343,51407,52183,52883,53639,54037,54577,55469,56359,56659,59669,60961,61441,61949,62383,63467,65123,66173,67601,68329]
private def numbers07 : Array ℕ := #[68639,68713,68899,69341,69439,73613,73907,74101,75161,75967,76003,76283,78889,80473,80677,81293,81343,81439,83609,84631,90127,95461,95633,96043,96329,96457,96461,97301,97829,98507,101879,102967,105503,108131,110939,112207,118619,120941,123449,124567,130811,132347,138683,141223,142123,147227,150323,155833,155851,158663,162017,163627,168491,172519,173039,173827,174617,179407,179689,194809,194813,195493,195659,211007]
private def numbers08 : Array ℕ := #[213307,216263,217351,229309,236261,241249,248141,266089,272227,274243,281993,289417,304013,309731,314747,317077,321247,322709,325079,330509,330697,334021,336983,343253,368647,370241,372497,379513,383489,389773,390289,390739,390743,392213,392473,404191,404197,405607,412253,415603,432527,434689,443777,466357,480049,497197,521831,528763,566677,567389,570013,601819,627083,631307,634597,637423,644363,650599,677627,732731,747497,762373,781969,781973]
private def numbers09 : Array ℕ := #[791933,806639,821489,833269,847339,850679,894119,920651,980293,1041673,1070417,1099421,1157669,1163989,1186001,1207039,1276679,1285993,1287541,1493273,1563967,1563971,1680557,1792319,1804507,1868561,1901551,1990969,2024371,2035361,2037857,2073937,2080963,2127077,2196401,2221447,2300513,2422873,2429269,2438957,2444639,2472931,2728067,2776129,3128887,3128891,3200929,3231451,3317009,3366497,3474547,3477697,3559979,3699613,3952981,3995437,4389223,4392523,4540201,4574239,4889279,5216269,5400443,5460449]
private def numbers10 : Array ℕ := #[5615651,5719291,5781637,6258649,6258653,6281237,6805433,7444231,7530349,7573921,7668667,8366461,8625073,10444963,10535669,10762231,10921831,11315779,11973361,12006941,12485779,12517667,12521473,12522439,12522443,13159033,13757563,14283173,14724109,15291307,16427249,21522491,21726703,22214471,22266911,23491907,23893589,24338533,25045103,25046027,25047859,25047863,26819521,26931977,28566347,28872113,28976947,31216583,31631059,32066017,32854499,34039639,38884081,40803881,43801319,45443527,46811971,47821349,48356023,50095777,50095781,50647481,51085943,52567789]
private def numbers11 : Array ℕ := #[58968521,60130379,62433167,65525389,66092443,71200177,76346233,76651583,80162569,80828927,83011547,93538813,93769007,100192247,100195871,100197649,100197653,128264069,141728107,159817481,167119409,179118487,194339617,194341313,200395961,200396897,200397623,200399233,200401181,200401699,200401703,200402201,204254777,205225613,208430239,210110081,212091767,226016117,267203177,289864639,299653267,328886699,336642407,353608261,388683041,400804399,400804403,410451227,429116581,432394619,497667217,515156849,616524281,683515969,695088923,696564767,705846907,786304669,801609157,801609161,801625691,858681937,874228039,1026112553]
private def numbers12 : Array ℕ := #[1116114317,1129160971,1203665623,1257120911,1603218313,1603219063,1603228573,1603251379,1603251383,1802195671,1936085119,2734063877,3206503427,3206538407,3206541787,3206541791,3706100569,4664191513,6413084807,6413142973,6413144737,6413144741,8209024541,11401388177,12826289807,12826290293,12826393273,12826393277,15201853453,25652813779,25652813783,34204164493,45605693953,51305627651,51305640053,51305658889,51305741987,51305744797,51305898257,51305899453,51305920217,51306038869,51306038873,102612077857,102612081289,102612082207,102612213283,102612213287,205224427043,205224601301,205224628909,205224631243,205224645649,205224648257,205224986959,205224986963,273634024813,273634027061,410449974373,410449974377,820899952837,820899954887,820899955643,820900026643]
private def numbers13 : Array ℕ := #[820900086463,820900090453,820900090457,1641800257243,1641801543559,1641801561683,1641802376567,1641802401409,1641802553869,1641803905813,1641804148879,1641804156523,1641804162367,1641804881447,1641804908201,1641804982309,1641805023823,1641805023827,3283610048057,3283610440727,3283610716273]
private def table : Array (Array ℕ) := #[numbers00,numbers01,numbers02,numbers03,numbers04,numbers05,numbers06,numbers07,numbers08,numbers09,numbers10,numbers11,numbers12,numbers13]

private def rows0000 : List (ℕ × List ℕ) := [
  (0,[]),
  (2,[0]),
  (2,[0,0]),
  (3,[0,1]),
  (2,[0,2]),
  (2,[0,0,1]),
  (3,[0,0,0,0]),
  (2,[0,1,1]),
  (5,[0,4]),
  (2,[0,0,3]),
  (3,[0,1,2]),
  (2,[0,0,1,1]),
  (6,[0,0,0,2]),
  (3,[0,1,3]),
  (5,[0,8]),
  (2,[0,0,5]),
  (2,[0,9]),
  (2,[0,0,1,2]),
  (2,[0,1,4]),
  (7,[0,2,3]),
  (5,[0,0,0,1,1]),
  (3,[0,1,5]),
  (2,[0,12]),
  (3,[0,0,0,4]),
  (5,[0,0,0,0,0,1]),
  (2,[0,0,2,2]),
  (5,[0,1,6]),
  (2,[0,15]),
  (6,[0,0,1,1,1]),
  (3,[0,0,0,0,3]),
  (3,[0,1,1,3]),
  (2,[0,2,5]),
  (3,[0,0,0,6]),
  (2,[0,1,8]),
  (2,[0,0,11]),
  (6,[0,1,2,2]),
  (5,[0,0,1,5]),
  (2,[0,1,1,1,1]),
  (5,[0,22]),
  (2,[0,0,13])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0040 : Known table 40 :=
  certifyRows rows0000 (fun _ h => by omega : Known table 0) (by decide +kernel)

private def rows0040 : List (ℕ × List ℕ) := [
  (2,[0,23]),
  (2,[0,0,1,1,2]),
  (19,[0,2,7]),
  (5,[0,0,0,0,0,0,1]),
  (2,[0,0,3,3]),
  (3,[0,1,1,4]),
  (2,[0,1,2,3]),
  (3,[0,1,11]),
  (2,[0,29]),
  (3,[0,0,0,9]),
  (7,[0,3,6]),
  (7,[0,0,0,0,1,2]),
  (6,[0,2,2,2]),
  (3,[0,0,0,0,0,0,0,0]),
  (5,[0,31]),
  (2,[0,0,18]),
  (6,[0,1,1,1,2]),
  (5,[0,0,1,8]),
  (3,[0,0,0,2,3]),
  (3,[0,1,14]),
  (2,[0,0,20]),
  (5,[0,1,1,6]),
  (17,[0,2,10]),
  (10,[0,0,0,1,5]),
  (2,[0,0,21]),
  (10,[0,0,0,0,1,3]),
  (2,[0,39]),
  (2,[0,0,1,9]),
  (3,[0,0,0,0,0,4]),
  (7,[0,40]),
  (2,[0,0,1,10]),
  (2,[0,1,1,1,3]),
  (5,[0,42]),
  (2,[0,0,24]),
  (5,[0,0,1,1,4]),
  (3,[0,0,0,0,2,2]),
  (21,[0,0,0,1,6]),
  (2,[0,4,7]),
  (7,[0,2,13]),
  (5,[0,0,0,0,1,1,1])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0080 : Known table 80 :=
  certifyRows rows0040 known0040 (by decide +kernel)

private def rows0080 : List (ℕ × List ℕ) := [
  (15,[0,1,20]),
  (2,[0,5,6]),
  (3,[0,0,0,0,0,0,3]),
  (2,[0,0,2,8]),
  (3,[0,1,3,4]),
  (2,[0,49]),
  (13,[0,50]),
  (3,[0,1,1,1,1,1]),
  (2,[0,2,3,3]),
  (7,[0,1,22]),
  (5,[0,52]),
  (2,[0,0,30]),
  (2,[0,0,1,1,1,2]),
  (2,[0,1,3,5]),
  (2,[0,0,33]),
  (2,[0,58]),
  (3,[0,0,0,19]),
  (3,[0,1,2,7]),
  (5,[0,0,0,0,0,0,1,1]),
  (3,[0,0,0,0,11]),
  (7,[0,5,8]),
  (7,[0,0,0,1,2,2]),
  (3,[0,1,25]),
  (2,[0,0,1,1,6]),
  (2,[0,1,26]),
  (3,[0,0,0,0,0,0,0,2]),
  (5,[0,6,7]),
  (2,[0,0,37]),
  (2,[0,3,14]),
  (2,[0,0,1,2,4]),
  (5,[0,4,10]),
  (2,[0,0,2,2,3]),
  (11,[0,69]),
  (5,[0,1,4,4]),
  (6,[0,0,1,17]),
  (5,[0,3,15]),
  (3,[0,1,2,2,2]),
  (2,[0,0,1,1,1,3]),
  (6,[0,0,0,2,7]),
  (11,[0,0,0,0,0,0,0,0,1])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0120 : Known table 120 :=
  certifyRows rows0080 known0080 (by decide +kernel)

private def rows0120 : List (ℕ × List ℕ) := [
  (2,[0,1,31]),
  (2,[0,0,45]),
  (3,[0,0,0,25]),
  (3,[0,1,1,1,1,2]),
  (3,[0,1,32]),
  (2,[0,0,1,19]),
  (3,[0,0,0,27]),
  (2,[0,1,4,5]),
  (5,[0,78]),
  (2,[0,1,1,3,3]),
  (5,[0,81]),
  (17,[0,2,3,5]),
  (3,[0,0,0,3,6]),
  (3,[0,0,0,0,17]),
  (5,[0,88]),
  (6,[0,1,1,2,4]),
  (3,[0,0,4,8]),
  (2,[0,91]),
  (10,[0,0,1,2,6]),
  (14,[0,2,26]),
  (3,[0,1,39]),
  (3,[0,0,0,31]),
  (2,[0,0,2,15]),
  (3,[0,1,1,16]),
  (3,[0,1,41]),
  (3,[0,0,0,32]),
  (5,[0,7,9]),
  (2,[0,0,1,1,10]),
  (2,[0,1,4,6]),
  (11,[0,0,0,1,14]),
  (17,[0,2,2,8]),
  (5,[0,3,22]),
  (2,[0,1,1,2,5]),
  (7,[0,0,2,16]),
  (2,[0,99]),
  (11,[0,0,0,0,1,2,2]),
  (3,[0,0,0,0,0,0,7]),
  (2,[0,0,61]),
  (3,[0,1,2,12]),
  (3,[0,1,1,19])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0160 : Known table 160 :=
  certifyRows rows0120 known0120 (by decide +kernel)

private def rows0160 : List (ℕ × List ℕ) := [
  (2,[0,105]),
  (6,[0,0,0,3,8]),
  (10,[0,0,0,0,1,1,1,1]),
  (2,[0,0,2,2,5]),
  (13,[0,108]),
  (3,[0,1,5,6]),
  (5,[0,110]),
  (2,[0,0,3,3,3]),
  (3,[0,0,0,0,0,0,0,4]),
  (3,[0,0,0,40]),
  (7,[0,112]),
  (3,[0,1,1,1,1,1,1]),
  (6,[0,1,2,3,3]),
  (3,[0,0,0,2,11]),
  (5,[0,115]),
  (2,[0,0,70]),
  (11,[0,2,35]),
  (2,[0,1,1,2,6]),
  (19,[0,7,12]),
  (3,[0,1,54]),
  (11,[0,0,1,3,7]),
  (3,[0,0,0,0,0,0,2,2]),
  (2,[0,122]),
  (11,[0,0,0,1,1,8]),
  (2,[0,0,1,33]),
  (2,[0,0,1,1,14]),
  (3,[0,0,0,0,0,15]),
  (3,[0,0,3,17]),
  (3,[0,1,3,12]),
  (2,[0,0,79]),
  (2,[0,0,1,2,9]),
  (7,[0,0,0,1,20]),
  (6,[0,1,60]),
  (5,[0,0,0,0,1,11]),
  (6,[0,2,41]),
  (6,[0,1,63]),
  (2,[0,132]),
  (3,[0,0,0,50]),
  (2,[0,0,87]),
  (2,[0,0,6,9])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0200 : Known table 200 :=
  certifyRows rows0160 known0160 (by decide +kernel)

private def rows0200 : List (ℕ × List ℕ) := [
  (5,[0,3,4,5]),
  (2,[0,0,1,5,5]),
  (5,[0,139]),
  (2,[0,1,66]),
  (5,[0,3,34]),
  (2,[0,141]),
  (7,[0,2,46]),
  (2,[0,1,2,19]),
  (10,[0,0,0,1,23]),
  (5,[0,146]),
  (2,[0,0,5,13]),
  (7,[0,1,1,2,2,2]),
  (2,[0,4,26]),
  (3,[0,0,0,0,0,19]),
  (7,[0,0,1,1,2,5]),
  (2,[0,0,7,10]),
  (5,[0,1,74]),
  (6,[0,2,51]),
  (6,[0,0,0,2,17]),
  (17,[0,0,0,1,1,2,3]),
  (2,[0,1,1,1,14]),
  (7,[0,2,3,11]),
  (3,[0,0,0,0,37]),
  (3,[0,1,1,1,3,3]),
  (5,[0,4,4,4]),
  (2,[0,0,1,47]),
  (2,[0,1,1,34]),
  (5,[0,6,21]),
  (3,[0,0,0,0,0,0,13]),
  (3,[0,1,83]),
  (5,[0,0,0,0,1,16]),
  (2,[0,0,2,4,5]),
  (13,[0,0,0,1,1,12]),
  (3,[0,0,0,3,15]),
  (5,[0,176]),
  (6,[0,0,1,1,2,6]),
  (6,[0,0,1,3,11]),
  (3,[0,1,6,10]),
  (2,[0,1,1,1,16]),
  (11,[0,2,4,9])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0240 : Known table 240 :=
  certifyRows rows0200 known0200 (by decide +kernel)

private def rows0240 : List (ℕ × List ℕ) := [
  (6,[0,0,1,55]),
  (3,[0,1,2,28]),
  (2,[0,6,24]),
  (3,[0,0,3,4,4]),
  (5,[0,5,31]),
  (2,[0,0,125]),
  (7,[0,0,0,0,0,0,0,1,1,1]),
  (2,[0,189]),
  (2,[0,0,129]),
  (3,[0,0,0,0,0,29]),
  (5,[0,194]),
  (7,[0,1,3,23]),
  (2,[0,0,5,20]),
  (3,[0,1,3,3,5]),
  (2,[0,0,1,1,27]),
  (2,[0,1,1,3,10]),
  (3,[0,1,1,1,20]),
  (5,[0,200]),
  (2,[0,3,3,12]),
  (3,[0,0,0,0,4,8]),
  (2,[0,2,76]),
  (5,[0,0,0,0,1,23]),
  (2,[0,0,144]),
  (3,[0,1,1,5,7]),
  (3,[0,0,0,0,0,0,0,2,3]),
  (2,[0,1,116]),
  (3,[0,1,1,52]),
  (2,[0,213]),
  (11,[0,0,0,0,1,2,7]),
  (5,[0,9,21]),
  (2,[0,1,5,16]),
  (5,[0,4,46]),
  (2,[0,1,120]),
  (17,[0,0,0,1,44]),
  (2,[0,0,8,15]),
  (2,[0,0,1,1,32]),
  (6,[0,0,1,2,2,6]),
  (2,[0,1,128]),
  (7,[0,3,5,9]),
  (2,[0,0,165])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0280 : Known table 280 :=
  certifyRows rows0240 known0240 (by decide +kernel)

private def rows0280 : List (ℕ × List ℕ) := [
  (3,[0,0,0,0,65]),
  (3,[0,1,4,22]),
  (3,[0,1,3,31]),
  (2,[0,228]),
  (13,[0,10,23]),
  (2,[0,0,1,84]),
  (2,[0,0,2,3,12]),
  (6,[0,1,3,33]),
  (31,[0,0,0,1,2,3,3]),
  (3,[0,0,0,4,18]),
  (2,[0,2,101]),
  (2,[0,0,4,32]),
  (5,[0,234]),
  (17,[0,1,136]),
  (5,[0,1,1,66]),
  (2,[0,0,179]),
  (3,[0,1,1,2,20]),
  (2,[0,0,1,1,4,6]),
  (2,[0,243]),
  (2,[0,245]),
  (3,[0,0,0,0,3,17]),
  (3,[0,0,0,0,0,0,28]),
  (3,[0,0,0,0,2,23]),
  (5,[0,3,91]),
  (3,[0,0,0,9,10]),
  (7,[0,0,0,1,61]),
  (5,[0,7,44]),
  (7,[0,0,1,1,2,13]),
  (2,[0,0,5,35]),
  (2,[0,0,4,40]),
  (2,[0,0,201]),
  (11,[0,2,124]),
  (13,[0,0,0,1,2,19]),
  (3,[0,1,169]),
  (5,[0,0,1,1,5,7]),
  (2,[0,0,8,25]),
  (2,[0,0,1,1,2,2,4]),
  (3,[0,1,4,35]),
  (3,[0,0,2,90]),
  (2,[0,1,9,16])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0320 : Known table 320 :=
  certifyRows rows0280 known0280 (by decide +kernel)

private def rows0320 : List (ℕ × List ℕ) := [
  (10,[0,0,0,0,0,1,27]),
  (2,[0,0,223]),
  (2,[0,0,225]),
  (2,[0,0,229]),
  (5,[0,8,51]),
  (3,[0,0,0,168]),
  (3,[0,1,3,55]),
  (2,[0,0,1,8,12]),
  (2,[0,1,196]),
  (5,[0,16,24]),
  (11,[0,2,10,11]),
  (2,[0,286]),
  (7,[0,0,0,1,87]),
  (2,[0,0,232]),
  (3,[0,0,0,174]),
  (3,[0,0,0,2,3,13]),
  (13,[0,0,0,0,1,52]),
  (5,[0,3,7,14]),
  (13,[0,0,0,0,1,2,15]),
  (7,[0,2,159]),
  (2,[0,1,1,3,26]),
  (2,[0,1,2,81]),
  (10,[0,0,2,4,17]),
  (7,[0,0,0,0,0,1,2,9]),
  (2,[0,304]),
  (10,[0,1,2,88]),
  (17,[0,14,36]),
  (3,[0,0,0,0,3,3,7]),
  (5,[0,0,1,1,1,1,3,3]),
  (5,[0,15,35]),
  (2,[0,0,1,5,26]),
  (2,[0,0,1,167]),
  (2,[0,0,1,5,27]),
  (7,[0,8,70]),
  (2,[0,0,1,171]),
  (19,[0,0,0,0,0,1,2,11]),
  (2,[0,0,263]),
  (3,[0,0,0,0,0,0,0,0,0,2,3]),
  (2,[0,0,270]),
  (13,[0,0,0,0,1,2,3,4])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0360 : Known table 360 :=
  certifyRows rows0320 known0320 (by decide +kernel)

private def rows0360 : List (ℕ × List ℕ) := [
  (2,[0,0,1,8,18]),
  (2,[0,0,2,2,4,6]),
  (11,[0,2,4,39]),
  (2,[0,0,1,3,48]),
  (5,[0,0,0,1,4,20]),
  (2,[0,1,6,42]),
  (2,[0,0,1,8,19]),
  (2,[0,1,1,149]),
  (5,[0,4,8,12]),
  (2,[0,321]),
  (2,[0,322]),
  (2,[0,0,2,2,3,10]),
  (17,[0,0,0,1,1,2,17]),
  (6,[0,1,1,158]),
  (3,[0,0,0,0,0,0,2,19]),
  (2,[0,0,9,44]),
  (5,[0,330]),
  (3,[0,1,1,1,3,17]),
  (2,[0,0,7,61]),
  (2,[0,0,287]),
  (3,[0,0,0,0,172]),
  (5,[0,5,131]),
  (5,[0,0,0,1,1,1,1,11]),
  (3,[0,0,2,4,28]),
  (3,[0,0,0,2,102]),
  (2,[0,0,293]),
  (7,[0,2,2,88]),
  (14,[0,0,0,1,1,1,2,8]),
  (5,[0,19,41]),
  (2,[0,1,2,127]),
  (3,[0,0,0,7,39]),
  (5,[0,4,155]),
  (13,[0,23,35]),
  (3,[0,0,2,7,19]),
  (2,[0,1,265]),
  (2,[0,0,1,1,117]),
  (6,[0,1,1,1,2,25]),
  (3,[0,1,16,21]),
  (10,[0,0,0,0,1,100]),
  (2,[0,14,61])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0400 : Known table 400 :=
  certifyRows rows0360 known0360 (by decide +kernel)

private def rows0400 : List (ℕ × List ℕ) := [
  (6,[0,1,1,2,66]),
  (6,[0,0,1,2,8,8]),
  (3,[0,0,0,257]),
  (6,[0,0,0,0,2,4,11]),
  (5,[0,4,6,23]),
  (3,[0,1,285]),
  (2,[0,0,1,3,74]),
  (19,[0,353]),
  (2,[0,1,294]),
  (3,[0,1,1,205]),
  (5,[0,3,228]),
  (2,[0,1,3,3,33]),
  (2,[0,0,1,1,1,1,30]),
  (5,[0,1,10,48]),
  (7,[0,369]),
  (23,[0,0,0,1,1,2,3,6]),
  (3,[0,1,7,71]),
  (2,[0,371]),
  (3,[0,0,0,0,0,0,3,24]),
  (2,[0,0,2,2,2,23]),
  (2,[0,375]),
  (3,[0,0,2,2,2,2,7]),
  (7,[0,0,0,0,0,0,1,52]),
  (2,[0,0,336]),
  (5,[0,386]),
  (2,[0,0,3,192]),
  (11,[0,0,1,3,7,10]),
  (2,[0,3,250]),
  (5,[0,1,13,45]),
  (5,[0,388]),
  (3,[0,1,1,5,47]),
  (2,[0,32,43]),
  (11,[0,5,202]),
  (2,[0,0,1,1,7,21]),
  (5,[0,0,0,0,1,1,71]),
  (2,[0,0,3,3,59]),
  (3,[0,1,1,10,25]),
  (2,[0,1,3,7,19]),
  (2,[0,0,3,207]),
  (7,[0,0,0,0,0,1,2,30])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0440 : Known table 440 :=
  certifyRows rows0400 known0400 (by decide +kernel)

private def rows0440 : List (ℕ × List ℕ) := [
  (17,[0,0,0,0,0,0,0,0,0,0,0,0,1,2]),
  (2,[0,0,6,131]),
  (5,[0,1,11,58]),
  (2,[0,5,218]),
  (2,[0,403]),
  (2,[0,0,19,49]),
  (3,[0,0,0,0,2,2,5,5]),
  (11,[0,0,0,1,1,5,20]),
  (7,[0,407]),
  (5,[0,0,0,1,3,76]),
  (2,[0,1,331]),
  (3,[0,0,2,247]),
  (3,[0,1,19,37]),
  (2,[0,0,3,4,50]),
  (2,[0,3,278]),
  (2,[0,0,1,2,2,5,7]),
  (3,[0,0,0,2,195]),
  (3,[0,1,4,150]),
  (5,[0,1,15,50]),
  (2,[0,13,130]),
  (11,[0,0,0,1,7,39]),
  (5,[0,0,0,1,3,86]),
  (2,[0,0,1,1,1,1,1,22]),
  (2,[0,0,367]),
  (6,[0,1,1,266]),
  (3,[0,1,3,3,57]),
  (3,[0,0,0,3,175]),
  (6,[0,1,2,3,5,10]),
  (3,[0,1,1,1,184]),
  (2,[0,0,1,2,11,13]),
  (3,[0,0,0,0,13,33]),
  (2,[0,1,349]),
  (3,[0,0,0,335]),
  (5,[0,0,0,1,258]),
  (2,[0,0,2,3,5,15]),
  (2,[0,0,2,2,3,33]),
  (2,[0,0,11,109]),
  (2,[0,425]),
  (7,[0,3,7,72]),
  (3,[0,1,31,31])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0480 : Known table 480 :=
  certifyRows rows0440 known0440 (by decide +kernel)

private def rows0480 : List (ℕ × List ℕ) := [
  (10,[0,6,9,27]),
  (6,[0,2,4,134]),
  (2,[0,435]),
  (5,[0,1,361]),
  (2,[0,30,85]),
  (2,[0,0,2,292]),
  (3,[0,0,0,5,154]),
  (3,[0,1,5,180]),
  (6,[0,2,26,30]),
  (2,[0,445]),
  (2,[0,451]),
  (3,[0,1,380]),
  (2,[0,1,381]),
  (2,[0,453]),
  (2,[0,456]),
  (7,[0,0,0,1,13,35]),
  (10,[0,1,2,2,140]),
  (7,[0,3,3,182]),
  (3,[0,0,0,0,0,17,22]),
  (2,[0,1,396]),
  (2,[0,2,3,9,22]),
  (3,[0,1,398]),
  (11,[0,51,69]),
  (3,[0,1,1,1,1,9,11]),
  (3,[0,0,0,5,8,20]),
  (3,[0,1,1,317]),
  (7,[0,0,0,1,306]),
  (7,[0,0,0,1,310]),
  (2,[0,0,29,78]),
  (5,[0,0,1,4,173]),
  (2,[0,476]),
  (5,[0,480]),
  (3,[0,1,20,87]),
  (5,[0,481]),
  (7,[0,1,1,1,2,2,3,8]),
  (7,[0,0,1,24,44]),
  (2,[0,0,2,333]),
  (11,[0,0,0,0,0,1,3,69]),
  (3,[0,0,2,7,107]),
  (7,[0,0,0,1,324])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0520 : Known table 520 :=
  certifyRows rows0480 known0480 (by decide +kernel)

private def rows0520 : List (ℕ × List ℕ) := [
  (2,[0,1,16,119]),
  (2,[0,1,420]),
  (3,[0,0,0,25,67]),
  (10,[0,0,0,1,10,73]),
  (2,[0,0,458]),
  (2,[0,2,14,108]),
  (2,[0,51,107]),
  (5,[0,0,1,391]),
  (6,[0,1,1,1,1,1,109]),
  (2,[0,0,462]),
  (17,[0,5,337]),
  (2,[0,0,15,178]),
  (5,[0,0,0,1,1,1,177]),
  (2,[0,0,1,2,7,60]),
  (5,[0,500]),
  (2,[0,0,3,5,8,12]),
  (11,[0,1,440]),
  (3,[0,0,0,0,0,0,2,5,23]),
  (3,[0,0,0,0,10,116]),
  (5,[0,0,0,1,1,1,3,52]),
  (3,[0,0,0,0,0,0,0,0,0,3,27]),
  (2,[0,0,1,1,1,1,1,75]),
  (17,[0,0,0,0,1,14,39]),
  (2,[0,1,444]),
  (10,[0,4,355]),
  (2,[0,0,10,237]),
  (5,[0,0,0,1,1,1,8,21]),
  (3,[0,1,1,1,1,2,89]),
  (7,[0,0,1,5,221]),
  (3,[0,1,446]),
  (2,[0,0,8,264]),
  (2,[0,1,1,4,205]),
  (5,[0,513]),
  (11,[0,0,0,0,0,0,0,0,0,1,59]),
  (3,[0,0,0,0,0,0,0,247]),
  (6,[0,0,1,4,248]),
  (7,[0,0,0,0,1,20,32]),
  (5,[0,0,1,1,3,199]),
  (7,[0,2,430]),
  (2,[0,1,5,298])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0560 : Known table 560 :=
  certifyRows rows0520 known0520 (by decide +kernel)

private def rows0560 : List (ℕ × List ℕ) := [
  (2,[0,0,1,1,1,1,1,4,15]),
  (2,[0,0,22,187]),
  (2,[0,0,1,421]),
  (2,[0,1,3,3,8,23]),
  (2,[0,51,163]),
  (2,[0,5,384]),
  (5,[0,0,1,431]),
  (3,[0,1,8,10,34]),
  (2,[0,45,182]),
  (3,[0,1,5,7,80]),
  (2,[0,8,345]),
  (2,[0,2,14,178]),
  (3,[0,0,0,47,77]),
  (2,[0,0,1,1,1,1,5,41]),
  (7,[0,0,0,0,1,4,173]),
  (2,[0,0,509]),
  (3,[0,0,9,299]),
  (7,[0,3,3,311]),
  (3,[0,0,0,0,428]),
  (2,[0,0,1,452]),
  (10,[0,1,491]),
  (7,[0,8,360]),
  (7,[0,38,225]),
  (2,[0,2,2,358]),
  (2,[0,0,1,35,92]),
  (10,[0,0,0,1,417]),
  (3,[0,0,0,0,34,82]),
  (2,[0,0,2,3,308]),
  (2,[0,0,523]),
  (2,[0,0,1,1,3,10,34]),
  (3,[0,0,0,0,2,2,2,99]),
  (6,[0,1,3,9,135]),
  (23,[0,5,424]),
  (5,[0,0,0,1,1,15,65]),
  (6,[0,0,1,1,2,8,62]),
  (3,[0,0,0,4,19,50]),
  (5,[0,1,1,6,7,55]),
  (2,[0,2,9,280]),
  (2,[0,0,16,302]),
  (7,[0,4,53,64])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0600 : Known table 600 :=
  certifyRows rows0560 known0560 (by decide +kernel)

private def rows0600 : List (ℕ × List ℕ) := [
  (2,[0,1,4,7,170]),
  (6,[0,0,0,0,2,379]),
  (6,[0,1,2,2,3,194]),
  (11,[0,0,0,1,3,3,185]),
  (2,[0,1,1,2,22,56]),
  (3,[0,0,0,0,0,2,338]),
  (3,[0,0,0,0,0,13,173]),
  (5,[0,0,0,0,1,416]),
  (2,[0,1,1,5,314]),
  (2,[0,0,3,457]),
  (3,[0,0,0,0,2,2,6,6,7]),
  (3,[0,1,537]),
  (5,[0,0,0,0,0,9,11,18]),
  (5,[0,0,0,1,1,1,1,251]),
  (2,[0,0,1,24,204]),
  (2,[0,0,5,6,10,23]),
  (7,[0,3,504]),
  (12,[0,1,1,1,1,2,13,19]),
  (2,[0,4,4,325]),
  (7,[0,0,0,0,0,0,1,7,118]),
  (11,[0,1,1,503]),
  (2,[0,2,33,211]),
  (19,[0,0,0,0,0,1,405]),
  (2,[0,1,1,2,2,13,38]),
  (3,[0,0,0,0,71,93]),
  (3,[0,0,0,0,0,3,3,7,29]),
  (2,[0,1,22,301]),
  (5,[0,0,0,0,0,0,1,16,61]),
  (2,[0,10,18,126]),
  (2,[0,0,1,1,3,15,57]),
  (2,[0,0,1,1,2,372]),
  (2,[0,0,1,20,268]),
  (6,[0,1,46,247]),
  (2,[0,1,1,1,464]),
  (11,[0,0,0,1,2,2,3,8,14]),
  (3,[0,1,573]),
  (13,[0,616]),
  (10,[0,0,1,553]),
  (2,[0,54,319]),
  (3,[0,0,0,0,0,3,7,160])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0640 : Known table 640 :=
  certifyRows rows0600 known0600 (by decide +kernel)

private def rows0640 : List (ℕ × List ℕ) := [
  (2,[0,2,2,10,250]),
  (15,[0,1,2,62,103]),
  (15,[0,0,1,1,3,376]),
  (7,[0,0,0,1,4,35,36]),
  (2,[0,0,6,10,233]),
  (3,[0,0,5,45,102]),
  (3,[0,0,0,581]),
  (6,[0,1,2,518]),
  (2,[0,0,1,3,36,97]),
  (7,[0,0,0,0,0,1,2,10,91]),
  (3,[0,1,1,6,7,164]),
  (2,[0,0,1,2,7,12,40]),
  (5,[0,0,0,0,1,506]),
  (2,[0,1,4,4,344]),
  (2,[0,0,4,5,29,37]),
  (6,[0,1,2,17,288]),
  (3,[0,1,2,35,217]),
  (2,[0,1,6,482]),
  (29,[0,0,0,0,1,2,3,303]),
  (2,[0,0,2,4,434]),
  (2,[0,1,608]),
  (2,[0,3,582]),
  (10,[0,0,0,0,0,0,0,0,0,0,0,0,1,137]),
  (3,[0,1,1,1,1,6,267]),
  (2,[0,8,520]),
  (5,[0,0,0,1,12,13,62]),
  (17,[0,1,1,3,5,11,48]),
  (2,[0,0,106,284]),
  (6,[0,0,1,1,3,3,6,88]),
  (2,[0,1,1,96,175]),
  (6,[0,0,0,0,7,433]),
  (2,[0,2,4,510]),
  (5,[0,1,1,591]),
  (11,[0,2,611]),
  (7,[0,2,23,30,44]),
  (2,[0,23,56,87]),
  (2,[0,0,85,339]),
  (2,[0,0,1,114,229]),
  (5,[0,235,260]),
  (2,[0,190,304])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0680 : Known table 680 :=
  certifyRows rows0640 known0640 (by decide +kernel)

private def rows0680 : List (ℕ × List ℕ) := [
  (3,[0,1,4,539]),
  (5,[0,3,65,279]),
  (19,[0,0,0,0,0,0,1,2,3,5,61]),
  (3,[0,0,0,625]),
  (2,[0,667]),
  (3,[0,0,0,0,600]),
  (5,[0,1,19,52,56]),
  (5,[0,7,578]),
  (3,[0,1,1,13,411]),
  (5,[0,0,0,0,0,1,533]),
  (2,[0,670]),
  (3,[0,1,1,42,316]),
  (7,[0,0,0,0,1,2,498]),
  (3,[0,0,0,2,5,31,100]),
  (7,[0,4,603]),
  (3,[0,1,649]),
  (2,[0,1,1,2,37,239]),
  (2,[0,0,9,550]),
  (11,[0,1,4,5,436]),
  (5,[0,0,0,0,0,1,558]),
  (11,[0,0,2,3,7,11,91]),
  (3,[0,0,0,2,5,39,95]),
  (5,[0,43,489]),
  (2,[0,0,1,3,3,5,5,8,8]),
  (6,[0,0,0,2,5,35,116]),
  (2,[0,3,4,94,111]),
  (5,[0,687]),
  (2,[0,0,1,639]),
  (3,[0,1,5,580]),
  (17,[0,0,0,0,1,17,385]),
  (10,[0,0,0,1,18,21,101]),
  (5,[0,3,3,3,9,254]),
  (26,[0,0,0,1,1,1,31,230]),
  (5,[0,7,609]),
  (2,[0,23,555]),
  (2,[0,0,1,11,42,146]),
  (5,[0,9,25,349]),
  (5,[0,3,4,569]),
  (37,[0,2,9,27,240]),
  (7,[0,0,0,0,1,1,1,1,1,389])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0720 : Known table 720 :=
  certifyRows rows0680 known0680 (by decide +kernel)

private def rows0720 : List (ℕ × List ℕ) := [
  (2,[0,0,85,432]),
  (2,[0,0,689]),
  (3,[0,1,5,7,470]),
  (3,[0,0,0,2,631]),
  (3,[0,0,0,0,653]),
  (3,[0,1,1,1,624]),
  (7,[0,0,0,0,0,1,604]),
  (3,[0,0,0,0,0,0,4,12,297]),
  (6,[0,0,0,2,23,41,62]),
  (3,[0,0,0,0,0,3,10,399]),
  (5,[0,83,514]),
  (5,[0,0,0,0,0,0,0,1,4,4,7,48]),
  (2,[0,0,2,3,3,3,31,47]),
  (3,[0,1,3,69,341]),
  (5,[0,7,14,483]),
  (3,[0,0,0,2,2,114,166]),
  (3,[0,0,0,4,4,511]),
  (5,[0,0,7,7,492]),
  (3,[0,1,15,60,210]),
  (3,[0,0,0,0,0,0,0,2,49,168]),
  (5,[0,216,419]),
  (2,[0,0,296,313]),
  (3,[0,0,0,25,532]),
  (7,[0,1,1,3,612]),
  (3,[0,1,4,634]),
  (2,[0,3,675]),
  (5,[0,326,347]),
  (2,[0,0,1,2,11,14,243]),
  (3,[0,0,0,0,0,2,614]),
  (3,[0,1,1,674]),
  (2,[0,735]),
  (2,[0,737]),
  (2,[0,0,1,1,2,14,427]),
  (2,[0,8,26,54,66]),
  (5,[0,0,0,0,1,55,410]),
  (3,[0,0,0,0,6,14,16,110]),
  (3,[0,0,0,2,10,557]),
  (7,[0,0,0,0,0,0,1,628]),
  (2,[0,4,14,106,140]),
  (5,[0,6,143,364])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0760 : Known table 760 :=
  certifyRows rows0720 known0720 (by decide +kernel)

private def rows0760 : List (ℕ × List ℕ) := [
  (2,[0,1,1,1,46,441]),
  (7,[0,0,1,707]),
  (2,[0,0,1,1,1,8,529]),
  (3,[0,0,0,2,4,6,10,246]),
  (2,[0,2,712]),
  (10,[0,0,0,0,1,1,3,38,276]),
  (11,[0,1,7,650]),
  (3,[0,0,0,721]),
  (2,[0,0,17,635]),
  (15,[0,1,1,2,3,599]),
  (3,[0,1,26,161,176]),
  (7,[0,2,13,104,272]),
  (5,[0,0,0,1,1,1,8,529]),
  (6,[0,1,742]),
  (2,[0,0,1,1,1,4,68,253]),
  (2,[0,1,1,15,598]),
  (5,[0,764]),
  (12,[0,1,2,4,6,528]),
  (3,[0,1,4,16,557]),
  (2,[0,0,757]),
  (2,[0,3,312,392]),
  (5,[0,356,468]),
  (5,[0,1,3,710]),
  (13,[0,2,20,633]),
  (7,[0,0,0,1,1,1,1,641]),
  (5,[0,0,0,1,727]),
  (5,[0,22,32,522]),
  (5,[0,0,1,24,26,34,69]),
  (5,[0,0,0,0,0,1,6,14,466]),
  (2,[0,0,2,8,209,295]),
  (2,[0,0,2,751]),
  (3,[0,0,0,0,197,538]),
  (5,[0,4,17,162,305]),
  (2,[0,0,28,74,455]),
  (5,[0,0,0,1,1,3,3,4,531]),
  (2,[0,0,366,499]),
  (2,[0,0,1,1,19,197,236]),
  (2,[0,1,1,1,61,109,214]),
  (5,[0,6,10,677]),
  (2,[0,0,1,6,9,642])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0800 : Known table 800 :=
  certifyRows rows0760 known0760 (by decide +kernel)

private def rows0800 : List (ℕ × List ℕ) := [
  (5,[0,0,0,0,0,0,0,0,0,1,1,1,3,3,5,277]),
  (2,[0,2,2,767]),
  (2,[0,0,188,647]),
  (17,[0,0,0,1,4,726]),
  (2,[0,212,657]),
  (2,[0,0,1,6,323,374]),
  (3,[0,0,0,0,10,37,566]),
  (2,[0,0,1,191,615]),
  (3,[0,0,0,32,696]),
  (2,[0,0,1,3,114,579]),
  (5,[0,0,0,4,10,80,415]),
  (5,[0,0,0,0,0,1,1,1,1,13,583]),
  (17,[0,0,0,1,22,30,549]),
  (3,[0,1,16,743]),
  (2,[0,1,6,300,493]),
  (5,[0,4,785]),
  (2,[0,13,152,606]),
  (2,[0,0,2,2,249,561]),
  (2,[0,0,1,5,157,586]),
  (2,[0,1,8,25,668]),
  (17,[0,0,0,0,1,4,748]),
  (3,[0,0,0,0,0,0,17,703]),
  (6,[0,1,799]),
  (2,[0,334,652]),
  (2,[0,0,1,9,761]),
  (10,[0,0,2,12,256,467]),
  (5,[0,0,1,1,791]),
  (3,[0,0,0,5,44,83,418]),
  (5,[0,0,1,17,116,595]),
  (5,[0,4,10,770]),
  (2,[0,5,17,57,601]),
  (2,[0,1,13,400,478]),
  (3,[0,1,1,1,796]),
  (2,[0,0,1,5,17,18,594]),
  (3,[0,0,0,15,778]),
  (2,[0,1,63,766]),
  (3,[0,1,4,4,289,540]),
  (2,[0,343,704]),
  (5,[0,4,9,10,714]),
  (17,[0,0,0,0,0,0,0,1,5,745])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0840 : Known table 840 :=
  certifyRows rows0800 known0800 (by decide +kernel)

private def rows0840 : List (ℕ × List ℕ) := [
  (6,[0,0,1,231,697]),
  (5,[0,0,1,3,14,89,125,133]),
  (3,[0,1,824]),
  (2,[0,1,1,8,244,589]),
  (3,[0,1,825]),
  (5,[0,7,450,564]),
  (3,[0,0,0,2,2,790]),
  (6,[0,0,1,1,800]),
  (3,[0,1,556,562]),
  (2,[0,4,13,33,660]),
  (3,[0,0,0,5,10,10,690]),
  (5,[0,3,3,3,4,23,636]),
  (5,[0,0,0,0,1,104,222,414])]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem known0853 : Known table 853 :=
  certifyRows rows0840 known0840 (by decide +kernel)

private def lookup := certifiedAt known0853


private def state000 : State := ⟨556,1127,499,(494,499) :: (158,163) :: (74,79) :: (32,37) :: (8,13) :: initial.records⟩
private def groups000 : List Segment := [
  .small [6,2,1,2,19,9,33,9,75,2,1,14,4,1,5,4,1,6,1,10,3,5,1,5,2,7,3,7,25,4,1,4,1,7,8,3,201,9,19,5,2,1,2,1,16,1,1,5]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid000 : Valid state000 :=
  segments_valid lookup groups000 initial_valid (by decide +kernel)

private def state001 : State := ⟨11960,23715,11443,(11438,11443) :: (5498,5503) :: (2678,2683) :: (1274,1279) :: state000.records⟩
private def groups001 : List Segment := [
  .small [1,14,4,9,16,5,5,1,34,1,1,2,1,2,1],
  .large 621 [159] [160],
  .small [25,2,5,1,21,2,1,12],
  .large 1335 [226] [227],
  .small [2,1,31,8,3,2,4,6,11,18,6,1,8,1,2,1],
  .large 2715 [282] [283],
  .small [2,1,3,34,5,46,9,1,1,2,1,6,1,5,16,2,7,1,4,4,1,6,1,10,3,5,4,1,2,1,7,3,6,1,2,2,1,4,1,6,1,64,2],
  .large 5655 [328] [329],
  .small [2,1,5,1,14,4,34,2,8,1,2,1,8,113,5,1,3,3,10,3,1,2,1,20,4,12,4,2,4,1,6,1,12,1,4,1,4,1,6,1,117,1,1,1,3,46,5,4,2,2,1,2,1,19,5,1,1,1]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid001 : Valid state001 :=
  segments_valid lookup groups001 valid000 (by decide +kernel)

private def state002 : State := ⟨195549,390221,194809,(194804,194809) :: (96452,96457) :: (48188,48193) :: (23972,23977) :: state001.records⟩
private def groups002 : List Segment := [
  .small [2,1,15,2,1,2],
  .large 11989 [382] [383],
  .small [9,93,31,2,3,3,6,1,4,1],
  .large 24063 [422] [423],
  .small [2,1,8,1,2,1,8,4,4,1,1],
  .large 48231 [473] [474],
  .small [10,44,3,1,4,1,18,10,7,1,59,1,2,17,5,9,1,2,20,141,1,3,14,1,34,8,1,4,1,2,2,1,1,8,1,2,1,16,2,8,1,2,1,4,3,5,3,1,1,1,8,1,2,1,10,4,2,1,1,8,1,2,1,11,11,4,1,2,1,194,2,1,1,8,1,2,1,16,2,9,1,1,1,3,3,1,4,1,6,107,1,14,4,2,1,2,1,11],
  .large 97390 [507] [508],
  .small [208,8,3,6,1,4,1],
  .large 466 [541] [76,132],
  .small [8,1,4,1,20,4,10]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid002 : Valid state002 :=
  segments_valid lookup groups002 valid001 (by decide +kernel)

private def state003 : State := ⟨6258660,12517321,6258649,(6258644,6258649) :: (3128882,3128887) :: (1563962,1563967) :: (781964,781969) :: (390734,390739) :: state002.records⟩
private def groups003 : List Segment := [
  .small [1,6,1,8,9],
  .large 541 [542] [57,168],
  .small [5,1,8,1,2,1,37,9,1,6,1,36,3,9,5,1,20,4],
  .large 194469 [543] [544],
  .small [18,11,4,3,200,1,8,1,2,1,11],
  .large 390970 [574] [575],
  .small [49,2],
  .large 781947 [596] [597],
  .small [176,1,113,1,6,1,4,1,82,2,1,3,1,1,4,1,6,1,6,34,2,177,3,8,3,1,8,1,2,1,23,3,1,2,1,2,4,7],
  .large 1564226 [620] [621],
  .small [18,156,3,1,4,1,7,4,1,9,3,1,4,1,5,1,13,7,3,1,3,2,1,8,1,2,1,10,72,2,11,2,5,4,1,6,1,7,5,1,5,1,3,1,1,8,1,2,1,102,6,9,3,6,1,4,1,8,2,2,3,3],
  .large 3129201 [643] [644],
  .small [6,10]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid003 : Valid state003 :=
  segments_valid lookup groups003 valid002 (by decide +kernel)

private def state004 : State := ⟨12523010,25046025,12522439,(12522434,12522439) :: state003.records⟩
private def groups004 : List Segment := [
  .small [10,1,64,4,1,1,1,1,28,9,5,4,1,6,1,11,1,1,5,4,1,6,1,31,5,4,22,4,5,1,1,4,1],
  .large 1245 [223,273] [661],
  .small [25,4,1,2,1,3,3,1,4,1,15,97,5,3,11,1,2,1,2,1,95,1,9,2,1,8,1,2,1,10],
  .large 681 [84,394] [203,290],
  .small [5,1,5,8,52,4,1,1,8,1,2,1],
  .large 370 [662] [98,371],
  .small [94,67,3,25,1,4,2,1,2,1,6,6,4,1,6,1,26,4,2,1,2,1],
  .large 6260571 [663] [664],
  .small [6,31,2,23,4,3,6,1,4,1,18,6,1,5,4,1,1,8,1,2,1,5,2],
  .large 350 [116,406] [678],
  .small [9,1,5,4,1,6,1,14,4,4,1,1,3,20,1,5,1,8,1]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid004 : Valid state004 :=
  segments_valid lookup groups004 valid003 (by decide +kernel)

private def state005 : State := ⟨50099758,100196605,50095777,(50095772,50095777) :: (25047854,25047859) :: state004.records⟩
private def groups005 : List Segment := [
  .small [2,1],
  .large 2539 [186,346] [679],
  .small [5,2,1,2,1,15,3,9,3,6,1,4,1],
  .large 12522249 [680] [681],
  .small [10,2,3,1,4,1,5,1],
  .large 25047891 [699] [700],
  .small [10,12,5,1,5,4,1,6,1,20,2,1,1,8,1,2,1,5,1,25,5,1,4,1,10,2,3,3,6,1,4,1,25,10,1,8,1,2,1,10,2,4,1,6,1,22,1,1,8,1,2,1,8,4,4,1,6,1,31,13,31,3,26,4,9,8,6,1,1,4,1],
  .large 2845 [198,429] [717],
  .small [5,21,3,1,5,4,1,6,1,10,8,4,1,1,3,3,3,3,6,1,4,1,39,6,3,31,3,2,18,2,1,2,1,8,1,3,35,3,29,5,47,22,3,6],
  .large 341 [59,87,113] [718],
  .small [12]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid005 : Valid state005 :=
  segments_valid lookup groups005 valid004 (by decide +kernel)

private def state006 : State := ⟨100199678,200397365,100197649,(100197644,100197649) :: state005.records⟩
private def groups006 : List Segment := [
  .small [5,6,1,6,1,17,1,4,1,6,1,8,4,3,50,7,1,4,1,81,5,8,1,6,1],
  .large 50097657 [719] [720],
  .small [34,5,2,4,110,1,2,1,3,3,1,4,1,2,3,1,8,1,2,1,13,4,1,8,1,2,1,10,16,1,2,1,11,1,10,29,3,2,1,2,1,1,5,1,5,4,1,2,2,4,1,1,7,2],
  .large 955 [106,525] [728],
  .small [5,1,4,1,15,9,64,2,7,20,3,5,1,6,2,1,4,6,5,4,1,1,5,1,3,3,8,4,2],
  .large 393 [62,568] [729],
  .small [1,9,3,6,1,3,1,1,5,1,8,1,2,1,11,9,4,2,1,3,6,1,2,2,1,8,7,3,6,1,4,1,33]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid006 : Valid state006 :=
  segments_valid lookup groups006 valid005 (by decide +kernel)

private def state007 : State := ⟨400804630,801609143,400804399,(400804394,400804399) :: (200401694,200401699) :: state006.records⟩
private def groups007 : List Segment := [
  .small [3,8,1,2,1,6,6,4,1,1,8,1,1,1,1,7,5,5,1,8,1,2,1,10],
  .large 717 [147,505] [730],
  .small [10,1,14,10,5,1,7,5,1,22,1,10,8,5,1,11,20,5,3,3,4,2,1,1,4,15,3,18,6,114,6],
  .large 1306 [731] [183,485],
  .small [7,9,1,2,1,24,5,6,1,1,5,2,4,8,1,2,1,5,71,10,1,2,6,1,1,3,2],
  .large 383 [71,559] [732],
  .small [2,5,4,1,5],
  .large 100199009 [733] [734],
  .small [139,2,21,3,1,5,3,32,1,14,4,1,5,4,1,6,1],
  .large 264 [195,512] [93,571],
  .large 200402193 [749] [750],
  .small [9,3,3,1,4,1,28,2,4,1,6,1,3,16,5,8,1,2,1,37,10,1,2,14,2,1,5,4,1,6,1,39,3,11]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid007 : Valid state007 :=
  segments_valid lookup groups007 valid006 (by decide +kernel)

private def state008 : State := ⟨1603251395,3206502793,1603251379,(1603251374,1603251379) :: (801609152,801609157) :: state007.records⟩
private def groups008 : List Segment := [
  .small [1,16,2],
  .large 400804503 [762] [763],
  .large 697 [772] [83,627],
  .small [2,9,3,6,1,4,1,17,1,6,1,4,1,8,90,4,2,2,2,4,2,1,5,4,1,6,1,16,2,1,4,1,8,1,3,6,1,4,1],
  .large 4094 [773] [315,501],
  .small [1,2,1,5,1,250,19,1,1,4,1],
  .large 24538 [774] [351,475],
  .small [5,2,1,8,1,2,1,12,6,4,2,66,7,5,4,1,6,1,21,2,1,8,1,3,3,4,5,5,1,1],
  .large 3279 [352,471] [262,536],
  .small [2,16,35,3,2,1,2,1,7,2,3,5,10,3,6,1,4,1,3,21,6,4,1,6,1,3,3,6,1,4,1,21,3,1,4,1,8,21,2,5,15,2,1,12,6,99,3,10,1,6,1],
  .large 801608517 [775] [776],
  .small [9,6,1,5]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid008 : Valid state008 :=
  segments_valid lookup groups008 valid007 (by decide +kernel)

private def state009 : State := ⟨3206561495,6413122933,3206541787,(3206541782,3206541787) :: state008.records⟩
private def groups009 : List Segment := [
  .small [19,5,1,5,4,1,6,1,26,158,2,11,1,21,3,1,5,4,1,1,6,14,9,1,8,1,2,1],
  .large 16637 [404,472] [780],
  .small [1],
  .large 294 [259,576] [97,640],
  .small [29,1,5,1,8,1,2,1,11,2,5,3,89,3,1,20,2,1,1,8,1,2,1,73,4,4,6,9,1,5,11,18,5,2,122,4,2,1,2,1,11,146,5,39,8,1,6,1,4,1],
  .large 1497 [241,584] [781],
  .small [29,4,4,1,1,24],
  .large 1603270887 [782] [783],
  .small [6,2,1,8,1,2,1,10],
  .large 666 [327,560] [82,121,357],
  .small [2,34,2,52,2,25,5,9,3,1,3,2,1,5,4,1,6,1,5,4,3,1,5,4,1,6,1,8,9,116,5,6,6,166,2],
  .large 13395 [397,515] [786],
  .small [10,10,1],
  .large 5030 [412,496] [318,567],
  .small [4,5,1,3,49,2]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid009 : Valid state009 :=
  segments_valid lookup groups009 valid008 (by decide +kernel)

private def state010 : State := ⟨6413145570,12826290257,6413144737,(6413144732,6413144737) :: state009.records⟩
private def groups010 : List Segment := [
  .small [73,13,9,1,8,1,2,1,79,5,17,1,5,1,5,1,34,8,1,4,1],
  .large 28513 [362,534] [460,463],
  .small [5,1,5,1,4,1,14,1,3,6,1,4,1,52,2,1,5,4,1,6,1,4,2,22,9,5,10,21,5,5,1,8,1,2,1,23,1,1,4,1,6,1,4,1],
  .large 862 [787] [138,645],
  .small [16,7,18,3,12,6,1,5,4,1,1,5,1,14,8,1,6,1,12,6,5,1,8,1,2,1,15,1,1,6,1,5,8,3,2,7,5,46,2,80,5,5,4,1,6,1,15,3,29,1],
  .large 3206552937 [788] [789],
  .small [28,9,1,6,1,27,3,14,4,4,1,6,1,5,1,7,5,4,1,6,1,109,4,6,1],
  .large 583 [82,684] [792]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid010 : Valid state010 :=
  segments_valid lookup groups010 valid009 (by decide +kernel)

private def state011 : State := ⟨12826406810,25652813625,12826393273,(12826393268,12826393273) :: state010.records⟩
private def groups011 : List Segment := [
  .small [5,5,52,3],
  .large 153955 [479,487] [793],
  .small [10,1,1,5],
  .large 6413093661 [794] [795],
  .small [2,1,70,2,1,5,10,1,6,1,4,1,7,1,4,1,20,20,2,3,3,6,1,4,1,8,16,6,4,1,6,1,63,8,1,37,4,6,1,4,8,1,3,17,5,4,1,5,4,1,6,1,2,1,2,1,8,4],
  .large 265 [41,722] [373,588],
  .small [3,2,5,1,8,1,3,1,1,4,12,4,26,6,14,4,4,1,6,1,96,28,8,1,1,5,29,6,6,182,1,2,1,10],
  .large 1203 [123,688] [156,261,275],
  .small [4,10,1,2,21,3,14,4,4,1,6,1,6,7,5,4,1,4,6,3,3,22,5,3,4,249,2],
  .large 10727 [378,587] [443,547],
  .small [1,5,1,2,3,1,13,12,4,1,8,1]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid011 : Valid state011 :=
  segments_valid lookup groups011 valid010 (by decide +kernel)

private def state012 : State := ⟨25652872751,51305743177,25652813779,(25652813774,25652813779) :: state011.records⟩
private def groups012 : List Segment := [
  .small [2,1,10,21,5,1,4,1,12,6,16,2,9,3,4,2],
  .large 12826406865 [797] [798],
  .small [34,5,10,7,1,1,44,3],
  .large 17473 [332,632] [801],
  .small [8,3,1,5,1,5,4,1,6,1,237,3,3,1,1,1,27,18,1,2,8,1,2,1,21,3,3,4,1,15,1,17,27,6,9,1,8,1,2,1,1,5,10,1,6,1,3,3,5,1,1,5,4,1,1,5,1],
  .large 34355 [359,619] [802],
  .small [11],
  .large 348 [48,741] [61,724],
  .small [1,13],
  .large 3444 [803] [261,659],
  .small [4,4,4,2,3,1,10,17,3,2,1,2,1,27,8,1,8,2,10,1,2,1,34,2,5,1],
  .large 536 [340,630] [142,698],
  .small [4,2,2,1,1,8,1,2,1,77,1,8,1,2,1,5,1,2,31,6,2,1,93,10],
  .large 1686 [149,695] [804],
  .small [8,58,5]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid012 : Valid state012 :=
  segments_valid lookup groups012 valid011 (by decide +kernel)

private def state013 : State := ⟨25653138079,51306038861,25652813779,state012.records⟩
private def groups013 : List Segment := [
  .small [1,5,4,9,5,4,1,6,1,10,10,2,1,1,8,1,2,1,4,2,1,5,4,49,5,2,4,1,6,1],
  .large 355 [42,185,497] [197,682],
  .small [5,13,9,1,1,10,1,1,5,7,5,13,6,10,11,10,1,4,7,2,3,2,1,2,1,9,19,2,6,1,2,4,8,6,3],
  .large 1612 [805] [193,685],
  .small [61,1,2,1,110,9,1,3,6,1,4,1,195,3,1,10],
  .large 11781 [348,623] [393,602],
  .small [4,7,5,8,1,2,1,11,6,1,8,1,2,1,18,6,2,1,2,1,49,7,1,3,6,1,4,1],
  .large 61682 [488,545] [486,551],
  .small [2,1,1,13,27,7],
  .large 480 [136,701] [806],
  .small [1,3,45,2,1,2,1,28,8,1,4,1],
  .large 10376 [807] [368,617],
  .small [4,4,1,6,1],
  .large 177913 [484,552] [808],
  .small [5,9,22,5,8]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid013 : Valid state013 :=
  segments_valid lookup groups013 valid012 (by decide +kernel)

private def state014 : State := ⟨102612213491,205224426997,102612213283,(102612213278,102612213283) :: (51306038864,51306038869) :: state013.records⟩
private def groups014 : List Segment := [
  .small [1,2,1],
  .large 25652900781 [809] [810],
  .small [6,28,11,6,5,1,2],
  .large 1652 [811] [145,715],
  .small [2,3,3],
  .large 662 [99,219,448] [90,208,469],
  .small [4,5,1,47,1,7,5,4,1,6,1,15,3,5,1,6,2,1,9,7,79,4,10,1,1,8,1,2,1,6,26,1,3,10,1,6,1],
  .large 1076 [812] [120,181,465],
  .small [7,99,6,4,1,5,1,1,3,3],
  .large 146122 [813] [477,585],
  .small [1,1,2,5,5,1,5,4,1,6,1,10,3,5,4,1,6,1,9,1,2,24,5,1,6,5,1,3,3],
  .large 13688 [426,607] [402,622],
  .small [4,2,34,4,1,1,8,1,2,1,11,1,11,1,3,3,2],
  .large 51306010513 [814] [815],
  .small [2,1,2,32,2,3,3,16,2,1,23,15,3,6,1,4,1,22,2,4,27,1,4,6,6,2,1,2,1,17,1]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid014 : Valid state014 :=
  segments_valid lookup groups014 valid013 (by decide +kernel)

private def state015 : State := ⟨102612324098,205224648211,102612213283,state014.records⟩
private def groups015 : List Segment := [
  .small [2,12,4,1,10,1],
  .large 86513 [502,590] [816],
  .small [1,9,16,5,10,4,1,2,1,3,24,9,1,4,1,3,2,1,8,1,2,1,8,4,3,2,1,8,1,2,1,6,1,5,4,1,6,1,17,5,2],
  .large 417 [114,129,527] [81,190,519],
  .small [2,1],
  .large 13629 [395,648] [817],
  .small [9,1,5,11,56,5,2,1,2,1,14,20,2,2,79,7,1,1,1,5,4,1,1,2,11,5,1,9,1,1,5,1],
  .large 970 [818] [111,206,490],
  .small [2,9,1,1,1,8,1,2,1,30,6,1,5,9,1,2,2,1,2,1,14,2,1,1,8,1,2,1],
  .large 6710 [819] [342,669],
  .small [4,2,1,2,1,167,1,2,197,10,1,3,6,31,2,29,1,7,5,4,1,6,1,2,1,2,1,10],
  .large 1262 [820] [220,713],
  .small [3]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid015 : Valid state015 :=
  segments_valid lookup groups015 valid014 (by decide +kernel)

private def state016 : State := ⟨205224987130,410449974255,205224986959,(205224986954,205224986959) :: state015.records⟩
private def groups016 : List Segment := [
  .small [2,1,5,1,3,11,4,4,1,6,1],
  .large 487603 [530,565] [821],
  .small [4,1,7,3,2,3,3,6,1,4,1,8,29,5,11,36,1,3,1,1,1,8,1,2,1,103,7,26,1,6,1,10,2,1,1,4,28,7,1,8,1,2,1,17,1,9,3,2,4,1,3,2,31,3,2,7,1,1,2,1,26,1,3,4,57,1,4,10,1,6,1],
  .large 270 [363,655] [50,765],
  .small [6,5,2,5,4,1,6,1,12,1,5,11,20,5,5,3,1,3,6,1,5,4,1,2,4,1],
  .large 5013 [245,705] [291,691],
  .small [3,6,1,4,1,7],
  .large 102612169232 [822] [823],
  .small [25,8,2,1,2,1,11,2,5,8,1,2,1,40,8,1,5,11,21,1,2,1,8,4,4,1]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid016 : Valid state016 :=
  segments_valid lookup groups016 valid015 (by decide +kernel)

private def state017 : State := ⟨410450012782,820900025567,410449974373,(410449974368,410449974373) :: state016.records⟩
private def groups017 : List Segment := [
  .small [1,10,9,5,4,1,1,8,1,2,1,9],
  .large 205224987186 [826] [827],
  .small [2,1,13],
  .large 2002 [258,736] [516,626],
  .small [1,11,1,5,1,5,1,3],
  .large 587 [828] [151,760],
  .small [4,4,1,6,1,10,3,5,4,1,2,2,5,1,2,1,100,4,2,1,6,1,14,9,1,8,1,2,1,47,1,6,8,140,2,36],
  .large 973 [107,771] [829],
  .small [4,5,5,3,6,1,4,1,12,3,3,6,1,4,1,11,24,1],
  .large 30495 [442,665] [830],
  .small [3,1,4,1,8,4,3,3,6,1,4,1],
  .large 1753 [153,758] [350,702],
  .small [5,7,5,4,1,6,1,22,2,2,6,1,2,1,32,4,8,15,1,6,1,4,1,8,9],
  .large 1643 [409,672] [197,752],
  .small [2,32,4,5,1,1,5,4,1,6,1,95,1,2,4,1,4,1,7,5,2,1,2]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid017 : Valid state017 :=
  segments_valid lookup groups017 valid016 (by decide +kernel)

private def state018 : State := ⟨820900771619,1641801543241,820900090453,(820900090448,820900090453) :: state017.records⟩
private def groups018 : List Segment := [
  .small [1,55,4,1,6,1,4,1,7,5,2,1,2,1,11,17,2,6,24,4,2,1,5,3,3,26,3,1,2,4,5],
  .large 1052 [113,769] [269,725],
  .large 29113 [831] [438,666],
  .small [2,1,1,2,32,2,2,1,2,1,20,4,3,3,6,1,4,1],
  .large 5848 [832] [255,739],
  .small [14,6,2,34,6],
  .large 410450041293 [833] [834],
  .small [2,1,5,1,14,4,10],
  .large 103062 [459,671] [449,676],
  .small [3,5,4,1,1,6,26,4,3,1,1,1,7,5,11],
  .large 5282 [281,744] [439,683],
  .small [1,1,2,1,18,6,2,1,2,1,5,5,2,4,1,6,1,8,5,5,4,1,6,1,13,9,1,6,1,3,3,8,4,5,1,4,7,10,8,3,7,3,5,3,4,4,1,6,1,4,7],
  .large 525 [370,711] [131,777],
  .small [4,1,2,2,1,26,1,2,1],
  .large 571926 [835] [592,593]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid018 : Valid state018 :=
  segments_valid lookup groups018 valid017 (by decide +kernel)

private def state019 : State := ⟨820901276033,1641802552069,820900090453,state018.records⟩
private def groups019 : List Segment := [
  .small [1,5,4,1,6,1,102,1,5,4,1,6,1,3,10,10,1],
  .large 8754 [836] [354,716],
  .small [10,22,2,1,1,2,9,1,7,5,8,4,3,1,1,1,48,10,2,14,2,1,1,8,1,2,1,10,12,4,1,2,1,17,1,4,4,1,2,1,7,2,3,19,1,4,1,2,9,18,1,5,4,1,6,1,9],
  .large 403298 [577,605] [837],
  .small [1,5,1,8,1,2,1],
  .large 3870 [252,753] [307,740],
  .small [28,8,1,4,1,69,3,3,3,6,1,4,1,8,4,2,1,2,1,13,4,1,16,2,10,1,6,1,9,3,1,4,1,2,3,1,8,1,2,1],
  .large 37255 [387,708] [838],
  .small [11],
  .large 50318 [839] [494,656],
  .small [2,1,1,8,1,2,1,10,118,4,4,1,1,8,1,2,1]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid019 : Valid state019 :=
  segments_valid lookup groups019 valid018 (by decide +kernel)

private def state020 : State := ⟨820902317104,1641804152573,820900090453,state019.records⟩
private def groups020 : List Segment := [
  .large 664 [413,692] [81,784],
  .small [2,11,9,1,5,11,4,1,8,1,2,1,8,95,3,1,1,8,1,2,1,21,3,3,3,6,1,5,4,1,1,8,1,2,1,10],
  .large 300902 [840] [563,618],
  .small [30,16,2,1,5,1,5,6],
  .large 3529 [215,759] [271,747],
  .small [5,1,5,6,5,1,20,2,2,13],
  .large 371392 [572,610] [554,629],
  .small [1,7,5,4,1,6,1],
  .large 361864 [841] [517,646],
  .small [5,23,10,1,5,11,17,2,4,1,6,1,11,2,5,4,1,6,1,86,4,3,3,6,1,5,239,1,4,1,6,1,17,1,4,1,4,2,1,8,5,5,4,1,6,1,78,2,3,1,3,3,2,1,2,1,11],
  .large 1493 [842] [242,754],
  .small [2,16,1,8,6,8,1,1,1,98,10,1,4,1,12,3,3,6,1,4]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid020 : Valid state020 :=
  segments_valid lookup groups020 valid019 (by decide +kernel)

private def state021 : State := ⟨820903113608,1641804877685,820900090453,state020.records⟩
private def groups021 : List Segment := [
  .small [1,5,1,4,11,3,1,4,1,81,11,2,1,6,1],
  .large 786 [843] [148,249,548],
  .small [7,5,4,1,6,1,6,6,1,5,4,1,1,8,1,2,1,1,6,5,19,5,1,5,4,1,6,1,14,4,5,1,8,1,2,1,33,3,1,3,6,1,6,1,1,7,14,1,1,8,1,2,1,43,3,1,1,8,1,2,1,2,4,4,15,2,3,11],
  .large 2297 [224,756] [172,768],
  .small [18,1,1,4,19,1,3,5,36,1,2,1,2,5,5,4,1,1,8,1,2,1,172,2,2,1,3],
  .large 776662 [844] [570,613],
  .small [2,3,3,6,1,3,6,1,6,1,35],
  .large 15781 [437,686] [408,694],
  .small [4,2,1,4,1,12,2,1,2,1,17,1,1,7,1,2,1,72,3]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid021 : Valid state021 :=
  segments_valid lookup groups021 valid020 (by decide +kernel)

private def state022 : State := ⟨820903156211,1641804982111,820900090453,state021.records⟩
private def groups022 : List Segment := [
  .small [3,12,6,1,1,4,14,4,7,2,3],
  .large 5640 [524,638] [238,755],
  .small [5,1,8,1,1,1,1,163,3,1,6,1,85,5,2,1,2,1,2,4,1,5,4,1,6,1,16,4,2,1,6,1,7,26,3,10,2,6,9,3,6,1,4,1],
  .large 24291 [377,709] [845],
  .small [2,1,1,5,4,1,6,1,15,64,4,3,3,1,3,3,4,2,1,5,4,1,1,3,2,1,38,4,4,4,21,1,226,19,1,4,1,6,1,217,5,10,1,5,41,1,2,12,1,5,2,1,2,1,19,14,175,4,4,1,4,1,7,17,5,2,4,1,8,1,2,1],
  .large 845 [117,401,447] [495,654],
  .small [18,1,2,1,2,1,30,33,2,1,8,4],
  .large 10199 [454,673] [846],
  .small [1]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid022 : Valid state022 :=
  segments_valid lookup groups022 valid021 (by decide +kernel)

private def state023 : State := ⟨1641805360295,3283610718391,1641805023823,(1641805023818,1641805023823) :: state022.records⟩
private def groups023 : List Segment := [
  .small [9,3,6,1,4,1,8,6,1,2,1,53,3,1,2,1,4,3,67,3,6,1,4],
  .large 7636 [847] [320,723],
  .small [2,1,6,1],
  .large 2821 [390,706] [309,738],
  .small [2,2,1,3,16,1,3,1],
  .large 3401 [274,746] [526,637],
  .small [1,7],
  .large 820901853512 [848] [849],
  .small [2,1,2,116,3,5,2,1,2,1,13,32,7,5,10,5,11],
  .large 196222 [546,651] [850],
  .small [2,1,8,1,2,1,15,2,1,8,1,2,1,3,3,1,4,1,136,2],
  .large 137025 [521,658] [851],
  .small [2,1,52,2,28,9,8,3,4,5,3,143,1,62,4,36,11,8,3,2,11],
  .large 710 [88,365,535] [461,693],
  .small [5,8,1,2,1,8,1,3,5,1,8,1,2,1],
  .large 1306 [852] [155,779],
  .small [43,4,3,1,4,1,24,13,4,4,3,6,1,1,3,1,49,49,3,4,3,6,1,3,2,6,114]]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem valid023 : Valid state023 :=
  segments_valid lookup groups023 valid022 (by decide +kernel)

end A213536Events
namespace A213536Events

open OMA.S_oeis_a213536
/-- The complete record table covers the original registered differences. -/
theorem complete_table {n v : ℕ} :
    (n,v) ∈ state023.records ↔ n ≤ 1641805360295 ∧ IsRecord n ∧ d n=v :=
  valid023.exact_records n v

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
/-- Every record difference in the finite range and its successor at distance four are prime. -/
theorem finite_range {n : ℕ} (hn : n ≤ 1641805360295) (r : IsRecord n) :
    (d n).Prime ∧ (d n+4).Prime := by
  let pairs : List ({p : ℕ // Nat.Prime p} × {p : ℕ // Nat.Prime p}) := [(lookup 848,lookup 849),(lookup 833,lookup 834),(lookup 826,lookup 827),(lookup 822,lookup 823),(lookup 814,lookup 815),(lookup 809,lookup 810),(lookup 797,lookup 798),(lookup 794,lookup 795),(lookup 788,lookup 789),(lookup 782,lookup 783),(lookup 775,lookup 776),(lookup 762,lookup 763),(lookup 749,lookup 750),(lookup 733,lookup 734),(lookup 719,lookup 720),(lookup 699,lookup 700),(lookup 680,lookup 681),(lookup 663,lookup 664),(lookup 643,lookup 644),(lookup 620,lookup 621),(lookup 596,lookup 597),(lookup 574,lookup 575),(lookup 543,lookup 544),(lookup 507,lookup 508),(lookup 473,lookup 474),(lookup 422,lookup 423),(lookup 382,lookup 383),(lookup 328,lookup 329),(lookup 282,lookup 283),(lookup 226,lookup 227),(lookup 159,lookup 160),(lookup 89,lookup 90),(lookup 37,lookup 38),(lookup 21,lookup 22),(lookup 11,lookup 12),(lookup 5,lookup 6),(lookup 3,lookup 4)]
  have table : state023.records.map Prod.snd = pairs.map (fun v => v.1.val) := by decide +kernel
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
def H1 : Prop := ∀ n : ℕ, 1641805360295 < n → IsRecord n →
    (n < 2+2*(d n+4).sqrt ∨ ∃ t, n ≤ t+2*(d n+4).sqrt ∧ t < n ∧ d t ≠ 1) →
    (d n).Prime ∧ (d n+4).Prime

/-- On the remaining isolated records, any small candidate factor of the companion must also test the odd-position offset. -/
def H2 : Prop := ∀ n : ℕ, 1641805360295 < n → IsRecord n →
    2+2*(d n+4).sqrt ≤ n → (∀ t, n ≤ t+2*(d n+4).sqrt → t < n → d t=1) →
    ∀ q : ℕ, q.Prime → q ∣ d n+4 → q^2 ≤ d n+4 → a (n-1) ≡ n+1 [MOD q]

theorem main : H1 → H2 → OMA.R_oeis_a213536_R1.H1 := by
  intro crowded alignment n _ recordFact _
  by_cases early : n ≤ 1641805360295
  · exact A213536Events.finite_range early recordFact
  have late : 1641805360295 < n := by omega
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
