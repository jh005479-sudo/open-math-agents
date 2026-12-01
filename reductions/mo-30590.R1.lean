import OMAStatements.S_mo_30590

/-!
# Uniform short intervals for the second Hardy–Littlewood conjecture

This file proves the inequality unconditionally when the smaller summand is at most 210. The starting point may be arbitrarily large. We check all residues of the starting
point against a finite list of small primes. Each base-4096 digit is zero or one,
so remainder modulo 4095 counts all surviving positions in the certified range.
The proof is an elementary formal verification of a range covered by earlier
work on admissible sets, including Gordon and Rodemich, *Dense admissible sets*.
Segal and Schinzel–Sierpiński studied the original prime-counting inequality.
The existing project reduction using residues modulo 30 covers short sides up to 68.
-/

/-! Counting primes with one binary place per base-4096 digit.
The residue modulo 4095 counts the surviving places for every width below 4095. -/
namespace WindowPacked

private def pack (f : ℕ → Bool) (w : ℕ) : ℕ :=
  match w with
  | 0 => 0
  | k+1 => (if f 0 then 1 else 0) + 4096 * pack (fun i => f (i+1)) k

private theorem digit_and (a b : Bool) (x y : ℕ) :
    (((if a then 1 else 0)+4096*x) &&& ((if b then 1 else 0)+4096*y)) =
    (if a && b then 1 else 0)+4096*(x &&& y) := by
  let l : ℕ := (if a then 1 else 0)+4096*x
  let r : ℕ := (if b then 1 else 0)+4096*y
  have d := Nat.and_div_two_pow (a:=l) (b:=r) (n:=12)
  have e := Nat.and_mod_two_pow (a:=l) (b:=r) (n:=12)
  change (l &&& r)/4096=l/4096 &&& r/4096 at d
  change (l &&& r)%4096=(l%4096) &&& (r%4096) at e
  have split := Nat.mod_add_div (l &&& r) 4096
  change l &&& r = _
  cases a <;> cases b <;> simp [l,r,Nat.add_mul_div_left] at * <;> omega

theorem pack_and (f g : ℕ → Bool) (w : ℕ) :
    pack f w &&& pack g w = pack (fun i => f i && g i) w := by
  induction w generalizing f g with
  | zero => simp [pack]
  | succ w ih =>
    simp only [pack,digit_and]
    rw [ih]

theorem residue (f : ℕ → Bool) {w : ℕ} (hw : w<4095) :
    pack f w % 4095 = Nat.count (fun i => f i=true) w := by
  induction w generalizing f with
  | zero => rfl
  | succ w ih =>
    let tail := fun i => f (i+1)
    have rem := ih tail (by omega)
    have bound := Nat.count_le (fun i => tail i=true) (n:=w)
    rw [pack,Nat.count_succ']
    change ((if f 0 then 1 else 0)+4096*pack tail w)%4095 =
      Nat.count (fun i => tail i=true) w + _
    cases eq : f 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

private def Valid (x w b : ℕ) := ∃ f : ℕ → Bool, b=pack f w ∧
    ∀ i, i<w → (x+i+1).Prime → f i=true

private def allowed (w p r : ℕ) := pack (fun i => decide ((r+i+1)%p≠0)) w

theorem narrow {x w b p : ℕ} (v : Valid x w b) (hp : 2≤p) (hx : p≤x) :
    Valid x w (b &&& allowed w p (x%p)) := by
  obtain ⟨f,rfl,ok⟩:=v
  refine ⟨_,pack_and _ _ _,?_⟩
  intro i hi prime
  have nonzero : (x+i+1)%p≠0 := by
    intro h
    rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h) with h|h <;> omega
  have cong : (x%p+i+1)%p=(x+i+1)%p := by simp [Nat.add_assoc]
  simp [ok i hi prime,cong,nonzero]

theorem bound {x w b k : ℕ} (hw : w<4095) (good : Valid x w b) (h : b%4095≤k) :
    (x+w).primeCounting ≤ x.primeCounting+k := by
  obtain ⟨f,rfl,v⟩:=good
  rw [residue f hw] at h
  have c := (Nat.count_mono_left (p:=fun i => (x+i+1).Prime) (q:=fun i => f i=true) v).trans h
  change Nat.count Nat.Prime (x+w+1) ≤ Nat.count Nat.Prime (x+1)+k
  rw [show x+w+1=x+1+w by omega,Nat.count_add]
  exact Nat.add_le_add_left (by simpa only [Nat.add_right_comm] using c) _

end WindowPacked


namespace WindowPacked

private def wheel (w p : ℕ) := (List.range p).map (allowed w p)

private def sieve (k b : ℕ) : List (List ℕ) → Bool
  | [] => decide (b%4095≤k)
  | row::rs => decide (b%4095≤k) || row.all (fun v => sieve k (b &&& v) rs)

theorem sieve_sound {x w k : ℕ} (hw : w<4095) (ps : List ℕ)
    (bounded : ∀ p ∈ ps, 2≤p ∧ p≤x) (b : ℕ) (good : Valid x w b)
    (ok : sieve k b (ps.map (wheel w))=true) : (x+w).primeCounting≤x.primeCounting+k := by
  induction ps generalizing b with
  | nil =>
    exact bound hw good (by simpa [sieve] using ok)
  | cons p ps ih =>
    obtain ⟨hp,hx⟩:=bounded p (by simp)
    simp only [List.map_cons,sieve,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    rcases ok with ok|ok
    · exact bound hw good ok
    · have member : allowed w p (x%p) ∈ wheel w p := by
        apply List.mem_map.mpr
        exact ⟨x%p,List.mem_range.mpr (Nat.mod_lt _ (by omega)),rfl⟩
      exact ih (fun q hq => bounded q (by simp [hq])) _ (narrow good hp hx) (ok _ member)

private def initial (w : ℕ) := pack (fun _ => true) w

theorem interval {w k : ℕ} (hw : w<4095) (ps : List ℕ)
    (ok : sieve k (initial w) (ps.map (wheel w))=true)
    (x : ℕ) (hx : ∀ p∈ps, 2≤p ∧ p≤x) : (x+w).primeCounting ≤ x.primeCounting+k :=
  sieve_sound hw ps hx _ ⟨fun _ => true,rfl,fun _ _ _ => rfl⟩ ok

end WindowPacked


namespace WindowPacked

/-- The first and last window length in a row have the indicated shared upper bound. -/
private structure Cover where
  lo : ℕ
  hi : ℕ
  num : ℕ
  deriving DecidableEq, Repr

private def Cover.proved (threshold : ℕ) (e : Cover) : Prop :=
  e.num ≤ e.lo.primeCounting ∧ ∀ x, threshold ≤ x →
    (x+e.hi).primeCounting ≤ x.primeCounting + e.num

theorem join {threshold : ℕ} {e : Cover} {rest : List Cover}
    (he : Cover.proved threshold e) (hr : ∀ b∈rest,Cover.proved threshold b) :
    ∀ b∈e::rest,Cover.proved threshold b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|h
  · exact he
  · exact hr b h

theorem limited {limit threshold : ℕ} {points : List Cover}
    (covered : ∀ n : Fin (limit+1), 2≤n.val → ∃ e∈points,e.lo≤n.val ∧ n.val≤e.hi)
    (cert : ∀ b∈points,Cover.proved threshold b)
    (small : ∀ x y : Fin threshold, 2≤x.val → 2≤y.val →
      (x.val+y.val).primeCounting ≤ x.val.primeCounting+y.val.primeCounting)
    {x y : ℕ} (lo : 2≤y) (hy : y≤x) (hi : y≤limit) :
    (x+y).primeCounting ≤ x.primeCounting+y.primeCounting := by
  by_cases hx : x<threshold
  · exact small ⟨x,hx⟩ ⟨y,hy.trans_lt hx⟩ (lo.trans hy) lo
  obtain ⟨e,mem,lower,upper⟩ := covered ⟨y,by omega⟩ lo
  obtain ⟨count,bound⟩ := cert e mem
  exact (Nat.monotone_primeCounting (Nat.add_le_add_left upper x)).trans <|
    (bound x (by omega)).trans <| Nat.add_le_add_left (count.trans <| Nat.monotone_primeCounting lower) _

theorem block_bound (B : ℕ)
    (uniform : ∀ x, 2≤x → (x+B).primeCounting≤x.primeCounting+B.primeCounting)
    (x q : ℕ) (hx : 2≤x) :
    (x+q*B).primeCounting ≤ x.primeCounting+q*B.primeCounting := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc]
    have inc := uniform (x+q*B) (by omega)
    omega

end WindowPacked

namespace WindowPacked

private def ps2 : List ℕ := [2]
set_option maxRecDepth 16000 in
private theorem run2 : sieve 1 (initial 2) (ps2.map (wheel 2))=true := by decide +kernel
private theorem part2 : Cover.proved 13 ⟨2,2,1⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps2 run2
    intro p hp
    simp only [ps2,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps4 : List ℕ := [2]
set_option maxRecDepth 16000 in
private theorem run4 : sieve 2 (initial 4) (ps4.map (wheel 4))=true := by decide +kernel
private theorem part4 : Cover.proved 13 ⟨3,4,2⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps4 run4
    intro p hp
    simp only [ps4,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps6 : List ℕ := [2]
set_option maxRecDepth 16000 in
private theorem run6 : sieve 3 (initial 6) (ps6.map (wheel 6))=true := by decide +kernel
private theorem part6 : Cover.proved 13 ⟨5,6,3⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps6 run6
    intro p hp
    simp only [ps6,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps10 : List ℕ := [2,3]
set_option maxRecDepth 16000 in
private theorem run10 : sieve 4 (initial 10) (ps10.map (wheel 10))=true := by decide +kernel
private theorem part10 : Cover.proved 13 ⟨7,10,4⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps10 run10
    intro p hp
    simp only [ps10,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps12 : List ℕ := [2,3]
set_option maxRecDepth 16000 in
private theorem run12 : sieve 5 (initial 12) (ps12.map (wheel 12))=true := by decide +kernel
private theorem part12 : Cover.proved 13 ⟨11,12,5⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps12 run12
    intro p hp
    simp only [ps12,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps16 : List ℕ := [2,3]
set_option maxRecDepth 16000 in
private theorem run16 : sieve 6 (initial 16) (ps16.map (wheel 16))=true := by decide +kernel
private theorem part16 : Cover.proved 13 ⟨13,16,6⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps16 run16
    intro p hp
    simp only [ps16,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps18 : List ℕ := [2,3]
set_option maxRecDepth 16000 in
private theorem run18 : sieve 7 (initial 18) (ps18.map (wheel 18))=true := by decide +kernel
private theorem part18 : Cover.proved 13 ⟨17,18,7⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps18 run18
    intro p hp
    simp only [ps18,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps22 : List ℕ := [2,3]
set_option maxRecDepth 16000 in
private theorem run22 : sieve 8 (initial 22) (ps22.map (wheel 22))=true := by decide +kernel
private theorem part22 : Cover.proved 13 ⟨19,22,8⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps22 run22
    intro p hp
    simp only [ps22,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps28 : List ℕ := [2,3,5]
set_option maxRecDepth 16000 in
private theorem run28 : sieve 9 (initial 28) (ps28.map (wheel 28))=true := by decide +kernel
private theorem part28 : Cover.proved 13 ⟨23,28,9⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps28 run28
    intro p hp
    simp only [ps28,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps30 : List ℕ := [2,3]
set_option maxRecDepth 16000 in
private theorem run30 : sieve 10 (initial 30) (ps30.map (wheel 30))=true := by decide +kernel
private theorem part30 : Cover.proved 13 ⟨29,30,10⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps30 run30
    intro p hp
    simp only [ps30,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps36 : List ℕ := [2,3,5]
set_option maxRecDepth 16000 in
private theorem run36 : sieve 11 (initial 36) (ps36.map (wheel 36))=true := by decide +kernel
private theorem part36 : Cover.proved 13 ⟨31,36,11⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps36 run36
    intro p hp
    simp only [ps36,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps40 : List ℕ := [2,3,5]
set_option maxRecDepth 16000 in
private theorem run40 : sieve 12 (initial 40) (ps40.map (wheel 40))=true := by decide +kernel
private theorem part40 : Cover.proved 13 ⟨37,40,12⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps40 run40
    intro p hp
    simp only [ps40,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps42 : List ℕ := [2,3,5]
set_option maxRecDepth 16000 in
private theorem run42 : sieve 13 (initial 42) (ps42.map (wheel 42))=true := by decide +kernel
private theorem part42 : Cover.proved 13 ⟨41,42,13⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps42 run42
    intro p hp
    simp only [ps42,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps46 : List ℕ := [2,3,5]
set_option maxRecDepth 16000 in
private theorem run46 : sieve 14 (initial 46) (ps46.map (wheel 46))=true := by decide +kernel
private theorem part46 : Cover.proved 13 ⟨43,46,14⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps46 run46
    intro p hp
    simp only [ps46,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps52 : List ℕ := [2,3,5]
set_option maxRecDepth 16000 in
private theorem run52 : sieve 15 (initial 52) (ps52.map (wheel 52))=true := by decide +kernel
private theorem part52 : Cover.proved 13 ⟨47,52,15⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps52 run52
    intro p hp
    simp only [ps52,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps58 : List ℕ := [2,3,5]
set_option maxRecDepth 16000 in
private theorem run58 : sieve 16 (initial 58) (ps58.map (wheel 58))=true := by decide +kernel
private theorem part58 : Cover.proved 13 ⟨53,58,16⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps58 run58
    intro p hp
    simp only [ps58,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps60 : List ℕ := [2,3,5]
set_option maxRecDepth 16000 in
private theorem run60 : sieve 17 (initial 60) (ps60.map (wheel 60))=true := by decide +kernel
private theorem part60 : Cover.proved 13 ⟨59,60,17⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps60 run60
    intro p hp
    simp only [ps60,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps66 : List ℕ := [2,3,5]
set_option maxRecDepth 16000 in
private theorem run66 : sieve 18 (initial 66) (ps66.map (wheel 66))=true := by decide +kernel
private theorem part66 : Cover.proved 13 ⟨61,66,18⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps66 run66
    intro p hp
    simp only [ps66,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps70 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run70 : sieve 19 (initial 70) (ps70.map (wheel 70))=true := by decide +kernel
private theorem part70 : Cover.proved 13 ⟨67,70,19⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps70 run70
    intro p hp
    simp only [ps70,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps72 : List ℕ := [2,3,5]
set_option maxRecDepth 16000 in
private theorem run72 : sieve 20 (initial 72) (ps72.map (wheel 72))=true := by decide +kernel
private theorem part72 : Cover.proved 13 ⟨71,72,20⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps72 run72
    intro p hp
    simp only [ps72,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps78 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run78 : sieve 21 (initial 78) (ps78.map (wheel 78))=true := by decide +kernel
private theorem part78 : Cover.proved 13 ⟨73,78,21⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps78 run78
    intro p hp
    simp only [ps78,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps82 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run82 : sieve 22 (initial 82) (ps82.map (wheel 82))=true := by decide +kernel
private theorem part82 : Cover.proved 13 ⟨79,82,22⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps82 run82
    intro p hp
    simp only [ps82,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps88 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run88 : sieve 23 (initial 88) (ps88.map (wheel 88))=true := by decide +kernel
private theorem part88 : Cover.proved 13 ⟨83,88,23⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps88 run88
    intro p hp
    simp only [ps88,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps96 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run96 : sieve 24 (initial 96) (ps96.map (wheel 96))=true := by decide +kernel
private theorem part96 : Cover.proved 13 ⟨89,96,24⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps96 run96
    intro p hp
    simp only [ps96,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps100 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run100 : sieve 25 (initial 100) (ps100.map (wheel 100))=true := by decide +kernel
private theorem part100 : Cover.proved 13 ⟨97,100,25⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps100 run100
    intro p hp
    simp only [ps100,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps102 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run102 : sieve 26 (initial 102) (ps102.map (wheel 102))=true := by decide +kernel
private theorem part102 : Cover.proved 13 ⟨101,102,26⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps102 run102
    intro p hp
    simp only [ps102,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps106 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run106 : sieve 27 (initial 106) (ps106.map (wheel 106))=true := by decide +kernel
private theorem part106 : Cover.proved 13 ⟨103,106,27⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps106 run106
    intro p hp
    simp only [ps106,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps108 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run108 : sieve 28 (initial 108) (ps108.map (wheel 108))=true := by decide +kernel
private theorem part108 : Cover.proved 13 ⟨107,108,28⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps108 run108
    intro p hp
    simp only [ps108,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps112 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run112 : sieve 29 (initial 112) (ps112.map (wheel 112))=true := by decide +kernel
private theorem part112 : Cover.proved 13 ⟨109,112,29⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps112 run112
    intro p hp
    simp only [ps112,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps126 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run126 : sieve 30 (initial 126) (ps126.map (wheel 126))=true := by decide +kernel
private theorem part126 : Cover.proved 13 ⟨113,126,30⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps126 run126
    intro p hp
    simp only [ps126,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps130 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run130 : sieve 31 (initial 130) (ps130.map (wheel 130))=true := by decide +kernel
private theorem part130 : Cover.proved 13 ⟨127,130,31⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps130 run130
    intro p hp
    simp only [ps130,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps136 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run136 : sieve 32 (initial 136) (ps136.map (wheel 136))=true := by decide +kernel
private theorem part136 : Cover.proved 13 ⟨131,136,32⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps136 run136
    intro p hp
    simp only [ps136,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps138 : List ℕ := [2,3,5,7]
set_option maxRecDepth 16000 in
private theorem run138 : sieve 33 (initial 138) (ps138.map (wheel 138))=true := by decide +kernel
private theorem part138 : Cover.proved 13 ⟨137,138,33⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps138 run138
    intro p hp
    simp only [ps138,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps148 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run148 : sieve 34 (initial 148) (ps148.map (wheel 148))=true := by decide +kernel
private theorem part148 : Cover.proved 13 ⟨139,148,34⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps148 run148
    intro p hp
    simp only [ps148,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps150 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run150 : sieve 35 (initial 150) (ps150.map (wheel 150))=true := by decide +kernel
private theorem part150 : Cover.proved 13 ⟨149,150,35⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps150 run150
    intro p hp
    simp only [ps150,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps156 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run156 : sieve 36 (initial 156) (ps156.map (wheel 156))=true := by decide +kernel
private theorem part156 : Cover.proved 13 ⟨151,156,36⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps156 run156
    intro p hp
    simp only [ps156,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps162 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run162 : sieve 37 (initial 162) (ps162.map (wheel 162))=true := by decide +kernel
private theorem part162 : Cover.proved 13 ⟨157,162,37⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps162 run162
    intro p hp
    simp only [ps162,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps166 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run166 : sieve 38 (initial 166) (ps166.map (wheel 166))=true := by decide +kernel
private theorem part166 : Cover.proved 13 ⟨163,166,38⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps166 run166
    intro p hp
    simp only [ps166,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps172 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run172 : sieve 39 (initial 172) (ps172.map (wheel 172))=true := by decide +kernel
private theorem part172 : Cover.proved 13 ⟨167,172,39⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps172 run172
    intro p hp
    simp only [ps172,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps178 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run178 : sieve 40 (initial 178) (ps178.map (wheel 178))=true := by decide +kernel
private theorem part178 : Cover.proved 13 ⟨173,178,40⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps178 run178
    intro p hp
    simp only [ps178,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps180 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run180 : sieve 41 (initial 180) (ps180.map (wheel 180))=true := by decide +kernel
private theorem part180 : Cover.proved 13 ⟨179,180,41⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps180 run180
    intro p hp
    simp only [ps180,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps190 : List ℕ := [2,3,5,7,11,13]
set_option maxRecDepth 16000 in
private theorem run190 : sieve 42 (initial 190) (ps190.map (wheel 190))=true := by decide +kernel
private theorem part190 : Cover.proved 13 ⟨181,190,42⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps190 run190
    intro p hp
    simp only [ps190,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps192 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run192 : sieve 43 (initial 192) (ps192.map (wheel 192))=true := by decide +kernel
private theorem part192 : Cover.proved 13 ⟨191,192,43⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps192 run192
    intro p hp
    simp only [ps192,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps196 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run196 : sieve 44 (initial 196) (ps196.map (wheel 196))=true := by decide +kernel
private theorem part196 : Cover.proved 13 ⟨193,196,44⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps196 run196
    intro p hp
    simp only [ps196,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps198 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run198 : sieve 45 (initial 198) (ps198.map (wheel 198))=true := by decide +kernel
private theorem part198 : Cover.proved 13 ⟨197,198,45⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps198 run198
    intro p hp
    simp only [ps198,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def ps210 : List ℕ := [2,3,5,7,11]
set_option maxRecDepth 16000 in
private theorem run210 : sieve 46 (initial 210) (ps210.map (wheel 210))=true := by decide +kernel
private theorem part210 : Cover.proved 13 ⟨199,210,46⟩ := by
  constructor
  · decide +kernel
  · intro x hx
    apply interval (by decide) ps210 run210
    intro p hp
    simp only [ps210,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega

private def points : List Cover := [⟨2,2,1⟩,⟨3,4,2⟩,⟨5,6,3⟩,⟨7,10,4⟩,⟨11,12,5⟩,⟨13,16,6⟩,⟨17,18,7⟩,⟨19,22,8⟩,⟨23,28,9⟩,⟨29,30,10⟩,⟨31,36,11⟩,⟨37,40,12⟩,⟨41,42,13⟩,⟨43,46,14⟩,⟨47,52,15⟩,⟨53,58,16⟩,⟨59,60,17⟩,⟨61,66,18⟩,⟨67,70,19⟩,⟨71,72,20⟩,⟨73,78,21⟩,⟨79,82,22⟩,⟨83,88,23⟩,⟨89,96,24⟩,⟨97,100,25⟩,⟨101,102,26⟩,⟨103,106,27⟩,⟨107,108,28⟩,⟨109,112,29⟩,⟨113,126,30⟩,⟨127,130,31⟩,⟨131,136,32⟩,⟨137,138,33⟩,⟨139,148,34⟩,⟨149,150,35⟩,⟨151,156,36⟩,⟨157,162,37⟩,⟨163,166,38⟩,⟨167,172,39⟩,⟨173,178,40⟩,⟨179,180,41⟩,⟨181,190,42⟩,⟨191,192,43⟩,⟨193,196,44⟩,⟨197,198,45⟩,⟨199,210,46⟩]
private theorem all_parts : ∀ e∈points,Cover.proved 13 e := by
  unfold points
  apply join part2
  apply join part4
  apply join part6
  apply join part10
  apply join part12
  apply join part16
  apply join part18
  apply join part22
  apply join part28
  apply join part30
  apply join part36
  apply join part40
  apply join part42
  apply join part46
  apply join part52
  apply join part58
  apply join part60
  apply join part66
  apply join part70
  apply join part72
  apply join part78
  apply join part82
  apply join part88
  apply join part96
  apply join part100
  apply join part102
  apply join part106
  apply join part108
  apply join part112
  apply join part126
  apply join part130
  apply join part136
  apply join part138
  apply join part148
  apply join part150
  apply join part156
  apply join part162
  apply join part166
  apply join part172
  apply join part178
  apply join part180
  apply join part190
  apply join part192
  apply join part196
  apply join part198
  apply join part210
  simp
set_option maxRecDepth 16000 in
private theorem covers_point :
    ∀ y : Fin 211, 2≤y.val → ∃ e∈points,e.lo≤y.val ∧ y.val≤e.hi := by
  have cert : ∀ y : Fin 211, 2≤y.val →
      points.any (fun e => decide (e.lo≤y.val ∧ y.val≤e.hi)) = true := by decide +kernel
  intro y hy
  simpa using List.any_eq_true.mp (cert y hy)

private theorem small_inputs : ∀ x y : Fin 13, 2≤x.val → 2≤y.val →
    (x.val+y.val).primeCounting≤x.val.primeCounting+y.val.primeCounting := by decide +kernel

theorem short_side {x y : ℕ} (hx : 2≤x) (hy : 2≤y) (short : min x y ≤ 210) :
    (x+y).primeCounting≤x.primeCounting+y.primeCounting := by
  rcases le_total y x with le|le
  · rw [Nat.min_eq_right le] at short
    exact limited covers_point all_parts small_inputs hy le short
  · rw [Nat.min_eq_left le] at short
    simpa only [Nat.add_comm] using limited covers_point all_parts small_inputs hx le short

theorem arbitrary_length (x t : ℕ) (hx : 2≤x) :
    (x+t*210).primeCounting ≤ x.primeCounting+t*(210:ℕ).primeCounting := by
  apply block_bound
  intro m hm
  exact short_side hm (by decide) (min_le_right _ _)
  exact hx
end WindowPacked


namespace WindowPacked

theorem prime_endpoint (x : ℕ) :
    ∃ u, x≤u ∧ (u+1).Prime ∧ u.primeCounting=x.primeCounting := by
  classical
  have existsP : ∃ k : ℕ, x+1≤k ∧ k.Prime := Nat.exists_infinite_primes _
  let p := Nat.find existsP
  have hp : x+1≤p ∧ p.Prime := Nat.find_spec existsP
  have before {n : ℕ} (base : x≤n) (hi : n<p) : n.primeCounting=x.primeCounting := by
    induction n,base using Nat.le_induction with
    | base => rfl
    | succ n le ih =>
      have composite : ¬(n+1).Prime := by
        intro h
        exact Nat.find_min existsP hi ⟨by omega,h⟩
      change Nat.count Nat.Prime (n+1+1)=_
      rw [Nat.count_succ,if_neg composite,Nat.add_zero]
      exact ih (by omega)
  refine ⟨p-1,by omega,?_,before (by omega) (by omega)⟩
  simpa only [show p-1+1=p by omega] using hp.2

end WindowPacked

namespace OMA.R_mo_30590_R1
/-- Comparable summands, each one less than a prime, after the certified windows. -/
def H1 : Prop := ∀ u v : ℕ, 211≤v → v≤u → u≤2*v → (u+1).Prime → (v+1).Prime →
    (u+v).primeCounting ≤ u.primeCounting + v.primeCounting

/-- Widely separated prime endpoints, beyond the same uniform range. -/
def H2 : Prop := ∀ u v : ℕ, 211≤v → 2*v<u → (u+1).Prime → (v+1).Prime →
    (u+v).primeCounting ≤ u.primeCounting + v.primeCounting

theorem main : H1 → H2 → type_of% @OMA.S_mo_30590.main := by
  intro close spaced x y hx hy
  by_cases short : min x y ≤ 210
  · exact WindowPacked.short_side hx hy short
  obtain ⟨u,ux,pu,cu⟩:=WindowPacked.prime_endpoint x
  obtain ⟨v,vy,pv,cv⟩:=WindowPacked.prime_endpoint y
  have largeX : 211≤u := by have := min_le_left x y; omega
  have largeY : 211≤v := by have := min_le_right x y; omega
  suffices endBound : (u+v).primeCounting≤u.primeCounting+v.primeCounting by
    rw [cu,cv] at endBound
    exact (Nat.monotone_primeCounting (Nat.add_le_add ux vy)).trans endBound
  rcases le_total v u with le|le
  · by_cases near : u≤2*v
    · exact close u v largeY le near pu pv
    · exact spaced u v largeY (by omega) pu pv
  · have h : (v+u).primeCounting≤v.primeCounting+u.primeCounting := by
      by_cases near : v≤2*u
      · exact close v u largeX le near pv pu
      · exact spaced v u largeX (by omega) pv pu
    simpa only [Nat.add_comm] using h
end OMA.R_mo_30590_R1
